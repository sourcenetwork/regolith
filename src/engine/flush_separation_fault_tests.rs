//! Power cuts around the two durable steps a separating flush takes, under a
//! fault shim: the sync of the blob file, and the MANIFEST batch that
//! publishes the table whose entries are pointers.
//!
//! The rule is `PointerHasBytes` in `proofs/tla/ValueSeparation.tla`: a
//! pointer a reopened version can read must name bytes that reached the
//! disk. Two orderings can break it, and each has a test here that fails if
//! the order is swapped back:
//!
//! - the MANIFEST batch becoming durable before the blob file's sync
//!   (RED `PointerBeforeFile`, and `ValueSeparation.tla`'s `WritePointer`
//!   guard would be `f \in onDisk` unmet);
//! - the blob file's directory not being made durable before the MANIFEST
//!   batch that names the file inside it, which loses the whole file on a
//!   power cut even though its bytes were synced.
//!
//! The shim is a [`MemEnv`] rather than the `LD_PRELOAD` harness the
//! `tests/` suites drive, because value separation's setter is
//! `pub(crate)` in this stage: a `tests/` binary cannot reach it. What the
//! shim reproduces is the part of a power cut that matters here, and the
//! module says so at each point rather than implying more.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use crate::env::{
    Capabilities, Env, FileLock, FileMeta, JoinHandle, MemEnv, ReadDir, ReadFile, WriteFile,
    WriteMode,
};
use crate::{Db, Options};

/// Small enough that the values below are separated.
const THRESHOLD: usize = 64;

/// The value every test writes, long enough to be separated.
fn large() -> Vec<u8> {
    vec![b'L'; 4096]
}

fn separating(env: Arc<dyn Env>) -> Options {
    Options::default()
        .max_background_compactions(0)
        .env(env)
        .value_separation(true)
        .value_separation_threshold(THRESHOLD)
}

/// What the shim can be told to do at the next durable step it sees.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
enum Arm {
    /// Nothing; every call is passed through.
    #[default]
    Nothing,
    /// The next blob file sync reports a failure, as a device that refused
    /// it does.
    FailBlobSync,
    /// The first MANIFEST write after a blob file was synced reports a
    /// failure, as a full disk does. That is the batch that publishes the
    /// version naming the file, not the file-id reservation an earlier
    /// seal made: the reservation comes before any blob exists.
    FailManifestWrite,
}

/// One durable step of a flush, in the order the flush made it.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Step {
    /// The blob file's bytes were synced.
    BlobSync,
    /// The `blobs` directory itself was synced, which is what makes the
    /// file's directory entry durable.
    BlobDirSync,
    /// The database directory was synced while a `blobs` directory existed
    /// inside it, which is what makes `blobs`'s own entry durable.
    BlobDirParentSync,
    /// One edit batch reached the MANIFEST.
    ManifestWrite,
}

/// The state the shim and every handle it hands out share.
#[derive(Debug, Default)]
struct Shared {
    /// The step to fail next, consumed by the call that meets it.
    arm: Mutex<Arm>,
    /// Set once a test asks for the journal, so the open's own MANIFEST
    /// writes are not mistaken for a flush's publication.
    watching: AtomicBool,
    /// The durable steps seen since the watch began, in the order they came.
    journal: Mutex<Vec<Step>>,
    /// Blob file syncs seen since the watch began.
    blob_syncs: AtomicUsize,
    /// MANIFEST writes seen since the watch began.
    manifest_writes: AtomicUsize,
    /// Whether a `blobs` directory sync was seen at all.
    blob_dir_synced: AtomicBool,
}

impl Shared {
    /// Start the journal, forgetting anything recorded before.
    fn watch(&self) {
        self.journal.lock().unwrap().clear();
        self.blob_syncs.store(0, Ordering::SeqCst);
        self.manifest_writes.store(0, Ordering::SeqCst);
        self.blob_dir_synced.store(false, Ordering::SeqCst);
        self.watching.store(true, Ordering::SeqCst);
    }

    /// Arm a step to fail, which also starts the journal.
    fn arm(&self, arm: Arm) {
        self.watch();
        *self.arm.lock().unwrap() = arm;
    }

    fn journal(&self) -> Vec<Step> {
        self.journal.lock().unwrap().clone()
    }

    fn note(&self, step: Step) {
        if !self.watching.load(Ordering::SeqCst) {
            return;
        }
        match step {
            Step::BlobSync => {
                self.blob_syncs.fetch_add(1, Ordering::SeqCst);
            }
            Step::BlobDirSync => self.blob_dir_synced.store(true, Ordering::SeqCst),
            Step::BlobDirParentSync => {}
            Step::ManifestWrite => {
                self.manifest_writes.fetch_add(1, Ordering::SeqCst);
            }
        }
        self.journal.lock().unwrap().push(step);
    }

    /// Take the armed step if it is `step`, failing it.
    fn fail_if_armed(&self, step: Step) -> io::Result<()> {
        let mut arm = self.arm.lock().unwrap();
        // A MANIFEST write is armed only once a blob file's bytes are
        // durable: no batch before the sync can be the publication this
        // arm is about, and the ones before it are the seal's file-id
        // reservations.
        let publication = step == Step::ManifestWrite && self.blob_syncs.load(Ordering::SeqCst) > 0;
        let fail = match (*arm, step) {
            (Arm::FailBlobSync, Step::BlobSync) => true,
            (Arm::FailManifestWrite, Step::ManifestWrite) => publication,
            _ => false,
        };
        if fail {
            *arm = Arm::Nothing;
            return Err(io::Error::other("the shim refused this durable step"));
        }
        Ok(())
    }
}

/// A [`MemEnv`] that journals the durable steps of a flush and can fail one
/// of them on demand.
///
/// [`MemEnv`] keeps everything in memory, so a "power cut" here cannot be
/// simulated by losing unsynced bytes the way `tests/common/fault` does on a
/// real disk. What this shim checks is the other half of the same rule: that
/// the flush reports the failure, publishes nothing, and leaves the files it
/// did write as orphans no version names, which the next open's sweep then
/// removes. A sync that never happened, presented as if it had, is what a
/// flush must never do.
#[derive(Debug, Default)]
struct BlobFault {
    inner: MemEnv,
    shared: Arc<Shared>,
}

impl BlobFault {
    /// An env whose journal and arming the caller keeps, so a test can read
    /// what the flush did and fail a chosen step.
    fn with_shared(shared: Arc<Shared>) -> Self {
        Self {
            inner: MemEnv::default(),
            shared,
        }
    }
}

/// A [`BlobFault`] and the state a test inspects it through.
fn shim() -> (Arc<dyn Env>, Arc<Shared>) {
    let shared = Arc::new(Shared::default());
    let env: Arc<dyn Env> = Arc::new(BlobFault::with_shared(Arc::clone(&shared)));
    (env, shared)
}

/// A blob file's writer: its sync is journaled, so it can be failed.
struct BlobWrite {
    inner: Box<dyn WriteFile>,
    shared: Arc<Shared>,
}

impl WriteFile for BlobWrite {
    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        self.inner.write_all(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
    fn sync_all(&mut self) -> io::Result<()> {
        self.shared.blob_syncs.fetch_add(1, Ordering::SeqCst);
        self.shared.note(Step::BlobSync);
        self.shared.fail_if_armed(Step::BlobSync)?;
        self.inner.sync_all()
    }
    fn sync_data(&mut self) -> io::Result<()> {
        self.shared.blob_syncs.fetch_add(1, Ordering::SeqCst);
        self.shared.note(Step::BlobSync);
        self.shared.fail_if_armed(Step::BlobSync)?;
        self.inner.sync_data()
    }
    fn set_len(&mut self, len: u64) -> io::Result<()> {
        self.inner.set_len(len)
    }
    fn len(&self) -> io::Result<u64> {
        self.inner.len()
    }
}

/// The MANIFEST's writer: one write is one edit batch reaching the file.
struct ManifestWrite {
    inner: Box<dyn WriteFile>,
    shared: Arc<Shared>,
}

impl WriteFile for ManifestWrite {
    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        self.shared.manifest_writes.fetch_add(1, Ordering::SeqCst);
        self.shared.note(Step::ManifestWrite);
        self.shared.fail_if_armed(Step::ManifestWrite)?;
        self.inner.write_all(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
    fn sync_all(&mut self) -> io::Result<()> {
        self.inner.sync_all()
    }
    fn set_len(&mut self, len: u64) -> io::Result<()> {
        self.inner.set_len(len)
    }
    fn len(&self) -> io::Result<u64> {
        self.inner.len()
    }
}

/// Whether `path` is the blob directory or a file inside it.
fn in_blob_dir(path: &Path) -> bool {
    path.components().any(|part| part.as_os_str() == "blobs")
}

impl Env for BlobFault {
    fn create_dir_all(&self, path: &Path) -> io::Result<()> {
        self.inner.create_dir_all(path)
    }
    fn read_dir(&self, path: &Path) -> io::Result<ReadDir<'_>> {
        self.inner.read_dir(path)
    }
    fn open_read(&self, path: &Path) -> io::Result<Box<dyn ReadFile>> {
        self.inner.open_read(path)
    }
    fn open_write(&self, path: &Path, mode: WriteMode) -> io::Result<Box<dyn WriteFile>> {
        let name = path
            .file_name()
            .map(|name| name.to_string_lossy().into_owned())
            .unwrap_or_default();
        let is_blob = in_blob_dir(path) && name.ends_with(".blob");
        let is_manifest = name == "MANIFEST";
        let inner = self.inner.open_write(path, mode)?;
        if is_blob {
            return Ok(Box::new(BlobWrite {
                inner,
                shared: Arc::clone(&self.shared),
            }));
        }
        if is_manifest {
            return Ok(Box::new(ManifestWrite {
                inner,
                shared: Arc::clone(&self.shared),
            }));
        }
        Ok(inner)
    }
    fn metadata(&self, path: &Path) -> io::Result<FileMeta> {
        self.inner.metadata(path)
    }
    fn remove_file(&self, path: &Path) -> io::Result<()> {
        self.inner.remove_file(path)
    }
    fn rename(&self, from: &Path, to: &Path) -> io::Result<()> {
        self.inner.rename(from, to)
    }
    fn hard_link(&self, from: &Path, to: &Path) -> io::Result<()> {
        self.inner.hard_link(from, to)
    }
    fn sync_dir(&self, path: &Path) -> io::Result<()> {
        if in_blob_dir(path) {
            self.shared.blob_dir_synced.store(true, Ordering::SeqCst);
            self.shared.note(Step::BlobDirSync);
        } else if self.inner.exists(&path.join("blobs")) {
            // The database directory, synced while a `blobs` directory
            // existed inside it: this is the barrier that makes `blobs`'s
            // own entry durable. A sync of that directory before `blobs`
            // was created is not this barrier and is not journalled.
            self.shared.note(Step::BlobDirParentSync);
        }
        self.inner.sync_dir(path)
    }
    fn lock_file(&self, path: &Path, exclusive: bool) -> io::Result<Box<dyn FileLock>> {
        self.inner.lock_file(path, exclusive)
    }
    fn capabilities(&self) -> Capabilities {
        // The directory lock here does exclude a second open in this process
        // (MemEnv::lock_file), and the open only sweeps orphans where it can
        // exclude another writer: without this the sweep under test never
        // runs and an orphan would survive for the wrong reason.
        self.inner.capabilities().with_file_lock(true)
    }
    fn now_micros(&self) -> Option<u64> {
        self.inner.now_micros()
    }
    fn unix_secs(&self) -> Option<u64> {
        self.inner.unix_secs()
    }
    fn spawn(
        &self,
        name: &str,
        body: Box<dyn FnOnce() + Send + 'static>,
    ) -> io::Result<Box<dyn JoinHandle>> {
        self.inner.spawn(name, body)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::column_family::{DEFAULT_CF_ID, prefix_key};
    use crate::engine::block_cache::BlockCache;

    /// The body the current version's tables hold for `user_key`.
    fn body_of(db: &Db, user_key: &[u8]) -> Option<Vec<u8>> {
        let prefixed = prefix_key(DEFAULT_CF_ID, user_key);
        let version = db.engine().versions.current();
        let cache = BlockCache::new(0);
        for table in &version.levels[0] {
            for (internal, body) in table.reader.iter_internal(&cache).unwrap() {
                if crate::engine::internal_key::user_key_of(&internal) == prefixed {
                    return Some(body);
                }
            }
        }
        None
    }

    /// The blob files the current version names.
    fn named_blob_files(db: &Db) -> usize {
        db.engine().versions.current().blob_files.len()
    }

    /// The `.blob` files present in the blob directory.
    fn blob_files_on_disk(env: &dyn Env, db_dir: &Path) -> Vec<PathBuf> {
        let dir = db_dir.join("blobs");
        if !env.exists(&dir) {
            return Vec::new();
        }
        let mut names: Vec<PathBuf> = env
            .read_dir(&dir)
            .unwrap()
            .map(|entry| entry.unwrap().path)
            .filter(|path| {
                path.file_name()
                    .is_some_and(|name| name.to_string_lossy().ends_with(".blob"))
            })
            .collect();
        names.sort();
        names
    }

    /// The whole point, on the happy path: the blob file's bytes are synced,
    /// the `blobs` directory is synced, and only then does the MANIFEST batch
    /// that publishes the table naming them reach the log. This is the order
    /// `PointerHasBytes` demands.
    #[test]
    fn the_blob_file_and_its_directory_are_durable_before_the_manifest_batch() {
        let (env, shared) = shim();
        let dir = std::path::Path::new("/db");
        let db = Db::open(dir, separating(env.clone())).unwrap();

        // After the open, not before it: the open writes its own batches, and
        // none of them is the one this test is about.
        shared.watch();
        db.put(b"large", &large()).unwrap();
        db.flush().unwrap();

        let steps = shared.journal();
        let synced = steps
            .iter()
            .position(|step| *step == Step::BlobSync)
            .unwrap_or_else(|| panic!("the flush synced no blob file: {steps:?}"));
        // The flush's last MANIFEST batch is the one that publishes the
        // version naming the blob file: nothing after it applies an edit, so
        // a batch after the sync is that batch and no other.
        let published = steps
            .iter()
            .rposition(|step| *step == Step::ManifestWrite)
            .unwrap_or_else(|| panic!("the flush published no MANIFEST batch: {steps:?}"));
        assert!(
            synced < published,
            "the batch publishing the blob file preceded its sync: {steps:?}"
        );
        assert_eq!(
            steps[synced + 1..]
                .iter()
                .filter(|step| **step == Step::ManifestWrite)
                .count(),
            1,
            "the flush made more than one MANIFEST batch after the sync: {steps:?}"
        );
        assert!(
            steps[..published].contains(&Step::BlobDirSync),
            "the blobs directory was not synced before the batch naming a file in it: {steps:?}"
        );
        assert_eq!(named_blob_files(&db), 1, "the version names no blob file");
        assert_eq!(
            blob_files_on_disk(&*env, dir).len(),
            1,
            "the flush wrote no blob file"
        );
    }

    /// A power cut at the blob file's own sync: the flush fails and nothing is
    /// published. No version names the file, and the flush's own cleanup
    /// removes it, so no reader can reach a pointer whose bytes were never
    /// made durable.
    #[test]
    fn a_failed_blob_sync_publishes_nothing() {
        let (env, shared) = shim();
        let dir = std::path::Path::new("/db");
        let db = Db::open(dir, separating(env.clone())).unwrap();

        shared.arm(Arm::FailBlobSync);
        db.put(b"large", &large()).unwrap();
        let err = db
            .flush()
            .expect_err("the flush reported success though its blob sync failed");
        assert!(
            err.to_string().contains("refused this durable step"),
            "the flush failed for another reason: {err}"
        );

        assert_eq!(named_blob_files(&db), 0, "the version names a blob file");
        assert!(
            body_of(&db, b"large").is_none(),
            "the table holds an entry though the flush failed"
        );
        // The record the flush appended is unlinked by its own cleanup, so no
        // file is left that a later pointer could name.
        assert!(
            blob_files_on_disk(&*env, dir).is_empty(),
            "the failed flush left a blob file behind"
        );

        // The value is not lost: the log holds it in full, so a reopen serves
        // it and names no blob file at all.
        drop(db);
        let reopened = Db::open(dir, separating(env.clone())).unwrap();
        assert_eq!(
            reopened.get(b"large").unwrap(),
            Some(large()),
            "the reopen lost the value the log holds in full"
        );
        assert_eq!(named_blob_files(&reopened), 0, "the reopen names a file");
    }

    /// The other ordering: the blob file is durable, but the MANIFEST batch
    /// that would publish the table naming it fails. Nothing is published, so
    /// the reopened version names no blob file, the sweep removes the orphan,
    /// and the value is still there only because the log holds it in full.
    #[test]
    fn a_failed_manifest_batch_leaves_no_pointer_behind() {
        let (env, shared) = shim();
        let dir = std::path::Path::new("/db");
        let db = Db::open(dir, separating(env.clone())).unwrap();

        shared.arm(Arm::FailManifestWrite);
        db.put(b"large", &large()).unwrap();
        db.flush()
            .expect_err("the flush reported success though its MANIFEST batch failed");

        // The arm landed on the publication, not on the seal's file-id
        // reservation: the blob file's bytes were synced first. Without this
        // the test would pass on a flush that never made a blob file at all.
        let steps = shared.journal();
        assert!(
            steps.contains(&Step::BlobSync),
            "the flush failed before any blob file was synced: {steps:?}"
        );
        assert_eq!(named_blob_files(&db), 0, "the version names a blob file");
        assert!(
            body_of(&db, b"large").is_none(),
            "the table holds an entry though publication failed"
        );
        // The failed batch gave up the claim on the file before it was
        // applied, so the cleanup does not unlink it: it stays behind as the
        // unreferenced blob the next open's sweep has to remove.
        assert_eq!(
            blob_files_on_disk(&*env, dir).len(),
            1,
            "the failed publication did not leave the durable blob file on disk"
        );

        // Reopening the same directory sweeps the orphan file and serves no
        // pointer: the value comes back from the log, in full, or not at all.
        drop(db);
        let reopened = Db::open(dir, separating(env.clone())).unwrap();
        assert_eq!(named_blob_files(&reopened), 0, "the reopen names a file");
        assert_eq!(
            reopened.get(b"large").unwrap(),
            Some(large()),
            "the reopen did not serve the log's copy of the value"
        );
        assert!(
            blob_files_on_disk(&*env, dir).is_empty(),
            "the orphan sweep kept a blob file no version names"
        );
    }

    /// The durability of the file's directory entry, which is the half a
    /// synced file does not give you: a blob file whose bytes are synced is
    /// still lost on a power cut if the directory that names it never was.
    #[test]
    fn the_blobs_directory_is_synced_when_it_is_created() {
        let (env, shared) = shim();
        let dir = std::path::Path::new("/db");
        let db = Db::open(dir, separating(env.clone())).unwrap();

        shared.watch();
        db.put(b"large", &large()).unwrap();
        db.flush().unwrap();

        assert!(
            shared.blob_dir_synced.load(Ordering::SeqCst),
            "the blobs directory was created without being synced: {:?}",
            shared.journal()
        );
        // And its entry in the database directory was synced too, before the
        // batch that could name a file inside it: a durable manifest record
        // is not enough if the directory holding the file never landed.
        let steps = shared.journal();
        let entry = steps
            .iter()
            .position(|step| *step == Step::BlobDirParentSync)
            .unwrap_or_else(|| {
                panic!("the blobs directory was never synced into its parent: {steps:?}")
            });
        // The flush's last batch is the one that publishes the version naming
        // the file; the `put` before it wrote batches of its own.
        let published = steps
            .iter()
            .rposition(|step| *step == Step::ManifestWrite)
            .unwrap_or_else(|| panic!("the flush published no MANIFEST batch: {steps:?}"));
        assert!(
            entry < published,
            "the batch naming a blob file preceded the sync of the directory that names it: \
             {steps:?}"
        );
        // Every blob file's own sync is there too, so the pair the model
        // needs (entry durable, bytes durable) is complete.
        assert!(
            shared.blob_syncs.load(Ordering::SeqCst) >= 1,
            "no blob file was synced: {:?}",
            shared.journal()
        );
    }

    /// The `blobs` directory entry is synced by every flush that separates,
    /// not only by the one that created it: a crash between the create and that sync
    /// leaves the directory in the OS cache, and no later call would ever
    /// make it durable, so a power loss after a published batch could take
    /// the directory that batch names with it.
    #[test]
    fn an_existing_blobs_directory_is_synced_into_its_parent_before_the_batch() {
        let (env, shared) = shim();
        let dir = std::path::Path::new("/db");
        let db = Db::open(dir, separating(env.clone())).unwrap();

        // The first flush creates the directory and syncs its entry.
        shared.watch();
        db.put(b"first", &large()).unwrap();
        db.flush().unwrap();
        assert!(
            shared.journal().contains(&Step::BlobDirParentSync),
            "the blobs directory was created without being synced: {:?}",
            shared.journal()
        );
        assert!(
            env.exists(&dir.join("blobs")),
            "the first flush created no blobs directory"
        );

        // A second file in the directory that already exists: the entry is
        // synced again before the batch that publishes it.
        let named = named_blob_files(&db);
        shared.watch();
        db.put(b"second", &large()).unwrap();
        db.flush().unwrap();

        let steps = shared.journal();
        let entry = steps
            .iter()
            .position(|step| *step == Step::BlobDirParentSync)
            .unwrap_or_else(|| {
                panic!("an existing blobs directory was never synced into its parent: {steps:?}")
            });
        let published = steps
            .iter()
            .rposition(|step| *step == Step::ManifestWrite)
            .unwrap_or_else(|| panic!("the flush published no MANIFEST batch: {steps:?}"));
        assert!(
            entry < published,
            "the batch naming a blob file preceded the sync of the directory that names it: \
             {steps:?}"
        );
        assert_eq!(
            named_blob_files(&db),
            named + 1,
            "the second flush published no new blob file"
        );
    }
    #[test]
    fn a_flush_of_several_blob_files_syncs_their_directory_once() {
        let (env, shared) = shim();
        let dir = std::path::Path::new("/db");
        // Every value fills a file of its own.
        let db = Db::open(dir, separating(env.clone()).blob_file_size(1024)).unwrap();

        shared.watch();
        for key in [b"a", b"b", b"c"] {
            db.put(key, &large()).unwrap();
        }
        db.flush().unwrap();

        let steps = shared.journal();
        let count = |wanted| steps.iter().filter(|step| **step == wanted).count();
        assert_eq!(named_blob_files(&db), 3);
        assert_eq!(count(Step::BlobSync), 3, "{steps:?}");
        assert_eq!(count(Step::BlobDirSync), 1, "{steps:?}");
        // After the last file, or that file's own entry is not durable.
        let last_file = steps.iter().rposition(|step| *step == Step::BlobSync);
        let directory = steps.iter().position(|step| *step == Step::BlobDirSync);
        assert!(last_file < directory, "{steps:?}");
    }

    #[test]
    fn separating_a_value_costs_a_flush_no_extra_manifest_batch() {
        let batches = |separate: bool| {
            let (env, shared) = shim();
            let dir = std::path::Path::new("/db");
            let db = Db::open(dir, separating(env).value_separation(separate)).unwrap();
            shared.watch();
            db.put(b"large", &large()).unwrap();
            db.flush().unwrap();
            shared.manifest_writes.load(Ordering::SeqCst)
        };
        assert_eq!(batches(true), batches(false));
    }
}
