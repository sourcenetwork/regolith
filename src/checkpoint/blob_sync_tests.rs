//! The order a checkpoint keeps between linking the blob files its tables
//! point into and writing the MANIFEST that names them: the links' directory
//! entries are synced first, so a power cut cannot leave a checkpoint whose
//! manifest names a file its `blobs` directory never held. That is
//! `DirEntriesDurable` in `proofs/tla/ValueSeparation.tla`, applied to the
//! copy of the rules a checkpoint makes.
//!
//! The order is taken from the environment, since that is where the link and
//! the sync are: an [`Env`] over [`StdEnv`] that notes both, and the write of
//! the MANIFEST, in one journal.

use std::io;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Mutex};

use crate::env::{
    Capabilities, Env, FileLock, FileMeta, JoinHandle, ReadDir, ReadFile, StdEnv, WriteFile,
    WriteMode,
};
use crate::{Db, Options};

/// One recorded operation, in the order the checkpoint made it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Step {
    /// A hard link created at the named path.
    Linked(PathBuf),
    /// A directory synced.
    Synced(PathBuf),
    /// A write of the named file.
    Written(PathBuf),
}

#[derive(Debug, Default)]
struct Journal {
    steps: Mutex<Vec<Step>>,
}

impl Journal {
    fn note(&self, step: Step) {
        self.steps.lock().unwrap().push(step);
    }

    fn steps(&self) -> Vec<Step> {
        self.steps.lock().unwrap().clone()
    }
}

#[derive(Debug)]
struct RecordingEnv {
    inner: StdEnv,
    journal: Arc<Journal>,
}

/// A file writer that notes the first write it is handed, so the MANIFEST's
/// write is told from any other file's.
struct Writing {
    inner: Box<dyn WriteFile>,
    path: PathBuf,
    journal: Arc<Journal>,
    noted: bool,
}

impl WriteFile for Writing {
    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        if !self.noted {
            self.noted = true;
            self.journal.note(Step::Written(self.path.clone()));
        }
        self.inner.write_all(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
    fn sync_all(&mut self) -> io::Result<()> {
        self.inner.sync_all()
    }
    fn sync_data(&mut self) -> io::Result<()> {
        self.inner.sync_data()
    }
    fn set_len(&mut self, len: u64) -> io::Result<()> {
        self.inner.set_len(len)
    }
    fn len(&self) -> io::Result<u64> {
        self.inner.len()
    }
}

impl Env for RecordingEnv {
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
        let inner = self.inner.open_write(path, mode)?;
        let is_manifest = path.file_name().is_some_and(|name| name == "MANIFEST");
        if !is_manifest {
            return Ok(inner);
        }
        Ok(Box::new(Writing {
            inner,
            path: path.to_path_buf(),
            journal: Arc::clone(&self.journal),
            noted: false,
        }))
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
    fn hard_link(&self, src: &Path, dst: &Path) -> io::Result<()> {
        self.inner.hard_link(src, dst)?;
        self.journal.note(Step::Linked(dst.to_path_buf()));
        Ok(())
    }
    fn sync_dir(&self, path: &Path) -> io::Result<()> {
        self.inner.sync_dir(path)?;
        self.journal.note(Step::Synced(path.to_path_buf()));
        Ok(())
    }
    fn lock_file(&self, path: &Path, exclusive: bool) -> io::Result<Box<dyn FileLock>> {
        self.inner.lock_file(path, exclusive)
    }
    fn capabilities(&self) -> Capabilities {
        self.inner.capabilities()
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

/// A checkpoint's `blobs` directory is durable before its MANIFEST names the
/// files in it, so a crash between the two leaves no manifest pointing into a
/// directory that lost the entry.
#[test]
fn a_checkpoints_blob_entries_are_durable_before_its_manifest_names_them() {
    let src_dir = tempfile::TempDir::new().unwrap();
    let tgt_dir = tempfile::TempDir::new().unwrap();
    let journal = Arc::new(Journal::default());
    let env: Arc<dyn Env> = Arc::new(RecordingEnv {
        inner: StdEnv,
        journal: Arc::clone(&journal),
    });
    let options = Options::default()
        .max_background_compactions(0)
        .env(env)
        .value_separation(true)
        .value_separation_threshold(64)
        .blob_file_size(1024);

    {
        let db = Db::open(src_dir.path(), options).unwrap();
        for i in 0..8u32 {
            let key = format!("big_{i:02}").into_bytes();
            let value: Vec<u8> = (0..512u32).map(|b| (b * 5 + i) as u8).collect();
            crate::through_stalls(|| db.put(&key, &value)).unwrap();
        }
        db.flush().unwrap();
        let cp = crate::Checkpoint::new(&db).unwrap();
        cp.create(tgt_dir.path()).wait().unwrap();
    }

    let steps = journal.steps();
    let blobs = tgt_dir.path().join("blobs");
    let linked = steps
        .iter()
        .rposition(|step| matches!(step, Step::Linked(path) if path.starts_with(&blobs)))
        .unwrap_or_else(|| panic!("the checkpoint linked no blob file: {steps:?}"));
    let synced = steps
        .iter()
        .position(|step| *step == Step::Synced(blobs.clone()))
        .unwrap_or_else(|| panic!("the checkpoint synced no blobs directory: {steps:?}"));
    let manifest = steps
        .iter()
        .position(|step| *step == Step::Written(tgt_dir.path().join("MANIFEST")))
        .unwrap_or_else(|| panic!("the checkpoint wrote no MANIFEST: {steps:?}"));

    assert!(
        linked < synced,
        "the blobs directory was synced before the links it holds: {steps:?}"
    );
    assert!(
        synced < manifest,
        "the MANIFEST was written before the blobs directory's entries were durable: {steps:?}"
    );
}
