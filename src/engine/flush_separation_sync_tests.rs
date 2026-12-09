//! The order a flush keeps between a blob file's sync and the MANIFEST edit
//! that names it: the bytes are durable before the version that publishes a
//! pointer into them, which is `ValueSeparation.tla`'s `PointerHasBytes`.
//!
//! The record is taken from the environment, since that is where the sync
//! is: an [`Env`] over [`StdEnv`] that notes every write and sync of a
//! `blobs/*.blob` file and every write of the MANIFEST, in one order.

use std::io;
use std::path::Path;
use std::sync::{Arc, Mutex};

use crate::env::{
    Capabilities, Env, FileLock, FileMeta, JoinHandle, ReadDir, ReadFile, StdEnv, WriteFile,
    WriteMode,
};
use crate::{Db, Options};

/// Small enough that the value below is separated, and above
/// [`crate::options::MIN_VALUE_SEPARATION_THRESHOLD`].
const THRESHOLD: usize = 64;

/// One recorded operation, in the order the flush made it.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Step {
    /// A write of the named blob file.
    BlobWrite(String),
    /// A sync of the named blob file.
    BlobSync(String),
    /// A write of the MANIFEST, which is what publishes an edit.
    ManifestWrite,
}

#[derive(Debug, Default)]
struct Recorder {
    steps: Mutex<Vec<Step>>,
}

impl Recorder {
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
    rec: Arc<Recorder>,
}

impl RecordingEnv {
    fn new(rec: Arc<Recorder>) -> Self {
        Self { inner: StdEnv, rec }
    }
}

/// A blob file's writer: its writes and syncs are noted under its name.
struct BlobWrite {
    inner: Box<dyn WriteFile>,
    name: String,
    rec: Arc<Recorder>,
}

impl WriteFile for BlobWrite {
    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        self.rec.note(Step::BlobWrite(self.name.clone()));
        self.inner.write_all(buf)
    }
    fn flush(&mut self) -> io::Result<()> {
        self.inner.flush()
    }
    fn sync_all(&mut self) -> io::Result<()> {
        self.rec.note(Step::BlobSync(self.name.clone()));
        self.inner.sync_all()
    }
    fn sync_data(&mut self) -> io::Result<()> {
        self.rec.note(Step::BlobSync(self.name.clone()));
        self.inner.sync_data()
    }
    fn set_len(&mut self, len: u64) -> io::Result<()> {
        self.inner.set_len(len)
    }
    fn len(&self) -> io::Result<u64> {
        self.inner.len()
    }
}

/// The MANIFEST's writer: every write is one edit batch reaching the file.
struct ManifestWrite {
    inner: Box<dyn WriteFile>,
    rec: Arc<Recorder>,
}

impl WriteFile for ManifestWrite {
    fn write_all(&mut self, buf: &[u8]) -> io::Result<()> {
        self.rec.note(Step::ManifestWrite);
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

fn file_name(path: &Path) -> String {
    path.file_name()
        .map(|name| name.to_string_lossy().into_owned())
        .unwrap_or_default()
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
        let name = file_name(path);
        let inner = self.inner.open_write(path, mode)?;
        if name.ends_with(".blob") {
            return Ok(Box::new(BlobWrite {
                inner,
                name,
                rec: Arc::clone(&self.rec),
            }));
        }
        if name == "MANIFEST" {
            return Ok(Box::new(ManifestWrite {
                inner,
                rec: Arc::clone(&self.rec),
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
        self.inner.sync_dir(path)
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

/// RED `PointerBeforeFile`: the edit that publishes the pointer reaches the
/// MANIFEST before the file's bytes are synced, so a power cut between the
/// two leaves a key whose value cannot be read back.
#[test]
fn a_blob_file_is_synced_before_the_edit_that_publishes_the_pointer() {
    let dir = tempfile::tempdir().unwrap();
    let rec = Arc::new(Recorder::default());
    let env: Arc<dyn Env> = Arc::new(RecordingEnv::new(Arc::clone(&rec)));
    let options = Options::default()
        .max_background_compactions(0)
        .env(env)
        .value_separation(true)
        .value_separation_threshold(THRESHOLD);

    {
        let db = Db::open(dir.path(), options).unwrap();
        db.put(b"large", &vec![b'L'; 4096]).unwrap();
        db.flush().unwrap();
    }

    let steps = rec.steps();
    let written = steps
        .iter()
        .position(|step| matches!(step, Step::BlobWrite(_)))
        .unwrap_or_else(|| panic!("the flush wrote no blob file: {steps:?}"));
    let Step::BlobWrite(name) = &steps[written] else {
        unreachable!("the position found a blob write");
    };
    let published = steps
        .iter()
        .enumerate()
        .skip(written)
        .find_map(|(at, step)| (*step == Step::ManifestWrite).then_some(at))
        .unwrap_or_else(|| panic!("the flush published no MANIFEST edit: {steps:?}"));

    assert!(
        steps[written..published].contains(&Step::BlobSync(name.clone())),
        "{name} reached the MANIFEST before it was synced: {steps:?}"
    );
}
