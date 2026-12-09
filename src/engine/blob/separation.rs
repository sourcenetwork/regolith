//! Appending one flush's separated values to blob files.
//!
//! A flush walks a frozen memtable once, so the values it separates are
//! appended to a file that is finished at the end of that same walk:
//! [`Separation::finish`] syncs the file and opens the reader the version
//! publishes. Finishing before publishing is what keeps a blob file's
//! recorded size equal to its length on disk, the equality replay checks
//! (`manifest::VersionSet::open`): a file the writer could still append to
//! would grow past the size its manifest record names, and a reopen would
//! refuse it.
//!
//! Values are appended in the order the walk meets them, which is
//! internal-key order, so a run of separated values in one file is in
//! ascending key order. Nothing downstream relies on that; it is a
//! property of the walk, not a rule of the format.

use std::path::PathBuf;
use std::sync::Arc;

use crate::engine::pending_outputs::PendingOutputs;
use crate::env::Env;

use super::BLOB_POINTER_LEN;
use super::file::BlobReader;
use super::write::BlobWriter;
use crate::engine::internal_key::VALUE_TYPE_VALUE;

/// The blob files one flush appends to, and what it has finished.
pub(crate) struct Separation {
    env: Arc<dyn Env>,
    dir: PathBuf,
    threshold: usize,
    target_size: u64,
    writer: Option<BlobWriter>,
    sealed: Vec<Arc<BlobReader>>,
}

impl Separation {
    pub(crate) fn new(env: Arc<dyn Env>, dir: PathBuf, threshold: usize, target_size: u64) -> Self {
        Self {
            env,
            dir,
            threshold,
            target_size,
            writer: None,
            sealed: Vec::new(),
        }
    }

    /// Whether the body of an entry of `value_type` is one this flush
    /// separates.
    ///
    /// The length test comes first and is exact rather than a heuristic: a
    /// body exactly [`BLOB_POINTER_LEN`] bytes long is read back as a
    /// pointer, so a body of that length is separated whatever the threshold
    /// says and whatever kind of entry carries it. A merge operand is a body
    /// like any other and a reader resolves it the same way, so leaving one
    /// inline at that length would put a record's offset in the place a value
    /// is folded from.
    pub(crate) fn separates(&self, value_type: Option<&u8>, value: &[u8]) -> bool {
        value.len() == BLOB_POINTER_LEN
            || (value_type == Some(&VALUE_TYPE_VALUE) && value.len() >= self.threshold)
    }

    /// Append `value` under `key` and hand back the pointer body that goes
    /// into the table in its place.
    ///
    /// The file is created on the first value that needs one, so a flush
    /// that separates nothing creates nothing. Its path is claimed in
    /// `pending` before the create, so a flush that fails afterwards
    /// unlinks it.
    pub(crate) fn append(
        &mut self,
        key: &[u8],
        value: &[u8],
        pending: &mut PendingOutputs,
        next_file_id: impl FnOnce() -> std::io::Result<u64>,
    ) -> std::io::Result<[u8; BLOB_POINTER_LEN]> {
        if self.writer.is_none() {
            let file_number = next_file_id()?;
            pending.track(self.dir.join(super::blob_filename(file_number)));
            self.writer = Some(BlobWriter::create_in(
                &*self.env,
                &self.dir,
                file_number,
                self.target_size,
            )?);
        }
        let writer = self
            .writer
            .as_mut()
            .ok_or_else(|| std::io::Error::other("a blob writer was not opened"))?;
        let body = writer.append(key, value)?.encode();
        if writer.should_seal() {
            self.seal()?;
        }
        Ok(body)
    }

    /// Seal what is open and hand back every file this flush finished, in
    /// file-number order, each synced and ready to be published.
    pub(crate) fn finish(&mut self) -> std::io::Result<Vec<Arc<BlobReader>>> {
        self.seal()?;
        Ok(std::mem::take(&mut self.sealed))
    }

    /// Finish the file being filled, if any, and keep its reader.
    fn seal(&mut self) -> std::io::Result<()> {
        let Some(writer) = self.writer.take() else {
            return Ok(());
        };
        let file_number = writer.file_number();
        // `finish` syncs, so the bytes are durable before the reader that
        // serves them is published. A file that took no record is removed
        // and published not at all.
        if let Some(len) = writer.finish(&*self.env, &self.dir)? {
            let reader = BlobReader::open_in(&*self.env, &self.dir, file_number)?;
            reader.set_len(len);
            self.sealed.push(reader);
        }
        Ok(())
    }
}

impl std::fmt::Debug for Separation {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("Separation")
            .field("dir", &self.dir)
            .field("threshold", &self.threshold)
            .field("target_size", &self.target_size)
            .field("sealing", &self.writer.is_some())
            .field("sealed", &self.sealed.len())
            .finish()
    }
}
