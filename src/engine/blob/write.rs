//! Appending separated values to the blob file being filled.
//!
//! One [`BlobWriter`] is live per database: the file current writes append
//! to. It is not shared across threads: the commit pipeline decides writes
//! in ring order and appends each request's separated values at the point
//! the request is decided, so the offsets a request's pointers carry are
//! the offsets its records occupy, and two requests never interleave
//! mid-record.
//!
//! # The two orders
//!
//! Within a request the record is appended *before* the write-ahead log
//! record that carries its pointer is written, and the blob file is synced
//! before the log record's sync completes. A crash then leaves at worst an
//! unreferenced record, which the sweeper drops; it never leaves a pointer
//! naming bytes that were never written.
//!
//! The file is synced once per request that appended to it, not once per
//! value: a batch of a thousand separated values pays one sync.
//!
//! # Sealing
//!
//! A writer whose file reaches [`BlobWriter::target_size`] seals itself:
//! the caller finishes the file, publishes it as a version member, and
//! opens the next one. Sealing only bounds a file's size; a file already
//! sealed is never appended to again, which is what lets the sweeper walk
//! it without racing a writer.

use crate::env::{Env, WriteFile, WriteMode};
use std::io;
use std::path::Path;

use super::pointer::BlobPointer;
use super::record::BlobRecordRef;

/// The blob file current writes append to.
pub(crate) struct BlobWriter {
    file: Box<dyn WriteFile>,
    file_number: u64,
    /// Bytes appended so far, which is also the next record's offset.
    offset: u64,
    /// Bytes this file may hold before the caller seals it.
    target_size: u64,
    /// Whether an append since the last sync has left bytes unsynced, so
    /// a caller can sync once per request rather than once per value.
    dirty: bool,
}

impl BlobWriter {
    /// Start a new blob file `file_number` under `dir`.
    ///
    /// The file is created empty and both of its directory entries are
    /// synced: `dir` itself into the database directory, then the file into
    /// `dir`. A manifest record naming this file can be durable while the
    /// process dies here, so a `blobs` directory that only reached the
    /// database directory's cache would leave that record naming a file no
    /// reopen can find.
    pub(crate) fn create_in(
        env: &dyn Env,
        dir: &Path,
        file_number: u64,
        target_size: u64,
    ) -> io::Result<Self> {
        let created = !env.exists(dir);
        env.create_dir_all(dir)?;
        if created {
            crate::env::sync_parent_dir(env, dir)?;
        }
        let path = dir.join(super::blob_filename(file_number));
        let file = env.open_write(&path, WriteMode::Truncate)?;
        crate::env::sync_parent_dir(env, &path)?;
        Ok(Self {
            file,
            file_number,
            offset: 0,
            target_size,
            dirty: false,
        })
    }

    /// The file this writer fills.
    pub(crate) fn file_number(&self) -> u64 {
        self.file_number
    }

    /// Bytes appended so far.
    pub(crate) fn offset(&self) -> u64 {
        self.offset
    }

    /// Whether the current file has reached its target size, so the
    /// caller should seal it and create the next one.
    pub(crate) fn should_seal(&self) -> bool {
        self.offset >= self.target_size
    }

    /// Append one value and hand back the pointer that replaces it.
    ///
    /// The value's bytes are not synced here: [`Self::sync`] does that
    /// once per request. A caller that appends and then fails to write its
    /// log record leaves an unreferenced record behind, which is the safe
    /// direction.
    pub(crate) fn append(&mut self, key: &[u8], value: &[u8]) -> io::Result<BlobPointer> {
        let record = BlobRecordRef { key, value };
        let mut framed = Vec::with_capacity(record.encoded_len() as usize);
        record.encode(&mut framed);
        let pointer = BlobPointer {
            file_number: self.file_number,
            offset: self.offset,
            len: value.len() as u64,
        };
        // Appending the header, the key and the value as one buffer keeps
        // the record contiguous on the host's side of the call; an
        // environment that writes them separately would still leave the
        // same bytes at the same offset.
        self.file.write_all(&framed)?;
        self.offset += framed.len() as u64;
        self.dirty = true;
        Ok(pointer)
    }

    /// Make every append since the last sync durable.
    ///
    /// Called before the write-ahead log record carrying these pointers is
    /// made durable. Cheap and idempotent when nothing was appended since
    /// the last call.
    pub(crate) fn sync(&mut self) -> io::Result<()> {
        if !self.dirty {
            return Ok(());
        }
        self.file.sync_data()?;
        self.dirty = false;
        Ok(())
    }

    /// Finish this file: sync it, truncate the length the appends left,
    /// and hand back its size.
    ///
    /// The caller publishes it as a version member afterwards. A file with
    /// no records is removed rather than published: a version entry that
    /// can serve no read is a file the sweeper would have to keep.
    pub(crate) fn finish(mut self, env: &dyn Env, dir: &Path) -> io::Result<Option<u64>> {
        self.sync()?;
        self.file.flush()?;
        let len = self.offset;
        drop(self.file);
        if len == 0 {
            let path = dir.join(super::blob_filename(self.file_number));
            crate::env::remove_file_and_sync_parent(env, &path)?;
            return Ok(None);
        }
        Ok(Some(len))
    }
}

impl std::fmt::Debug for BlobWriter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BlobWriter")
            .field("file_number", &self.file_number)
            .field("offset", &self.offset)
            .field("target_size", &self.target_size)
            .field("dirty", &self.dirty)
            .finish()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::MemEnv;
    use std::path::{Path, PathBuf};

    fn dir() -> PathBuf {
        Path::new("/db/blob").to_path_buf()
    }

    #[test]
    fn appends_land_at_the_offsets_the_pointers_name() {
        let env = MemEnv::new();
        let mut writer = BlobWriter::create_in(&env, &dir(), 1, 1 << 20).unwrap();
        let first = writer.append(b"a", b"alpha").unwrap();
        let second = writer.append(b"bb", b"beta!").unwrap();
        assert_eq!(first.offset, 0);
        assert_eq!(second.offset, first.offset + 16 + 1 + 5);
        assert_eq!(writer.offset(), second.offset + 16 + 2 + 5);
        writer.sync().unwrap();
    }

    #[test]
    fn a_written_record_reads_back_through_a_reader() {
        let env = MemEnv::new();
        let mut writer = BlobWriter::create_in(&env, &dir(), 2, 1 << 20).unwrap();
        let pointer = writer.append(b"key", &vec![9u8; 40_000]).unwrap();
        let size = writer.finish(&env, &dir()).unwrap().unwrap();
        assert!(size > 40_000);

        let reader = super::super::file::BlobReader::open_in(&env, &dir(), 2).unwrap();
        let value = reader.read(b"key", pointer.offset, pointer.len).unwrap();
        assert_eq!(value, vec![9u8; 40_000]);
    }

    #[test]
    fn sealing_is_reported_at_the_target_size() {
        let env = MemEnv::new();
        let mut writer = BlobWriter::create_in(&env, &dir(), 3, 64).unwrap();
        assert!(!writer.should_seal());
        writer.append(b"k", &[0u8; 48]).unwrap();
        assert!(writer.should_seal());
    }

    #[test]
    fn an_empty_file_is_removed_rather_than_published() {
        let env = MemEnv::new();
        let writer = BlobWriter::create_in(&env, &dir(), 4, 1024).unwrap();
        assert_eq!(writer.finish(&env, &dir()).unwrap(), None);
        assert!(!env.exists(&dir().join(super::super::blob_filename(4))));
    }

    #[test]
    fn syncing_twice_syncs_once() {
        let env = MemEnv::new();
        let mut writer = BlobWriter::create_in(&env, &dir(), 5, 1024).unwrap();
        writer.append(b"k", b"v").unwrap();
        writer.sync().unwrap();
        assert!(!writer.dirty);
        writer.sync().unwrap();
    }
}
