//! Appending separated values to a blob file while one flush separates them.
//!
//! A [`BlobWriter`] belongs to one flush: the flush walks its frozen memtable
//! once, appends each value at or over the threshold in that walk's order, and
//! seals the file at the end. Two flushes never append to one file, so the
//! offsets a flush's pointers carry are the offsets its records occupy and two
//! writers never interleave mid-record.
//!
//! # The publication boundary
//!
//! The write-ahead log keeps each value in full, so a crash before a flush
//! loses nothing but a memtable. Flush is where pointers are minted: it
//! appends the separated values, finishes and syncs the blob files, and only
//! then publishes those files and the table together in one MANIFEST batch. A
//! crash at any point leaves either a file no manifest names, which the
//! sweeper drops, or nothing at all; never a pointer naming bytes that were
//! never written.
//!
//! A file is synced once, when it is finished, not once per value: a batch of
//! a thousand separated values pays one sync.
//!
//! # Sealing
//!
//! A writer whose file reaches [`BlobWriter::target_size`] hands it back to the
//! flush, which seals it and opens the next one. Sealing only bounds a file's
//! size; a file already sealed is never appended to again, which is what lets
//! the sweeper walk it without racing a writer.
//!
//! With a keyring the file is an encrypted one ([`super::sealed`]): its header
//! names the key id it is sealed under, and each record is one sealed frame
//! written at its offset. Without one the file holds plain records.

use crate::env::{BufferedWriter, Env, WriteMode};
use std::io;
use std::path::Path;

use super::pointer::BlobPointer;
use super::record::{BlobRecordRef, RECORD_HEADER_LEN};
use super::sealed::{BlobSeal, HEADER_LEN};
use crate::engine::seal::Keyring;

/// The blob file current writes append to.
pub(crate) struct BlobWriter {
    file: BufferedWriter,
    file_number: u64,
    /// Bytes appended so far, which is also the next record's offset.
    offset: u64,
    /// Bytes this file may hold before the caller seals it.
    target_size: u64,
    /// Whether an append since the last sync has left bytes unsynced, so
    /// a caller can sync once per request rather than once per value.
    dirty: bool,
    /// The seal each record is written under, when the database has a
    /// keyring; the header is written once, at creation.
    seal: Option<BlobSeal>,
    /// One sealed record's plaintext, reused across appends.
    plain: Vec<u8>,
    /// One sealed record's frame (prefix, nonce, ciphertext, tag), reused.
    frame: Vec<u8>,
}

impl BlobWriter {
    /// Start a new blob file `file_number` under `dir`.
    ///
    /// The directory entries are the caller's to sync, once for all the files
    /// it writes, before a manifest record names one.
    pub(crate) fn create_in(
        env: &dyn Env,
        dir: &Path,
        file_number: u64,
        target_size: u64,
        keyring: Option<&Keyring>,
    ) -> io::Result<Self> {
        env.create_dir_all(dir)?;
        let path = dir.join(super::blob_filename(file_number));
        let seal = keyring.map(BlobSeal::fresh).transpose()?;
        let mut file = BufferedWriter::new(env.open_write(&path, WriteMode::Truncate)?);
        let mut offset = 0u64;
        if let Some(seal) = &seal {
            file.write_all(&seal.encode_header()?)?;
            offset = HEADER_LEN as u64;
        }
        Ok(Self {
            file,
            file_number,
            offset,
            target_size,
            dirty: false,
            seal,
            plain: Vec::new(),
            frame: Vec::new(),
        })
    }

    /// The file this writer fills.
    pub(crate) fn file_number(&self) -> u64 {
        self.file_number
    }

    /// Bytes appended so far.
    #[cfg(test)]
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
    /// The value's bytes are not synced here: [`Self::sync`] does that once
    /// per file, when the flush finishes it. A flush that fails before its
    /// manifest batch leaves an unreferenced record behind, which the open-time
    /// sweep removes with the rest of the file, which is the safe direction.
    pub(crate) fn append(&mut self, key: &[u8], value: &[u8]) -> io::Result<BlobPointer> {
        let record = BlobRecordRef { key, value };
        let header = record.header()?;
        let plain_len = RECORD_HEADER_LEN + key.len() + value.len();
        let written = match &self.seal {
            Some(seal) => {
                // The AEAD needs one contiguous plaintext; the scratch is
                // cleared, never reallocated, so appends stay copy-once.
                self.plain.clear();
                self.plain.extend_from_slice(&header);
                self.plain.extend_from_slice(key);
                self.plain.extend_from_slice(value);
                self.frame.clear();
                seal.seal_record(self.offset, &self.plain, &mut self.frame)?;
                self.file.write_all(&self.frame)?;
                self.frame.len()
            }
            None => {
                self.file.write_all_vectored(&[&header, key, value])?;
                plain_len
            }
        };
        let pointer = BlobPointer {
            file_number: self.file_number,
            offset: self.offset,
            len: value.len() as u64,
        };
        self.offset += written as u64;
        self.dirty = true;
        Ok(pointer)
    }

    /// Make every append since the last sync durable.
    ///
    /// Called when the flush finishes the file, before the manifest batch that
    /// publishes it. Cheap and idempotent when nothing was appended since
    /// the last call.
    pub(crate) fn sync(&mut self) -> io::Result<()> {
        if !self.dirty {
            return Ok(());
        }
        self.file.sync_data()?;
        self.dirty = false;
        Ok(())
    }

    /// Finish this file: flush what the handle buffered, sync it, and hand
    /// back its size. The caller publishes it as a version member afterwards.
    pub(crate) fn finish(mut self) -> io::Result<u64> {
        // Flush first: the handle's contract is that `flush` pushes what it
        // buffered, so a sync ahead of it could be a sync of less.
        self.file.flush()?;
        self.sync()?;
        Ok(self.offset)
    }
}

impl std::fmt::Debug for BlobWriter {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BlobWriter")
            .field("file_number", &self.file_number)
            .field("offset", &self.offset)
            .field("target_size", &self.target_size)
            .field("dirty", &self.dirty)
            .field("sealed", &self.seal.is_some())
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
        let mut writer = BlobWriter::create_in(&env, &dir(), 1, 1 << 20, None).unwrap();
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
        let mut writer = BlobWriter::create_in(&env, &dir(), 2, 1 << 20, None).unwrap();
        let pointer = writer.append(b"key", &vec![9u8; 40_000]).unwrap();
        let size = writer.finish().unwrap();
        assert!(size > 40_000);

        let reader = super::super::file::BlobReader::open_in(&env, &dir(), 2, None).unwrap();
        let value = reader.read(b"key", pointer.offset, pointer.len).unwrap();
        assert_eq!(value, vec![9u8; 40_000]);
    }

    #[test]
    fn a_sealed_record_reads_back_through_a_reader() {
        let env = MemEnv::new();
        let keyring = crate::engine::seal::test_keys::keyring(&[1]);
        let mut writer = BlobWriter::create_in(&env, &dir(), 6, 1 << 20, Some(&keyring)).unwrap();
        let value = vec![7u8; 40_000];
        let pointer = writer.append(b"key", &value).unwrap();
        writer.finish().unwrap();

        let reader =
            super::super::file::BlobReader::open_in(&env, &dir(), 6, Some(&keyring)).unwrap();
        let read = reader.read(b"key", pointer.offset, pointer.len).unwrap();
        assert_eq!(read.as_slice(), value.as_slice());
    }

    #[test]
    fn sealing_is_reported_at_the_target_size() {
        let env = MemEnv::new();
        let mut writer = BlobWriter::create_in(&env, &dir(), 3, 64, None).unwrap();
        assert!(!writer.should_seal());
        writer.append(b"k", &[0u8; 48]).unwrap();
        assert!(writer.should_seal());
    }

    #[test]
    fn syncing_twice_syncs_once() {
        let env = MemEnv::new();
        let mut writer = BlobWriter::create_in(&env, &dir(), 5, 1024, None).unwrap();
        writer.append(b"k", b"v").unwrap();
        writer.sync().unwrap();
        assert!(!writer.dirty);
        writer.sync().unwrap();
    }
}
