//! Reading one value back out of a blob file.
//!
//! A [`BlobReader`] is opened once per blob file and shared by every
//! reader of the version that names it, exactly as an
//! [`SsTableReader`](crate::engine::sstable::SsTableReader) is. It holds no
//! descriptor of its own for that lifetime: the handle comes from the
//! environment, so a counted one (`env::open_file_limit`) bounds it and
//! reopens the file for the read that needs it. It holds the file's length
//! so a pointer naming bytes past the end is refused before a read is
//! issued, and it reads with `read_exact_at`, so no cursor moves and no
//! lock is taken: two threads read two values from one file at once.
//!
//! Nothing is cached here. A separated value is by definition large, so a
//! cache of them would be a cache of the whole database; the block cache
//! that serves table reads is sized for blocks, and putting 128 KiB values
//! in it would evict everything else.

use std::io;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use crate::env::{Env, ReadFile};

use super::record::BlobRecordHeader;
use super::{corrupt, record::BlobRecordRef};

/// One open blob file, read at offsets.
pub(crate) struct BlobReader {
    file: Box<dyn ReadFile>,
    /// Cached length, which a pointer's bounds check runs against on every
    /// read. A file that is a sealed version member never changes length
    /// again, so the cache is exact. The file the writer is appending to
    /// does: it starts empty and grows with every record, and the writer
    /// publishes each new length here before the pointer that names bytes
    /// inside it can reach a reader. That ordering is what makes the
    /// bounds check safe on a growing file: a reader never sees a pointer
    /// past the length it reads.
    len: AtomicU64,
    file_number: u64,
}

impl std::fmt::Debug for BlobReader {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("BlobReader")
            .field("file_number", &self.file_number)
            .field("len", &self.len())
            .finish()
    }
}

impl BlobReader {
    /// Open the blob file `file_number` under `dir`.
    ///
    /// The file must exist: a version that names it says a live pointer
    /// may reference it, and its absence is corruption rather than an
    /// empty file.
    pub(crate) fn open_in(
        env: &dyn Env,
        dir: &std::path::Path,
        file_number: u64,
    ) -> io::Result<Arc<Self>> {
        let path = dir.join(super::blob_filename(file_number));
        let file = env.open_read(&path)?;
        let len = file.len()?;
        Ok(Arc::new(Self {
            file,
            len: AtomicU64::new(len),
            file_number,
        }))
    }

    /// The blob file's number.
    pub(crate) fn file_number(&self) -> u64 {
        self.file_number
    }

    /// The blob file's length in bytes.
    pub(crate) fn len(&self) -> u64 {
        self.len.load(Ordering::Acquire)
    }

    /// Record that the file now holds `len` bytes.
    ///
    /// Only the writer of the file the engine is appending to calls this,
    /// after a record's bytes are durable and before the pointer that
    /// names them can be read. A published, sealed file's length is never
    /// restated: it cannot change.
    pub(crate) fn set_len(&self, len: u64) {
        self.len.store(len, Ordering::Release);
    }

    /// Read the record at `offset`, which must be the record `key` names,
    /// and hand back the value's bytes.
    ///
    /// `expected_len` is the value length the pointer recorded. The
    /// record's own header is checked against it, so a pointer whose
    /// length was damaged is refused before its bytes are returned. The
    /// whole record must fit in the file, which is what bounds the
    /// reservation made for it below.
    pub(crate) fn read(&self, key: &[u8], offset: u64, expected_len: u64) -> io::Result<Vec<u8>> {
        let header = self.read_header(offset)?;
        if header.value_len != expected_len {
            return Err(corrupt(format!(
                "blob pointer for {key:?} says {} bytes but the record at {} in blob file {} \
                 holds {}",
                expected_len, offset, self.file_number, header.value_len
            )));
        }
        if header.key_len as usize != key.len() {
            return Err(corrupt(format!(
                "blob record at {offset} in blob file {} holds a {}-byte key but was read for \
                 the {}-byte key {key:?}",
                self.file_number,
                header.key_len,
                key.len()
            )));
        }
        let end = header.end(offset, self.len().saturating_sub(offset))?;
        let mut body = vec![0u8; (end - offset) as usize - super::record::RECORD_HEADER_LEN];
        self.file
            .read_exact_at(offset + super::record::RECORD_HEADER_LEN as u64, &mut body)?;
        header.verify(&body, key, offset)?;
        Ok(body.split_off(header.key_len as usize))
    }

    /// Length of the value the record at `offset` holds, without reading
    /// the value itself.
    ///
    /// This is what a length-only read pays: one 16-byte read, no
    /// allocation for the value.
    pub(crate) fn value_len_at(&self, offset: u64) -> io::Result<u64> {
        Ok(self.read_header(offset)?.value_len)
    }

    fn read_header(&self, offset: u64) -> io::Result<BlobRecordHeader> {
        let available = self.len().saturating_sub(offset);
        // Read the header's fixed prefix only: a record's key and value
        // are read separately, so a length-only request never touches
        // them and a full read reserves exactly what the header says.
        let mut buf = [0u8; super::record::RECORD_HEADER_LEN];
        if available < buf.len() as u64 {
            return Err(corrupt(format!(
                "blob record at {offset} needs {} header bytes but blob file {} has {available} \
                 bytes left",
                buf.len(),
                self.file_number
            )));
        }
        self.file.read_exact_at(offset, &mut buf)?;
        BlobRecordHeader::parse(&buf, offset)
    }

    /// Walk every record in the file, handing each one's key and the
    /// offset its value starts at to `visit` in append order.
    ///
    /// The sweeper uses this to find which records a version's pointers
    /// still name. A record that fails to parse stops the walk with its
    /// error: a file whose framing is damaged cannot be swept, because
    /// the sweeper cannot say which of its records are live.
    pub(crate) fn walk<F>(&self, mut visit: F) -> io::Result<()>
    where
        F: FnMut(&[u8], u64, u64),
    {
        let mut offset = 0u64;
        let len = self.len();
        while offset < len {
            let header = self.read_header(offset)?;
            // The record's extent is checked before its key is read or
            // handed on: a record that does not fit is refused rather than
            // visited, so no key is ever reported at an offset no record
            // ends at, and the key's allocation is bounded by the file.
            let end = header.end(offset, len - offset)?;
            let mut key = vec![0u8; header.key_len as usize];
            self.file
                .read_exact_at(offset + super::record::RECORD_HEADER_LEN as u64, &mut key)?;
            let value_offset =
                offset + super::record::RECORD_HEADER_LEN as u64 + header.key_len as u64;
            visit(&key, value_offset, header.value_len);
            offset = end;
        }
        Ok(())
    }
}

/// Encode a record body without copying the value twice.
///
/// Exposed so the writer and the tests frame records through one
/// function: a body the writer produces and a body the reader checks are
/// produced and verified by the same [`BlobRecordRef`].
pub(crate) fn encode_record<'a>(key: &'a [u8], value: &'a [u8]) -> BlobRecordRef<'a> {
    BlobRecordRef { key, value }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::env::MemEnv;

    fn write_file(env: &MemEnv, dir: &std::path::Path, number: u64, records: &[(&[u8], &[u8])]) {
        use crate::env::WriteMode;
        let path = dir.join(super::super::blob_filename(number));
        let mut file = env.open_write(&path, WriteMode::Truncate).unwrap();
        for (key, value) in records {
            let mut buf = Vec::new();
            encode_record(key, value).encode(&mut buf);
            file.write_all(&buf).unwrap();
        }
        file.sync_all().unwrap();
    }

    #[test]
    fn reads_back_what_was_written() {
        let env = MemEnv::new();
        let dir = std::path::Path::new("/blob");
        env.create_dir_all(dir).unwrap();
        write_file(&env, dir, 3, &[(b"a", b"alpha"), (b"b", b"beta")]);
        let reader = BlobReader::open_in(&env, dir, 3).unwrap();
        let offset_b = 16 + 1 + 5;
        assert_eq!(reader.read(b"b", offset_b, 4).unwrap(), b"beta");
        assert_eq!(reader.value_len_at(offset_b).unwrap(), 4);
    }

    #[test]
    fn a_pointer_past_the_end_is_corruption() {
        let env = MemEnv::new();
        let dir = std::path::Path::new("/blob");
        env.create_dir_all(dir).unwrap();
        write_file(&env, dir, 4, &[(b"a", b"alpha")]);
        let reader = BlobReader::open_in(&env, dir, 4).unwrap();
        let err = reader.read(b"a", 8192, 5).unwrap_err();
        assert!(err.to_string().contains("bytes left"), "{err}");
    }

    #[test]
    fn a_length_that_disagrees_with_the_record_is_corruption() {
        let env = MemEnv::new();
        let dir = std::path::Path::new("/blob");
        env.create_dir_all(dir).unwrap();
        write_file(&env, dir, 5, &[(b"a", b"alpha")]);
        let reader = BlobReader::open_in(&env, dir, 5).unwrap();
        let err = reader.read(b"a", 0, 6).unwrap_err();
        assert!(err.to_string().contains("holds 5"), "{err}");
    }

    #[test]
    fn walking_yields_every_record_in_order() {
        let env = MemEnv::new();
        let dir = std::path::Path::new("/blob");
        env.create_dir_all(dir).unwrap();
        write_file(
            &env,
            dir,
            6,
            &[(b"a", b"1"), (b"bb", b"22"), (b"ccc", b"333")],
        );
        let reader = BlobReader::open_in(&env, dir, 6).unwrap();
        let mut seen = Vec::new();
        reader
            .walk(|key, offset, len| seen.push((key.to_vec(), offset, len)))
            .unwrap();
        assert_eq!(
            seen,
            vec![
                (b"a".to_vec(), 17, 1),
                (b"bb".to_vec(), 34 + 2, 2),
                (b"ccc".to_vec(), 51 + 6, 3),
            ]
        );
    }

    #[test]
    fn a_walk_stops_at_a_record_that_does_not_fit() {
        // A record whose header claims more value bytes than the file holds
        // cannot be swept: the walk has to say so rather than hand the
        // sweeper a key at an offset no value lives at.
        use crate::env::WriteMode;
        let env = MemEnv::new();
        let dir = std::path::Path::new("/blob");
        env.create_dir_all(dir).unwrap();
        let path = dir.join(super::super::blob_filename(8));
        let mut file = env.open_write(&path, WriteMode::Truncate).unwrap();
        let mut buf = [0u8; super::super::record::RECORD_HEADER_LEN + 1];
        buf[4..8].copy_from_slice(&1u32.to_le_bytes());
        buf[8..16].copy_from_slice(&100u64.to_le_bytes());
        file.write_all(&buf).unwrap();
        file.sync_all().unwrap();

        let reader = BlobReader::open_in(&env, dir, 8).unwrap();
        let mut walked = 0;
        let err = reader
            .walk(|_, _, _| walked += 1)
            .expect_err("a record past the end of its file is corruption");
        assert_eq!(
            walked, 0,
            "no key is handed on for a record that is not there"
        );
        assert!(err.to_string().contains("describes"), "{err}");
    }

    #[test]
    fn an_empty_file_walks_to_nothing() {
        let env = MemEnv::new();
        let dir = std::path::Path::new("/blob");
        env.create_dir_all(dir).unwrap();
        write_file(&env, dir, 7, &[]);
        let reader = BlobReader::open_in(&env, dir, 7).unwrap();
        let mut count = 0;
        reader.walk(|_, _, _| count += 1).unwrap();
        assert_eq!(count, 0);
    }
}
