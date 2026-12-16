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
//!
//! A read still honours the caller's [`ReadMode`](crate::ReadMode): in a
//! `CacheOnly` call the record is a miss like any other, so it is queued on
//! the caller's `IoQueue` as a unit and the call gets `WouldBlock::Io` back.
//! What landed is kept by that queue for the retry, keyed by this file's
//! number and the record's offset, so the retried read never touches the
//! device. The cache the queues live in is attached by whoever publishes the
//! reader, since only a read path that may queue needs it.

use std::cell::Cell;
use std::io;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock, Weak};

use crate::env::{Env, ReadFile};

use super::corrupt;
use super::record::{BlobRecordHeader, RECORD_HEADER_LEN};
use crate::engine::block_cache::BlockCache;
use crate::engine::io::Landed;
use crate::engine::io::scope;
use crate::engine::io::unit::UnitKey;

/// The unit-key guard of a header-only read.
///
/// A header read lands a record's first 16 bytes and a full read lands the
/// whole record, so the two must never share one unit: the guard is what
/// tells their keys apart.
const HEADER_ONLY: usize = usize::MAX;

/// Largest record buffer a thread keeps between reads. A separated value is
/// large by definition, so a one-off huge one must not stay resident.
const SCRATCH_KEEP: usize = 1024 * 1024;

thread_local! {
    /// Per-thread buffer a blocking record read is landed in, so the record's
    /// key and value cost no allocation and the check that reads them both
    /// sees them contiguous.
    static RECORD_SCRATCH: Cell<Vec<u8>> = const { Cell::new(Vec::new()) };
}

/// Run `f` with this thread's record buffer.
///
/// The buffer is taken out of the thread-local rather than borrowed, so a
/// re-entrant read (a merge operator that calls back into the database)
/// allocates its own buffer instead of panicking on a double borrow.
fn with_record_scratch<R>(f: impl FnOnce(&mut Vec<u8>) -> R) -> R {
    let mut buf = RECORD_SCRATCH.with(|slot| slot.take());
    let out = f(&mut buf);
    // Keep the length, so a steady stream of reads never zero-fills again.
    if buf.capacity() > SCRATCH_KEEP {
        buf = Vec::new();
    }
    RECORD_SCRATCH.with(|slot| slot.set(buf));
    out
}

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
    /// The cache whose queues a `CacheOnly` read is met on, and this reader
    /// itself, so the unit a miss queues can run later from them. Both are
    /// absent until a read path that may queue publishes the reader.
    cache: OnceLock<Weak<BlockCache>>,
    me: OnceLock<Weak<BlobReader>>,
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
            cache: OnceLock::new(),
            me: OnceLock::new(),
        }))
    }

    /// Attach `cache`, which its queues are read through, and keep a weak
    /// handle on this reader for a unit to run from later.
    ///
    /// Called by the publisher of the reader: a version publishing this file
    /// knows the cache every read under it carries, and a flush sealing it
    /// knows the cache its install is read through.
    pub(crate) fn attach(self: &Arc<Self>, cache: Weak<BlockCache>) {
        let _ = self.cache.set(cache);
        let _ = self.me.set(Arc::downgrade(self));
    }

    /// The cache a `CacheOnly` read of this file is met on, or why this
    /// reader cannot serve one: a reader no engine attached has no queue to
    /// queue a record on.
    fn queue_source(&self) -> io::Result<(Arc<BlockCache>, Arc<BlobReader>)> {
        let cache = self.cache.get().and_then(Weak::upgrade).ok_or_else(|| {
            io::Error::other("this blob file cannot be read through an I/O queue")
        })?;
        let me = self.me.get().and_then(Weak::upgrade).ok_or_else(|| {
            io::Error::other("this blob file cannot be read through an I/O queue")
        })?;
        Ok((cache, me))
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
    /// whole record must fit in the file, which is what bounds the buffer
    /// it is landed in.
    pub(crate) fn read(&self, key: &[u8], offset: u64, expected_len: u64) -> io::Result<Vec<u8>> {
        // A queued read lands the whole record as one unit, since a retry has
        // to find every byte it checks. A blocking read has no retry to serve,
        // so it lands the record in this thread's buffer and copies out the
        // value alone: one allocation per resolved value.
        if scope::current().is_some() {
            return self.read_queued(key, offset, expected_len);
        }
        self.check_header_available(offset)?;
        let mut header_bytes = [0u8; RECORD_HEADER_LEN];
        self.file.read_exact_at(offset, &mut header_bytes)?;
        let header = BlobRecordHeader::parse(&header_bytes, offset)?;
        let total = self.checked_total(key, offset, expected_len, &header)?;
        with_record_scratch(|buf| {
            // The buffer keeps its high-water length, so this fill costs the
            // thread once rather than once per read.
            if buf.len() < total {
                buf.resize(total, 0);
            }
            let record = &mut buf[..total];
            self.file.read_exact_at(offset, record)?;
            let body = &record[RECORD_HEADER_LEN..];
            header.verify(body, key, offset)?;
            Ok(body[header.key_len as usize..].to_vec())
        })
    }

    /// [`Self::read`] for a call that may queue: the header and the record are
    /// each one unit, so the retry of this read never touches the device.
    fn read_queued(&self, key: &[u8], offset: u64, expected_len: u64) -> io::Result<Vec<u8>> {
        let header = self.read_header(offset)?;
        // The whole record, header included, so the unit's outcome is
        // everything the retry of this read checks and needs.
        let total = self.checked_total(key, offset, expected_len, &header)?;
        let landed = self.bytes_at(offset, total, total)?;
        let body = &landed[RECORD_HEADER_LEN..];
        header.verify(body, key, offset)?;
        Ok(body[header.key_len as usize..].to_vec())
    }

    /// Bytes the record at `offset` spans, after checking it is the record the
    /// pointer named and that it fits in its file.
    fn checked_total(
        &self,
        key: &[u8],
        offset: u64,
        expected_len: u64,
        header: &BlobRecordHeader,
    ) -> io::Result<usize> {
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
        Ok(usize::try_from(end - offset).unwrap_or(usize::MAX))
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
        self.check_header_available(offset)?;
        // The header's fixed prefix only: a record's key and value are read
        // separately, so a length-only request never touches them. A blocking
        // read needs no landed buffer to retry from, so its 16 bytes stay on
        // this frame and a length-only read allocates nothing.
        if scope::current().is_none() {
            let mut header_bytes = [0u8; RECORD_HEADER_LEN];
            self.file.read_exact_at(offset, &mut header_bytes)?;
            return BlobRecordHeader::parse(&header_bytes, offset);
        }
        let buf = self.bytes_at(offset, RECORD_HEADER_LEN, HEADER_ONLY)?;
        BlobRecordHeader::parse(&buf, offset)
    }

    /// Refuse an offset with fewer than a header's bytes left in the file.
    fn check_header_available(&self, offset: u64) -> io::Result<()> {
        let available = self.len().saturating_sub(offset);
        if available < RECORD_HEADER_LEN as u64 {
            return Err(corrupt(format!(
                "blob record at {offset} needs {RECORD_HEADER_LEN} header bytes but blob file {} \
                 has {available} bytes left",
                self.file_number
            )));
        }
        Ok(())
    }

    /// The `len` bytes at `offset`.
    ///
    /// In a `CacheOnly` call this reads nothing: the read is a miss like a
    /// table block's, queued on the caller's queue as a unit, and the call is
    /// handed the `WouldBlock` that records it. The retry runs this again and
    /// finds what landed for its queue, keyed by this file's number and
    /// `offset`, so the device is read once. `guard` keeps a header read and
    /// a whole-record read of one offset apart, since they land different
    /// lengths under the same offset.
    fn bytes_at(&self, offset: u64, len: usize, guard: usize) -> io::Result<Arc<[u8]>> {
        let Some(queue) = scope::current() else {
            return self.fill(offset, len);
        };
        let (cache, me) = self.queue_source()?;
        let key = UnitKey {
            file_id: self.file_number,
            offset,
            guard: Some(guard),
        };
        cache
            .io()
            .miss(queue, key, len, || {
                Ok(Box::new(move |_: &BlockCache| {
                    me.fill(offset, len).map(Landed::Blob)
                }))
            })?
            .into_blob()
    }

    /// Read `len` bytes at `offset` from the device: what a `Blocking` read
    /// does itself, and what a unit queued for a `CacheOnly` read runs later.
    fn fill(&self, offset: u64, len: usize) -> io::Result<Arc<[u8]>> {
        let mut buf = vec![0u8; len];
        self.file.read_exact_at(offset, &mut buf)?;
        Ok(Arc::from(buf))
    }

    /// Walk every record in the file, handing each one's key and the
    /// offset its value starts at to `visit` in append order.
    ///
    /// A record that fails to parse stops the walk, naming how far it got.
    #[cfg(test)]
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

/// The writer's own framing, so a test writes the bytes the reader checks.
#[cfg(test)]
pub(crate) fn encode_record<'a>(
    key: &'a [u8],
    value: &'a [u8],
) -> super::record::BlobRecordRef<'a> {
    super::record::BlobRecordRef { key, value }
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
            encode_record(key, value).encode(&mut buf).unwrap();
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
