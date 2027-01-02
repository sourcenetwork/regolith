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

use std::io;
use std::ops::Range;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock, Weak};

use crate::env::{Env, ReadFile, read_exact_vec};

use super::corrupt;
use super::record::{BlobRecordHeader, RECORD_HEADER_LEN};
use super::sealed::{self, BlobSeal, FRAME_PREFIX_LEN, MAGIC};
use crate::engine::block_cache::BlockCache;
use crate::engine::io::Landed;
use crate::engine::io::scope;
use crate::engine::io::unit::UnitKey;
use crate::engine::seal::Keyring;
use crate::slice::DbSlice;

/// The seal of the blob file `file`, or `None` when it is not sealed.
fn open_seal(
    file: &dyn ReadFile,
    len: u64,
    file_number: u64,
    keyring: Option<&Keyring>,
) -> io::Result<Option<BlobSeal>> {
    if len < MAGIC.len() as u64 {
        return Ok(None);
    }
    let mut head = [0u8; sealed::HEADER_LEN];
    let got = usize::try_from(len).map_or(head.len(), |len| len.min(head.len()));
    file.read_exact_at(0, &mut head[..got])?;
    if head[..MAGIC.len()] != MAGIC {
        return Ok(None);
    }
    BlobSeal::open_header(keyring, &head[..got], file_number).map(Some)
}

/// Authenticate the header of the blob file at `path` under the key it names.
/// A restore checks this before it writes, as it does each table's footer.
pub(crate) fn authenticate_header(
    env: &dyn Env,
    path: &std::path::Path,
    file_number: u64,
    keyring: Option<&Keyring>,
) -> io::Result<()> {
    let file = env.open_read(path)?;
    open_seal(&*file, file.len()?, file_number, keyring).map(drop)
}

/// One open blob file, read at offsets.
pub(crate) struct BlobReader {
    file: Box<dyn ReadFile>,
    /// Cached length, which a pointer's bounds check runs against on every
    /// read. A reader is opened on a finished file and the file never
    /// changes length again, so the cache is exact.
    len: AtomicU64,
    file_number: u64,
    /// The seal every record of this file was written under, when the file is
    /// sealed.
    seal: Option<BlobSeal>,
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
        keyring: Option<&Keyring>,
    ) -> io::Result<Arc<Self>> {
        let path = dir.join(super::blob_filename(file_number));
        let file = env.open_read(&path)?;
        let len = file.len()?;
        let seal = open_seal(&*file, len, file_number, keyring)?;
        Ok(Arc::new(Self {
            file,
            len: AtomicU64::new(len),
            file_number,
            seal,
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

    /// Record that the file holds `len` bytes.
    ///
    /// Only the flush that finished the file calls this, once its bytes are
    /// durable and before the reader is published: the reader is opened on the
    /// path, which reports the length it wrote with no read.
    pub(crate) fn set_len(&self, len: u64) {
        self.len.store(len, Ordering::Release);
    }

    /// Read the record at `offset`, which must be the record `key` names,
    /// and hand back the value's bytes.
    ///
    /// `expected_len` is the value length the pointer recorded. The key the
    /// caller holds and that length give the record's exact extent, so one
    /// read lands the whole record and the header it carries is checked
    /// against the pointer before its value is handed back.
    pub(crate) fn read(&self, key: &[u8], offset: u64, expected_len: u64) -> io::Result<DbSlice> {
        let extent = self.record_extent(key.len(), expected_len, offset)?;
        if scope::current().is_some() {
            return self.read_queued(key, offset, expected_len, extent);
        }
        if let Some(seal) = &self.seal {
            return self.read_sealed_blocking(seal, key, offset, expected_len, extent);
        }
        if self.len().saturating_sub(offset) < extent as u64 {
            return self.report_short_file(key, offset, expected_len);
        }
        let record = read_exact_vec(&*self.file, offset, extent)?;
        let header = BlobRecordHeader::parse(&record, offset)?;
        self.check_header(&header, key, offset, expected_len)?;
        header.verify(&record[RECORD_HEADER_LEN..], key, offset)?;
        let value = RECORD_HEADER_LEN + key.len()..extent;
        narrow(DbSlice::from_vec(record), value, offset)
    }

    /// Exact bytes the record at `offset` spans, from the pointer's lengths:
    /// header, key and value, plus the frame's prefix, nonce and tag when the
    /// file is sealed. Every sum is checked, so a damaged pointer is refused
    /// before it can ask for the memory it names.
    fn record_extent(&self, key_len: usize, expected_len: u64, offset: u64) -> io::Result<usize> {
        let plain = (RECORD_HEADER_LEN as u64)
            .checked_add(key_len as u64)
            .and_then(|n| n.checked_add(expected_len))
            .ok_or_else(|| {
                corrupt(format!(
                    "a blob pointer for a {key_len}-byte key says {expected_len} bytes at {offset} \
                     in blob file {}, a record longer than the address space",
                    self.file_number
                ))
            })?;
        let plain = usize::try_from(plain).map_err(|_| {
            corrupt(format!(
                "the blob record at {offset} in blob file {} is longer than this target can read",
                self.file_number
            ))
        })?;
        if self.seal.is_none() {
            return Ok(plain);
        }
        sealed::frame_len(plain).ok_or_else(|| {
            corrupt(format!(
                "the blob record at {offset} in blob file {} is longer than the address space",
                self.file_number
            ))
        })
    }

    /// Check a record header against the pointer that named its record: the
    /// value length must be the pointer's, and the key length the caller's.
    fn check_header(
        &self,
        header: &BlobRecordHeader,
        key: &[u8],
        offset: u64,
        expected_len: u64,
    ) -> io::Result<()> {
        if header.value_len != expected_len {
            return Err(corrupt(format!(
                "a blob pointer says {} bytes but the record at {offset} in blob file {} holds {}",
                expected_len, self.file_number, header.value_len
            )));
        }
        if header.key_len as usize != key.len() {
            return Err(corrupt(format!(
                "blob record at {offset} in blob file {} holds a {}-byte key but was read for \
                 the {}-byte key",
                self.file_number,
                header.key_len,
                key.len()
            )));
        }
        Ok(())
    }

    /// Why a file that ends before the record `offset` names is refused.
    fn short_file(&self, offset: u64, extent: usize) -> io::Error {
        let available = self.len().saturating_sub(offset);
        corrupt(format!(
            "blob record at {offset} needs {extent} bytes but blob file {} has {available} bytes \
             left",
            self.file_number
        ))
    }

    /// Refuse a read the file is too short to serve, after checking the
    /// header it does hold, so a damaged pointer length is reported as that
    /// rather than as a short file.
    fn report_short_file(&self, key: &[u8], offset: u64, expected_len: u64) -> io::Result<DbSlice> {
        let extent = self.record_extent(key.len(), expected_len, offset)?;
        self.check_header_available(offset)?;
        let mut bytes = [0u8; RECORD_HEADER_LEN];
        self.file.read_exact_at(offset, &mut bytes)?;
        let header = BlobRecordHeader::parse(&bytes, offset)?;
        self.check_header(&header, key, offset, expected_len)?;
        header.end(offset, self.len().saturating_sub(offset))?;
        Err(self.short_file(offset, extent))
    }

    /// A sealed file's record at `offset`, landed in one buffer.
    fn read_sealed_blocking(
        &self,
        seal: &BlobSeal,
        key: &[u8],
        offset: u64,
        expected_len: u64,
        extent: usize,
    ) -> io::Result<DbSlice> {
        self.check_prefix_available(offset)?;
        if self.len().saturating_sub(offset) < extent as u64 {
            return Err(self.short_file(offset, extent));
        }
        let mut frame = read_exact_vec(&*self.file, offset, extent)?;
        let value = self.open_frame(seal, &mut frame, key, offset, expected_len)?;
        narrow(DbSlice::from_vec(frame), value, offset)
    }

    /// [`Self::read`] for a call that may queue: the whole record is one unit,
    /// sized from the pointer, so a miss waits once.
    fn read_queued(
        &self,
        key: &[u8],
        offset: u64,
        expected_len: u64,
        extent: usize,
    ) -> io::Result<DbSlice> {
        let available = self.len().saturating_sub(offset);
        if let Some(seal) = &self.seal {
            self.check_prefix_available(offset)?;
            if available < extent as u64 {
                return Err(self.short_file(offset, extent));
            }
            let landed = self.bytes_at(offset, extent)?;
            // The frame opens in place, and the landed bytes are shared, so
            // the one record read is sealed into a buffer of its own.
            let mut frame = landed.to_vec();
            let value = self.open_frame(seal, &mut frame, key, offset, expected_len)?;
            return narrow(DbSlice::from_vec(frame), value, offset);
        }
        if available < extent as u64 {
            return Err(self.short_file(offset, extent));
        }
        let landed = self.bytes_at(offset, extent)?;
        let header = BlobRecordHeader::parse(&landed, offset)?;
        self.check_header(&header, key, offset, expected_len)?;
        header.verify(&landed[RECORD_HEADER_LEN..], key, offset)?;
        let value = RECORD_HEADER_LEN + key.len()..extent;
        narrow(DbSlice::from_arc_bytes(landed), value, offset)
    }

    /// Open the frame at `offset` in place and check the plaintext it holds is
    /// the record `key` names, handing back where the value sits in `frame`.
    fn open_frame(
        &self,
        seal: &BlobSeal,
        frame: &mut [u8],
        key: &[u8],
        offset: u64,
        expected_len: u64,
    ) -> io::Result<Range<usize>> {
        // The frame is exactly as long as the pointer's lengths say, so the
        // prefix has to declare the plaintext those lengths do too.
        let ext = sealed::frame_extent(
            &frame[..FRAME_PREFIX_LEN],
            offset,
            self.file_number,
            self.len().saturating_sub(offset),
        )?;
        if ext.total != frame.len() {
            return Err(corrupt(format!(
                "blob record at offset {offset} in blob file {} describes {} bytes but its frame \
                 holds {}",
                self.file_number,
                ext.total,
                frame.len()
            )));
        }
        let plain = open_sealed(seal, frame, offset, ext, self.file_number)?;
        let value = verify_plain(&frame[plain.clone()], key, offset, expected_len)?;
        Ok(plain.start + value.start..plain.start + value.end)
    }

    /// Refuse an offset with fewer than a frame prefix's bytes left.
    fn check_prefix_available(&self, offset: u64) -> io::Result<()> {
        let available = self.len().saturating_sub(offset);
        if available < FRAME_PREFIX_LEN as u64 {
            return Err(corrupt(format!(
                "blob record at {offset} needs {FRAME_PREFIX_LEN} prefix bytes but blob file {} \
                 has {available} bytes left",
                self.file_number
            )));
        }
        Ok(())
    }

    /// Length of the value the record at `offset` holds, without reading
    /// the value itself.
    ///
    /// This is what a length-only read pays: one 16-byte read, no
    /// allocation for the value.
    pub(crate) fn value_len_at(&self, offset: u64) -> io::Result<u64> {
        if let Some(seal) = &self.seal {
            // One frame is the unit of authentication, so the length is read
            // from the opened record rather than from bytes no tag covers.
            let record = self.open_sealed_at(seal, offset)?;
            return Ok(BlobRecordHeader::parse(&record, offset)?.value_len);
        }
        Ok(self.read_header(offset)?.value_len)
    }

    /// The plaintext record at `offset` in a sealed file, opened and returned.
    fn open_sealed_at(&self, seal: &BlobSeal, offset: u64) -> io::Result<Vec<u8>> {
        let ext = self.sealed_extent_at(offset)?;
        let mut frame = if scope::current().is_none() {
            let mut frame = vec![0u8; ext.total];
            self.file.read_exact_at(offset, &mut frame)?;
            frame
        } else {
            // Landed bytes are shared, so the frame opens in a copy of its
            // own. The length is the whole record's, so a read `get` of the
            // same record finds what this one landed.
            self.bytes_at(offset, ext.total)?.to_vec()
        };
        let plain = open_sealed(seal, &mut frame, offset, ext, self.file_number)?;
        Ok(frame[plain].to_vec())
    }

    /// What the frame prefix at `offset` in a sealed file declares.
    fn sealed_extent_at(&self, offset: u64) -> io::Result<sealed::FrameExtent> {
        self.check_prefix_available(offset)?;
        let prefix = if scope::current().is_none() {
            let mut bytes = [0u8; FRAME_PREFIX_LEN];
            self.file.read_exact_at(offset, &mut bytes)?;
            bytes.to_vec()
        } else {
            self.bytes_at(offset, FRAME_PREFIX_LEN)?.to_vec()
        };
        sealed::frame_extent(
            &prefix,
            offset,
            self.file_number,
            self.len().saturating_sub(offset),
        )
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
        let buf = self.bytes_at(offset, RECORD_HEADER_LEN)?;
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
    /// `offset`, so the device is read once. The guard is the length read, so
    /// a header read and a whole-record read of one offset don't share a unit,
    /// and neither shares one with a block read, whose guard is `None`.
    fn bytes_at(&self, offset: u64, len: usize) -> io::Result<Arc<[u8]>> {
        let Some(queue) = scope::current() else {
            return self.fill(offset, len);
        };
        let (cache, me) = self.queue_source()?;
        let key = UnitKey {
            file_id: self.file_number,
            offset,
            guard: Some(len),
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
        if let Some(seal) = &self.seal {
            while offset < len {
                let record = self.open_sealed_at(seal, offset)?;
                let header = BlobRecordHeader::parse(&record, offset)?;
                let end = header.end(offset, record.len() as u64)?;
                if end != offset + record.len() as u64 {
                    return Err(corrupt(format!(
                        "blob record at offset {offset} in blob file {} does not end where its \
                         frame does",
                        self.file_number
                    )));
                }
                let key = &record[RECORD_HEADER_LEN..RECORD_HEADER_LEN + header.key_len as usize];
                visit(key, offset, header.value_len);
                offset = end;
            }
            return Ok(());
        }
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

/// Narrow `record` to the value's range, refusing a record too short to hold
/// the value its lengths named.
fn narrow(record: DbSlice, value: Range<usize>, offset: u64) -> io::Result<DbSlice> {
    let len = record.len();
    record.try_subslice(value).ok_or_else(|| {
        corrupt(format!(
            "the blob record at {offset} landed {len} bytes, too short for the value it names"
        ))
    })
}

/// Decrypt the sealed frame `frame`, read at `offset`, in place and hand back
/// where its plaintext record sits.
fn open_sealed(
    seal: &BlobSeal,
    frame: &mut [u8],
    offset: u64,
    ext: sealed::FrameExtent,
    file_number: u64,
) -> io::Result<std::ops::Range<usize>> {
    let (_, rest) = frame.split_at_mut(FRAME_PREFIX_LEN);
    let range = seal.open_frame(offset, rest, file_number)?;
    if range.len() as u64 != ext.plain_len {
        return Err(corrupt(format!(
            "blob record at offset {offset} in blob file {file_number} opened to {} bytes, not \
             the {} its prefix declares",
            range.len(),
            ext.plain_len
        )));
    }
    Ok(FRAME_PREFIX_LEN + range.start..FRAME_PREFIX_LEN + range.end)
}

/// Check the plaintext record at `offset` is the record `key` names and holds
/// `expected_len` value bytes, and hand back the value's slice.
fn verify_plain(
    record: &[u8],
    key: &[u8],
    offset: u64,
    expected_len: u64,
) -> io::Result<Range<usize>> {
    let header = BlobRecordHeader::parse(record, offset)?;
    if header.value_len != expected_len {
        return Err(corrupt(format!(
            "a blob pointer says {expected_len} bytes but the record at {offset} holds {}",
            header.value_len
        )));
    }
    if header.key_len as usize != key.len() {
        return Err(corrupt(format!(
            "blob record at {offset} holds a {}-byte key but was read for the {}-byte key",
            header.key_len,
            key.len()
        )));
    }
    let end = header.end(offset, record.len() as u64)?;
    if end != offset + record.len() as u64 {
        return Err(corrupt(format!(
            "blob record at offset {offset} describes {} bytes but its frame holds {}",
            end - offset,
            record.len()
        )));
    }
    header.verify(&record[RECORD_HEADER_LEN..], key, offset)?;
    Ok(RECORD_HEADER_LEN + header.key_len as usize..record.len())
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
        let reader = BlobReader::open_in(&env, dir, 3, None).unwrap();
        let offset_b = 16 + 1 + 5;
        assert_eq!(reader.read(b"b", offset_b, 4).unwrap().as_slice(), b"beta");
        assert_eq!(reader.value_len_at(offset_b).unwrap(), 4);
    }

    #[test]
    fn a_pointer_past_the_end_is_corruption() {
        let env = MemEnv::new();
        let dir = std::path::Path::new("/blob");
        env.create_dir_all(dir).unwrap();
        write_file(&env, dir, 4, &[(b"a", b"alpha")]);
        let reader = BlobReader::open_in(&env, dir, 4, None).unwrap();
        let err = reader.read(b"a", 8192, 5).unwrap_err();
        assert!(err.to_string().contains("bytes left"), "{err}");
    }

    #[test]
    fn a_length_that_disagrees_with_the_record_is_corruption() {
        let env = MemEnv::new();
        let dir = std::path::Path::new("/blob");
        env.create_dir_all(dir).unwrap();
        write_file(&env, dir, 5, &[(b"a", b"alpha")]);
        let reader = BlobReader::open_in(&env, dir, 5, None).unwrap();
        let err = reader.read(b"a", 0, 6).unwrap_err();
        assert!(err.to_string().contains("holds 5"), "{err}");
    }

    #[test]
    fn a_pointer_length_that_overflows_the_record_is_corruption() {
        let env = MemEnv::new();
        let dir = std::path::Path::new("/blob");
        env.create_dir_all(dir).unwrap();
        write_file(&env, dir, 9, &[(b"a", b"alpha")]);
        let reader = BlobReader::open_in(&env, dir, 9, None).unwrap();
        let err = reader.read(b"a", 0, u64::MAX).unwrap_err();
        assert_eq!(err.kind(), io::ErrorKind::InvalidData);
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
        let reader = BlobReader::open_in(&env, dir, 6, None).unwrap();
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

        let reader = BlobReader::open_in(&env, dir, 8, None).unwrap();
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
        let reader = BlobReader::open_in(&env, dir, 7, None).unwrap();
        let mut count = 0;
        reader.walk(|_, _, _| count += 1).unwrap();
        assert_eq!(count, 0);
    }
}
