//! The `.backup` file under `meta/`: what one backup holds.
//!
//! Every version begins `[magic "REGOMBKP"][version u32]` and ends with an
//! xxh3 checksum (`u64`) of every byte before it, checked first and with no
//! key, so accidental damage reads as damage in every version.
//!
//! **Version 3** is written for a database without a key provider, all of
//! it in plaintext:
//!
//! ```text
//! [created_at u64][next_file_id u64][last_seq u64][count u32]
//! count x [level u32][file_id u64][file_size u64][num_entries u64]
//!         [content id u128][smallest len u32][smallest]
//!         [largest len u32][largest][ingest seq u64, 0 for none]
//! [blob count u32]
//! blob count x [file number u64][file_size u64][content id u128]
//! ```
//!
//! Version 2 is version 3 without the ingest sequence, and still reads.
//! Versions 2, 3 and 4 recorded no blob file, so a backup of a database with
//! value separation could not be restored from one: `blob count` is absent
//! there and reads as zero. **Version 5** is the plaintext version that
//! records the blob files a backup holds and, per table, which of them its
//! pointers name; 2 and 3 still read.
//!
//! **Version 4** is written for a database encrypted at rest. It keeps in
//! plaintext only the listing, which `shared/` shows anyway (each shared
//! object's name and size), and seals the rest under the database's
//! current key, naming that key:
//!
//! ```text
//! listing  [created_at u64][count u32] count x [content id u128][file_size u64]
//!          [blob count u32] blob count x [content id u128][file_size u64]
//! seal     [key id u32][nonce: 12][sealed contents][tag: 16]
//! contents [next_file_id u64][last_seq u64]
//!          count x [level u32][file_id u64][num_entries u64][ingest seq u64]
//!                  [table sealed u8][table key id u32]
//!                  [smallest len u32][smallest][largest len u32][largest]
//!          [blob count u32] blob count x [file number u64]
//! ```
//!
//! A blob file's number is sealed with the tables' keys, because a pointer
//! names its file by number; only its content id and size are clear, so a
//! collection can strike it without a key. **Version 6** is the sealed
//! version that records blob files beside the tables' keys; 4 still reads,
//! and its listing held no blob count.
//!
//! Listing, deleting and purging backups read only the listing, so they
//! need no key and count every backup's shared objects, sealed or not. The
//! tag binds the listing all the same: its associated data is
//! `[b'B'][backup id u64]` followed by every byte from the magic through
//! the key id. A listing changed to name other objects, a changed key id,
//! or a `.backup` file renamed to another backup's id fails the tag like a
//! wrong key, and the restore refuses rather than put back tables the
//! backup never held (`proofs/tla/BackupSeal.tla`, RED `ListingUnbound` and
//! `IdUnbound`).
//!
//! Each table's key id is recorded so a restore can refuse a provider that
//! lacks it before writing anything, as the open refuses one.

use std::io;

use crate::encryption::KeyId;
use crate::engine::checksum;
use crate::engine::seal::{DOMAIN_BACKUP, Keyring, OVERHEAD, Sealer};

use super::BackupId;

/// One table a backup captured.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct BackupFileEntry {
    pub(super) level: u32,
    pub(super) file_id: u64,
    pub(super) file_size: u64,
    /// The content id: the table's name in `shared/`.
    pub(super) hash: u128,
    pub(super) smallest_key: Vec<u8>,
    pub(super) largest_key: Vec<u8>,
    pub(super) num_entries: u64,
    /// The sequence an ingested table's entries read at, which lives in
    /// the manifest and not in the file. Without it a restored ingested
    /// table would read at the sequences the file stores.
    pub(super) global_seq: Option<u64>,
    /// The key the table's own footer names, `None` for a plaintext table
    /// and for every table of a version 2 or 3 backup, which never
    /// recorded it.
    pub(super) seal_key: Option<KeyId>,
    /// The blob files the table's separated values point into. The restored
    /// manifest records them against the table, so the restored version
    /// names the files its pointers land in; empty for every table of an
    /// older backup, which never recorded them.
    pub(super) blob_files: Vec<u64>,
}

/// One blob file a backup captured: the separated values its tables point at
/// live in it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct BackupBlobFile {
    /// The number the restored database must open it under, since a pointer
    /// names the file by this number.
    pub(super) file_number: u64,
    pub(super) file_size: u64,
    /// The content id: the file's name in `shared/`.
    pub(super) hash: u128,
}

/// Everything one backup holds.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct BackupManifest {
    pub(super) created_at_unix: u64,
    pub(super) files: Vec<BackupFileEntry>,
    /// The blob files the tables above may point into. A restore must write
    /// them under the numbers they had: a pointer names its file by number.
    pub(super) blob_files: Vec<BackupBlobFile>,
    pub(super) next_file_id: u64,
    pub(super) last_seq: u64,
    /// The key the metadata is sealed under, `None` when it is plaintext.
    pub(super) sealed_under: Option<KeyId>,
    /// The database it was taken from had its range deletes checked for
    /// ones an earlier release left behind older keys they cover
    /// (`engine::buried_range_deletes`), so the manifest a restore writes
    /// says so. True for versions 3 and up, which only this release line
    /// writes, and every database it backs up was checked when it opened;
    /// false for version 2, which 0.1.x wrote, so the restored database is
    /// checked at its first open. Not stored: the version says it.
    pub(super) range_deletes_checked: bool,
}

/// What every version shows without a key: when the backup was taken, and
/// each shared object it lists as `(content id, size)`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Listing {
    pub(super) created_at_unix: u64,
    /// The tables, in the order the sealed body stores them.
    pub(super) objects: Vec<(u128, u64)>,
    /// The blob files the tables point into, listed too so a collection
    /// strikes none of them without a key
    /// (`proofs/tla/BackupSeal.tla`, `SweepRemovesEveryUnlisted`).
    pub(super) blob_objects: Vec<(u128, u64)>,
}

/// Identifier at the head of a backup manifest: `REGOMBKP`.
pub(super) const MAGIC: [u8; 8] = *b"REGOMBKP";

/// The version written for a database without a key provider. Version 3
/// adds each table's ingest sequence, 0 for none, to version 2; version 5
/// adds the blob files the backup holds and, per table, the blob files that
/// table's pointers name, which a restore needs to name them at all.
pub(super) const VERSION_PLAIN: u32 = 5;

/// The version written for a database encrypted at rest.
pub(super) const VERSION_SEALED: u32 = 6;

/// The sealed version before blob files were recorded.
const VERSION_SEALED_WITHOUT_BLOBS: u32 = 4;

/// Whether version `version`'s metadata is sealed: plain line 2, 3, 5;
/// sealed line 4, 6.
fn is_sealed(version: u32) -> bool {
    version == VERSION_SEALED || version == VERSION_SEALED_WITHOUT_BLOBS
}

/// The first version whose database had its range deletes checked for ones an
/// earlier release left behind (`VERSION_PLAIN` when it was 3), so a restore
/// need not run the check again.
const VERSION_FIRST_CHECKED: u32 = 3;

/// The last version that recorded no blob file, sealed or plain: value
/// separation and its blob files landed after it, and a backup of one holds
/// tables with no pointer in them.
const VERSION_LAST_WITHOUT_BLOBS: u32 = 4;

/// The oldest version this build reads.
const VERSION_OLDEST: u32 = 2;

/// Bytes of the magic and the version.
const HEAD_LEN: usize = MAGIC.len() + 4;

/// Bytes of one listing entry: a content id and a size. A blob file's entry
/// in the listing is the same pair.
const LISTING_ENTRY_LEN: usize = 16 + 8;

/// Bytes of one blob file's entry in a sealed listing.
const BLOB_LISTING_ENTRY_LEN: usize = LISTING_ENTRY_LEN;

/// The fewest bytes one table takes in the plaintext body of version 2:
/// its fixed fields and two empty keys. Bounds the entry count a damaged
/// or hostile count field can make a decoder reserve room for.
const PLAIN_ENTRY_MIN_LEN: usize = 4 + 8 + 8 + 8 + 16 + 4 + 4;

/// The fewest bytes one table takes in sealed contents.
const SEALED_ENTRY_MIN_LEN: usize = 4 + 8 + 8 + 8 + 1 + 4 + 4 + 4;

/// Bytes of one blob file's entry in the plaintext body: a file number, a
/// size and a content id.
const BLOB_PLAIN_ENTRY_LEN: usize = 8 + 8 + 16;

/// Bytes of one blob file's number in sealed contents: the numbers are the
/// only thing sealed, the listing already gave each its id and size.
const BLOB_SEALED_ENTRY_LEN: usize = 8;

/// Encode `m` as backup `id`'s metadata: sealed under `sealer`
/// ([`VERSION_SEALED`]) when given, plaintext ([`VERSION_PLAIN`]) otherwise.
pub(super) fn encode(
    m: &BackupManifest,
    id: BackupId,
    sealer: Option<&Sealer>,
) -> io::Result<Vec<u8>> {
    let mut out = Vec::new();
    out.extend_from_slice(&MAGIC);
    match sealer {
        None => {
            out.extend_from_slice(&VERSION_PLAIN.to_le_bytes());
            encode_plain(m, &mut out)?;
        }
        Some(sealer) => {
            out.extend_from_slice(&VERSION_SEALED.to_le_bytes());
            encode_sealed(m, id, sealer, &mut out)?;
        }
    }
    let checksum = checksum::backup_manifest(&out);
    out.extend_from_slice(&checksum.to_le_bytes());
    Ok(out)
}

fn encode_plain(m: &BackupManifest, out: &mut Vec<u8>) -> io::Result<()> {
    out.extend_from_slice(&m.created_at_unix.to_le_bytes());
    out.extend_from_slice(&m.next_file_id.to_le_bytes());
    out.extend_from_slice(&m.last_seq.to_le_bytes());
    out.extend_from_slice(&count_field(m.files.len())?.to_le_bytes());
    for f in &m.files {
        out.extend_from_slice(&f.level.to_le_bytes());
        out.extend_from_slice(&f.file_id.to_le_bytes());
        out.extend_from_slice(&f.file_size.to_le_bytes());
        out.extend_from_slice(&f.num_entries.to_le_bytes());
        out.extend_from_slice(&f.hash.to_le_bytes());
        put_var_bytes(out, &f.smallest_key)?;
        put_var_bytes(out, &f.largest_key)?;
        out.extend_from_slice(&f.global_seq.unwrap_or(0).to_le_bytes());
        out.extend_from_slice(&count_field(f.blob_files.len())?.to_le_bytes());
        for number in &f.blob_files {
            out.extend_from_slice(&number.to_le_bytes());
        }
    }
    out.extend_from_slice(&count_field(m.blob_files.len())?.to_le_bytes());
    for b in &m.blob_files {
        out.extend_from_slice(&b.file_number.to_le_bytes());
        out.extend_from_slice(&b.file_size.to_le_bytes());
        out.extend_from_slice(&b.hash.to_le_bytes());
    }
    Ok(())
}

fn encode_sealed(
    m: &BackupManifest,
    id: BackupId,
    sealer: &Sealer,
    out: &mut Vec<u8>,
) -> io::Result<()> {
    out.extend_from_slice(&m.created_at_unix.to_le_bytes());
    out.extend_from_slice(&count_field(m.files.len())?.to_le_bytes());
    for f in &m.files {
        out.extend_from_slice(&f.hash.to_le_bytes());
        out.extend_from_slice(&f.file_size.to_le_bytes());
    }
    // Every object the backup holds is listed here, blobs included, so a
    // collection can strike all of them without a key.
    out.extend_from_slice(&count_field(m.blob_files.len())?.to_le_bytes());
    for b in &m.blob_files {
        out.extend_from_slice(&b.hash.to_le_bytes());
        out.extend_from_slice(&b.file_size.to_le_bytes());
    }
    out.extend_from_slice(&sealer.id().0.to_le_bytes());

    let mut contents = Vec::new();
    contents.extend_from_slice(&m.next_file_id.to_le_bytes());
    contents.extend_from_slice(&m.last_seq.to_le_bytes());
    for f in &m.files {
        contents.extend_from_slice(&f.level.to_le_bytes());
        contents.extend_from_slice(&f.file_id.to_le_bytes());
        contents.extend_from_slice(&f.num_entries.to_le_bytes());
        contents.extend_from_slice(&f.global_seq.unwrap_or(0).to_le_bytes());
        contents.push(u8::from(f.seal_key.is_some()));
        contents.extend_from_slice(&f.seal_key.map_or(0, |k| k.0).to_le_bytes());
        put_var_bytes(&mut contents, &f.smallest_key)?;
        put_var_bytes(&mut contents, &f.largest_key)?;
        // The table's own files, sealed with its keys: a pointer in the
        // table names them by number, so the restored manifest must.
        contents.extend_from_slice(&count_field(f.blob_files.len())?.to_le_bytes());
        for number in &f.blob_files {
            contents.extend_from_slice(&number.to_le_bytes());
        }
    }
    // The numbers are what a pointer names, so they are sealed with the keys.
    contents.extend_from_slice(&count_field(m.blob_files.len())?.to_le_bytes());
    for b in &m.blob_files {
        contents.extend_from_slice(&b.file_number.to_le_bytes());
    }
    let aad = aad(id, out);
    sealer.seal_frame(&aad, &contents, out)
}

/// The associated data a sealed file's tag binds: the domain, the
/// backup id its name carries, and `head`, every byte from the magic
/// through the key id.
fn aad(id: BackupId, head: &[u8]) -> Vec<u8> {
    let mut aad = Vec::with_capacity(1 + 8 + head.len());
    aad.push(DOMAIN_BACKUP);
    aad.extend_from_slice(&id.0.to_le_bytes());
    aad.extend_from_slice(head);
    aad
}

/// Decode backup `id`'s metadata. A sealed one is opened under the key it
/// names: without a `keyring` it refuses with
/// [`crate::Error::KeyProviderRequired`], under a key the keyring lacks
/// with [`crate::Error::UnknownKey`], and when its tag fails (a wrong key,
/// or a changed byte) as damaged data.
pub(super) fn decode(
    data: &[u8],
    id: BackupId,
    keyring: Option<&Keyring>,
) -> io::Result<BackupManifest> {
    let (version, body) = checked_body(data)?;
    if !is_sealed(version) {
        return decode_plain(body, version);
    }
    let mut p = HEAD_LEN;
    let listing = decode_sealed_listing(body, &mut p, version)?;
    let key = KeyId(read_u32(body, &mut p)?);
    let keyring = keyring.ok_or_else(|| crate::Error::KeyProviderRequired.into_io_error())?;
    let sealer = keyring.sealer(key)?;
    let mut frame = body[p..].to_vec();
    let Some(plain) = sealer.open_frame(&aad(id, &body[..p]), &mut frame) else {
        return Err(invalid_data(format!(
            "backup {id}: its metadata does not verify under key id {key}; \
             the key is wrong or the file is damaged"
        )));
    };
    let contents = &frame[plain];
    let mut q = 0;
    let next_file_id = read_u64(contents, &mut q)?;
    let last_seq = read_u64(contents, &mut q)?;
    let mut files = Vec::with_capacity(
        listing
            .objects
            .len()
            .min(contents.len() / SEALED_ENTRY_MIN_LEN),
    );
    for &(hash, file_size) in &listing.objects {
        let level = read_u32(contents, &mut q)?;
        let file_id = read_u64(contents, &mut q)?;
        let num_entries = read_u64(contents, &mut q)?;
        let global_seq = Some(read_u64(contents, &mut q)?).filter(|&seq| seq != 0);
        let sealed = read_u8(contents, &mut q)?;
        let table_key = KeyId(read_u32(contents, &mut q)?);
        let seal_key = match sealed {
            0 => None,
            1 => Some(table_key),
            other => {
                return Err(invalid_data(format!(
                    "backup {id}: a table's seal flag is {other}"
                )));
            }
        };
        let smallest_key = read_var_bytes(contents, &mut q)?;
        let largest_key = read_var_bytes(contents, &mut q)?;
        let blob_files = if version > VERSION_LAST_WITHOUT_BLOBS {
            let count = read_u32(contents, &mut q)? as usize;
            let mut blob_files = Vec::with_capacity(count.min(1024));
            for _ in 0..count {
                blob_files.push(read_u64(contents, &mut q)?);
            }
            blob_files
        } else {
            Vec::new()
        };
        files.push(BackupFileEntry {
            level,
            file_id,
            file_size,
            hash,
            smallest_key,
            largest_key,
            num_entries,
            global_seq,
            seal_key,
            blob_files,
        });
    }
    // The blob numbers, one per listed blob, sealed beside the tables they
    // belong to. The listing already gave each its id and its size.
    let sealed_blobs = blob_count(contents, &mut q, version, BLOB_SEALED_ENTRY_LEN)? as usize;
    if sealed_blobs != listing.blob_objects.len() {
        return Err(invalid_data(format!(
            "backup {id}: its listing names {} blob files but its sealed body holds {sealed_blobs}",
            listing.blob_objects.len()
        )));
    }
    let mut blob_files = Vec::with_capacity(sealed_blobs);
    for &(hash, file_size) in &listing.blob_objects {
        blob_files.push(BackupBlobFile {
            file_number: read_u64(contents, &mut q)?,
            file_size,
            hash,
        });
    }
    if q != contents.len() {
        return Err(invalid_data(format!(
            "backup {id}: its metadata holds bytes after its last blob file"
        )));
    }
    Ok(BackupManifest {
        created_at_unix: listing.created_at_unix,
        files,
        blob_files,
        next_file_id,
        last_seq,
        sealed_under: Some(key),
        range_deletes_checked: true,
    })
}

/// The listing of a backup's metadata, which every version holds where no
/// key is needed to read it.
pub(super) fn decode_listing(data: &[u8]) -> io::Result<Listing> {
    let (version, body) = checked_body(data)?;
    if is_sealed(version) {
        let mut p = HEAD_LEN;
        let listing = decode_sealed_listing(body, &mut p, version)?;
        // The seal must be there whole, even though nothing here opens it.
        if body.len().saturating_sub(p) < 4 + OVERHEAD {
            return Err(invalid_data("backup manifest ends before its seal"));
        }
        return Ok(listing);
    }
    let m = decode_plain(body, version)?;
    Ok(Listing {
        created_at_unix: m.created_at_unix,
        objects: m.files.iter().map(|f| (f.hash, f.file_size)).collect(),
        blob_objects: m.blob_files.iter().map(|b| (b.hash, b.file_size)).collect(),
    })
}

/// The version and the bytes before the checksum, once the checksum, the
/// magic and the version check out.
fn checked_body(data: &[u8]) -> io::Result<(u32, &[u8])> {
    let Some((body, stored)) = data.split_last_chunk::<8>() else {
        return Err(invalid_data("short backup"));
    };
    if checksum::backup_manifest(body) != u64::from_le_bytes(*stored) {
        return Err(invalid_data("backup manifest checksum mismatch"));
    }
    if body.len() < MAGIC.len() || body[..MAGIC.len()] != MAGIC {
        return Err(invalid_data("backup manifest bad magic"));
    }
    let mut p = MAGIC.len();
    let version = read_u32(body, &mut p)?;
    if !(VERSION_OLDEST..=VERSION_SEALED).contains(&version) {
        return Err(invalid_data(format!(
            "unsupported backup manifest version {version}"
        )));
    }
    Ok((version, body))
}

fn decode_sealed_listing(body: &[u8], p: &mut usize, version: u32) -> io::Result<Listing> {
    let created_at_unix = read_u64(body, p)?;
    let count = read_u32(body, p)? as usize;
    let mut objects = Vec::with_capacity(count.min(body.len() / LISTING_ENTRY_LEN));
    for _ in 0..count {
        let hash = read_u128(body, p)?;
        let size = read_u64(body, p)?;
        objects.push((hash, size));
    }
    // A sealed backup lists its blob files here too, in head position, so a
    // collection sees them without a key. The listing stops here; the rest
    // of the head is the key id and the seal.
    let mut blob_objects = Vec::new();
    for _ in 0..blob_count(body, p, version, BLOB_LISTING_ENTRY_LEN)? {
        let hash = read_u128(body, p)?;
        let size = read_u64(body, p)?;
        blob_objects.push((hash, size));
    }
    Ok(Listing {
        created_at_unix,
        objects,
        blob_objects,
    })
}

/// The count of a blob list, at most what the bytes left after it can hold:
/// each entry is `entry_len` bytes, so a count past that is damage, and is
/// answered without reserving room for the entries it claims.
fn blob_count(body: &[u8], p: &mut usize, version: u32, entry_len: usize) -> io::Result<u32> {
    if version <= VERSION_LAST_WITHOUT_BLOBS {
        return Ok(0);
    }
    let count = read_u32(body, p)?;
    let room = body.len().saturating_sub(*p) / entry_len;
    if count as usize > room {
        return Err(invalid_data(format!(
            "backup manifest counts {count} blob files where {room} fit"
        )));
    }
    Ok(count)
}

fn decode_plain(body: &[u8], version: u32) -> io::Result<BackupManifest> {
    let mut p = HEAD_LEN;
    let created_at_unix = read_u64(body, &mut p)?;
    let next_file_id = read_u64(body, &mut p)?;
    let last_seq = read_u64(body, &mut p)?;
    let count = read_u32(body, &mut p)? as usize;
    let mut files = Vec::with_capacity(count.min(body.len() / PLAIN_ENTRY_MIN_LEN));
    for _ in 0..count {
        let level = read_u32(body, &mut p)?;
        let file_id = read_u64(body, &mut p)?;
        let file_size = read_u64(body, &mut p)?;
        let num_entries = read_u64(body, &mut p)?;
        let hash = read_u128(body, &mut p)?;
        let smallest_key = read_var_bytes(body, &mut p)?;
        let largest_key = read_var_bytes(body, &mut p)?;
        // Sequences start at 1, so 0 is the encoding of "none".
        let global_seq = match version {
            VERSION_OLDEST => None,
            _ => Some(read_u64(body, &mut p)?).filter(|&seq| seq != 0),
        };
        let blob_files = if version > VERSION_LAST_WITHOUT_BLOBS {
            let blob_count = read_u32(body, &mut p)? as usize;
            let mut blob_files = Vec::with_capacity(blob_count.min(1024));
            for _ in 0..blob_count {
                blob_files.push(read_u64(body, &mut p)?);
            }
            blob_files
        } else {
            Vec::new()
        };
        files.push(BackupFileEntry {
            level,
            file_id,
            file_size,
            hash,
            smallest_key,
            largest_key,
            num_entries,
            global_seq,
            seal_key: None,
            blob_files,
        });
    }
    let blobs = blob_count(body, &mut p, version, BLOB_PLAIN_ENTRY_LEN)? as usize;
    let mut blob_files = Vec::with_capacity(blobs);
    for _ in 0..blobs {
        blob_files.push(BackupBlobFile {
            file_number: read_u64(body, &mut p)?,
            file_size: read_u64(body, &mut p)?,
            hash: read_u128(body, &mut p)?,
        });
    }
    Ok(BackupManifest {
        created_at_unix,
        files,
        blob_files,
        next_file_id,
        last_seq,
        sealed_under: None,
        range_deletes_checked: version >= VERSION_FIRST_CHECKED,
    })
}

fn count_field(n: usize) -> io::Result<u32> {
    u32::try_from(n).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "a backup holds more than 4294967295 tables",
        )
    })
}

fn put_var_bytes(out: &mut Vec<u8>, bytes: &[u8]) -> io::Result<()> {
    let len = u32::try_from(bytes.len()).map_err(|_| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "a table's key range is longer than 4 GiB",
        )
    })?;
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(bytes);
    Ok(())
}

fn invalid_data(message: impl Into<String>) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, message.into())
}

fn short() -> io::Error {
    io::Error::new(io::ErrorKind::UnexpectedEof, "short")
}

fn read_array<const N: usize>(data: &[u8], p: &mut usize) -> io::Result<[u8; N]> {
    let bytes = data
        .get(*p..)
        .and_then(|rest| rest.first_chunk::<N>())
        .ok_or_else(short)?;
    *p += N;
    Ok(*bytes)
}

fn read_u8(data: &[u8], p: &mut usize) -> io::Result<u8> {
    Ok(read_array::<1>(data, p)?[0])
}

fn read_u32(data: &[u8], p: &mut usize) -> io::Result<u32> {
    read_array(data, p).map(u32::from_le_bytes)
}

fn read_u64(data: &[u8], p: &mut usize) -> io::Result<u64> {
    read_array(data, p).map(u64::from_le_bytes)
}

fn read_u128(data: &[u8], p: &mut usize) -> io::Result<u128> {
    read_array(data, p).map(u128::from_le_bytes)
}

fn read_var_bytes(data: &[u8], p: &mut usize) -> io::Result<Vec<u8>> {
    let len = read_u32(data, p)? as usize;
    let bytes = data
        .get(*p..)
        .and_then(|rest| rest.get(..len))
        .ok_or_else(short)?;
    *p += len;
    Ok(bytes.to_vec())
}

#[cfg(test)]
#[path = "format_tests.rs"]
mod tests;
