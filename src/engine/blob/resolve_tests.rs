//! Reads a separated value back the way a caller does, and pins the two things
//! resolution must never get wrong: an inline 29-byte value stays itself, and
//! damaged bytes are corruption rather than data.

use std::io;
use std::path::Path;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use super::{Body, Want};
use crate::column_family::{DEFAULT_CF_ID, prefix_key};
use crate::engine::blob::file::BlobReader;
use crate::engine::blob::file::encode_record;
use crate::engine::blob::pointer::BlobPointer;
use crate::engine::blob::record::RECORD_HEADER_LEN;
use crate::engine::blob::{self, BLOB_POINTER_LEN, blob_filename};
use crate::engine::internal_key::{VALUE_TYPE_BLOB_INDEX, VALUE_TYPE_MERGE, VALUE_TYPE_VALUE};
use crate::engine::manifest::Version;
use crate::env::{
    Capabilities, DiskSpace, Env, FileLock, FileMeta, JoinHandle, LogFile, MemEnv, ReadDir,
    ReadFile, WriteFile, WriteMode,
};
use crate::{Db, Error, MergeOperator, Options};

/// Joins an operand onto the base, so every operand shows in the result.
struct Append;

impl MergeOperator for Append {
    fn full_merge(&self, _key: &[u8], base: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
        let mut out = base.map(<[u8]>::to_vec).unwrap_or_default();
        for operand in operands {
            out.extend_from_slice(operand);
        }
        Some(out)
    }

    fn name(&self) -> &'static str {
        "append"
    }
}

/// Separated above this width, so every value these tests call large is separated.
const THRESHOLD: usize = 64;

fn separating() -> Options {
    Options::default()
        .max_background_compactions(0)
        .value_separation(true)
        .value_separation_threshold(THRESHOLD)
}

fn not_separating() -> Options {
    Options::default().max_background_compactions(0)
}

/// The body each table of the current version holds for `user_key`.
fn body_of(db: &Db, user_key: &[u8]) -> Vec<u8> {
    let version = db.engine().versions.current();
    let cache = crate::engine::block_cache::BlockCache::new(0);
    let prefixed = prefix_key(DEFAULT_CF_ID, user_key);
    for table in version.levels.iter().flatten() {
        for (key, value) in table.reader.iter_internal(&cache).unwrap() {
            if crate::engine::internal_key::user_key_of(&key) == prefixed {
                return value;
            }
        }
    }
    panic!("no table of the current version holds {user_key:?}");
}

/// The value type the current version's tables tag `user_key`'s entry with.
fn type_of(db: &Db, user_key: &[u8]) -> u8 {
    let version = db.engine().versions.current();
    let cache = crate::engine::block_cache::BlockCache::new(0);
    let prefixed = prefix_key(DEFAULT_CF_ID, user_key);
    for table in version.levels.iter().flatten() {
        for (key, _) in table.reader.iter_internal(&cache).unwrap() {
            if crate::engine::internal_key::user_key_of(&key) == prefixed {
                return crate::engine::internal_key::decode_internal_key(&key).2;
            }
        }
    }
    panic!("no table of the current version holds {user_key:?}");
}

/// Every body the tables of the current version hold for `user_key`, with the
/// type each entry carries, in table order.
fn typed_bodies_of(db: &Db, user_key: &[u8]) -> Vec<(u8, Vec<u8>)> {
    let version = db.engine().versions.current();
    let cache = crate::engine::block_cache::BlockCache::new(0);
    let prefixed = prefix_key(DEFAULT_CF_ID, user_key);
    let mut out = Vec::new();
    for table in version.levels.iter().flatten() {
        for (key, value) in table.reader.iter_internal(&cache).unwrap() {
            if crate::engine::internal_key::user_key_of(&key) == prefixed {
                out.push((
                    crate::engine::internal_key::decode_internal_key(&key).2,
                    value,
                ));
            }
        }
    }
    out
}

/// The pointer the flush left in the table for `user_key`.
fn pointer_of(db: &Db, user_key: &[u8]) -> BlobPointer {
    let body = body_of(db, user_key);
    assert_eq!(
        body.len(),
        BLOB_POINTER_LEN,
        "{user_key:?} was stored inline at {} bytes",
        body.len()
    );
    BlobPointer::decode(&body)
        .unwrap_or_else(|e| panic!("{user_key:?}'s body is not a pointer: {e}"))
}

#[test]
fn a_separated_value_reads_back_through_every_read() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), separating()).unwrap();
    let large = vec![b'L'; 4096];
    let small = b"inline".to_vec();
    db.put(b"a-large", &large).unwrap();
    db.put(b"b-small", &small).unwrap();
    db.flush().unwrap();

    // The premise: the value is a pointer in a table, not in the memtable.
    assert_eq!(pointer_of(&db, b"a-large").len, large.len() as u64);
    assert_eq!(
        db.engine().versions.current().blob_files.len(),
        1,
        "the version names no blob file"
    );

    assert_eq!(
        db.get(b"a-large").unwrap().as_deref(),
        Some(large.as_slice())
    );
    assert_eq!(
        db.get_slice(b"a-large").unwrap().unwrap().as_slice(),
        large.as_slice()
    );
    assert_eq!(db.get_size(b"a-large").unwrap(), Some(large.len()));
    assert!(db.has(b"a-large").unwrap());
    assert_eq!(
        db.multi_get(&[b"a-large", b"b-small", b"missing"]).unwrap(),
        vec![Some(large.clone()), Some(small.clone()), None]
    );

    let scanned = db.scan(None, None).unwrap();
    assert_eq!(
        scanned,
        vec![
            (b"a-large".to_vec(), large.clone()),
            (b"b-small".to_vec(), small.clone()),
        ]
    );

    let mut iter = db.iter();
    iter.seek_to_first();
    assert!(iter.valid(), "the iterator found nothing");
    assert_eq!(iter.key(), Some(b"a-large".as_slice()));
    assert_eq!(iter.value(), Some(large.as_slice()));
    assert_eq!(
        iter.value_slice().unwrap().as_slice(),
        large.as_slice(),
        "a value slice outlives the cursor moving on"
    );
    iter.next();
    assert_eq!(iter.value(), Some(small.as_slice()));

    let snapshot = db.snapshot();
    assert_eq!(
        snapshot.get(b"a-large").unwrap().as_deref(),
        Some(large.as_slice())
    );
}

#[test]
fn a_twenty_nine_byte_value_in_a_table_without_pointers_reads_back_as_itself() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), not_separating()).unwrap();
    // A pointer's exact width, so length alone would resolve it as one.
    let value = vec![b'X'; BLOB_POINTER_LEN];
    db.put(b"k", &value).unwrap();
    db.flush().unwrap();

    assert_eq!(body_of(&db, b"k"), value, "the body is not the value");
    assert_eq!(db.get(b"k").unwrap(), Some(value.clone()));
    assert_eq!(db.get_size(b"k").unwrap(), Some(BLOB_POINTER_LEN));
}

#[test]
fn separation_turned_off_after_the_write_still_reads_the_pointers_written() {
    let dir = tempfile::tempdir().unwrap();
    let large = vec![b'L'; 4096];
    {
        let db = Db::open(dir.path(), separating()).unwrap();
        db.put(b"k", &large).unwrap();
        db.flush().unwrap();
        assert_eq!(pointer_of(&db, b"k").len, large.len() as u64);
    }

    // The table's own flag decides, not this open's option.
    let db = Db::open(dir.path(), not_separating()).unwrap();
    assert_eq!(db.get(b"k").unwrap().as_deref(), Some(large.as_slice()));
    assert_eq!(db.get_size(b"k").unwrap(), Some(large.len()));
}

#[test]
fn a_merge_over_a_separated_base_and_a_pointer_width_operand_sees_the_values() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(
        dir.path(),
        separating().merge_operator(Some(Arc::new(Append))),
    )
    .unwrap();
    // The operand is a pointer's exact width: only the type may decide, and a
    // merge entry is never separated.
    let base = vec![b'B'; 4096];
    let operand = vec![b'O'; BLOB_POINTER_LEN];
    db.put(b"k", &base).unwrap();
    db.merge(b"k", &operand).unwrap();
    db.flush().unwrap();

    let bodies = typed_bodies_of(&db, b"k");
    assert_eq!(bodies.len(), 2, "the flush wrote {} entries", bodies.len());
    let mut seen = Vec::new();
    for (value_type, body) in &bodies {
        seen.push(*value_type);
        if *value_type == VALUE_TYPE_BLOB_INDEX {
            assert_eq!(
                body.len(),
                BLOB_POINTER_LEN,
                "a pointer of {} bytes",
                body.len()
            );
            BlobPointer::decode(body).unwrap();
        } else {
            assert_eq!(*value_type, VALUE_TYPE_MERGE, "the operand lost its type");
            assert_eq!(
                body.as_slice(),
                operand.as_slice(),
                "the operand was rewritten"
            );
        }
    }
    seen.sort_unstable();
    assert_eq!(
        seen,
        vec![VALUE_TYPE_MERGE, VALUE_TYPE_BLOB_INDEX],
        "the flush wrote types {seen:?}"
    );

    // A fold that read the base as its 29-byte pointer would splice an offset in.
    let mut expected = base.clone();
    expected.extend_from_slice(&operand);
    assert_eq!(db.get(b"k").unwrap().as_deref(), Some(expected.as_slice()));
    assert_eq!(db.get_size(b"k").unwrap(), Some(expected.len()));
    let scanned = db.scan(None, None).unwrap();
    assert_eq!(
        scanned,
        vec![(b"k".to_vec(), expected)],
        "the scan folded the pointers in place of the values"
    );
}

#[test]
fn a_covering_range_tombstone_over_a_separated_chain_hands_the_fold_bytes() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(
        dir.path(),
        separating().merge_operator(Some(Arc::new(Append))),
    )
    .unwrap();
    // A separated base in one table, a range delete over it, and an operand
    // above the delete in the next: the tombstone hides the base, so the fold
    // starts from nothing and is handed the operand's own bytes.
    db.put(b"k", &vec![b'B'; 4096]).unwrap();
    db.flush().unwrap();
    db.delete_range(b"k", b"l").unwrap();
    db.merge(b"k", b"operand").unwrap();
    db.flush().unwrap();

    assert_eq!(
        db.get(b"k").unwrap(),
        Some(b"operand".to_vec()),
        "the fold was not handed the operand's bytes"
    );
    assert_eq!(
        db.scan(None, None).unwrap(),
        vec![(b"k".to_vec(), b"operand".to_vec())]
    );
}

#[test]
fn a_pointer_newer_than_a_covering_range_tombstone_is_folded_as_its_bytes() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(
        dir.path(),
        separating().merge_operator(Some(Arc::new(Append))),
    )
    .unwrap();
    // The pointer stands above the tombstone, which therefore cannot hide it:
    // it is the chain's base, and what the fold is handed has to be the value
    // in the blob file rather than the 29 bytes that name it.
    db.put(b"k", &vec![b'B'; 4096]).unwrap();
    db.flush().unwrap();
    db.delete_range(b"k", b"l").unwrap();
    let newer = vec![b'N'; 4096];
    db.put(b"k", &newer).unwrap();
    db.merge(b"k", b"x").unwrap();
    db.flush().unwrap();

    let mut expected = newer.clone();
    expected.push(b'x');
    assert_eq!(
        db.get(b"k").unwrap().as_deref(),
        Some(expected.as_slice()),
        "the fold was handed the tombstone's base, or a pointer's bytes"
    );
}

#[test]
fn a_compaction_copies_the_pointer_with_its_type() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), separating()).unwrap();
    let large = vec![b'L'; 4096];
    let small = b"inline".to_vec();
    db.put(b"a-large", &large).unwrap();
    db.put(b"b-small", &small).unwrap();
    db.flush().unwrap();
    db.compact_range(None, None).wait().unwrap();

    // A rewritten entry that lost its type would hand its pointer back as the
    // value, so the output has to carry both.
    let version = db.engine().versions.current();
    let tables: Vec<_> = version.levels.iter().flatten().collect();
    assert_eq!(
        tables.len(),
        1,
        "the compaction left {} tables",
        tables.len()
    );
    assert_eq!(
        type_of(&db, b"a-large"),
        VALUE_TYPE_BLOB_INDEX,
        "the compacted entry is not a blob index\n"
    );
    assert_eq!(type_of(&db, b"b-small"), VALUE_TYPE_VALUE);
    assert_eq!(pointer_of(&db, b"a-large").len, large.len() as u64);
    assert_eq!(
        db.get(b"a-large").unwrap().as_deref(),
        Some(large.as_slice())
    );
    assert_eq!(
        db.get(b"b-small").unwrap().as_deref(),
        Some(small.as_slice())
    );
    assert_eq!(
        db.scan(None, None).unwrap(),
        vec![(b"a-large".to_vec(), large), (b"b-small".to_vec(), small),]
    );
}

#[test]
fn a_damaged_blob_record_is_corruption_and_never_the_pointer_bytes() {
    let dir = tempfile::tempdir().unwrap();
    let large = vec![b'L'; 4096];
    let pointer = {
        let db = Db::open(dir.path(), separating()).unwrap();
        db.put(b"k", &large).unwrap();
        db.flush().unwrap();
        pointer_of(&db, b"k")
    };

    // One value byte flipped: only the record's checksum can catch it.
    let path = dir
        .path()
        .join("blobs")
        .join(blob_filename(pointer.file_number));
    let mut on_disk = std::fs::read(&path).unwrap();
    let at = pointer.offset as usize + RECORD_HEADER_LEN + prefix_key(DEFAULT_CF_ID, b"k").len();
    on_disk[at] ^= 0xff;
    std::fs::write(&path, &on_disk).unwrap();

    let db = Db::open(dir.path(), not_separating()).unwrap();
    match db.get(b"k").unwrap_err() {
        Error::Corruption(source) => {
            assert_eq!(source.kind(), std::io::ErrorKind::InvalidData);
            assert!(source.to_string().contains("checksum"), "{source}");
        }
        other => panic!("a damaged record read as {other:?}"),
    }
    // A length-only read never touches the value, so it cannot see this.
    assert_eq!(db.get_size(b"k").unwrap(), Some(large.len()));
}

/// A version naming one blob file with one record, framed by the writer.
fn one_record_version(env: &MemEnv, key: &[u8], value: &[u8]) -> (Version, BlobPointer) {
    let dir = Path::new("/blob");
    env.create_dir_all(dir).unwrap();
    let path = dir.join(blob_filename(9));
    let mut file = env.open_write(&path, WriteMode::Truncate).unwrap();
    let mut buf = Vec::new();
    encode_record(key, value).encode(&mut buf).unwrap();
    file.write_all(&buf).unwrap();
    file.sync_all().unwrap();

    let mut version = Version::new();
    version.add_blob_file(BlobReader::open_in(env, dir, 9, None).unwrap());
    let pointer = BlobPointer {
        file_number: 9,
        offset: 0,
        len: value.len() as u64,
    };
    (version, pointer)
}

#[test]
fn a_pointer_resolves_to_the_bytes_it_names() {
    let env = MemEnv::new();
    let (version, pointer) = one_record_version(&env, b"the-key", b"the-value");
    let body = pointer.encode();

    assert_eq!(
        blob::resolve::body(
            &version,
            b"the-key",
            VALUE_TYPE_BLOB_INDEX,
            &body,
            Want::Bytes
        )
        .unwrap(),
        Body::Bytes(crate::slice::DbSlice::from_vec(b"the-value".to_vec()))
    );
    assert_eq!(
        blob::resolve::body(
            &version,
            b"the-key",
            VALUE_TYPE_BLOB_INDEX,
            &body,
            Want::Length
        )
        .unwrap(),
        Body::Length(b"the-value".len())
    );
}

#[test]
fn a_value_entry_is_the_value_whatever_its_length_and_costs_no_copy() {
    let env = MemEnv::new();
    let (version, _) = one_record_version(&env, b"the-key", b"the-value");
    // Every length, the pointer's included: a value entry is never resolved.
    for body in [&b"short"[..], &[b'X'; BLOB_POINTER_LEN][..]] {
        assert_eq!(
            blob::resolve::body(&version, b"the-key", VALUE_TYPE_VALUE, body, Want::Bytes).unwrap(),
            Body::Inline
        );
        assert_eq!(
            blob::resolve::body(&version, b"the-key", VALUE_TYPE_VALUE, body, Want::Length)
                .unwrap()
                .len(body.len()),
            body.len()
        );
    }
}

#[test]
fn a_blob_index_entry_that_does_not_decode_is_corruption_not_a_value() {
    let env = MemEnv::new();
    let (version, _) = one_record_version(&env, b"the-key", b"the-value");
    // Being tagged a pointer is the test: bytes that do not decode are damage
    // of some kind, and which one is the decoder's to name.
    let inline = [b'X'; BLOB_POINTER_LEN];
    let err = blob::resolve::body(
        &version,
        b"the-key",
        VALUE_TYPE_BLOB_INDEX,
        &inline,
        Want::Bytes,
    )
    .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("format version"), "{err}");
}

#[test]
fn a_pointer_whose_checksum_does_not_cover_it_is_corruption() {
    let env = MemEnv::new();
    let (version, pointer) = one_record_version(&env, b"the-key", b"the-value");

    // A damaged checksum is a pointer naming the wrong file, offset or length.
    let mut body = pointer.encode();
    let last = body.len() - 1;
    body[last] ^= 0xff;
    for want in [Want::Bytes, Want::Length] {
        let err = blob::resolve::body(&version, b"the-key", VALUE_TYPE_BLOB_INDEX, &body, want)
            .unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("checksum"), "{err}");
    }

    // As is a format version this build does not read.
    let mut body = pointer.encode();
    body[0] = 0xff;
    let err = blob::resolve::body(
        &version,
        b"the-key",
        VALUE_TYPE_BLOB_INDEX,
        &body,
        Want::Bytes,
    )
    .unwrap_err();
    assert!(err.to_string().contains("format version"), "{err}");
}

#[test]
fn a_pointer_into_a_file_the_version_does_not_name_is_corruption() {
    let env = MemEnv::new();
    let (version, pointer) = one_record_version(&env, b"the-key", b"the-value");
    let missing = BlobPointer {
        file_number: pointer.file_number + 1,
        ..pointer
    };
    let err = blob::resolve::body(
        &version,
        b"the-key",
        VALUE_TYPE_BLOB_INDEX,
        &missing.encode(),
        Want::Bytes,
    )
    .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(
        err.to_string().contains("does not name"),
        "a pointer to an unnamed file read as {err}"
    );
}

#[test]
fn a_record_that_is_not_the_one_the_pointer_names_is_corruption() {
    let env = MemEnv::new();
    let (version, pointer) = one_record_version(&env, b"the-key", b"the-value");

    // The record holds another key's bytes, at a key of the same length.
    let err = blob::resolve::body(
        &version,
        b"the-kez",
        VALUE_TYPE_BLOB_INDEX,
        &pointer.encode(),
        Want::Bytes,
    )
    .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("not the"), "{err}");
    // The message names lengths only: a key's bytes must not be printed.
    assert!(!err.to_string().contains("the-kez"), "{err}");
    assert!(!err.to_string().contains("the-key"), "{err}");

    // A key of another length is caught before the bytes are compared.
    let err = blob::resolve::body(
        &version,
        b"other-key",
        VALUE_TYPE_BLOB_INDEX,
        &pointer.encode(),
        Want::Bytes,
    )
    .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(
        err.to_string().contains("byte key"),
        "a wrong-length key read as {err}"
    );

    // A length the record disagrees with, caught without reading the value.
    let wrong = BlobPointer {
        len: pointer.len + 1,
        ..pointer
    };
    let err = blob::resolve::body(
        &version,
        b"the-key",
        VALUE_TYPE_BLOB_INDEX,
        &wrong.encode(),
        Want::Length,
    )
    .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("holds"), "{err}");
}

#[test]
fn a_record_whose_bytes_were_damaged_fails_its_checksum() {
    let env = MemEnv::new();
    let dir = Path::new("/blob");
    env.create_dir_all(dir).unwrap();
    let path = dir.join(blob_filename(11));

    // A genuine record's header and checksum, one value byte changed.
    let mut buf = Vec::new();
    encode_record(b"the-key", b"the-value")
        .encode(&mut buf)
        .unwrap();
    let last = buf.len() - 1;
    buf[last] ^= 0xff;
    let mut file = env.open_write(&path, WriteMode::Truncate).unwrap();
    file.write_all(&buf).unwrap();
    file.sync_all().unwrap();

    let mut version = Version::new();
    version.add_blob_file(BlobReader::open_in(&env, dir, 11, None).unwrap());
    let pointer = BlobPointer {
        file_number: 11,
        offset: 0,
        len: b"the-value".len() as u64,
    };
    let err = blob::resolve::body(
        &version,
        b"the-key",
        VALUE_TYPE_BLOB_INDEX,
        &pointer.encode(),
        Want::Bytes,
    )
    .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("checksum"), "{err}");
}

#[test]
fn a_length_read_refuses_a_pointer_whose_record_is_not_there() {
    let env = MemEnv::new();
    let (version, pointer) = one_record_version(&env, b"the-key", b"the-value");
    let past_the_end = BlobPointer {
        offset: 8192,
        ..pointer
    };
    let err = blob::resolve::body(
        &version,
        b"the-key",
        VALUE_TYPE_BLOB_INDEX,
        &past_the_end.encode(),
        Want::Length,
    )
    .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("bytes left"), "{err}");
}

/// The value shapes a history mixes: one class is a pointer's exact width.
fn mixed_value(i: usize) -> Vec<u8> {
    let len = match i % 4 {
        0 => 300,
        1 => 20,
        2 => BLOB_POINTER_LEN,
        _ => 1500,
    };
    let mut v = vec![0u8; len];
    for (at, b) in v.iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(31).wrapping_add(at as u8);
    }
    // Never the pointer format byte, so no value can pass for a pointer.
    v[0] = 0xFF;
    v
}

fn mixed_key(i: usize) -> Vec<u8> {
    format!("key_{i:06}").into_bytes()
}

/// Write ops `from..to` of the mixed history.
fn apply_mixed(db: &Db, from: usize, to: usize) {
    for i in from..to {
        if i % 9 == 8 {
            db.delete(&mixed_key(i - 3)).unwrap();
        } else {
            db.put(&mixed_key(i), &mixed_value(i)).unwrap();
        }
    }
}

fn tight() -> Options {
    Options::default().write_buffer_size(8 * 1024)
}

fn tight_separating() -> Options {
    separating().write_buffer_size(8 * 1024)
}

#[test]
fn a_29_byte_inline_value_still_reads_as_itself_after_a_reopen_with_separation_on() {
    let dir = tempfile::tempdir().unwrap();
    // Values written with separation off, in many small flushes: some are
    // exactly 29 bytes, so the tables say they hold no pointers.
    {
        let db = Db::open(dir.path(), tight()).unwrap();
        apply_mixed(&db, 0, 120);
        db.flush().unwrap();
        db.close().unwrap();
    }
    // Reopened with separation on: more writes, many flushes, so the level is
    // compacted with the tables the first run left.
    {
        let db = Db::open(dir.path(), tight_separating()).unwrap();
        apply_mixed(&db, 120, 240);
        db.flush().unwrap();
        db.close().unwrap();
    }

    let db = Db::open(dir.path(), tight_separating()).unwrap();
    let mut forward = Vec::new();
    let mut it = db.iter();
    it.seek_to_first();
    while it.valid() {
        forward.push((it.key().unwrap().to_vec(), it.value().unwrap().to_vec()));
        it.next();
    }
    let status = it.status();
    let mut backward = Vec::new();
    let mut rit = db.iter();
    rit.seek_to_last();
    while rit.valid() {
        backward.push((rit.key().unwrap().to_vec(), rit.value().unwrap().to_vec()));
        rit.prev();
    }
    let rstatus = rit.status();
    backward.reverse();
    assert_eq!(
        backward.len(),
        forward.len(),
        "reverse scan yielded {} entries, forward yielded {} (statuses: {:?} / {:?})",
        backward.len(),
        forward.len(),
        status.as_ref().err().map(ToString::to_string),
        rstatus.as_ref().err().map(ToString::to_string),
    );
    assert_eq!(backward, forward, "the two directions disagree");
    status.unwrap();
    rstatus.unwrap();
    // Mirror apply_mixed: 239 is written but its delete (i = 242) is past the range.
    let mut expected: Vec<_> = (0..240)
        .filter(|i| i % 9 != 8)
        .map(|i| (mixed_key(i), mixed_value(i)))
        .collect();
    for i in (0..240).filter(|i| i % 9 == 8) {
        expected.retain(|(k, _)| k != &mixed_key(i - 3));
    }
    assert_eq!(forward, expected);
    for (k, v) in &forward {
        assert_eq!(db.get(k).unwrap().as_deref(), Some(v.as_slice()));
        assert_eq!(db.get_size(k).unwrap(), Some(v.len()));
    }
}

#[test]
fn a_compaction_of_a_pointer_table_and_an_inline_one_keeps_the_29_byte_value() {
    let dir = tempfile::tempdir().unwrap();
    // Separation off: a 29-byte value lives inline in a table that says it
    // holds no pointers.
    {
        let db = Db::open(dir.path(), not_separating()).unwrap();
        db.put(b"a-inline", &[b'X'; BLOB_POINTER_LEN]).unwrap();
        db.flush().unwrap();
        db.close().unwrap();
    }
    // Reopened with separation on: the flush's table says it may hold pointers.
    let db = Db::open(dir.path(), separating()).unwrap();
    db.put(b"b-large", &vec![b'L'; 4096]).unwrap();
    db.flush().unwrap();
    db.compact_range(None, None).wait().unwrap();

    // A merged output holds the pointer next to the inline 29-byte value, so
    // the inline one must stay readable.
    for (k, want) in [
        (b"a-inline".as_slice(), vec![b'X'; BLOB_POINTER_LEN]),
        (b"b-large".as_slice(), vec![b'L'; 4096]),
    ] {
        assert_eq!(
            db.get(k).unwrap().as_deref(),
            Some(want.as_slice()),
            "get {:?}",
            String::from_utf8_lossy(k)
        );
    }
    let scanned = db.scan(None, None).unwrap();
    assert_eq!(scanned.len(), 2, "the scan lost an entry: {scanned:?}");
    assert_eq!(scanned[0].0, b"a-inline".to_vec());
    assert_eq!(scanned[1].1, vec![b'L'; 4096]);
}

// Each of these four checks one way a pointer could be read as a value or
// the other way round.

#[test]
fn a_keys_only_scan_resolves_no_blob_value() {
    let dir = tempfile::tempdir().unwrap();
    {
        let db = Db::open(dir.path(), separating()).unwrap();
        for key in [b"a".as_slice(), b"b", b"c"] {
            db.put(key, &vec![b'V'; 4096]).unwrap();
        }
        db.flush().unwrap();
    }
    // Damage every blob file's record bytes: a keys-only scan that resolves
    // as it lands would fail, and one that defers cannot notice.
    let blobs = dir.path().join("blobs");
    let mut damaged = 0;
    for entry in std::fs::read_dir(&blobs).unwrap() {
        let path = entry.unwrap().path();
        let mut on_disk = std::fs::read(&path).unwrap();
        for byte in on_disk.iter_mut().skip(RECORD_HEADER_LEN) {
            *byte ^= 0xff;
        }
        std::fs::write(&path, &on_disk).unwrap();
        damaged += 1;
    }
    assert!(damaged > 0, "no blob file was written");

    let db = Db::open(dir.path(), separating()).unwrap();
    let mut it = db.iter();
    it.seek_to_first();
    let mut keys = Vec::new();
    while it.valid() {
        keys.push(it.key().unwrap().to_vec());
        it.status().unwrap();
        it.next();
    }
    assert_eq!(keys.len(), 3, "keys {keys:?}");
    it.status().unwrap();

    // Reading the value now is what reaches the damaged record.
    let mut it = db.iter();
    it.seek_to_first();
    assert!(it.key().is_some());
    assert_eq!(it.value(), None);
    assert!(it.status().is_err(), "a damaged record has no status");
}

#[test]
fn a_scan_reads_separated_values_forward_and_in_reverse() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), separating()).unwrap();
    let keys: [&[u8]; 3] = [b"a", b"b", b"c"];
    for (i, key) in keys.iter().enumerate() {
        db.put(key, &vec![b'F' + i as u8; 4096]).unwrap();
    }
    db.flush().unwrap();

    let mut forward = db.iter();
    forward.seek_to_first();
    for (i, key) in keys.iter().enumerate() {
        assert!(forward.valid());
        assert_eq!(forward.key(), Some(*key));
        assert_eq!(forward.value(), Some(&vec![b'F' + i as u8; 4096][..]));
        assert_eq!(
            forward.value_slice().unwrap().as_slice(),
            &vec![b'F' + i as u8; 4096][..]
        );
        forward.status().unwrap();
        forward.next();
    }
    assert!(!forward.valid());
    assert!(forward.status().is_ok());

    let mut reverse = db.iter();
    reverse.seek_to_last();
    for (i, key) in keys.iter().enumerate().rev() {
        assert!(reverse.valid());
        assert_eq!(reverse.key(), Some(*key));
        assert_eq!(reverse.value(), Some(&vec![b'F' + i as u8; 4096][..]));
        assert_eq!(
            reverse.value_slice().unwrap().as_slice(),
            &vec![b'F' + i as u8; 4096][..]
        );
        reverse.status().unwrap();
        reverse.prev();
    }
    assert!(!reverse.valid());
    assert!(reverse.status().is_ok());
}

#[test]
fn reverse_scan_does_not_read_a_shadowed_version() {
    let dir = tempfile::tempdir().unwrap();
    let old = {
        let db = Db::open(dir.path(), separating()).unwrap();
        db.put(b"k", &vec![b'O'; 4096]).unwrap();
        db.flush().unwrap();
        let old = pointer_of(&db, b"k");
        db.put(b"k", &vec![b'N'; 4096]).unwrap();
        db.flush().unwrap();
        old
    };
    // Damage only the overwritten version's record.
    let path = dir
        .path()
        .join("blobs")
        .join(blob_filename(old.file_number));
    let mut on_disk = std::fs::read(&path).unwrap();
    let at = old.offset as usize + RECORD_HEADER_LEN + prefix_key(DEFAULT_CF_ID, b"k").len();
    on_disk[at] ^= 0xff;
    std::fs::write(&path, &on_disk).unwrap();

    let db = Db::open(dir.path(), separating()).unwrap();
    assert_eq!(db.get(b"k").unwrap(), Some(vec![b'N'; 4096]), "forward get");
    let mut it = db.iter();
    it.seek_to_last();
    it.status().unwrap();
    assert_eq!(it.value(), Some(&vec![b'N'; 4096][..]), "reverse scan");
}

#[test]
fn mixed_compaction_keeps_an_inline_29_byte_value() {
    let dir = tempfile::tempdir().unwrap();
    let value = vec![b'X'; BLOB_POINTER_LEN];
    {
        let db = Db::open(dir.path(), not_separating()).unwrap();
        db.put(b"a", &value).unwrap();
        db.flush().unwrap();
    }
    let db = Db::open(dir.path(), separating()).unwrap();
    db.put(b"b", &vec![b'L'; 4096]).unwrap();
    db.flush().unwrap();
    db.compact_range(None, None).wait().unwrap();
    assert_eq!(db.get(b"a").unwrap(), Some(value));
}

#[test]
fn compaction_fold_folds_operands_onto_a_separated_base() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(
        dir.path(),
        separating().merge_operator(Some(Arc::new(Append))),
    )
    .unwrap();
    let base = vec![b'B'; 4096];
    db.put(b"k", &base).unwrap();
    db.flush().unwrap();
    db.merge(b"k", b"x").unwrap();
    db.flush().unwrap();
    db.compact_range(None, None).wait().unwrap();
    let mut expected = base.clone();
    expected.push(b'x');
    assert_eq!(db.get(b"k").unwrap(), Some(expected));
}

#[test]
fn manifest_rewrite_keeps_blob_files() {
    let dir = tempfile::tempdir().unwrap();
    let large = vec![b'L'; 4096];
    {
        let db = Db::open(dir.path(), separating()).unwrap();
        db.put(b"k", &large).unwrap();
        db.flush().unwrap();
        db.engine().force_manifest_rewrite().unwrap();
    }
    let db = Db::open(dir.path(), separating()).unwrap();
    assert_eq!(db.get(b"k").unwrap(), Some(large));
}

/// Rewrites the one key it is told to to exactly a pointer's width, so a
/// compaction writes back 29 bytes that are a caller's value and not an
/// address.
struct ShrinkToPointerWidth(&'static [u8]);

impl crate::CompactionFilter for ShrinkToPointerWidth {
    fn filter(&self, _level: usize, key: &[u8], _value: &[u8]) -> crate::CompactionDecision {
        if key == self.0 {
            crate::CompactionDecision::Change(vec![b'C'; BLOB_POINTER_LEN])
        } else {
            crate::CompactionDecision::Keep
        }
    }

    fn name(&self) -> &'static str {
        "shrink_to_pointer_width"
    }
}

#[test]
fn a_filter_change_and_a_merge_fold_that_yield_29_bytes_read_back_after_compaction_and_reopen() {
    let dir = tempfile::tempdir().unwrap();
    let large = vec![b'L'; 4096];
    let operand = b"operand".to_vec();
    let short = vec![b'S'; BLOB_POINTER_LEN - operand.len()];
    // The fold's own output is exactly a pointer's width, in a table a filter
    // then rewrites to the same width: neither may be read as an address.
    let mut folded = short.clone();
    folded.extend_from_slice(&operand);
    assert_eq!(
        folded.len(),
        BLOB_POINTER_LEN,
        "the operand was meant to land the fold on a pointer's width"
    );

    {
        let db = Db::open(
            dir.path(),
            separating()
                .merge_operator(Some(Arc::new(Append)))
                .compaction_filter(Some(Arc::new(ShrinkToPointerWidth(b"a-filtered")))),
        )
        .unwrap();
        db.put(b"a-filtered", &large).unwrap();
        db.put(b"b-folded", &short).unwrap();
        db.merge(b"b-folded", &operand).unwrap();
        db.flush().unwrap();
        db.compact_range(None, None).wait().unwrap();

        let filtered = vec![b'C'; BLOB_POINTER_LEN];
        assert_eq!(
            db.get(b"a-filtered").unwrap(),
            Some(filtered.clone()),
            "the filter's 29 bytes read back as something else"
        );
        assert_eq!(
            db.get_size(b"a-filtered").unwrap(),
            Some(BLOB_POINTER_LEN),
            "the filter's entry was separated again"
        );
        assert_eq!(
            db.get(b"b-folded").unwrap(),
            Some(folded.clone()),
            "the fold's output read back as something else"
        );
        assert_eq!(db.get_size(b"b-folded").unwrap(), Some(folded.len()));
        let scanned = db.scan(None, None).unwrap();
        assert_eq!(
            scanned,
            vec![
                (b"a-filtered".to_vec(), filtered.clone()),
                (b"b-folded".to_vec(), folded.clone()),
            ],
            "the scan disagreed with the point reads"
        );
    }

    // A reopen reads the same entries out of the tables the compaction wrote.
    let db = Db::open(
        dir.path(),
        separating().merge_operator(Some(Arc::new(Append))),
    )
    .unwrap();
    let filtered = vec![b'C'; BLOB_POINTER_LEN];
    assert_eq!(db.get(b"a-filtered").unwrap(), Some(filtered.clone()));
    assert_eq!(db.get_size(b"a-filtered").unwrap(), Some(BLOB_POINTER_LEN));
    assert_eq!(db.get(b"b-folded").unwrap(), Some(folded.clone()));
    assert_eq!(
        db.scan(None, None).unwrap(),
        vec![
            (b"a-filtered".to_vec(), filtered),
            (b"b-folded".to_vec(), folded),
        ],
        "the reopen's scan disagreed with its point reads"
    );
}

/// The blob files of `dir`, sorted.
fn all_blobs(dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = std::fs::read_dir(dir.join("blobs"))
        .unwrap()
        .map(|entry| entry.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

#[test]
fn a_separated_database_with_a_key_provider_round_trips_and_seals_its_blobs() {
    use crate::engine::blob::sealed::FRAME_PREFIX_LEN;
    use crate::engine::seal::NONCE_LEN;
    use crate::engine::seal::test_keys::TestKeys;

    let dir = tempfile::tempdir().unwrap();
    let keys = || TestKeys::new(&[1, 2]);
    let opts = || separating().key_provider(keys()).blob_file_size(1024);
    let values: Vec<(Vec<u8>, Vec<u8>)> = (0..8u8)
        .map(|i| (format!("k{i}").into_bytes(), vec![b'A' + i; 4096]))
        .collect();
    {
        let db = Db::open(dir.path(), opts()).unwrap();
        for (key, value) in &values {
            db.put(key, value).unwrap();
        }
        db.flush().unwrap();
        for (key, value) in &values {
            assert_eq!(db.get(key).unwrap().as_deref(), Some(&value[..]), "{key:?}");
        }
        let pointer = pointer_of(&db, b"k0");
        let on_disk = std::fs::read(
            dir.path()
                .join("blobs")
                .join(blob_filename(pointer.file_number)),
        )
        .unwrap();
        let needle = vec![b'A'; 32];
        assert!(
            !on_disk.windows(needle.len()).any(|w| w == needle),
            "the blob file holds a value's plaintext"
        );
    }
    let blob_names = all_blobs(dir.path());
    assert!(
        blob_names.len() > 1,
        "expected several blob files: {blob_names:?}"
    );

    let db = Db::open(dir.path(), opts()).unwrap();
    for (key, value) in &values {
        assert_eq!(db.get(key).unwrap().as_deref(), Some(&value[..]), "{key:?}");
        assert_eq!(db.get_size(key).unwrap(), Some(value.len()), "{key:?}");
    }
    let pointer = pointer_of(&db, b"k0");
    db.flush().unwrap();
    drop(db);

    // A flipped byte anywhere in the sealed record is refused as corruption.
    let path = dir
        .path()
        .join("blobs")
        .join(blob_filename(pointer.file_number));
    let mut on_disk = std::fs::read(&path).unwrap();
    let at = pointer.offset as usize + FRAME_PREFIX_LEN + NONCE_LEN + 4;
    on_disk[at] ^= 0xff;
    std::fs::write(&path, &on_disk).unwrap();

    let db = Db::open(dir.path(), opts()).unwrap();
    match db.get(b"k0").unwrap_err() {
        Error::Corruption(source) => {
            assert_eq!(source.kind(), std::io::ErrorKind::InvalidData);
        }
        other => panic!("a flipped blob byte read as {other:?}"),
    }
}

#[test]
fn a_cache_only_read_of_a_separated_value_completes_after_one_would_block() {
    let dir = tempfile::tempdir().unwrap();
    let large = vec![b'C'; 4096];
    {
        let db = Db::open(dir.path(), separating()).unwrap();
        db.put(b"a-large", &large).unwrap();
        db.flush().unwrap();
        db.close().unwrap();
    }
    let db = Db::open(dir.path(), separating()).unwrap();
    let mut queue = db.io_queue();
    let snapshot = db
        .snapshot()
        .with_read_mode(crate::ReadMode::CacheOnly(queue.id()));
    let first = snapshot.get(b"a-large");
    assert!(
        matches!(first, Err(Error::WouldBlock(crate::WouldBlock::Io(_)))),
        "{first:?}"
    );
    queue.poll(crate::IoBudget::ALL);
    assert_eq!(
        snapshot.get(b"a-large").unwrap().as_deref(),
        Some(large.as_slice())
    );
}

/// An environment that counts every read of a `.blob` file that reaches the
/// device, so a test can tell what a call read from what a poll read for it.
#[derive(Debug)]
struct BlobReads {
    inner: Arc<dyn Env>,
    reads: Arc<AtomicU64>,
}

impl BlobReads {
    /// Over the standard environment, counting nothing yet.
    fn new() -> Self {
        Self {
            inner: crate::env::std_env(),
            reads: Arc::new(AtomicU64::new(0)),
        }
    }

    /// Blob reads counted since the last reset.
    fn reads(&self) -> u64 {
        self.reads.load(Ordering::Relaxed)
    }

    fn reset(&self) {
        self.reads.store(0, Ordering::Relaxed);
    }
}

/// A blob file whose device reads are counted before they run.
struct CountedRead {
    file: Box<dyn ReadFile>,
    reads: Arc<AtomicU64>,
}

impl ReadFile for CountedRead {
    fn read_exact_at(&self, offset: u64, buf: &mut [u8]) -> io::Result<()> {
        self.reads.fetch_add(1, Ordering::Relaxed);
        self.file.read_exact_at(offset, buf)
    }

    fn len(&self) -> io::Result<u64> {
        self.file.len()
    }
}

impl Env for BlobReads {
    fn create_dir_all(&self, path: &Path) -> io::Result<()> {
        self.inner.create_dir_all(path)
    }
    fn read_dir(&self, path: &Path) -> io::Result<ReadDir<'_>> {
        self.inner.read_dir(path)
    }
    fn open_read(&self, path: &Path) -> io::Result<Box<dyn ReadFile>> {
        let file = self.inner.open_read(path)?;
        if path.extension().is_none_or(|ext| ext != "blob") {
            return Ok(file);
        }
        Ok(Box::new(CountedRead {
            file,
            reads: Arc::clone(&self.reads),
        }))
    }
    fn open_write(&self, path: &Path, mode: WriteMode) -> io::Result<Box<dyn WriteFile>> {
        self.inner.open_write(path, mode)
    }
    fn open_log(&self, path: &Path, mode: WriteMode) -> io::Result<Box<dyn LogFile>> {
        self.inner.open_log(path, mode)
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
        self.inner.hard_link(src, dst)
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
    fn disk_space(&self, path: &Path) -> io::Result<Option<DiskSpace>> {
        self.inner.disk_space(path)
    }
    fn drop_page_cache(&self, path: &Path) {
        self.inner.drop_page_cache(path);
    }
}

#[test]
fn a_cache_only_length_read_of_a_sealed_value_waits_and_reads_no_device() {
    use crate::engine::seal::test_keys::TestKeys;

    let dir = tempfile::tempdir().unwrap();
    let value = vec![b'L'; 4096];
    let counts = Arc::new(BlobReads::new());
    let opts = || {
        separating()
            .key_provider(TestKeys::new(&[1, 2]))
            .blob_file_size(1024)
            .env(Arc::clone(&counts) as Arc<dyn Env>)
    };
    {
        let db = Db::open(dir.path(), opts()).unwrap();
        db.put(b"a-large", &value).unwrap();
        db.flush().unwrap();
        db.close().unwrap();
    }

    // `get_size`, on a database opened afresh: the table's block, the frame
    // prefix and the frame each wait, and none of their reads runs in the call.
    {
        let db = Db::open(dir.path(), opts()).unwrap();
        let mut queue = db.io_queue();
        let snapshot = db
            .snapshot()
            .with_read_mode(crate::ReadMode::CacheOnly(queue.id()));
        counts.reset();
        let size = wait_for(&counts, &mut queue, || snapshot.get_size(b"a-large"));
        assert_eq!(size, Some(value.len()));
        assert!(counts.reads() > 0, "get_size never waited on a blob read");
    }

    // `has`, the same way, on a database of its own.
    {
        let db = Db::open(dir.path(), opts()).unwrap();
        let mut queue = db.io_queue();
        let snapshot = db
            .snapshot()
            .with_read_mode(crate::ReadMode::CacheOnly(queue.id()));
        counts.reset();
        let has = wait_for(&counts, &mut queue, || snapshot.has(b"a-large"));
        assert!(has);
        assert!(counts.reads() > 0, "has never waited on a blob read");
    }
}

/// Run `read` until it answers, polling `queue` on each wait. The calls may
/// queue but must not read the device themselves: those reads run in the poll,
/// so the count stays put across each call and rises after a wait.
fn wait_for<T, F>(counts: &BlobReads, queue: &mut crate::IoQueue, read: F) -> T
where
    F: Fn() -> crate::Result<T>,
{
    let mut waits = 0;
    loop {
        let before = counts.reads();
        let got = read();
        assert_eq!(counts.reads(), before, "a call read the device itself");
        match got {
            Err(Error::WouldBlock(crate::WouldBlock::Io(_))) => {
                waits += 1;
                assert!(waits <= 100, "waited {waits} times");
                queue.poll(crate::IoBudget::ALL);
            }
            other => return other.unwrap(),
        }
    }
}

type Rows = Vec<(Vec<u8>, Vec<u8>)>;

/// Rows of values stored apart, in a database whose cache is empty.
fn cold_separated_rows(dir: &Path) -> (Db, Rows) {
    let rows: Vec<_> = (0..4u8)
        .map(|i| (vec![b'a' + i], vec![b'A' + i; 4096]))
        .collect();
    {
        let db = Db::open(dir, separating()).unwrap();
        for (key, value) in &rows {
            db.put(key, value).unwrap();
        }
        db.flush().unwrap();
        db.close().unwrap();
    }
    (Db::open(dir, separating()).unwrap(), rows)
}

#[test]
fn a_cache_only_scan_waits_for_each_separated_value_and_misses_none() {
    for reverse in [false, true] {
        let dir = tempfile::tempdir().unwrap();
        let (db, rows) = cold_separated_rows(dir.path());
        let mut queue = db.io_queue();
        let snapshot = db
            .snapshot()
            .with_read_mode(crate::ReadMode::CacheOnly(queue.id()));
        let mut entries = if reverse {
            snapshot.iter().entries_rev()
        } else {
            snapshot.iter().entries()
        };
        let (mut read, mut waits) = (Vec::new(), 0);
        for entry in entries.by_ref() {
            match entry {
                Ok((key, value)) => read.push((key, value.as_slice().to_vec())),
                Err(Error::WouldBlock(_)) => {
                    waits += 1;
                    assert!(waits < 100, "the scan does not get on");
                    queue.poll(crate::IoBudget::ALL);
                }
                Err(error) => panic!("{error}"),
            }
        }
        entries.status().unwrap();
        let mut expected = rows.clone();
        if reverse {
            expected.reverse();
        }
        assert_eq!(read, expected, "reverse: {reverse}");
        assert!(
            waits >= rows.len(),
            "a value was read without waiting: {waits} waits, reverse: {reverse}"
        );
    }
}

#[test]
fn a_cache_only_cursor_stays_on_the_entry_whose_value_has_to_wait() {
    let dir = tempfile::tempdir().unwrap();
    let (db, rows) = cold_separated_rows(dir.path());
    let mut queue = db.io_queue();
    let snapshot = db
        .snapshot()
        .with_read_mode(crate::ReadMode::CacheOnly(queue.id()));
    let mut cursor = snapshot.iter();
    cursor.seek_to_first();
    while !cursor.valid() {
        queue.poll(crate::IoBudget::ALL);
        cursor.resume();
    }
    assert!(cursor.value().is_none());
    assert!(matches!(cursor.status(), Err(Error::WouldBlock(_))));

    queue.poll(crate::IoBudget::ALL);
    cursor.resume();
    assert_eq!(cursor.key(), Some(rows[0].0.as_slice()));
    assert_eq!(cursor.value(), Some(rows[0].1.as_slice()));
}

#[test]
fn a_cache_only_transaction_pages_through_separated_values() {
    use crate::{
        OptimisticTransactionDb, ReadMode, ScanCheck, ScanDirection, TransactionError, TxnOptions,
    };

    let dir = tempfile::tempdir().unwrap();
    let (db, rows) = cold_separated_rows(dir.path());
    db.close().unwrap();
    drop(db);
    let db = OptimisticTransactionDb::open(dir.path(), separating()).unwrap();
    let mut queue = db.db().io_queue();
    let txn = db.begin(&TxnOptions::new().read_mode(ReadMode::CacheOnly(queue.id())));
    let mut cursor = txn.cursor(None, None, ScanDirection::Forward, ScanCheck::Stretch);
    let (mut read, mut waits) = (Vec::new(), 0);
    loop {
        match cursor.next_page(&txn, 0) {
            Ok(page) => {
                let page_rows = page.entries.iter();
                read.extend(page_rows.map(|(key, value)| (key.clone(), value.as_slice().to_vec())));
                if page.done {
                    break;
                }
            }
            Err(TransactionError::WouldBlock(_)) => {
                waits += 1;
                assert!(waits < 100, "the scan does not get on");
                queue.poll(crate::IoBudget::ALL);
            }
            Err(error) => panic!("{error}"),
        }
    }
    assert_eq!(read, rows);
    assert!(waits >= rows.len(), "a value was read without waiting");
}

#[test]
fn a_flush_reports_the_bytes_it_wrote_beside_its_table() {
    use std::sync::atomic::{AtomicU64, Ordering};

    use crate::statistics::{Statistics, Ticker};

    #[derive(Default)]
    struct Flushed {
        table: AtomicU64,
        blobs: AtomicU64,
    }

    impl crate::EventListener for Flushed {
        fn on_flush_completed(&self, info: &crate::FlushJobInfo) {
            self.table.store(info.file_size, Ordering::SeqCst);
            self.blobs.store(info.blob_bytes, Ordering::SeqCst);
        }
    }

    let dir = tempfile::tempdir().unwrap();
    let stats = Arc::new(Statistics::new());
    let flushed = Arc::new(Flushed::default());
    let options = separating()
        .statistics(Some(Arc::clone(&stats)))
        .add_listener(Arc::clone(&flushed) as Arc<dyn crate::EventListener>);
    let db = Db::open(dir.path(), options).unwrap();
    db.put(b"a-large", &vec![b'C'; 4096]).unwrap();
    db.flush().unwrap();

    let table = flushed.table.load(Ordering::SeqCst);
    let blobs = flushed.blobs.load(Ordering::SeqCst);
    assert!(blobs >= 4096, "{blobs}");
    assert_eq!(stats.get_ticker(Ticker::FlushBytesWritten), table + blobs);
}

#[test]
fn a_batched_read_of_separated_values_waits_once_for_all_of_them() {
    let dir = tempfile::tempdir().unwrap();
    let (db, rows) = cold_separated_rows(dir.path());
    let mut queue = db.io_queue();
    let snapshot = db
        .snapshot()
        .with_read_mode(crate::ReadMode::CacheOnly(queue.id()));
    // Against the file's order, one key twice and one that is not there.
    let keys: [&[u8]; 6] = [b"d", b"b", b"none", b"a", b"b", b"c"];
    let expected: Vec<_> = keys
        .iter()
        .map(|key| {
            let row = rows.iter().find(|(stored, _)| stored == key);
            row.map(|(_, value)| value.clone())
        })
        .collect();
    let mut waits = 0;
    let read = loop {
        match snapshot.multi_get(&keys) {
            Ok(read) => break read,
            Err(Error::WouldBlock(_)) => {
                waits += 1;
                assert!(waits < 100, "the read does not get on");
                queue.poll(crate::IoBudget::ALL);
            }
            Err(error) => panic!("{error}"),
        }
    };
    let read: Vec<_> = read
        .into_iter()
        .map(|value| value.map(|value| value.to_vec()))
        .collect();
    assert_eq!(read, expected);
    // The table's own block may take a wait; the four values share one.
    assert!(waits <= 2, "{waits} waits");
}
