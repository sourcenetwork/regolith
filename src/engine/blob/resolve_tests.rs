//! Reads a separated value back the way a caller does, and pins the two things
//! resolution must never get wrong: an inline 29-byte value stays itself, and
//! damaged bytes are corruption rather than data.

use std::path::Path;
use std::sync::Arc;

use super::{Body, Want};
use crate::column_family::{DEFAULT_CF_ID, prefix_key};
use crate::engine::blob::file::BlobReader;
use crate::engine::blob::file::encode_record;
use crate::engine::blob::pointer::BlobPointer;
use crate::engine::blob::record::RECORD_HEADER_LEN;
use crate::engine::blob::{self, BLOB_POINTER_LEN, blob_filename};
use crate::engine::manifest::Version;
use crate::env::{Env, MemEnv, WriteMode};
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

/// Every body the tables of the current version hold for `user_key`, in table order.
fn bodies_of(db: &Db, user_key: &[u8]) -> Vec<Vec<u8>> {
    let version = db.engine().versions.current();
    let cache = crate::engine::block_cache::BlockCache::new(0);
    let prefixed = prefix_key(DEFAULT_CF_ID, user_key);
    let mut out = Vec::new();
    for table in version.levels.iter().flatten() {
        for (key, value) in table.reader.iter_internal(&cache).unwrap() {
            if crate::engine::internal_key::user_key_of(&key) == prefixed {
                out.push(value);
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
        .unwrap()
        .unwrap_or_else(|| panic!("{user_key:?}'s body is not a pointer"))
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
fn a_merge_over_a_separated_base_and_a_separated_operand_sees_the_values() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(
        dir.path(),
        separating().merge_operator(Some(Arc::new(Append))),
    )
    .unwrap();
    // The operand is a pointer's exact width, so it is separated too.
    let base = vec![b'B'; 4096];
    let operand = vec![b'O'; BLOB_POINTER_LEN];
    db.put(b"k", &base).unwrap();
    db.merge(b"k", &operand).unwrap();
    db.flush().unwrap();

    // A fold that read either pointer as 29 bytes would splice an offset in.
    let bodies = bodies_of(&db, b"k");
    assert_eq!(bodies.len(), 2, "the flush wrote {} entries", bodies.len());
    for body in &bodies {
        assert_eq!(
            body.len(),
            BLOB_POINTER_LEN,
            "a body of {} bytes was stored inline",
            body.len()
        );
        BlobPointer::decode(body).unwrap().unwrap();
    }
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
fn a_compacted_table_still_says_it_may_hold_pointers() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), separating()).unwrap();
    let large = vec![b'L'; 4096];
    let small = b"inline".to_vec();
    db.put(b"a-large", &large).unwrap();
    db.put(b"b-small", &small).unwrap();
    db.flush().unwrap();
    db.compact_range(None, None).wait().unwrap();

    // A rewritten table that stopped saying it may hold pointers would hand
    // its pointers back as values.
    let version = db.engine().versions.current();
    let tables: Vec<_> = version.levels.iter().flatten().collect();
    assert_eq!(
        tables.len(),
        1,
        "the compaction left {} tables",
        tables.len()
    );
    assert!(
        tables[0].reader.holds_pointers(),
        "the compacted table does not say it may hold pointers"
    );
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
    encode_record(key, value).encode(&mut buf);
    file.write_all(&buf).unwrap();
    file.sync_all().unwrap();

    let mut version = Version::new();
    version.add_blob_file(BlobReader::open_in(env, dir, 9).unwrap());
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
        blob::resolve::body(&version, b"the-key", &body, true, Want::Bytes).unwrap(),
        Body::Bytes(b"the-value".to_vec())
    );
    assert_eq!(
        blob::resolve::body(&version, b"the-key", &body, true, Want::Length).unwrap(),
        Body::Length(b"the-value".len())
    );
}

#[test]
fn a_body_that_is_not_pointer_shaped_is_the_value_and_costs_no_copy() {
    let env = MemEnv::new();
    let (version, _) = one_record_version(&env, b"the-key", b"the-value");
    for holds in [true, false] {
        assert_eq!(
            blob::resolve::body(&version, b"the-key", b"short", holds, Want::Bytes).unwrap(),
            Body::Inline
        );
    }
}

#[test]
fn a_pointer_shaped_body_from_a_table_that_may_not_hold_pointers_is_the_value() {
    let env = MemEnv::new();
    let (version, _) = one_record_version(&env, b"the-key", b"the-value");
    // A real 29-byte inline value, never looked at: the table says no.
    let inline = [b'X'; BLOB_POINTER_LEN];
    assert_eq!(
        blob::resolve::body(&version, b"the-key", &inline, false, Want::Bytes).unwrap(),
        Body::Inline
    );
    assert_eq!(
        blob::resolve::body(&version, b"the-key", &inline, false, Want::Length)
            .unwrap()
            .len(BLOB_POINTER_LEN),
        BLOB_POINTER_LEN
    );
    // From a table that does say so, the same bytes are damage, not a value.
    assert!(
        blob::resolve::body(&version, b"the-key", &inline, true, Want::Bytes).is_err(),
        "a pointer-shaped body from a table that may hold pointers read as a value"
    );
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
        let err = blob::resolve::body(&version, b"the-key", &body, true, want).unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
        assert!(err.to_string().contains("checksum"), "{err}");
    }

    // As is a format version this build does not read.
    let mut body = pointer.encode();
    body[0] = 0xff;
    let err = blob::resolve::body(&version, b"the-key", &body, true, Want::Bytes).unwrap_err();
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
    let err = blob::resolve::body(&version, b"the-key", &missing.encode(), true, Want::Bytes)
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
    let err = blob::resolve::body(&version, b"the-kez", &pointer.encode(), true, Want::Bytes)
        .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(err.to_string().contains("holds the key"), "{err}");

    // A key of another length is caught before the bytes are compared.
    let err = blob::resolve::body(&version, b"other-key", &pointer.encode(), true, Want::Bytes)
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
    let err =
        blob::resolve::body(&version, b"the-key", &wrong.encode(), true, Want::Length).unwrap_err();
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
    encode_record(b"the-key", b"the-value").encode(&mut buf);
    let last = buf.len() - 1;
    buf[last] ^= 0xff;
    let mut file = env.open_write(&path, WriteMode::Truncate).unwrap();
    file.write_all(&buf).unwrap();
    file.sync_all().unwrap();

    let mut version = Version::new();
    version.add_blob_file(BlobReader::open_in(&env, dir, 11).unwrap());
    let pointer = BlobPointer {
        file_number: 11,
        offset: 0,
        len: b"the-value".len() as u64,
    };
    let err = blob::resolve::body(&version, b"the-key", &pointer.encode(), true, Want::Bytes)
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
        &past_the_end.encode(),
        true,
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
