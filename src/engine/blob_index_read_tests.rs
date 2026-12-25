//! A separated entry stores a pointer where an inline entry stores a value, so
//! every read path has to resolve it: these tests compare the paths against
//! each other and against the bytes that were written, which is what a reader
//! sees. The table keeps the pointer; only the caller sees the value.

use std::sync::Arc;

use crate::engine::blob::BLOB_POINTER_LEN;
use crate::engine::blob::pointer::BlobPointer;
use crate::engine::block_cache::BlockCache;
use crate::engine::internal_key::{VALUE_TYPE_BLOB_INDEX, decode_internal_key};
use crate::{Db, MergeOperator, Options};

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

/// Small enough that every value these tests call large is separated.
const THRESHOLD: usize = 64;

fn separating() -> Options {
    Options::default()
        .max_background_compactions(0)
        .value_separation(true)
        .value_separation_threshold(THRESHOLD)
}

/// `len` bytes that repeat `key`, so a value read for another key differs.
fn large(key: &[u8], len: usize) -> Vec<u8> {
    key.iter().copied().cycle().take(len).collect()
}

/// How many entries of the current version carry the blob-index type.
fn blob_index_entries(db: &Db) -> usize {
    let version = db.engine().versions.current();
    let cache = BlockCache::new(0);
    version
        .levels
        .iter()
        .flatten()
        .flat_map(|table| table.reader.iter_internal(&cache).unwrap())
        .filter(|(key, _)| decode_internal_key(key).2 == VALUE_TYPE_BLOB_INDEX)
        .count()
}

/// The body the current version's tables store for `user_key`, unresolved: what
/// `db.get` would hand back only if nothing were a pointer. A read resolves a
/// pointer, so a test that needs the stored bytes reads the table itself.
fn stored_body(db: &Db, user_key: &[u8]) -> Vec<u8> {
    let version = db.engine().versions.current();
    let cache = BlockCache::new(0);
    let prefixed = crate::column_family::prefix_key(crate::column_family::DEFAULT_CF_ID, user_key);
    for table in version.levels.iter().flatten() {
        for (key, value) in table.reader.iter_internal(&cache).unwrap() {
            if crate::engine::internal_key::user_key_of(&key) == prefixed {
                return value;
            }
        }
    }
    panic!("no table of the current version holds {user_key:?}");
}

/// Every live entry, ascending by user key.
fn forward_scan(db: &Db) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut out = Vec::new();
    let mut it = db.iter();
    it.seek_to_first();
    while it.valid() {
        let key = it.key().expect("a valid iterator has a key").to_vec();
        let value = it.value().expect("a valid iterator has a value").to_vec();
        out.push((key, value));
        it.next();
    }
    out
}

/// The same entries, walked backward and put back in ascending order.
fn reverse_scan(db: &Db) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut out = Vec::new();
    let mut it = db.iter();
    it.seek_to_last();
    while it.valid() {
        let key = it.key().expect("a valid iterator has a key").to_vec();
        let value = it.value().expect("a valid iterator has a value").to_vec();
        out.push((key, value));
        it.prev();
    }
    out.reverse();
    out
}

/// Both scans and a point read agree on every key, and on no key otherwise.
fn assert_paths_agree(db: &Db) -> Vec<(Vec<u8>, Vec<u8>)> {
    let forward = forward_scan(db);
    let keys: Vec<&[u8]> = forward.iter().map(|(key, _)| key.as_slice()).collect();
    let many = db.multi_get(&keys).expect("multi_get");
    for (i, (key, value)) in forward.iter().enumerate() {
        assert_eq!(
            db.get(key).expect("get").as_deref(),
            Some(value.as_slice()),
            "get {:?} disagrees with the forward scan",
            String::from_utf8_lossy(key)
        );
        assert_eq!(
            db.get_size(key).expect("get_size"),
            Some(value.len()),
            "get_size {:?} disagrees with the forward scan",
            String::from_utf8_lossy(key)
        );
        assert_eq!(
            many[i].as_deref(),
            Some(value.as_slice()),
            "multi_get {:?} disagrees with the forward scan",
            String::from_utf8_lossy(key)
        );
    }
    let backward = reverse_scan(db);
    assert_eq!(
        forward,
        backward,
        "the reverse scan ({}) disagrees with the forward scan ({})",
        backward.len(),
        forward.len()
    );
    forward
}

#[test]
fn a_second_flush_overwriting_separated_keys_reads_the_same_both_ways() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), separating()).unwrap();
    for i in 0..12u8 {
        let key = [b'k', i];
        db.put(&key, &large(&key, 512)).unwrap();
    }
    db.put(b"small", b"inline").unwrap();
    db.flush().unwrap();
    let first = forward_scan(&db);

    // Overwrites and a deletion in a second flush: each key's newest version
    // is a pointer in a newer table than the one it has to hide.
    for i in (0..12u8).step_by(2) {
        let key = [b'k', i];
        db.put(&key, &large(&key, 700)).unwrap();
    }
    db.delete(b"k\x01").unwrap();
    db.flush().unwrap();
    assert!(blob_index_entries(&db) > 0, "nothing was separated");

    let scan = assert_paths_agree(&db);
    let keys: Vec<&[u8]> = scan.iter().map(|(key, _)| key.as_slice()).collect();
    assert_eq!(keys.len(), 12, "the scan yielded {} keys", keys.len());
    for (key, value) in &scan {
        let before = first.iter().find(|(k, _)| k == key).map(|(_, v)| v);
        if key.len() != 2 {
            // Only the two-byte keys hold values over the threshold.
            assert_eq!(value.as_slice(), b"inline", "{:?} changed", key);
            continue;
        }
        // The second flush's version wins for the even keys, the first for the
        // odd ones, and each read has to be the bytes that write stored.
        let newest = if key[1] % 2 == 0 { 700 } else { 512 };
        assert_eq!(
            value.as_slice(),
            large(key, newest).as_slice(),
            "{:?} did not read the value its newest write stored",
            String::from_utf8_lossy(key)
        );
        if key[1] % 2 == 0 {
            assert_ne!(
                Some(value),
                before,
                "the newest version of {:?} lost",
                String::from_utf8_lossy(key)
            );
        } else {
            assert_eq!(
                Some(value),
                before,
                "{:?} moved without a newer write",
                String::from_utf8_lossy(key)
            );
        }
    }
}

#[test]
fn an_operand_over_a_separated_base_folds_onto_its_value() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(
        dir.path(),
        separating().merge_operator(Some(Arc::new(Append))),
    )
    .unwrap();
    db.put(b"m", &large(b"m", 512)).unwrap();
    db.put(b"s", b"inline").unwrap();
    db.flush().unwrap();
    db.merge(b"m", b"-tail").unwrap();
    db.flush().unwrap();
    assert!(blob_index_entries(&db) > 0, "nothing was separated");

    let scan = assert_paths_agree(&db);
    let value = scan
        .iter()
        .find(|(key, _)| key == b"m")
        .expect("the operand's key was dropped")
        .1
        .as_slice();
    assert_eq!(
        value,
        large(b"m", 512)
            .iter()
            .copied()
            .chain(*b"-tail")
            .collect::<Vec<u8>>()
            .as_slice(),
        "the fold did not build on the stored value"
    );
    assert!(value.ends_with(b"-tail"), "the operand did not fold");
}

#[test]
fn a_compacted_separated_key_still_reads_both_ways() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), separating()).unwrap();
    for i in 0..8u8 {
        let key = [b'c', i];
        db.put(&key, &large(&key, 512)).unwrap();
    }
    db.flush().unwrap();
    for i in (0..8u8).step_by(2) {
        let key = [b'c', i];
        db.put(&key, &large(&key, 800)).unwrap();
    }
    db.flush().unwrap();
    let before = assert_paths_agree(&db);
    db.compact_range(None, None).wait().unwrap();
    assert!(
        blob_index_entries(&db) > 0,
        "compaction dropped every pointer"
    );

    let scan = assert_paths_agree(&db);
    assert_eq!(
        scan, before,
        "compaction changed what a reader sees of a separated key"
    );
    assert_eq!(scan.len(), 8, "the scan yielded {} keys", scan.len());
    for (key, value) in &scan {
        // The compacted entry keeps the pointer; the read is still the value.
        let newest = if key[1] % 2 == 0 { 800 } else { 512 };
        assert_eq!(
            value.as_slice(),
            large(key, newest).as_slice(),
            "{:?} did not read the value it stored before compaction",
            String::from_utf8_lossy(key)
        );
    }
}

/// Guards the tests above against passing while nothing is a pointer.
#[test]
fn the_test_workload_stores_pointers_not_values() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), separating()).unwrap();
    db.put(b"k", &large(b"k", 512)).unwrap();
    db.flush().unwrap();
    assert_eq!(blob_index_entries(&db), 1);
}

/// A range delete hides every version at or below its sequence, so a value
/// under it is never part of an answer: whichever record holds it, damaged or
/// not, the key reads as absent. Resolving first would report corruption for a
/// key the reader asked about and cannot have, so this test damages the blob
/// files and checks that only the key with no tombstone over it sees the damage.
#[test]
fn a_range_deleted_key_over_a_damaged_blob_record_reads_as_absent() {
    let dir = tempfile::tempdir().unwrap();
    let hidden: &[u8] = b"a-hidden";
    let live: &[u8] = b"b-live";
    {
        let db = Db::open(dir.path(), separating()).unwrap();
        // One record per blob file, so the damage below lands on both keys.
        db.put(hidden, &large(hidden, 512)).unwrap();
        db.flush().unwrap();
        db.put(live, &large(live, 512)).unwrap();
        db.flush().unwrap();
        db.delete_range(hidden, b"a-hidden\x00").unwrap();
        db.flush().unwrap();
        assert!(blob_index_entries(&db) > 0, "nothing was separated");
    }

    // Each blob file holds one record, and a record's value is its last bytes,
    // so flipping a file's last byte leaves only the record's checksum to catch
    // it: no length or key check can.
    let blobs = dir.path().join("blobs");
    let mut damaged = 0;
    for entry in std::fs::read_dir(&blobs).unwrap() {
        let path = entry.unwrap().path();
        let mut bytes = std::fs::read(&path).unwrap();
        let last = bytes.len() - 1;
        bytes[last] ^= 0xff;
        std::fs::write(&path, &bytes).unwrap();
        damaged += 1;
    }
    assert_eq!(damaged, 2, "the two flushes wrote {damaged} blob files");

    let db = Db::open(dir.path(), separating()).unwrap();
    // The damage is real: the key nothing hides it from is corruption.
    match db.get(live).unwrap_err() {
        crate::Error::Corruption(source) => assert!(
            source.to_string().contains("checksum"),
            "the damage should fail the record's checksum: {source}"
        ),
        other => panic!("a damaged record read as {other:?}"),
    }
    assert_eq!(db.get(hidden).unwrap(), None, "the hidden key was read");
    assert_eq!(db.get_size(hidden).unwrap(), None, "the hidden key's size");
    assert_eq!(
        db.multi_get(&[hidden]).unwrap()[0],
        None,
        "multi_get resolved the hidden key's record"
    );
    let scan = db.scan(Some(hidden), Some(b"a-hidden\x00")).unwrap();
    assert!(scan.is_empty(), "the scan yielded the hidden key: {scan:?}");
}

/// Each separating flush leaves its own blob file, and there are far more of
/// them than the store has open-file slots. A reopen must nonetheless hand
/// every separated value back byte for byte: a blob file holds no descriptor
/// for its version's lifetime, it is reopened for the read that needs it.
#[test]
fn a_store_with_more_blob_files_than_open_file_slots_reads_every_value_back() {
    const FLUSHES: u8 = 16;
    const SLOTS: usize = 4;
    let dir = tempfile::tempdir().unwrap();
    let options = separating().max_open_files(SLOTS);
    {
        let db = Db::open(dir.path(), options.clone()).unwrap();
        for i in 0..FLUSHES {
            let key = [b'b', i];
            db.put(&key, &large(&key, 512)).unwrap();
            db.flush().unwrap();
        }
        db.close().unwrap();
    }

    let db = Db::open(dir.path(), options).unwrap();
    assert_eq!(
        db.engine().versions.current().blob_files.len(),
        FLUSHES as usize,
        "the flushes did not leave one blob file each"
    );
    for i in 0..FLUSHES {
        let key = [b'b', i];
        // The read path: what a caller sees, which is the value even though the
        // table holds a pointer.
        assert_eq!(
            db.get(&key).unwrap().expect("a flushed key reads back"),
            large(&key, 512),
            "the read for {key:?} did not resolve its pointer"
        );
        let stored = stored_body(&db, &key);
        assert_eq!(stored.len(), BLOB_POINTER_LEN, "not the stored pointer");
        let pointer = BlobPointer::decode(&stored).unwrap();
        let file = db
            .engine()
            .versions
            .current()
            .blob_file(pointer.file_number)
            .expect("a live pointer names a file the version keeps")
            .clone();
        // A record repeats the key as the tree stores it, in its prefixed form.
        let record_key =
            crate::column_family::prefix_key(crate::column_family::DEFAULT_CF_ID, &key);
        assert_eq!(
            file.read(&record_key, pointer.offset, pointer.len).unwrap(),
            large(&key, 512),
            "blob file {} did not hand back the value for {key:?}",
            pointer.file_number
        );
    }
}
