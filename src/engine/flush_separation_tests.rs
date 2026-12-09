//! A flush writes the values value separation separates into a blob file and
//! leaves the pointer in the table in their place. Reading a value back is
//! not wired yet, so these tests read the table's bytes and the manifest's
//! records rather than a caller's `get`.

use std::path::Path;
use std::sync::Arc;

use crate::column_family::{DEFAULT_CF_ID, prefix_key};
use crate::engine::blob::BLOB_POINTER_LEN;
use crate::engine::blob::pointer::BlobPointer;
use crate::engine::block_cache::BlockCache;
use crate::engine::internal_key::user_key_of;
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

/// Small enough that every value these tests call large is separated, and
/// above [`crate::options::MIN_VALUE_SEPARATION_THRESHOLD`].
const THRESHOLD: usize = 64;

fn separating() -> Options {
    Options::default()
        .max_background_compactions(0)
        .value_separation(true)
        .value_separation_threshold(THRESHOLD)
}

/// Every entry of every table the current version names, as
/// `(internal key, stored body)`.
fn entries(db: &Db) -> Vec<(Vec<u8>, Vec<u8>)> {
    let version = db.engine().versions.current();
    let cache = BlockCache::new(0);
    let mut out = Vec::new();
    for table in &version.levels[0] {
        out.extend(table.reader.iter_internal(&cache).unwrap());
    }
    out
}

/// The body the flush stored for `user_key`.
fn body_of<'a>(entries: &'a [(Vec<u8>, Vec<u8>)], user_key: &[u8]) -> &'a [u8] {
    let prefixed = prefix_key(DEFAULT_CF_ID, user_key);
    let at = entries
        .iter()
        .position(|(key, _)| user_key_of(key) == prefixed)
        .unwrap_or_else(|| panic!("the flush dropped {user_key:?}"));
    &entries[at].1
}

/// The blob files in the database directory's `blobs`, as file names.
fn blob_files(db_dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = match std::fs::read_dir(db_dir.join("blobs")) {
        Ok(entries) => entries
            .map(|entry| entry.unwrap().file_name().into_string().unwrap())
            .collect(),
        Err(_) => Vec::new(),
    };
    names.sort();
    names
}

#[test]
fn a_flush_writes_large_values_to_a_blob_file_and_keeps_small_ones_inline() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), separating()).unwrap();
    let large = vec![b'L'; 4096];
    let medium = vec![b'M'; 100];
    let small = b"inline".to_vec();
    db.put(b"a-large", &large).unwrap();
    db.put(b"b-small", &small).unwrap();
    db.put(b"c-medium", &medium).unwrap();
    db.flush().unwrap();

    let entries = entries(&db);
    assert_eq!(
        entries.len(),
        3,
        "the flush wrote {} entries",
        entries.len()
    );
    assert_eq!(body_of(&entries, b"b-small"), small.as_slice());
    for (key, value) in [
        (b"a-large".as_slice(), large.as_slice()),
        (b"c-medium".as_slice(), medium.as_slice()),
    ] {
        let body = body_of(&entries, key);
        assert_eq!(
            body.len(),
            BLOB_POINTER_LEN,
            "{key:?} was stored inline at {} bytes",
            body.len()
        );
        let pointer = BlobPointer::decode(body)
            .unwrap()
            .unwrap_or_else(|| panic!("{key:?}'s body is not a pointer"));
        assert_eq!(
            pointer.len,
            value.len() as u64,
            "{key:?} names another length"
        );
    }

    let names = blob_files(dir.path());
    assert_eq!(names.len(), 1, "the flush wrote blob files {names:?}");
    let version = db.engine().versions.current();
    assert_eq!(
        version.blob_files.len(),
        1,
        "the version names no blob file"
    );
    let blob = &version.blob_files[0];
    assert_eq!(
        names[0],
        crate::engine::blob::blob_filename(blob.file_number())
    );
    let on_disk = std::fs::metadata(dir.path().join("blobs").join(&names[0]))
        .unwrap()
        .len();
    assert_eq!(blob.len(), on_disk, "the version holds a stale file length");
}

#[test]
fn a_value_as_long_as_a_pointer_is_separated_below_the_threshold() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), separating()).unwrap();
    // Exactly the pointer's width and below the threshold: a reader tells a
    // pointer from an inline value by length alone, so this body has to be a
    // pointer or it would be read back as one.
    let value = vec![b'X'; BLOB_POINTER_LEN];
    db.put(b"k", &value).unwrap();
    db.flush().unwrap();

    let entries = entries(&db);
    let body = body_of(&entries, b"k");
    assert_eq!(body.len(), BLOB_POINTER_LEN, "the body was stored inline");
    let pointer = BlobPointer::decode(body)
        .unwrap()
        .expect("a value as long as a pointer was stored as one");
    assert_eq!(pointer.len, BLOB_POINTER_LEN as u64);
    assert_eq!(blob_files(dir.path()).len(), 1, "no blob file was written");
}

#[test]
fn a_merge_operand_as_long_as_a_pointer_is_separated_too() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(
        dir.path(),
        separating().merge_operator(Some(Arc::new(Append))),
    )
    .unwrap();
    // A merge operand is a body like any other, and a reader resolves it the
    // same way, so the length rule has to hold for it as well: an operand of
    // the pointer's own width left inline would be read back as a pointer.
    let operand = vec![b'O'; BLOB_POINTER_LEN];
    db.merge(b"k", &operand).unwrap();
    db.flush().unwrap();

    let entries = entries(&db);
    let body = body_of(&entries, b"k");
    assert_eq!(
        body.len(),
        BLOB_POINTER_LEN,
        "the operand was stored inline"
    );
    let pointer = BlobPointer::decode(body)
        .unwrap()
        .expect("an operand as long as a pointer was stored as one");
    assert_eq!(pointer.len, operand.len() as u64);
    assert_eq!(blob_files(dir.path()).len(), 1, "no blob file was written");
}

#[test]
fn value_separation_off_writes_no_blob_file() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), Options::default().max_background_compactions(0)).unwrap();
    let large = vec![b'L'; 4096];
    db.put(b"a-large", &large).unwrap();
    db.put(b"b-small", b"inline").unwrap();
    db.flush().unwrap();

    let entries = entries(&db);
    assert_eq!(body_of(&entries, b"a-large"), large.as_slice());
    assert_eq!(body_of(&entries, b"b-small"), b"inline");
    assert!(blob_files(dir.path()).is_empty(), "a blob file was created");
    assert!(
        db.engine().versions.current().blob_files.is_empty(),
        "the version names a blob file"
    );
}

#[test]
fn a_reopen_names_the_blob_file_the_flush_wrote() {
    let dir = tempfile::tempdir().unwrap();
    let written = {
        let db = Db::open(dir.path(), separating()).unwrap();
        db.put(b"k", &vec![7u8; 512]).unwrap();
        db.flush().unwrap();
        db.engine().versions.current().blob_files[0].clone()
    };

    let db = Db::open(dir.path(), Options::default().max_background_compactions(0)).unwrap();
    let version = db.engine().versions.current();
    let blob = version
        .blob_files
        .iter()
        .find(|file| file.file_number() == written.file_number())
        .expect("the replayed manifest does not name the flushed blob file");
    assert_eq!(blob.len(), written.len());
    assert_eq!(blob_files(dir.path()).len(), 1);
}
