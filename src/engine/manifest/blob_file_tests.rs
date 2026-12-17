//! The blob files a version names, from the open's side: replay opens every
//! file the manifest records, a truncated one fails the open rather than
//! reading short later, and a writable open removes the files nothing names
//! while leaving the ones a pointer may still reach.

use std::path::{Path, PathBuf};

use tempfile::TempDir;

use super::tests::make_live_sst;
use super::*;
use crate::engine::blob::pointer::BlobPointer;
use crate::engine::blob::write::BlobWriter;
use crate::engine::blob::{blob_dir_for, blob_filename};

/// One sealed blob file holding one separated value, as the unwired write
/// path will leave it: the file's number, its published size, and the
/// pointer and bytes a reader would resolve.
struct Sealed {
    number: u64,
    size: u64,
    pointer: BlobPointer,
    key: Vec<u8>,
    value: Vec<u8>,
}

/// Seal a blob file `number` under `sst_dir`'s sibling `blobs` directory
/// with one value in it, the way the write path will.
fn seal(sst_dir: &Path, number: u64) -> Sealed {
    let env = crate::env::std_env();
    let dir = blob_dir_for(sst_dir);
    let mut writer = BlobWriter::create_in(&*env, &dir, number, 1 << 20).unwrap();
    let key = b"a-separated-value".to_vec();
    let value = vec![7u8; 8 * 1024];
    let pointer = writer.append(&key, &value).unwrap();
    let size = writer
        .finish(&*env, &dir)
        .unwrap()
        .expect("a file with a record in it is published");
    Sealed {
        number,
        size,
        pointer,
        key,
        value,
    }
}

fn blob_path(sst_dir: &Path, number: u64) -> PathBuf {
    blob_dir_for(sst_dir).join(blob_filename(number))
}

/// A database directory with an empty `sst` directory beside it.
fn database() -> (TempDir, PathBuf) {
    let db = TempDir::new().unwrap();
    let sst_dir = db.path().join("sst");
    std::fs::create_dir_all(&sst_dir).unwrap();
    (db, sst_dir)
}

/// Publish `sealed` as a version member, then close the database again.
fn publish(db: &Path, sst_dir: &Path, sealed: &Sealed, next_file_id: u64) {
    let env = crate::env::std_env();
    let file = BlobReader::open_in(&*env, &blob_dir_for(sst_dir), sealed.number).unwrap();
    let mut vs = VersionSet::open(db, sst_dir).unwrap();
    vs.apply(&[
        VersionEdit::AddBlobFile {
            file,
            size: sealed.size,
        },
        VersionEdit::SetNextFileId(next_file_id),
    ])
    .unwrap();
}

/// Gap 1. The manifest records the file and the reopen has to make it
/// readable again: a version that named no blob file could not resolve a
/// single pointer, and the open's sweep would then delete every one.
#[test]
fn a_reopened_version_names_the_blob_file_it_published() {
    let (db, sst_dir) = database();
    let sealed = seal(&sst_dir, 3);
    publish(db.path(), &sst_dir, &sealed, 10);

    let vs = VersionSet::open(db.path(), &sst_dir).unwrap();
    let version = vs.current();

    let file = version
        .blob_file(sealed.number)
        .expect("the replayed version dropped a file the manifest names");
    assert_eq!(file.file_number(), sealed.number);
    assert_eq!(file.len(), sealed.size);
    assert_eq!(version.blob_files.len(), 1);
    assert_eq!(
        file.read(&sealed.key, sealed.pointer.offset, sealed.pointer.len)
            .unwrap(),
        sealed.value
    );
}

/// A file that shrank after the manifest recorded it is refused at the open:
/// a pointer into the missing tail would otherwise read as damage at the
/// first `get`, long after the crash that caused it.
#[test]
fn a_truncated_blob_file_fails_the_open_rather_than_reading_short() {
    let (db, sst_dir) = database();
    let sealed = seal(&sst_dir, 3);
    publish(db.path(), &sst_dir, &sealed, 10);
    let path = blob_path(&sst_dir, sealed.number);
    std::fs::write(&path, vec![0u8; sealed.size as usize - 1]).unwrap();

    let err = VersionSet::open(db.path(), &sst_dir)
        .err()
        .expect("a truncated blob file must not open");

    assert_eq!(err.kind(), std::io::ErrorKind::InvalidData);
    assert!(
        err.to_string().contains("but it holds"),
        "the error should name both lengths: {err}"
    );
}

/// A file the manifest names but the directory lacks is an error: the
/// version says a live pointer may reference it, so an empty file in its
/// place would turn that pointer into a read of somebody else's bytes.
#[test]
fn a_blob_file_the_manifest_names_but_the_directory_lacks_fails_the_open() {
    let (db, sst_dir) = database();
    let sealed = seal(&sst_dir, 3);
    publish(db.path(), &sst_dir, &sealed, 10);
    std::fs::remove_file(blob_path(&sst_dir, sealed.number)).unwrap();

    assert!(VersionSet::open(db.path(), &sst_dir).is_err());
}

/// Gap 2. A file nothing names is what a crash between `create_in` and the
/// manifest record leaves behind, and it would otherwise hold its id for
/// the life of the database.
#[test]
fn an_open_removes_a_blob_file_the_manifest_does_not_name() {
    let (db, sst_dir) = database();
    let sealed = seal(&sst_dir, 3);
    publish(db.path(), &sst_dir, &sealed, 10);
    let orphan = 5;
    std::fs::write(blob_path(&sst_dir, orphan), vec![0u8; 40]).unwrap();

    let vs = VersionSet::open(db.path(), &sst_dir).unwrap();

    assert!(
        !blob_path(&sst_dir, orphan).exists(),
        "an unreferenced blob file survived the open"
    );
    assert!(
        blob_path(&sst_dir, sealed.number).exists(),
        "the open swept a blob file a version names"
    );
    assert!(vs.current().blob_file(sealed.number).is_some());
}

/// The other direction of the same rule: a file at or above `next_file_id`
/// may belong to an allocation whose record never became durable, so the
/// open keeps it and moves the id past it rather than handing the number
/// out to a table or a log.
#[test]
fn a_blob_file_at_or_above_the_next_file_id_is_kept_and_its_id_is_not_reused() {
    let (db, sst_dir) = database();
    let sealed = seal(&sst_dir, 3);
    publish(db.path(), &sst_dir, &sealed, 10);
    let ahead = 12;
    std::fs::write(blob_path(&sst_dir, ahead), vec![0u8; 8]).unwrap();

    let vs = VersionSet::open(db.path(), &sst_dir).unwrap();

    assert!(
        blob_path(&sst_dir, ahead).exists(),
        "an id at or past next_file_id must be left alone"
    );
    assert_eq!(vs.current().next_file_id, ahead + 1);
}

/// A torn manifest may have lost the record that names a live file, so a
/// replay that did not consume the whole log judges nothing unreferenced.
#[test]
fn a_torn_manifest_keeps_the_unreferenced_blob_file() {
    let (db, sst_dir) = database();
    let sealed = seal(&sst_dir, 3);
    publish(db.path(), &sst_dir, &sealed, 10);
    let orphan = 5;
    std::fs::write(blob_path(&sst_dir, orphan), vec![0u8; 40]).unwrap();
    let manifest = db.path().join("MANIFEST");
    let mut bytes = std::fs::read(&manifest).unwrap();
    bytes.extend_from_slice(&[0xAB; 7]);
    std::fs::write(&manifest, bytes).unwrap();

    let vs = VersionSet::open(db.path(), &sst_dir).unwrap();

    assert!(
        blob_path(&sst_dir, orphan).exists(),
        "a replay that lost records must not judge what is unreferenced"
    );
    assert!(vs.current().blob_file(sealed.number).is_some());
}

/// The table sweep and the blob sweep share one id space: the open's next id
/// is past the highest of either directory, which is what keeps a table and
/// a blob file from ever taking the same number.
#[test]
fn the_next_file_id_is_past_the_highest_id_in_either_directory() {
    let (db, sst_dir) = database();
    let sealed = seal(&sst_dir, 3);
    publish(db.path(), &sst_dir, &sealed, 10);
    let table = make_live_sst(&sst_dir, 20, b"a", b"z");
    {
        let mut vs = VersionSet::open(db.path(), &sst_dir).unwrap();
        vs.apply(&[VersionEdit::AddFile {
            level: 0,
            file: table,
        }])
        .unwrap();
    }

    let vs = VersionSet::open(db.path(), &sst_dir).unwrap();

    assert_eq!(vs.current().next_file_id, 21);
}

#[test]
fn a_rewritten_manifest_still_names_the_blob_files_its_tables_point_into() {
    let dir = tempfile::tempdir().unwrap();
    let db = crate::Db::open(
        dir.path(),
        crate::Options::default()
            .max_background_compactions(0)
            .value_separation(true)
            .value_separation_threshold(64),
    )
    .unwrap();
    let big = vec![9u8; 4096];
    db.put(b"k", &big).unwrap();
    db.flush().unwrap();
    assert_eq!(&*db.get(b"k").unwrap().unwrap(), &big[..]);

    db.engine().force_manifest_rewrite().unwrap();
    assert_eq!(&*db.get(b"k").unwrap().unwrap(), &big[..]);
    drop(db);

    // A rewrite that dropped the `AddBlobFile` records would leave this open
    // naming no file the flushed table's pointer lands in.
    let reopened =
        crate::Db::open(dir.path(), crate::Options::default().value_separation(true)).unwrap();
    assert_eq!(&*reopened.get(b"k").unwrap().unwrap(), &big[..]);
    assert!(
        !reopened.engine().versions.current().blob_files.is_empty(),
        "the reopened version named no blob file"
    );
}
