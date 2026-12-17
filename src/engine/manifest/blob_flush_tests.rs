//! A flush's edit batch names the blob file its table points into before the
//! table, which is the order `ValueSeparation.tla` requires: a version names
//! every file a pointer it publishes can reach.

use super::*;
use crate::Db;

#[test]
fn a_flush_names_its_blob_file_before_the_table_that_points_into_it() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(
        dir.path(),
        crate::Options::default()
            .max_background_compactions(0)
            .value_separation(true)
            .value_separation_threshold(64),
    )
    .unwrap();
    db.put(b"k", &vec![7u8; 512]).unwrap();
    db.flush().unwrap();
    let tables: Vec<u64> = db.engine().versions.current().levels[0]
        .iter()
        .map(|table| table.meta.file_id)
        .collect();
    drop(db);

    let data = std::fs::read(dir.path().join("MANIFEST")).unwrap();
    let mut offset = MANIFEST_STAMP_LEN;
    let mut named = Vec::new();
    while let Some(batch) = tail::batch_at(&data, offset) {
        let mut pos = 0;
        let mut blob = None;
        let mut table = None;
        let mut index = 0;
        while let Some(record) = ManifestRecord::decode(batch.records, &mut pos).unwrap() {
            match record {
                ManifestRecord::AddBlobFile { file_number, .. } => {
                    blob = Some((index, file_number))
                }
                ManifestRecord::AddFile { meta, .. } if tables.contains(&meta.file_id) => {
                    table = Some(index)
                }
                _ => {}
            }
            index += 1;
        }
        if let (Some((blob_at, file_number)), Some(table_at)) = (blob, table) {
            assert!(
                blob_at < table_at,
                "the batch added the table at {table_at} before the blob file at {blob_at}"
            );
            named.push(file_number);
        }
        offset = batch.end;
    }
    assert_eq!(
        named.len(),
        1,
        "the batch that added the flushed table named {named:?}"
    );
    assert!(
        dir.path()
            .join("blobs")
            .join(crate::engine::blob::blob_filename(named[0]))
            .exists(),
        "the manifest names a blob file the flush did not write"
    );
}

/// A manifest rewrite rebuilds the image from the live version, so it must
/// carry the blob files that version names: the open-time sweep judges a
/// blob file by the version replay builds, and a rewrite that dropped the
/// `AddBlobFile` records makes every separated value's file look
/// unreferenced and it is unlinked.
#[test]
fn a_manifest_rewrite_keeps_the_blob_files_the_tables_point_into() {
    let dir = tempfile::tempdir().unwrap();
    let options = crate::Options::default()
        .max_background_compactions(0)
        .value_separation(true)
        .value_separation_threshold(64);
    let db = Db::open(dir.path(), options.clone()).unwrap();
    let body = vec![7u8; 512];
    db.put(b"k", &body).unwrap();
    db.flush().unwrap();
    let named: Vec<u64> = db
        .engine()
        .versions
        .current()
        .blob_files
        .iter()
        .map(|file| file.file_number())
        .collect();
    assert_eq!(named.len(), 1, "the flush named {named:?}");
    let blobs = dir.path().join("blobs");
    let path = blobs.join(crate::engine::blob::blob_filename(named[0]));
    assert!(path.exists(), "the flush wrote no blob file");

    // Rewrite the manifest, as a flush past the threshold does.
    db.engine()
        .versions
        .run(|guard| guard.compact_manifest())
        .unwrap();
    let image = std::fs::read(dir.path().join("MANIFEST")).unwrap();
    let mut offset = MANIFEST_STAMP_LEN;
    let mut rewritten = Vec::new();
    while let Some(batch) = tail::batch_at(&image, offset) {
        let mut pos = 0;
        while let Some(record) = ManifestRecord::decode(batch.records, &mut pos).unwrap() {
            if let ManifestRecord::AddBlobFile { file_number, .. } = record {
                rewritten.push(file_number);
            }
        }
        offset = batch.end;
    }
    assert_eq!(
        rewritten, named,
        "the rewritten manifest does not name the blob files the version does"
    );
    drop(db);

    // The reopen sweeps the blob directory against the version replay
    // built, so a rewrite that lost the file costs the separated value its
    // bytes.
    let db = Db::open(dir.path(), options).unwrap();
    assert!(
        path.exists(),
        "the open-time sweep unlinked blob file {} the live table points into",
        named[0]
    );
    // The stored body is the pointer, and the blob file it names still hands
    // back the value this test put.
    let stored = db.get(b"k").unwrap().expect("a flushed key reads back");
    let pointer = crate::engine::blob::pointer::BlobPointer::decode(&stored)
        .expect("the stored body is a pointer");
    assert_eq!(pointer.file_number, named[0]);
    assert_eq!(
        db.engine()
            .versions
            .current()
            .blob_file(pointer.file_number)
            .expect("a live pointer names a file the version keeps")
            .read(
                &crate::column_family::prefix_key(crate::column_family::DEFAULT_CF_ID, b"k"),
                pointer.offset,
                pointer.len,
            )
            .unwrap(),
        body
    );
}
