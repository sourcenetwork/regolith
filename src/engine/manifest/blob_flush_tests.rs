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
