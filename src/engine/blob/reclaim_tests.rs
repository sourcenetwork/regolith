//! A blob file no table points into leaves the version, the manifest and the
//! disk, and every value still reachable keeps its bytes.

use std::path::Path;

use super::blob_filename;
use crate::Db;
use crate::Options;
use crate::column_family::{DEFAULT_CF_ID, prefix_key};
use crate::engine::flush::separation_tests::{blob_files, separating};

/// Separating, with a blob file small enough that a few large values make
/// several of them.
fn small_blob_files() -> Options {
    separating().blob_file_size(1024)
}

/// A value large enough to be separated into a blob file of its own.
fn large(fill: u8) -> Vec<u8> {
    vec![fill; 4096]
}

/// The blob file numbers the current version names, ascending.
fn version_blobs(db: &Db) -> Vec<u64> {
    let mut numbers: Vec<u64> = db
        .engine()
        .versions
        .current()
        .blob_files
        .iter()
        .map(|file| file.file_number())
        .collect();
    numbers.sort();
    numbers
}

/// The blob file numbers the tables of the current version point into,
/// ascending and deduplicated.
fn referenced_blobs(db: &Db) -> Vec<u64> {
    let version = db.engine().versions.current();
    let mut numbers: Vec<u64> = version
        .levels
        .iter()
        .flat_map(|level| level.iter())
        .flat_map(|table| table.meta.blob_files.iter().copied())
        .collect();
    numbers.sort();
    numbers.dedup();
    numbers
}

/// Whether any file of the blob directory is `number`'s own or its grave.
fn claimed_on_disk(db_dir: &Path, number: u64) -> bool {
    let live = blob_filename(number);
    blob_files(db_dir)
        .iter()
        .any(|name| name.starts_with(&live))
}

/// The live blob file names of the blob directory, ascending.
fn live_blob_files(db_dir: &Path) -> Vec<String> {
    let mut names: Vec<String> = blob_files(db_dir)
        .into_iter()
        .filter(|name| !name.contains(".removed-"))
        .collect();
    names.sort();
    names
}

/// A scan started before a compaction still reads the values it named, with
/// one open-file slot: the scan holds the version that names the blob files,
/// so the reclamation moves the files aside rather than unlinking them, and
/// each read evicts the handle of the read before it and reopens the file
/// where the reclamation moved it.
#[test]
fn a_snapshot_scan_reads_reclaimed_blob_values_after_its_handles_are_evicted() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), small_blob_files().max_open_files(1)).unwrap();
    let keys: [&[u8]; 4] = [b"a", b"b", b"c", b"d"];
    for (i, key) in keys.iter().enumerate() {
        db.put(key, &large(i as u8 + 1)).unwrap();
    }
    db.flush().unwrap();
    let taken = version_blobs(&db);
    assert_eq!(taken.len(), 4, "the flush wrote {taken:?}");
    // The scan captures the version that names the files. The snapshot is let
    // go, so its sequence is no longer pinned and compaction may drop the
    // entries the scan is about to read.
    let snapshot = db.snapshot();
    let seq = snapshot.sequence();
    let mut scan = db.engine().new_iter_at(seq);
    drop(snapshot);

    for (i, key) in keys.iter().enumerate() {
        db.put(key, &large(i as u8 + 11)).unwrap();
    }
    db.flush().unwrap();
    db.compact_range(None, None).wait().unwrap();

    for number in &taken {
        assert!(
            !referenced_blobs(&db).contains(number),
            "blob file {number} was not reclaimed while the scan read it"
        );
    }
    for (i, key) in keys.iter().enumerate() {
        assert_eq!(&*db.get(key).unwrap().unwrap(), &large(i as u8 + 11)[..]);
    }
    // One slot for every file, so each of these reopens a blob file the
    // reclamation has already renamed away.
    scan.seek(&prefix_key(DEFAULT_CF_ID, keys[0]));
    for (i, key) in keys.iter().enumerate() {
        assert!(scan.valid(), "the scan stopped before {key:?}");
        assert_eq!(scan.key(), Some(prefix_key(DEFAULT_CF_ID, key).as_slice()));
        assert_eq!(scan.value(), Some(&large(i as u8 + 1)[..]));
        scan.next();
    }
    assert!(!scan.valid(), "the scan handed back an extra key");
}

/// An overwrite that a compaction supersedes frees the blob file of the value
/// it replaced: no table points into it, so it leaves the version, the
/// manifest and the disk.
#[test]
fn an_overwritten_value_frees_the_blob_file_it_lived_in() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), small_blob_files()).unwrap();
    db.put(b"a", &large(1)).unwrap();
    db.flush().unwrap();
    let old = version_blobs(&db);
    assert_eq!(old.len(), 1, "the flush wrote {old:?}");
    assert!(claimed_on_disk(dir.path(), old[0]));

    db.put(b"a", &large(2)).unwrap();
    db.flush().unwrap();
    let both = version_blobs(&db);
    assert_eq!(both.len(), 2, "the two tables name {both:?}");
    let live = both.iter().copied().find(|n| *n != old[0]).unwrap();

    db.compact_range(None, None).wait().unwrap();

    assert_eq!(&*db.get(b"a").unwrap().unwrap(), &large(2)[..]);
    assert_eq!(
        version_blobs(&db),
        vec![live],
        "the version still names the blob file nothing points into"
    );
    assert_eq!(referenced_blobs(&db), vec![live]);
    assert!(
        !claimed_on_disk(dir.path(), old[0]),
        "blob file {} outlived the pointer into it",
        old[0]
    );
    assert_eq!(
        live_blob_files(dir.path()),
        vec![blob_filename(live)],
        "the blob directory holds a file no table points into"
    );
}

/// A snapshot reads the values it was taken over after the compaction that
/// superseded them, and the blob file holding them is freed once it drops and
/// the table is rewritten.
#[test]
fn a_snapshot_reads_its_own_values_and_the_file_is_free_once_it_drops() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), small_blob_files()).unwrap();
    db.put(b"a", &large(1)).unwrap();
    db.put(b"b", &large(2)).unwrap();
    db.flush().unwrap();
    let taken = version_blobs(&db);
    assert_eq!(taken.len(), 2, "the flush wrote {taken:?}");
    let snapshot = db.snapshot();

    db.put(b"a", &large(3)).unwrap();
    db.flush().unwrap();
    db.compact_range(None, None).wait().unwrap();

    assert_eq!(&*snapshot.get(b"a").unwrap().unwrap(), &large(1)[..]);
    assert_eq!(&*snapshot.get(b"b").unwrap().unwrap(), &large(2)[..]);
    assert_eq!(&*db.get(b"a").unwrap().unwrap(), &large(3)[..]);
    assert_eq!(&*db.get(b"b").unwrap().unwrap(), &large(2)[..]);
    // The superseded value is still in the table for the snapshot's stripe,
    // so its file is still one a table points into.
    for number in &taken {
        assert!(
            referenced_blobs(&db).contains(number),
            "blob file {number} left the version while a snapshot read it"
        );
    }

    drop(snapshot);
    // Rewriting the table the stale entries live in is what drops the stripe
    // no snapshot reads, and with it the pointer into the file.
    db.put(b"b", b"inline").unwrap();
    db.flush().unwrap();
    db.compact_range(None, None).wait().unwrap();

    assert_eq!(&*db.get(b"a").unwrap().unwrap(), &large(3)[..]);
    assert_eq!(&*db.get(b"b").unwrap().unwrap(), b"inline");
    let version_now = version_blobs(&db);
    assert_eq!(referenced_blobs(&db), version_now);
    assert_eq!(
        live_blob_files(dir.path()).len(),
        version_now.len(),
        "the blob directory and the version disagree on the live files"
    );
    // With no snapshot left, the compaction drops the stale entries, and with
    // them the last pointer into the files they lived in.
    for number in &taken {
        assert!(
            !version_now.contains(number) && !claimed_on_disk(dir.path(), *number),
            "blob file {number} outlived the last pointer into it"
        );
    }
}

/// A reopen after a reclamation reads every live value and names exactly the
/// blob files its tables point into.
#[test]
fn a_reopen_after_a_reclamation_names_exactly_the_referenced_files() {
    let dir = tempfile::tempdir().unwrap();
    let live = {
        let db = Db::open(dir.path(), small_blob_files()).unwrap();
        db.put(b"a", &large(1)).unwrap();
        db.put(b"b", &large(2)).unwrap();
        db.flush().unwrap();
        db.put(b"a", &large(3)).unwrap();
        db.flush().unwrap();
        db.compact_range(None, None).wait().unwrap();
        let live = version_blobs(&db);
        assert_eq!(live.len(), 2, "the version names {live:?}");
        live
    };

    let db = Db::open(dir.path(), small_blob_files()).unwrap();
    assert_eq!(&*db.get(b"a").unwrap().unwrap(), &large(3)[..]);
    assert_eq!(&*db.get(b"b").unwrap().unwrap(), &large(2)[..]);
    assert_eq!(version_blobs(&db), live);
    assert_eq!(referenced_blobs(&db), live);
    assert_eq!(
        live_blob_files(dir.path()),
        live.iter().map(|n| blob_filename(*n)).collect::<Vec<_>>()
    );
}

/// A compaction drops the table that pointed into two blob files: the one
/// nothing points into any more goes, and the one a surviving table points
/// into stays.
#[test]
fn a_file_still_pointed_into_survives_the_compaction_that_drops_a_table() {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(dir.path(), small_blob_files()).unwrap();
    db.put(b"a", &large(1)).unwrap();
    db.put(b"b", &large(2)).unwrap();
    db.flush().unwrap();
    let first = version_blobs(&db);
    assert_eq!(first.len(), 2, "one flush wrote {first:?}");

    db.put(b"a", &large(3)).unwrap();
    db.flush().unwrap();
    db.compact_range(None, None).wait().unwrap();

    let referenced = referenced_blobs(&db);
    assert_eq!(
        referenced.len(),
        2,
        "the output does not point into both surviving files: {referenced:?}"
    );
    let kept = version_blobs(&db);
    assert_eq!(kept, referenced);
    // The first flush's file holding the overwritten value is the one the
    // compaction dropped; the other holds a value that is still live.
    let dropped: Vec<u64> = first
        .iter()
        .copied()
        .filter(|number| !kept.contains(number))
        .collect();
    assert_eq!(dropped.len(), 1, "the compaction dropped {dropped:?}");
    assert!(!claimed_on_disk(dir.path(), dropped[0]));
    for number in first.iter().filter(|number| kept.contains(number)) {
        assert!(
            claimed_on_disk(dir.path(), *number),
            "blob file {number} went while a table still pointed into it"
        );
    }
    assert_eq!(&*db.get(b"a").unwrap().unwrap(), &large(3)[..]);
    assert_eq!(&*db.get(b"b").unwrap().unwrap(), &large(2)[..]);
}
