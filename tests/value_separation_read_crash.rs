//! Every acknowledged value, separated and inline, reads back byte for byte after a process kill
//! (#324, read half): in a flush, in a compaction that copies pointer tables, and across a reopen
//! with separation off.
//!
//! What can go wrong: a kill between the blob file's sync and the manifest batch publishes a
//! pointer to bytes that were never durable, so a reopened read resolves to garbage or fails with
//! something other than `Error::Corruption`; and a 29-byte inline value read as a pointer. What
//! must hold: every acked write reads back exactly, and a damaged blob file is corruption.
#![cfg(target_os = "linux")]

mod common;
#[path = "common/vsep.rs"]
mod vsep;

use common::fault;
use regolith::{Db, Error};
use tempfile::TempDir;

#[test]
fn crash_child() {
    fault::child_entrypoint(vsep::dispatch);
}

fn all_acked() -> Vec<usize> {
    (0..vsep::OPS).collect()
}

#[test]
fn a_kill_in_a_flush_reads_back_every_value_with_separation_off_and_on() {
    let journal = vsep::clean_journal();
    let second = vsep::second_flush_index(&journal);
    for n in [0, second] {
        for cut in vsep::blob_cuts(&journal, n) {
            let tmp = TempDir::new().unwrap();
            let db_dir = tmp.path().join("db");
            let out = vsep::run_cut(vsep::WORKLOAD, &db_dir, &cut);
            vsep::reopen_both_ways(&db_dir, &vsep::history(), &out.acked());
        }
    }
}

#[test]
fn a_kill_in_a_compaction_copying_pointer_tables_keeps_every_value_readable() {
    let journal = vsep::compact_clean_journal();
    for cut in vsep::compact_cuts(&journal) {
        let tmp = TempDir::new().unwrap();
        let db_dir = tmp.path().join("db");
        vsep::prepare_for_compaction(&db_dir);
        vsep::run_cut(vsep::COMPACT, &db_dir, &cut);
        vsep::reopen_both_ways(&db_dir, &vsep::history(), &all_acked());
        // The compaction the kill interrupted, run to the end over the same tables.
        let db = Db::open(&db_dir, vsep::reopen_options()).unwrap();
        db.compact_range(None, None).wait().unwrap();
        vsep::check_all(&db, &vsep::history(), &all_acked());
        db.close().unwrap();
    }
}

/// A real 29-byte value written with separation off is inline in its table; with separation on a
/// flush cut part way through must neither turn it into a pointer read nor lose the new ones.
#[test]
fn a_29_byte_inline_value_still_reads_as_itself_after_a_cut_mid_flush_with_separation_on() {
    let journal = vsep::tail_clean_journal();
    for cut in vsep::blob_cuts(&journal, 0) {
        let tmp = TempDir::new().unwrap();
        let db_dir = tmp.path().join("db");
        vsep::prepare_inline(&db_dir);
        let out = vsep::run_cut(vsep::TAIL, &db_dir, &cut);
        let mut acked: Vec<usize> = (0..vsep::TAIL_START).collect();
        acked.extend(out.acked());
        vsep::reopen_both_ways(&db_dir, &vsep::history(), &acked);
        let db = Db::open(&db_dir, vsep::reopen_options()).unwrap();
        assert_eq!(
            db.get(&vsep::key(2)).unwrap(),
            Some(vsep::value(2)),
            "{}: the inline 29-byte value changed",
            cut.name
        );
        assert_eq!(vsep::value(2).len(), 29);
        db.close().unwrap();
    }
}

fn first_blob_file(db_dir: &std::path::Path) -> std::path::PathBuf {
    let mut files: Vec<_> = std::fs::read_dir(db_dir.join("blobs"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect();
    files.sort();
    files.remove(0)
}

/// Every key reads as what the history wrote or as `Error::Corruption`; returns how many were corrupt.
fn assert_exact_or_corrupt(db: &Db) -> usize {
    let history = vsep::history();
    let expect = history.state_after(history.len());
    let mut corrupt = 0;
    for op in history.ops() {
        match db.get(&op.key) {
            Ok(got) => assert_eq!(
                got.as_ref(),
                expect.get(&op.key),
                "{:?}",
                String::from_utf8_lossy(&op.key)
            ),
            Err(Error::Corruption(_)) => corrupt += 1,
            Err(other) => panic!("a damaged blob file reported {other}, not corruption"),
        }
    }
    corrupt
}

/// A blob file the manifest names but whose bytes are short: refused as corruption, never other bytes.
#[test]
fn a_truncated_named_blob_file_is_corruption() {
    let tmp = TempDir::new().unwrap();
    let db_dir = tmp.path().join("db");
    vsep::clean_run(vsep::WORKLOAD, &db_dir);
    let file = first_blob_file(&db_dir);
    fault::truncate_at(&file, fault::file_len(&file) - 1);
    match Db::open(&db_dir, vsep::reopen_options()) {
        Err(e) => assert!(
            matches!(e, Error::Corruption(_)),
            "expected corruption, got {e}"
        ),
        Ok(db) => {
            // If a later release lets the open through, every read must still be exact or corrupt.
            assert_exact_or_corrupt(&db);
        }
    }
}

/// A flipped bit inside the first record of a named blob file: its key's read is corruption, and no
/// read anywhere returns bytes other than what was written.
#[test]
fn a_damaged_named_blob_file_reads_as_corruption_never_as_other_bytes() {
    let tmp = TempDir::new().unwrap();
    let db_dir = tmp.path().join("db");
    vsep::clean_run(vsep::WORKLOAD, &db_dir);
    // Offset 40 lies in the first record's value (16-byte header, 14-byte stored key).
    fault::flip_bit(&first_blob_file(&db_dir), 40, 0);
    let db = Db::open(&db_dir, vsep::reopen_options())
        .expect("a flipped bit keeps the length, so the open succeeds");
    assert!(
        assert_exact_or_corrupt(&db) >= 1,
        "no read noticed the damaged record"
    );
}
