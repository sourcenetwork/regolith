//! A process kill at every durable step of a flush that separates values (#320, write half).
//!
//! A recovered value is checked through the read path, which resolves a pointer to the bytes it
//! names (`vsep::check_recovered`), and every blob file left on disk is walked whole. Linux
//! only: the fault shim is an `LD_PRELOAD` interposer.
#![cfg(target_os = "linux")]

mod common;
#[path = "common/vsep.rs"]
mod vsep;

use common::fault;
use regolith::Db;
use tempfile::TempDir;
use vsep::Stage;

#[test]
fn crash_child() {
    fault::child_entrypoint(vsep::dispatch);
}

/// Kill at `cut`, reopen, and hold the database to the contract.
fn kill_and_reopen(cut: &vsep::Cut) {
    let tmp = TempDir::new().unwrap();
    let db_dir = tmp.path().join("db");
    let out = vsep::run_cut(vsep::WORKLOAD, &db_dir, cut);
    let db = Db::open(&db_dir, vsep::reopen_options()).unwrap_or_else(|e| {
        panic!(
            "{}: the database refuses to open after a kill: {e}",
            cut.name
        )
    });
    // Counted before anything else runs: a close flushes a full memtable and adds a table.
    let tables = db
        .get_int_property("regolith.num-files-at-level0")
        .expect("the property exists");
    let (_, files) = vsep::check_recovered(&db, &db_dir, &vsep::history(), &out.acked());
    let blob = db_dir.join("blobs").join(vsep::blob_name(cut.blob));
    if cut.stage >= Stage::Written {
        // A kill keeps what reached the page cache, so a written batch is replayed.
        assert!(
            tables >= 1,
            "{}: the flush's batch is in the manifest yet no table is open",
            cut.name
        );
        assert!(
            files.contains(&cut.blob),
            "{}: the published blob file {} was swept",
            cut.name,
            cut.blob
        );
    } else {
        // The values themselves are already checked above, through the read path.
        assert!(
            !blob.exists(),
            "{}: the open-time sweep left the unpublished blob file {}",
            cut.name,
            cut.blob
        );
    }
    db.close().unwrap();
}

#[test]
fn a_kill_at_each_step_of_the_first_blob_files_flush_keeps_every_acknowledged_write() {
    let journal = vsep::clean_journal();
    for cut in vsep::blob_cuts(&journal, 0) {
        kill_and_reopen(&cut);
    }
}

#[test]
fn a_kill_at_each_step_of_a_second_flush_into_a_new_blob_file_keeps_every_acknowledged_write() {
    let journal = vsep::clean_journal();
    let second = vsep::second_flush_index(&journal);
    for cut in vsep::blob_cuts(&journal, second) {
        kill_and_reopen(&cut);
    }
}

/// The checker is not vacuous: a run nobody killed recovers the whole history, values in several blob files.
#[test]
fn a_clean_run_recovers_every_write_through_its_blob_files() {
    let tmp = TempDir::new().unwrap();
    let db_dir = tmp.path().join("db");
    let out = vsep::clean_run(vsep::WORKLOAD, &db_dir);
    let db = Db::open(&db_dir, vsep::reopen_options()).unwrap();
    let history = vsep::history();
    let (report, files) = vsep::check_recovered(&db, &db_dir, &history, &out.acked());
    assert_eq!(report.k, history.len());
    assert!(
        files.len() >= 2,
        "expected values in several blob files, got {files:?}"
    );
    // Nobody cut this run, so every blob file is one the version names and holds whole records.
    for file in &files {
        assert!(
            vsep::walk_blob_file_exact(&db_dir.join("blobs").join(vsep::blob_name(*file))) > 0,
            "blob file {file} holds no record"
        );
    }
}
