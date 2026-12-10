//! A power cut at every durable step of a flush that separates values (#320, write half).
//!
//! The rule: a pointer a reopened version can read names bytes that reached the disk. A cut
//! anywhere keeps every acknowledged write (the WAL holds them until the manifest batch is
//! synced); once that batch is synced its blob files and table are part of the database.
#![cfg(target_os = "linux")]

mod common;
#[path = "common/vsep.rs"]
mod vsep;

use common::fault;
use regolith::Db;
use tempfile::TempDir;
use vsep::{Stage, TEARS};

#[test]
fn crash_child() {
    fault::child_entrypoint(vsep::dispatch);
}

fn power_cut(cut: &vsep::Cut, tear: fault::TearMode, strict_creates: bool) {
    let tmp = TempDir::new().unwrap();
    let db_dir = tmp.path().join("db");
    let out = vsep::run_cut(vsep::WORKLOAD, &db_dir, cut);
    let report = vsep::cut_power(&out, tear, strict_creates);
    let db = Db::open(&db_dir, vsep::reopen_options()).unwrap_or_else(|e| {
        panic!(
            "{}, {tear:?}: refuses to open after a power cut: {e}\n{}",
            cut.name,
            report.summary()
        )
    });
    let tables = db
        .get_int_property("regolith.num-files-at-level0")
        .expect("the property exists");
    let (_, files) = vsep::check_recovered(&db, &db_dir, &vsep::history(), &out.acked());
    if cut.stage == Stage::Synced {
        assert!(
            tables >= 1,
            "{}, {tear:?}: the batch was synced, yet no table is open\n{}",
            cut.name,
            report.summary()
        );
        assert!(
            files.contains(&cut.blob),
            "{}, {tear:?}: the batch was synced, yet no pointer reaches blob file {}\n{}",
            cut.name,
            cut.blob,
            report.summary()
        );
    }
    db.close().unwrap();
}

#[test]
fn a_power_cut_at_each_step_of_the_first_blob_files_flush_keeps_every_acknowledged_write() {
    let journal = vsep::clean_journal();
    for cut in vsep::blob_cuts(&journal, 0) {
        for tear in TEARS {
            power_cut(&cut, tear, false);
        }
    }
}

#[test]
fn a_power_cut_at_each_step_of_a_second_flush_into_a_new_blob_file_keeps_every_acknowledged_write()
{
    let journal = vsep::clean_journal();
    let second = vsep::second_flush_index(&journal);
    for cut in vsep::blob_cuts(&journal, second) {
        for tear in TEARS {
            power_cut(&cut, tear, false);
        }
    }
}

/// The blobs directory was fsynced when the file was created, before the batch that names it: a
/// cut that also drops every unsynced blob FILE entry must not lose a published blob file. (The
/// simulator drops files only, never a directory, so that is the whole of what it checks here.)
#[test]
fn a_synced_batch_keeps_its_blob_file_even_when_unsynced_directory_entries_are_dropped() {
    let journal = vsep::clean_journal();
    for cut in vsep::blob_cuts(&journal, 0)
        .into_iter()
        .filter(|c| c.stage == Stage::Synced)
    {
        power_cut(&cut, fault::TearMode::Truncate, true);
    }
}
