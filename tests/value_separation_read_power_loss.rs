//! Every acknowledged value, separated and inline, reads back byte for byte after a power cut
//! (#324, read half): in a flush, in a compaction that copies pointer tables, with a 29-byte real
//! value written before separation was on, and across a reopen with separation off.
//!
//! What can go wrong: a batch that reached the manifest but not the disk survives as a pointer to
//! torn or missing blob bytes, and a torn record read as a shorter value returns another value's
//! bytes. What must hold: every acked write reads back exactly, and a damaged file is corruption.
#![cfg(target_os = "linux")]

mod common;
#[path = "common/vsep.rs"]
mod vsep;

use common::fault;
use regolith::Db;
use tempfile::TempDir;
use vsep::TEARS;

#[test]
fn crash_child() {
    fault::child_entrypoint(vsep::dispatch);
}

fn all_acked() -> Vec<usize> {
    (0..vsep::OPS).collect()
}

#[test]
fn a_power_cut_in_a_flush_reads_back_every_value_with_separation_off_and_on() {
    let journal = vsep::clean_journal();
    let second = vsep::second_flush_index(&journal);
    for n in [0, second] {
        for cut in vsep::blob_cuts(&journal, n) {
            for tear in TEARS {
                let tmp = TempDir::new().unwrap();
                let db_dir = tmp.path().join("db");
                let out = vsep::run_cut(vsep::WORKLOAD, &db_dir, &cut);
                vsep::cut_power(&out, &cut, tear, false);
                vsep::reopen_both_ways(&db_dir, &vsep::history(), &out.acked());
            }
        }
    }
}

#[test]
fn a_power_cut_in_a_compaction_copying_pointer_tables_keeps_every_value_readable() {
    let journal = vsep::compact_clean_journal();
    for cut in vsep::compact_cuts(&journal) {
        for tear in TEARS {
            let tmp = TempDir::new().unwrap();
            let db_dir = tmp.path().join("db");
            vsep::prepare_for_compaction(&db_dir);
            let out = vsep::run_cut(vsep::COMPACT, &db_dir, &cut);
            vsep::cut_power(&out, &cut, tear, false);
            vsep::reopen_both_ways(&db_dir, &vsep::history(), &all_acked());
            let db = Db::open(&db_dir, vsep::reopen_options()).unwrap();
            db.compact_range(None, None).wait().unwrap();
            vsep::check_all(&db, &vsep::history(), &all_acked());
            db.close().unwrap();
        }
    }
}

#[test]
fn a_29_byte_inline_value_still_reads_as_itself_after_a_power_cut_mid_flush_with_separation_on() {
    let journal = vsep::tail_clean_journal();
    for cut in vsep::blob_cuts(&journal, 0) {
        for tear in TEARS {
            let tmp = TempDir::new().unwrap();
            let db_dir = tmp.path().join("db");
            vsep::prepare_inline(&db_dir);
            let out = vsep::run_cut(vsep::TAIL, &db_dir, &cut);
            vsep::cut_power(&out, &cut, tear, false);
            let mut acked: Vec<usize> = (0..vsep::TAIL_START).collect();
            acked.extend(out.acked());
            vsep::reopen_both_ways(&db_dir, &vsep::history(), &acked);
            let db = Db::open(&db_dir, vsep::reopen_options()).unwrap();
            assert_eq!(
                db.get(&vsep::key(2)).unwrap(),
                Some(vsep::value(2)),
                "{}, {tear:?}",
                cut.name
            );
            db.close().unwrap();
        }
    }
}
