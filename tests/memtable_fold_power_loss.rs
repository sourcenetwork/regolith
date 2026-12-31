//! Power cuts around a memtable that folds a hot key's merge operands
//! (#323), under the `LD_PRELOAD` shim: a child is killed at an exact WAL
//! write, the directory is rebuilt the way a power cut would leave it, and
//! the database is reopened with folding on.
//!
//! What folding changes for durability is nothing on the write path: a fold
//! is a read-side index over entries that are already in the memtable, so a
//! crash that keeps an entry keeps the operands and a crash that loses one
//! loses them all. What could break it is a fold that outlives its entry
//! across a restart, and the two places a restart could do that are the open
//! that replays the logs and the open that rewrites the recovered memtable
//! into a new log. Each is cut here with a hot key folded before the cut.
//!
//! The yardstick is an unfolded reference: the same script applied to a
//! database with folding off, snapshotted after every write. The recovered
//! state must be one of those snapshots, must cover every write the child
//! acknowledged, and must read the same with folding on as with folding off.
//!
//! # Linux only
//!
//! `LD_PRELOAD` interposition is a glibc mechanism; the file is compiled out
//! elsewhere, like the other shim-backed suites.

#![cfg(target_os = "linux")]

mod common;

use std::collections::BTreeMap;
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::time::Duration;

use common::fault::{
    self, ChildSpec, CrashRun, CutPoint, DieKind, Phase, PowerLossOptions, TearMode, Trigger,
};
use regolith::{Db, DurabilityMode, MergeOperator, Options, WriteOptions};
use tempfile::TempDir;

/// The key the script merges onto, so its run folds once it is read.
const HOT: &[u8] = b"hot";
/// A put the script lands beside the hot key, so the fold has neighbours.
const COLD: &[u8] = b"cold";
/// Writes in the script: enough operands on [`HOT`] for several folds.
const WRITES: usize = 40;
/// The operands a fold covers: small, so the script folds early and often.
const FOLD_OPERANDS: usize = 4;

#[test]
fn crash_child() {
    fault::child_entrypoint(|spec| match &spec.phase {
        Phase::Custom(name) if name == WORKLOAD => workload(spec),
        Phase::Custom(name) if name == OPEN_ONLY => {
            Db::open(&spec.db_path, folding(spec.durability))
                .expect("child: open")
                .close()
                .expect("child: close");
        }
        _ => fault::builtin_workload(spec),
    });
}

const WORKLOAD: &str = "memtable_fold_power_loss";
const OPEN_ONLY: &str = "open_only";

/// A merge operator that sums one `u64` an operand and ignores any base, so
/// the script's every merge is representable by one number.
struct Sum;

impl MergeOperator for Sum {
    fn name(&self) -> &'static str {
        "sum"
    }

    fn full_merge(&self, _key: &[u8], _base: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
        let mut total = 0u64;
        for operand in operands {
            total = total.wrapping_add(u64::from_be_bytes((*operand).try_into().ok()?));
        }
        Some(total.to_be_bytes().to_vec())
    }

    fn partial_merge(&self, _key: &[u8], left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
        let left = u64::from_be_bytes(left.try_into().ok()?);
        let right = u64::from_be_bytes(right.try_into().ok()?);
        Some(left.wrapping_add(right).to_be_bytes().to_vec())
    }
}

/// The options a database is opened with: the sum operator, folding at
/// [`FOLD_OPERANDS`], and everything in one memtable.
fn folding(durability: DurabilityMode) -> Options {
    Options::default()
        .merge_operator(Some(Arc::new(Sum)))
        .memtable_merge_fold(NonZeroUsize::new(FOLD_OPERANDS))
        .durability(durability)
        .write_buffer_size(8 << 20)
}

/// The same, with folding off: the unfolded yardstick.
fn unfolded(durability: DurabilityMode) -> Options {
    Options::default()
        .merge_operator(Some(Arc::new(Sum)))
        .durability(durability)
        .write_buffer_size(8 << 20)
}

/// The script: one write per index, alternating merges onto [`HOT`] with
/// puts beside it, and a range delete over the cold key once.
fn write(db: &Db, index: usize) {
    match index {
        // Every fifth write is a put, so the hot run is not the whole key.
        i if i % 5 == 4 => db.put(COLD, &(i as u64).to_be_bytes()).unwrap(),
        // The range delete hides the cold key, so a fold that crossed it
        // would resurrect a value no read may see.
        23 => db.delete_range(b"c", b"d").unwrap(),
        // The rest merge one number onto the hot key.
        i => db
            .merge_opt(&WriteOptions::sync(), HOT, &(i as u64).to_be_bytes())
            .unwrap(),
    }
}

/// The child: apply the script, acknowledging each write, read the hot key
/// so its run folds, scan everything, and close.
fn workload(spec: &ChildSpec) {
    let db = Db::open(&spec.db_path, folding(spec.durability)).expect("child: open");
    let mut acks = common::fault::acks::Acks::open(&spec.ack_path);
    for index in 0..WRITES {
        write(&db, index);
        acks.ack([index as u64]);
        // A read after every write is what folds the run while it is still
        // short, and is the read a later crash must not have made wrong.
        let _ = db.get(HOT).unwrap();
    }
    // A scan takes the iterator's path over the same folds.
    let scan: Vec<_> = db.iter().into_iter().collect();
    assert!(!scan.is_empty(), "child: the scan must see the keys");
    db.close().expect("child: close");
}

/// Every key and value a database holds, for comparing two of them.
fn state(db: &Db) -> BTreeMap<Vec<u8>, Vec<u8>> {
    db.iter()
        .into_iter()
        .map(|entry| {
            let (key, value) = entry.unwrap();
            (key.to_vec(), value.to_vec())
        })
        .collect()
}

/// The unfolded reference: the state after each prefix of the script.
fn reference_states() -> Vec<BTreeMap<Vec<u8>, Vec<u8>>> {
    let tmp = TempDir::new().unwrap();
    let db = Db::open(tmp.path(), unfolded(DurabilityMode::Immediate)).unwrap();
    let mut states = vec![BTreeMap::new()];
    for index in 0..WRITES {
        write(&db, index);
        states.push(state(&db));
    }
    db.close().unwrap();
    states
}

/// Kill a child running the script at `trigger`, reconstruct the power cut.
fn crash(db: &std::path::Path, trigger: Trigger) -> common::fault::ChildOutcome {
    let spec = ChildSpec::new(Phase::Custom(WORKLOAD.into()), db)
        .durability(DurabilityMode::Immediate)
        .write_buffer_size(8 << 20)
        .ops(WRITES);
    let out = CrashRun::new(spec)
        .trigger(trigger)
        .timeout(Duration::from_secs(180))
        .run();
    out.assert_killed();
    let popts = PowerLossOptions::default().tear(TearMode::Truncate);
    fault::simulate_power_loss_with(&out.spec.db_path, &out.journal, CutPoint::End, &popts);
    out
}

/// Reopen a cut database with folding on and with folding off, and check
/// both read as one snapshot of the reference that covers every write `out`
/// acknowledged. `cut` says which cut this was, for a failure to print.
fn check_recovered(db: &std::path::Path, out: &common::fault::ChildOutcome, cut: &str) {
    let states = reference_states();
    let folded = Db::open(db, folding(DurabilityMode::Immediate)).unwrap();
    // The first read folds the hot key's run, so the scan below is served
    // from a fold; the second open has none and reads the operands.
    let _ = folded.get(HOT).unwrap();
    let seen = state(&folded);
    folded.close().unwrap();
    // The directory lock is held until the handle drops, not until close.
    drop(folded);
    let plain = Db::open(db, unfolded(DurabilityMode::Immediate)).unwrap();
    let expected = state(&plain);
    plain.close().unwrap();
    assert_eq!(
        seen, expected,
        "folding on read a different state than folding off after the cut\n{cut}"
    );
    let acked = out.acked();
    let k = states
        .iter()
        .position(|state| *state == seen)
        .unwrap_or_else(|| {
            panic!(
                "the recovered state is no prefix of the script: neither folding read the \
                 state any prefix of it writes\n{cut}"
            )
        });
    if let Some(last) = acked.iter().max() {
        assert!(
            k > *last,
            "the cut lost write {last}, which the child acknowledged: it recovered prefix \
             {k}\n{cut}"
        );
    }
}

/// A cut at every WAL write of the script: the open replays the surviving
/// log, folds the hot key on the read, and must read the state the unfolded
/// database reads, covering every write the child acknowledged.
#[test]
fn a_cut_at_any_wal_write_leaves_a_state_folds_read_as_the_operands_do() {
    for nth in [1u64, 2, 3, 5, 8, 13, 21, 34] {
        let tmp = TempDir::new().unwrap();
        let db = tmp.path().join("db");
        let out = crash(&db, Trigger::wal_write(nth));
        check_recovered(&db, &out, &format!("WAL write {nth}\n{}", out.journal));
    }
}

/// A cut inside the open that rewrites the recovered memtable into its new
/// log, after the first cut folded the hot key: the rewrite walks the
/// entries and not the folds, so the second recovery must lose nothing the
/// first would have kept, and must read the same state under both.
///
/// The open writes the new log's stamp, then the rewrite, syncs the log and
/// then its directory, and only then retires the old log. It is cut at both
/// ends of those syncs:
///
/// - before the first, so the power cut discards the rewrite and the old log
///   is the only copy;
/// - after the second, so the new log and its name are durable, both logs
///   hold every operand and the next open replays each one twice, which must
///   not count it twice.
#[test]
fn a_cut_inside_the_recovery_rewrite_keeps_the_folded_key_readable() {
    // The log directory's own path has no slash after `wal`, so this counts
    // its sync beside the log's.
    let after_both_syncs = Trigger::Syscall {
        kind: DieKind::Fsync,
        path_contains: "/wal".to_string(),
        nth: 2,
        before: false,
    };
    for (trigger, durable) in [
        (Trigger::before_wal_fsync(1), false),
        (after_both_syncs, true),
    ] {
        let tmp = TempDir::new().unwrap();
        let db = tmp.path().join("db");
        let first = crash(&db, Trigger::wal_write(20));
        let open_only = ChildSpec::new(Phase::Custom(OPEN_ONLY.into()), &db)
            .durability(DurabilityMode::Immediate)
            .write_buffer_size(8 << 20);
        let second = CrashRun::new(open_only)
            .trigger(trigger.clone())
            .timeout(Duration::from_secs(180))
            .run();
        second.assert_killed();
        second.journal.assert_killed_after_recovery_rewrite(durable);
        let mut popts = PowerLossOptions::default().tear(TearMode::Truncate);
        if durable {
            popts = popts.strict_creates();
        }
        fault::simulate_power_loss_with(
            &second.spec.db_path,
            &second.journal,
            CutPoint::End,
            &popts,
        );
        let cut = format!("{trigger:?}\n{}", second.journal);
        let logs = std::fs::read_dir(db.join("wal"))
            .unwrap()
            .filter(|log| log.as_ref().unwrap().metadata().unwrap().len() > 0)
            .count();
        assert_eq!(
            logs,
            if durable { 2 } else { 1 },
            "the wrong number of logs held data after the cut\n{cut}"
        );
        check_recovered(&db, &first, &cut);
    }
}
