//! A hot key's memtable operands, read with the memtable folding them and
//! without (#323), plus the write and concurrency gates the fold must not
//! move.
//!
//! The shared rows in `common::fold_workload` are run with folding off and on
//! in the same process, interleaved sample by sample, and every sample is
//! printed with its min, median and max and the counters that explain it.
//! They cover:
//!
//! - a point get of a hot key with 10,000 memtable operands;
//! - a scan of 1,000 keys with 10 hot keys;
//! - 16 concurrent readers of one hot key;
//! - 1 writer committing merges;
//! - 64 writers committing merges on their own keys;
//! - 1 writer at Immediate durability.
//!
//! The same shared rows are main-compatible (only public API the base has),
//! so a copy of `common::fold_workload` and a one-line entry point on main
//! runs the same workloads there. Build both binaries, pin them to fixed
//! CPUs with `taskset -c`, and alternate their invocations sample by sample;
//! the printed `sample N` lines and the allowed-CPU header record the pairing.
//!
//! `--mode off|on|both` selects the branch modes, `--row <name>` keeps one
//! row, `--samples <n>` sets the samples per mode, `--rep-ms <ms>` sets the
//! timed-window rows, and `--quick` shrinks the workload for a smoke run.
//!
//! Run it with `cargo bench --bench memtable_fold -- --quick`.

mod common;

use std::num::NonZeroUsize;
use std::sync::Arc;

use regolith::{Options, Statistics, Ticker};

use common::fold_workload::{self, Cli, RowOptions};

/// A sum of one `u64` a write, so the fold's bytes are a value's.
struct Sum;

impl MergeOperator for Sum {
    fn name(&self) -> &'static str {
        "sum"
    }

    fn full_merge(&self, _key: &[u8], base: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
        let mut total = base.map_or(0u64, |base| u64::from_be_bytes(base.try_into().unwrap()));
        for operand in operands {
            total = total.wrapping_add(u64::from_be_bytes((*operand).try_into().unwrap()));
        }
        Some(total.to_be_bytes().to_vec())
    }

    fn partial_merge(&self, _key: &[u8], left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
        let left = u64::from_be_bytes(left.try_into().unwrap());
        let right = u64::from_be_bytes(right.try_into().unwrap());
        Some(left.wrapping_add(right).to_be_bytes().to_vec())
    }
}

/// The branch's fold counters, beside the shared tickers.
fn extra(statistics: &Statistics) -> Vec<(&'static str, u64)> {
    vec![
        ("fold_recorded", statistics.get_ticker(Ticker::FoldRecorded)),
        ("fold_served", statistics.get_ticker(Ticker::FoldServed)),
        ("fold_refused", statistics.get_ticker(Ticker::FoldRefused)),
        (
            "fold_over_budget",
            statistics.get_ticker(Ticker::FoldOverBudget),
        ),
    ]
}

fn main() {
    let (unfolded, _dir) = build(None);
    let (folded, _dir) = build(Some(FOLD_OPERANDS));

    // The reads that fold the hot keys: the same count on both databases, so
    // the only difference the scan is timed under is the folds.
    let warmups = OPERANDS / FOLD_OPERANDS;
    for _ in 0..warmups {
        for i in 0..HOT_KEYS {
            for db in [&unfolded, &folded] {
                let _ = db.get(&key(i)).unwrap();
            }
        }
    }

    let expected = u64::try_from(OPERANDS).unwrap();
    let read = |db: &Db| {
        db.get(&key(0))
            .unwrap()
            .map(|value| u64::from_be_bytes(value.try_into().unwrap()))
    };
    );
    fold_workload::run_selected(&options);
}
