//! The workload table for #323: what folding a hot key's memtable operands
//! costs and saves, on this branch and on the #322 base it builds on, with
//! folding on and off.
//!
//! The rows are the shared `common::fold_workload` rows, printing every
//! sample with its min, median and max and the counters that explain it:
//!
//! | name | what it measures |
//! |---|---|
//! | point_get | one hot key with 10,000 memtable operands, microseconds/get |
//! | scan | a scan of 1,000 keys with 10 hot keys, milliseconds/scan |
//! | hot_readers | 16 concurrent readers of one hot key, gets/second |
//! | writers_1 | 1 writer committing merges, commits/second |
//! | writers_64 | 64 writers committing merges, commits/second |
//! | immediate | 1 writer at Immediate durability, commits/second |
//!
//! The same shared rows compile against main (they use only public API main
//! has), so interleaved main-vs-branch runs use the same workloads. Build
//! both binaries and run them under `taskset -c` on fixed CPUs, alternating
//! invocations sample by sample.
//!
//! Run with `cargo bench --bench memtable_fold_table`.

mod common;

use std::num::NonZeroUsize;
use std::sync::Arc;

use regolith::{Options, Statistics, Ticker};

use common::fold_workload::{self, Cli, RowOptions};

/// One row's options: the shared baseline plus the fold option under test.
fn open(fold_on: bool, statistics: Arc<Statistics>) -> Options {
    let options = fold_workload::options_with(statistics);
    options.memtable_merge_fold(
        fold_on.then_some(NonZeroUsize::new(fold_workload::FOLD_OPERANDS).unwrap()),
    )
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
    let cli = Cli::parse();
    let modes = fold_workload::select_modes(cli.mode.as_deref());
    fold_workload::print_header("memtable fold table", &cli, Some(cli.rep_ms), &modes);
    let options = RowOptions {
        cli: &cli,
        modes: &modes,
        open: &open,
        extra: &extra,
    };
    fold_workload::run_selected(&options);
}
