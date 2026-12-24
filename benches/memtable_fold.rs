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

/// One row's options: the shared baseline plus the fold option under test.
fn open(fold_on: bool, statistics: Arc<Statistics>) -> Options {
    let options = fold_workload::options_with(statistics);
    options.memtable_merge_fold(
        fold_on.then(|| NonZeroUsize::new(fold_workload::FOLD_OPERANDS).unwrap()),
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
    fold_workload::print_header("memtable fold gates", &cli, Some(cli.rep_ms), &modes);
    let options = RowOptions {
        cli: &cli,
        modes: &modes,
        open: &open,
        extra: &extra,
    };
    fold_workload::run_selected(&options);
}
