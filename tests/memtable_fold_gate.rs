//! The shared memtable fold rows as an ignored test, so the same binary shape
//! builds on main (which has no `memtable_merge_fold` option) and on the
//! branch. Run with `cargo test --release --test memtable_fold_gate -- --ignored --nocapture`;
//! on main the rows run with main's code, on the branch with folding off, and
//! the two can be interleaved on fixed CPUs.
//!
//! Every row prints each sample and its min, median and max, with the tickers
//! and process counters that explain it.

#[path = "../benches/common/mod.rs"]
mod common;

use std::sync::Arc;

use regolith::{Options, Statistics};

use common::fold_workload::{self, Cli, RowOptions};

/// Main's options: the shared baseline, folding not available there.
fn open(_fold_on: bool, statistics: Arc<Statistics>) -> Options {
    fold_workload::options_with(statistics)
}

/// No fold counters on main; the branch bench supplies its own.
fn extra(_statistics: &Statistics) -> Vec<(&'static str, u64)> {
    Vec::new()
}

#[test]
#[ignore = "timing benchmark"]
fn memtable_fold_gate() {
    let cli = Cli::parse();
    let modes = [("main", false)];
    fold_workload::print_header("memtable fold gate", &cli, Some(cli.rep_ms), &modes);
    let options = RowOptions {
        cli: &cli,
        modes: &modes,
        open: &open,
        extra: &extra,
    };
    fold_workload::run_selected(&options);
}
