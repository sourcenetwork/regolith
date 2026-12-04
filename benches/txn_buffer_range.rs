//! Uncommitted range-scan latency in large and small transactions.
//!
//! Measures `TxnCursor::next_page` over a transaction's buffered writes when
//! writes and narrow range scans interleave (forward and reverse), when scans
//! follow a bulk write burst, and when transactions stay below `spill_at`
//! (exercising the zero-allocation inline path). Every sample is printed so
//! interleaved before/after comparisons can inspect full distributions.

mod common;

use std::time::Instant;

use regolith::{IsolationLevel, OptimisticTransactionDb, ScanCheck, ScanDirection, TxnOptions};

fn fmt_key(prefix: &str, i: usize) -> Vec<u8> {
    format!("{prefix}:{i:06}").into_bytes()
}

fn bench_interleaved(db: &OptimisticTransactionDb, dir: ScanDirection, ops: usize) -> f64 {
    let txn = db.begin(&TxnOptions::new().isolation(IsolationLevel::SnapshotIsolation));
    let val64 = vec![b'v'; 64];
    let val32 = vec![b'x'; 32];
    let start = Instant::now();
    let mut hits = 0usize;
    for i in 0..ops {
        txn.put(&fmt_key("doc", i), &val64)
            .unwrap_or_else(|e| panic!("put doc: {e}"));
        txn.put(&fmt_key("idx", i), &val32)
            .unwrap_or_else(|e| panic!("put idx: {e}"));
        let lo = fmt_key("idx", i);
        let hi = fmt_key("idx", i + 1);
        let mut cursor = txn.cursor(Some(&lo), Some(&hi), dir, ScanCheck::Stretch);
        loop {
            let page = cursor
                .next_page(&txn, 64 * 1024)
                .unwrap_or_else(|e| panic!("next_page: {e}"));
            hits += page.entries.len();
            if page.done {
                break;
            }
        }
    }
    let elapsed_ms = start.elapsed().as_secs_f64() * 1e3;
    assert_eq!(hits, ops);
    elapsed_ms
}

fn bench_bulk(db: &OptimisticTransactionDb, ops: usize) -> f64 {
    let txn = db.begin(&TxnOptions::new().isolation(IsolationLevel::SnapshotIsolation));
    let val64 = vec![b'v'; 64];
    let val32 = vec![b'x'; 32];
    let start = Instant::now();
    for i in 0..ops {
        txn.put(&fmt_key("doc", i), &val64)
            .unwrap_or_else(|e| panic!("put doc: {e}"));
        txn.put(&fmt_key("idx", i), &val32)
            .unwrap_or_else(|e| panic!("put idx: {e}"));
    }
    let mut hits = 0usize;
    for i in 0..ops {
        let lo = fmt_key("idx", i);
        let hi = fmt_key("idx", i + 1);
        let mut cursor = txn.cursor(
            Some(&lo),
            Some(&hi),
            ScanDirection::Forward,
            ScanCheck::Stretch,
        );
        loop {
            let page = cursor
                .next_page(&txn, 64 * 1024)
                .unwrap_or_else(|e| panic!("next_page: {e}"));
            hits += page.entries.len();
            if page.done {
                break;
            }
        }
    }
    let elapsed_ms = start.elapsed().as_secs_f64() * 1e3;
    assert_eq!(hits, ops);
    elapsed_ms
}

fn bench_small(db: &OptimisticTransactionDb, txns: usize) -> f64 {
    let val16 = vec![b'v'; 16];
    let lo = fmt_key("k", 2);
    let hi = fmt_key("k", 6);
    let start = Instant::now();
    let mut hits = 0usize;
    for _ in 0..txns {
        let txn = db.begin(&TxnOptions::new().isolation(IsolationLevel::SnapshotIsolation));
        for i in 0..10usize {
            txn.put(&fmt_key("k", i), &val16)
                .unwrap_or_else(|e| panic!("put small: {e}"));
        }
        for _ in 0..10usize {
            let mut cursor = txn.cursor(
                Some(&lo),
                Some(&hi),
                ScanDirection::Forward,
                ScanCheck::Stretch,
            );
            loop {
                let page = cursor
                    .next_page(&txn, 64 * 1024)
                    .unwrap_or_else(|e| panic!("next_page small: {e}"));
                hits += page.entries.len();
                if page.done {
                    break;
                }
            }
        }
    }
    let elapsed_ms = start.elapsed().as_secs_f64() * 1e3;
    assert_eq!(hits, txns * 40);
    elapsed_ms
}

fn run_series<F>(label: &str, reps: usize, mut f: F) -> String
where
    F: FnMut() -> f64,
{
    let _ = f();
    let mut samples = Vec::with_capacity(reps);
    for _ in 0..reps {
        samples.push(f());
    }
    let raw: Vec<String> = samples.iter().map(|s| format!("{s:.3}")).collect();
    let mut sorted = samples;
    let med = common::median(&mut sorted);
    let min = sorted[0];
    let max = sorted[sorted.len() - 1];
    println!(
        "{label:<28} median={med:>7.3} ms  min={min:>7.3}  max={max:>7.3}  samples=[{}]",
        raw.join(", ")
    );
    format!(
        "{{\"workload\":\"{label}\",\"median_ms\":{med:.3},\"min_ms\":{min:.3},\
         \"max_ms\":{max:.3},\"samples_ms\":[{}]}}",
        raw.join(",")
    )
}

fn main() {
    let args = common::args();
    let quick = args.iter().any(|a| a == "--quick" || a == "--test");
    let once = args.iter().any(|a| a == "--once");
    let (ops, small_txns, reps) = if quick {
        (200usize, 100usize, 2usize)
    } else if once {
        (2_000usize, 1_000usize, 1usize)
    } else {
        (2_000usize, 1_000usize, 5usize)
    };

    let tmp = common::TempDb::new("txn-buffer-range");
    let db = OptimisticTransactionDb::open(tmp.path(), common::default_opts())
        .unwrap_or_else(|e| panic!("open: {e}"));

    let rows = [
        run_series("interleaved_fwd", reps, || {
            bench_interleaved(&db, ScanDirection::Forward, ops)
        }),
        run_series("interleaved_rev", reps, || {
            bench_interleaved(&db, ScanDirection::Reverse, ops)
        }),
        run_series("bulk_puts_then_scans", reps, || bench_bulk(&db, ops)),
        run_series("small_txns_inline", reps, || bench_small(&db, small_txns)),
    ];

    common::write_family(
        "txn_buffer_range",
        &format!(
            "{{\"quick\":{quick},\"ops\":{ops},\"small_txns\":{small_txns},\
             \"reps\":{reps},\"rows\":[{}]}}",
            rows.join(",")
        ),
    );
}
