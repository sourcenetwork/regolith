//! Forward full scans over keys rewritten V times, in a flushed table with
//! a warm and a cold block cache, and in the memtable. Timing only, no
//! assertions on time:
//!
//!   cargo test --release --test skip_versions_bench -- --ignored --nocapture
//!
//! Reproducing a comparison against main: build two worktrees (`main` and
//! the branch), each with its own `CARGO_TARGET_DIR`, and run the two
//! release test binaries interleaved on one pinned CPU, with nothing else
//! building on the machine. For example on Linux, after
//! `cargo test --release --test skip_versions_bench --no-run` in each tree:
//!
//!   for i in 1 2 3; do
//!     taskset -c 4 <main-binary> --ignored --nocapture
//!     taskset -c 4 <branch-binary> --ignored --nocapture
//!   done
//!
//! Every sample of every row is printed, with min, median and max in
//! milliseconds; compare the medians of the two binaries.

use std::time::{Duration, Instant};

use regolith::{Db, Options};

fn build(dir: &std::path::Path, keys: usize, versions: usize, cache: usize, flush: bool) -> Db {
    let db = Db::open(
        dir,
        Options::default()
            .max_background_compactions(0)
            .block_cache_size(cache),
    )
    .unwrap();
    for v in 0..versions {
        for k in 0..keys {
            db.put(
                format!("key{k:08}").as_bytes(),
                format!("value-{v:04}-{k:08}-padpadpadpad").as_bytes(),
            )
            .unwrap();
        }
    }
    if flush {
        db.flush().unwrap();
    }
    db
}

fn scan(db: &Db) -> (usize, Duration) {
    let t = Instant::now();
    let mut it = db.iter();
    it.seek_to_first();
    let mut n = 0;
    while it.valid() {
        n += 1;
        it.next();
    }
    it.status().unwrap();
    (n, t.elapsed())
}

fn ms(d: Duration) -> f64 {
    d.as_secs_f64() * 1e3
}

#[test]
#[ignore = "timing benchmark"]
fn skip_versions_bench() {
    for &(label, keys, versions, cache, flush) in &[
        ("sst warm  v=1 ", 20_000usize, 1usize, 256 << 20, true),
        ("sst warm  v=9 ", 20_000, 9, 256 << 20, true),
        ("sst warm  v=12", 20_000, 12, 256 << 20, true),
        ("sst warm  v=32", 10_000, 32, 256 << 20, true),
        ("sst cold  v=12", 20_000, 12, 64 << 10, true),
        ("sst cold  v=32", 10_000, 32, 64 << 10, true),
        ("mem       v=2 ", 5_000, 2, 256 << 20, false),
        ("mem       v=3 ", 5_000, 3, 256 << 20, false),
        ("mem       v=4 ", 5_000, 4, 256 << 20, false),
        ("mem       v=5 ", 5_000, 5, 256 << 20, false),
        ("mem       v=6 ", 5_000, 6, 256 << 20, false),
        ("mem       v=7 ", 5_000, 7, 256 << 20, false),
        ("mem       v=8 ", 5_000, 8, 256 << 20, false),
        ("mem       v=12", 5_000, 12, 256 << 20, false),
        ("mem       v=1000", 100, 1_000, 256 << 20, false),
    ] {
        let dir = tempfile::tempdir().unwrap();
        let db = build(dir.path(), keys, versions, cache, flush);
        let _ = scan(&db);
        let mut samples = Vec::with_capacity(7);
        for _ in 0..7 {
            let (n, d) = scan(&db);
            assert_eq!(n, keys);
            samples.push(d);
        }
        let mut sorted = samples.clone();
        sorted.sort();
        let min = sorted[0];
        let median = sorted[sorted.len() / 2];
        let max = sorted[sorted.len() - 1];
        let printed: Vec<String> = samples.iter().map(|&d| format!("{:.3}", ms(d))).collect();
        println!(
            "BENCH {label}: min {:>9.3} ms  median {:>9.3} ms  max {:>9.3} ms  samples [{}]",
            ms(min),
            ms(median),
            ms(max),
            printed.join(", ")
        );
    }
}
