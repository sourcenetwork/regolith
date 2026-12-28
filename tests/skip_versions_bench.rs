//! Forward full scans over keys rewritten V times, in a flushed table with
//! a warm and a cold block cache, and in the memtable. Timing only:
//! `cargo test --release --test skip_versions_bench -- --ignored --nocapture`.
//! The memtable rows bracket `MAX_SEQUENTIAL_VERSION_SKIPS` in
//! `src/engine/iterator.rs`.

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
        let mut best = Duration::MAX;
        for _ in 0..7 {
            let (n, d) = scan(&db);
            assert_eq!(n, keys);
            best = best.min(d);
        }
        println!("BENCH {label}: {:>9.3} ms", best.as_secs_f64() * 1e3);
    }
}
