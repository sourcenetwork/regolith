//! The workload table for #323: what folding a hot key's memtable operands
//! costs and saves, on this branch and on the #322 base it builds on, with
//! folding on and off.
//!
//! Five workloads, each timed on a fresh database that nothing flushes or
//! compacts, so every operand is a memtable entry and the fold is the only
//! difference:
//!
//! | name | what it measures |
//! |---|---|
//! | scan | a memtable scan over 200k plain keys, no operator |
//! | merges | 400k operands that never reach a fold (distinct keys) |
//! | hot | 128k operands onto hot keys with a 4 KiB base |
//! | puts | 400k puts after one folded key |
//! | gets | 640 gets of a hot key |
//!
//! Run with `cargo bench --bench memtable_fold_table`.

use std::hint::black_box;
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::time::Instant;

use regolith::{Db, MergeOperator, Options};

/// Keys a plain scan crosses.
const SCAN_KEYS: usize = 200_000;
/// Operands that never reach a fold: one per distinct key.
const SPREAD_MERGES: usize = 400_000;
/// Operands onto the hot keys.
const HOT_MERGES: usize = 128_000;
/// The hot key's base: 4 KiB, so a fold carries a real value.
const BASE_BYTES: usize = 4 * 1024;
/// Puts after the fold.
const PUTS: usize = 400_000;
/// Gets of the hot key.
const GETS: usize = 640;
/// Hot keys: four, so each carries a quarter of the operands.
const HOT_KEYS: usize = 4;
/// Rounds per measurement; the fastest is kept.
const ROUNDS: usize = 3;
/// The fold length.
const FOLD_OPERANDS: usize = 16;

struct Sum;

impl MergeOperator for Sum {
    fn name(&self) -> &'static str {
        "sum"
    }

    fn full_merge(&self, _key: &[u8], base: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
        // The total lives in the first eight bytes and the rest of the base
        // is kept, so a fold over a 4 KiB base carries 4 KiB.
        let mut out = base.map_or_else(|| vec![0; 8], <[u8]>::to_vec);
        let mut total = u64::from_be_bytes(out[..8].try_into().unwrap());
        for operand in operands {
            total = total.wrapping_add(u64::from_be_bytes((*operand).try_into().unwrap()));
        }
        out[..8].copy_from_slice(&total.to_be_bytes());
        Some(out)
    }

    fn partial_merge(&self, _key: &[u8], left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
        let left = u64::from_be_bytes(left[..8].try_into().unwrap());
        let right = u64::from_be_bytes(right.try_into().unwrap());
        Some(left.wrapping_add(right).to_be_bytes().to_vec())
    }
}

fn open(fold: bool, operator: bool, buffer: usize) -> (Db, tempfile::TempDir) {
    let dir = tempfile::tempdir().unwrap();
    let mut options = Options::default()
        .write_buffer_size(buffer)
        .max_background_compactions(0);
    if operator {
        options = options.merge_operator(Some(Arc::new(Sum)));
    }
    if fold {
        options = options.memtable_merge_fold(NonZeroUsize::new(FOLD_OPERANDS));
    }
    (Db::open(dir.path(), options).unwrap(), dir)
}

fn key(prefix: &str, i: usize) -> Vec<u8> {
    format!("{prefix}/{i:08}").into_bytes()
}

fn fastest(mut body: impl FnMut()) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..ROUNDS {
        let started = Instant::now();
        body();
        best = best.min(started.elapsed().as_secs_f64() * 1e6);
    }
    best
}

/// The fastest of [`ROUNDS`] runs of `body`, each on a fresh state from
/// `setup`, which is not timed: a write workload must not add versions to
/// the keys an earlier round wrote.
fn fastest_fresh<S>(mut setup: impl FnMut() -> S, mut body: impl FnMut(&S)) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..ROUNDS {
        let state = setup();
        let started = Instant::now();
        body(&state);
        best = best.min(started.elapsed().as_secs_f64() * 1e6);
    }
    best
}

fn scan_plain(fold: bool) -> f64 {
    let (db, _dir) = open(fold, false, 1 << 30);
    for i in 0..SCAN_KEYS {
        db.put(&key("cold", i), b"v").unwrap();
    }
    fastest(|| {
        let snapshot = db.snapshot();
        let mut iter = snapshot.iter();
        iter.seek_to_first();
        let mut seen = 0usize;
        while iter.valid() {
            black_box(iter.value());
            seen += 1;
            iter.next();
        }
        assert_eq!(seen, SCAN_KEYS);
    })
}

fn spread_merges(fold: bool) -> f64 {
    fastest_fresh(
        || open(fold, true, 1 << 30),
        |(db, _dir)| {
            for i in 0..SPREAD_MERGES {
                db.merge(&key("spread", i), &1u64.to_be_bytes()).unwrap();
            }
        },
    )
}

fn hot_merges(fold: bool) -> f64 {
    fastest_fresh(
        || {
            let (db, dir) = open(fold, true, 1 << 30);
            let base = vec![7u8; BASE_BYTES];
            for i in 0..HOT_KEYS {
                db.put(&key("hot", i), &base).unwrap();
            }
            (db, dir)
        },
        |(db, _dir)| {
            for i in 0..HOT_MERGES {
                db.merge(&key("hot", i % HOT_KEYS), &1u64.to_be_bytes())
                    .unwrap();
            }
        },
    )
}

fn puts_after_fold(fold: bool) -> f64 {
    fastest_fresh(
        || {
            let (db, dir) = open(fold, true, 1 << 30);
            let base = vec![7u8; BASE_BYTES];
            db.put(&key("hot", 0), &base).unwrap();
            for _ in 0..FOLD_OPERANDS * 2 {
                db.merge(&key("hot", 0), &1u64.to_be_bytes()).unwrap();
            }
            let folded = db.get(&key("hot", 0)).unwrap().expect("the hot key");
            assert_eq!(folded.len(), BASE_BYTES, "the fold keeps the whole base");
            (db, dir)
        },
        |(db, _dir)| {
            for i in 0..PUTS {
                db.put(&key("cold", i), b"v").unwrap();
            }
        },
    )
}

fn hot_gets(fold: bool) -> f64 {
    let (db, _dir) = open(fold, true, 1 << 30);
    let base = vec![7u8; BASE_BYTES];
    db.put(&key("hot", 0), &base).unwrap();
    for i in 0..HOT_MERGES / HOT_KEYS {
        db.merge(&key("hot", 0), &(i as u64).to_be_bytes()).unwrap();
    }
    let _ = db.get(&key("hot", 0)).unwrap();
    fastest(|| {
        for _ in 0..GETS {
            black_box(db.get(black_box(&key("hot", 0))).unwrap());
        }
    }) / GETS as f64
}

/// One workload row: its name, the run, and the unit its time is printed in.
type Row = (&'static str, fn(bool) -> f64, &'static str);

fn main() {
    let rows: [Row; 5] = [
        ("scan 200k keys, no operator", scan_plain, "ms / scan"),
        ("400k merges, no fold reached", spread_merges, "ms"),
        ("128k merges on 4 hot keys, 4 KiB base", hot_merges, "ms"),
        ("400k puts after one folded key", puts_after_fold, "ms"),
        ("640 gets of a folded hot key", hot_gets, "µs / get"),
    ];
    println!(
        "{:<44} {:>12} {:>12} {:>8}",
        "workload", "folding off", "folding on", "unit"
    );
    for (name, run, unit) in rows {
        let off = run(false);
        let on = run(true);
        let scale = if unit.starts_with("ms") { 1000.0 } else { 1.0 };
        println!(
            "{:<44} {:>12.2} {:>12.2} {:>8}",
            name,
            off / scale,
            on / scale,
            unit
        );
    }
}
