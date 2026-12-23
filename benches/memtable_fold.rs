//! A hot key's memtable operands, read with the memtable folding them and
//! without (#323).
//!
//! One key is merged `OPERANDS` times and left in the active memtable, so
//! every operand is a memtable entry and no flush or compaction runs. A point
//! get and a scan crossing the key are timed on two databases that differ only
//! in [`Options::memtable_merge_fold`]: the unfolded one pays every operand on
//! every read, the folded one pays at most one run of them.
//!
//! The scan is over `SCAN_KEYS` keys, `HOT_KEYS` of them carrying the merged
//! operands, so its cost is the scan's own plus the collapse of each hot key.
//! Both databases are warmed with the same reads first, because a fold is
//! recorded by a point read and never by a write or a scan: the folded
//! database has one fold over the run each read walked, and the unfolded one
//! has none and pays every operand, as it always did. Every hot key is warmed,
//! or the scan would cross the hot keys that never folded and pay their
//! operands on both. The scan's saving is therefore only available after
//! point gets have folded the keys: without those gets a scan records nothing
//! and costs the same folded or not.
//!
//! Run it with `cargo bench --bench memtable_fold`.

use std::hint::black_box;
use std::num::NonZeroUsize;
use std::sync::Arc;
use std::time::Instant;

use regolith::{Db, MergeOperator, Options};

/// The operands stacked on each hot key.
const OPERANDS: usize = 10_000;
/// The keys a scan crosses.
const SCAN_KEYS: usize = 1_000;
/// How many of them carry the merged operands.
const HOT_KEYS: usize = 10;
/// The fold's length for the folded database.
const FOLD_OPERANDS: usize = 16;
/// Reads per timing round.
const READS: usize = 200;
/// Scans per timing round.
const SCANS: usize = 10;
/// Rounds per measurement; the fastest is reported, to shed scheduler noise.
const ROUNDS: usize = 5;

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

fn key(i: usize) -> Vec<u8> {
    format!("hot/{i:05}").into_bytes()
}

/// A database with `HOT_KEYS` hot keys each merged `OPERANDS` times, folding
/// every `fold` operands or not at all.
fn build(fold: Option<usize>) -> (Db, tempfile::TempDir) {
    let dir = tempfile::tempdir().unwrap();
    let db = Db::open(
        dir.path(),
        Options::default()
            .merge_operator(Some(Arc::new(Sum)))
            .memtable_merge_fold(fold.and_then(NonZeroUsize::new))
            // Nothing may flush or compact: every operand must stay in the
            // memtable, which is where the fold is.
            .write_buffer_size(512 * 1024 * 1024)
            .max_background_compactions(0),
    )
    .unwrap();
    for i in 0..HOT_KEYS {
        db.put(&key(i), &0u64.to_be_bytes()).unwrap();
        for _ in 0..OPERANDS {
            db.merge(&key(i), &1u64.to_be_bytes()).unwrap();
        }
    }
    // The cold keys a scan crosses, all under one key in key order.
    for i in HOT_KEYS..SCAN_KEYS {
        db.put(&key(i), &0u64.to_be_bytes()).unwrap();
    }
    (db, dir)
}

/// The fastest of `ROUNDS` runs of `body`, in microseconds.
fn fastest(mut body: impl FnMut()) -> f64 {
    let mut best = f64::INFINITY;
    for _ in 0..ROUNDS {
        let started = Instant::now();
        body();
        best = best.min(started.elapsed().as_secs_f64() * 1e6);
    }
    best
}

fn point_get(db: &Db) -> f64 {
    let key = key(0);
    fastest(|| {
        for _ in 0..READS {
            black_box(db.get(black_box(&key)).unwrap());
        }
    }) / READS as f64
}

fn scan(db: &Db) -> f64 {
    fastest(|| {
        for _ in 0..SCANS {
            let snapshot = db.snapshot();
            let mut iter = snapshot.iter();
            iter.seek_to_first();
            while iter.valid() {
                black_box(iter.value());
                iter.next();
            }
        }
    }) / SCANS as f64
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
    assert_eq!(read(&unfolded), Some(expected), "the unfolded sum");
    assert_eq!(read(&folded), Some(expected), "the folded sum");

    println!(
        "{:>12} {:>16} {:>16} {:>10}",
        "operands", "point get", "scan 1000/10", "key"
    );
    for (name, db) in [("unfolded", &unfolded), ("folded", &folded)] {
        println!(
            "{:>12} {:>13.2} µs {:>13.2} µs {:>10}",
            OPERANDS,
            point_get(db),
            scan(db),
            name
        );
    }
}
