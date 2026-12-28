//! Cost of opening an iterator over a deep LSM tree.
//!
//! The database is built with 50+ files in each of levels 1..=5 and several
//! L0 files, then many short read transactions each open one iterator and
//! read a few keys. Reports the median nanoseconds per open and the
//! allocations per open, without range deletes, with some in the tables, and
//! with one more in the memtable. Then the cost of publishing one table.

mod common;

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::hint::black_box;
use std::process::ExitCode;
use std::sync::atomic::{AtomicBool, Ordering};
use std::time::Instant;

use regolith::{Db, IngestOptions, Options, SstFileWriter};

static COUNTING: AtomicBool = AtomicBool::new(false);

thread_local! {
    static ALLOCS: Cell<u64> = const { Cell::new(0) };
}

fn record() {
    let _ = ALLOCS.try_with(|c| c.set(c.get() + 1));
}

struct Counting;

// SAFETY: every method forwards to `System` unchanged; the counter is a
// thread-local `Cell<u64>` update that cannot allocate or unwind.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            record();
        }
        unsafe { System.alloc(layout) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            record();
        }
        unsafe { System.alloc_zeroed(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        if COUNTING.load(Ordering::Relaxed) {
            record();
        }
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

const LEVELS: usize = 5;
const FILES_PER_LEVEL: usize = 50;
const L0_FILES: usize = 6;

/// 12-digit fixed-width key so lexicographic order matches numeric order.
fn num_key(n: u64) -> Vec<u8> {
    format!("{n:012}").into_bytes()
}

fn opts() -> Options {
    Options::default()
        .max_background_compactions(0)
        .inline_compaction(false)
        .l0_compaction_trigger(1000)
        .level_base_bytes(1 << 50)
        .write_buffer_size(64 * 1024)
        .target_file_size(16 * 1024)
        .block_size(1024)
        .block_cache_size(64 * 1024 * 1024)
        .block_cache_num_shard_bits(0)
}

/// One SSTable with a few keys inside `[lo, hi]`.
fn write_file(
    dir: &std::path::Path,
    name: usize,
    lo: u64,
    hi: u64,
    o: &Options,
) -> std::path::PathBuf {
    let path = dir.join(format!("ingest-{name}.sst"));
    let mut w = SstFileWriter::create(&path, o).unwrap_or_else(|e| panic!("create sst: {e}"));
    let value = [b'v'; 64];
    let span = hi - lo;
    for j in 0..4u64 {
        let k = lo + span * j / 3;
        w.put(&num_key(k), &value)
            .unwrap_or_else(|e| panic!("put sst: {e}"));
    }
    w.finish().unwrap_or_else(|e| panic!("finish sst: {e}"));
    path
}

fn build(tag: &str) -> (common::TempDb, Db) {
    let staging = common::TempDb::new(&format!("{tag}-staging"));
    let o = opts();
    let (tmp, db) = common::open(tag, o.clone());
    let value = [b'v'; 64];

    // Several L0 files, all in the high key range outside every ingested range.
    for f in 0..L0_FILES {
        for j in 0..64u64 {
            let k = 900_000_000_000 + (f as u64) * 1000 + j;
            db.put(&num_key(k), &value)
                .unwrap_or_else(|e| panic!("put: {e}"));
        }
        db.flush().unwrap_or_else(|e| panic!("flush: {e}"));
    }

    // Level 6: one file covering the whole low key range.
    let mut n = 0usize;
    let path = write_file(staging.path(), n, 0, 500_000_000_000, &o);
    n += 1;
    db.ingest_external_files(std::slice::from_ref(&path), IngestOptions::default())
        .wait()
        .unwrap_or_else(|e| panic!("ingest: {e}"));

    // Levels 5 down to 1: each file nests inside the matching file one level
    // below, so placement puts it at the deepest level that does not yet hold
    // a file meeting its range.
    for depth in 0..LEVELS {
        let level = 5 - depth;
        let d5: u64 = 10_000_000_000;
        let stride: u64 = match level {
            5 => 100_000_000,
            4 => 1_000_000,
            3 => 10_000,
            2 => 100,
            _ => 10,
        };
        let mut paths = Vec::with_capacity(FILES_PER_LEVEL);
        for i in 0..FILES_PER_LEVEL {
            let base = (i as u64 + 1) * d5;
            let lo = base;
            let hi = base + stride - 1;
            paths.push(write_file(staging.path(), n, lo, hi, &o));
            n += 1;
        }
        db.ingest_external_files(&paths, IngestOptions::default())
            .wait()
            .unwrap_or_else(|e| panic!("ingest level {level}: {e}"));
    }

    let counts: Vec<u64> = (0..=6)
        .map(|level| {
            db.get_int_property(&format!("regolith.num-files-at-level{level}"))
                .unwrap_or(0)
        })
        .collect();
    for level in 0..=6 {
        let count = counts[level];
        if level == 0 {
            assert!(count >= L0_FILES as u64, "L0 files: {counts:?}");
        } else if level <= LEVELS {
            assert!(
                count >= FILES_PER_LEVEL as u64,
                "level {level} files: {count}"
            );
        }
    }
    (tmp, db)
}

/// Range deletes in every L0 file, away from the keys the scans read.
fn add_table_deletes(db: &Db) {
    for f in 0..L0_FILES as u64 {
        for j in 0..16u64 {
            let start = 800_000_000_000 + f * 1000 + j * 10;
            db.delete_range(&num_key(start), &num_key(start + 5))
                .unwrap_or_else(|e| panic!("delete range: {e}"));
        }
        db.flush().unwrap_or_else(|e| panic!("flush: {e}"));
    }
}

/// Median nanoseconds and allocations of one open with four seeks.
fn measure_opens(name: &str, db: &Db, read_keys: &[Vec<u8>], reps: usize) {
    let one_open = || {
        let snap = db.snapshot();
        let mut it = snap.iter();
        for k in read_keys {
            it.seek(k);
            black_box(it.valid());
        }
        black_box(it.status().is_ok());
    };

    // Warm the block cache and check the iterator sees the ingested keys.
    for _ in 0..32 {
        one_open();
    }
    // Scoped so its snapshot is gone before timing starts.
    {
        let snap = db.snapshot();
        let mut it = snap.iter();
        for k in read_keys {
            it.seek(k);
            assert_eq!(
                it.key(),
                Some(k.as_slice()),
                "seek did not land on {}",
                String::from_utf8_lossy(k)
            );
        }
        assert!(it.status().is_ok(), "the iterator reported an error");
    }

    let mut samples = Vec::with_capacity(reps);
    for _ in 0..reps {
        let started = Instant::now();
        one_open();
        samples.push(started.elapsed().as_secs_f64() * 1e9);
    }
    let ns = common::median(&mut samples);
    let (lo, hi) = common::min_max(&samples);

    ALLOCS.with(|c| c.set(0));
    COUNTING.store(true, Ordering::SeqCst);
    for _ in 0..reps {
        one_open();
    }
    COUNTING.store(false, Ordering::SeqCst);
    let allocs = ALLOCS.with(|c| c.get()) as f64 / reps as f64;

    println!("{name}: {reps} opens, 4 seeks each");
    println!("  median ns/open: {ns:.1} (min {lo:.1}, max {hi:.1})");
    println!("  allocs/open: {allocs:.2}");
}

/// What publishing one new table costs on a database that already holds many:
/// an ingest writes nothing but the table's record.
fn measure_publish(db: &Db, reps: usize) {
    let staging = common::TempDb::new("iter-open-publish");
    let o = opts();
    let paths: Vec<_> = (0..reps as u64)
        .map(|i| {
            let lo = 700_000_000_000 + i * 100;
            write_file(staging.path(), i as usize, lo, lo + 50, &o)
        })
        .collect();
    let mut samples = Vec::with_capacity(reps);
    for path in &paths {
        let started = Instant::now();
        db.ingest_external_files(std::slice::from_ref(path), IngestOptions::default())
            .wait()
            .unwrap_or_else(|e| panic!("ingest: {e}"));
        samples.push(started.elapsed().as_secs_f64() * 1e6);
    }
    let us = common::median(&mut samples);
    let (lo, hi) = common::min_max(&samples);
    println!("publish one table: {reps} ingests");
    println!("  median us/ingest: {us:.1} (min {lo:.1}, max {hi:.1})");
}

fn main() -> ExitCode {
    let quick = common::args().iter().any(|a| a == "--quick");
    let reps = if quick { 500 } else { 5_000 };
    let (_tmp, db) = build("iter-open");

    let read_keys: Vec<Vec<u8>> = (0..4u64)
        .map(|i| num_key((i + 1) * 10_000_000_000))
        .collect();

    measure_opens("no range deletes", &db, &read_keys, reps);
    add_table_deletes(&db);
    measure_opens("range deletes in tables", &db, &read_keys, reps);
    db.delete_range(&num_key(810_000_000_000), &num_key(810_000_000_005))
        .unwrap_or_else(|e| panic!("delete range: {e}"));
    measure_opens("and one in the memtable", &db, &read_keys, reps);
    measure_publish(&db, reps / 10);
    ExitCode::SUCCESS
}
