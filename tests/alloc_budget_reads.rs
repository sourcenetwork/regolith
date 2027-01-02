//! Allocation budgets for the read path, enforced as tests.
//!
//! A global allocator is process-wide, so these gates live in their own
//! test binary. Counters are thread-local: each case measures only the
//! allocations the measuring thread makes, which is exactly the per-op
//! cost a caller pays. Background compaction allocates on its own
//! thread and is deliberately not counted.
//!
//! Each case reports two numbers. `harness` keys are built with
//! `format!("key{:08}", i)` per operation, matching the shape of the
//! recorded baseline (so the harness's own 1 allocation per op is
//! included in both); `prebuilt` keys are hoisted out of the loop, so
//! that column is regolith's own cost with nothing added.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;

use regolith::{Db, Options};
use tempfile::TempDir;

thread_local! {
    /// Const-initialized and `Drop`-free, so the allocator hook can
    /// touch it without lazy initialization allocating re-entrantly.
    static ALLOCS: Cell<u64> = const { Cell::new(0) };
    static BYTES: Cell<u64> = const { Cell::new(0) };
}

struct Counting;

// SAFETY: every method forwards to `System` unchanged; the counters are
// thread-local `Cell<u64>` updates that cannot allocate or unwind.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCS.try_with(|c| c.set(c.get() + 1));
        let _ = BYTES.try_with(|c| c.set(c.get() + layout.size() as u64));
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let _ = ALLOCS.try_with(|c| c.set(c.get() + 1));
        let _ = BYTES.try_with(|c| c.set(c.get() + new_size as u64));
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static ALLOCATOR: Counting = Counting;

/// Allocations and bytes attributed to one measured region.
#[derive(Clone, Copy)]
struct Counts {
    allocs: u64,
    bytes: u64,
}

impl Counts {
    fn per_op(self, ops: u64) -> (f64, f64) {
        (
            self.allocs as f64 / ops as f64,
            self.bytes as f64 / ops as f64,
        )
    }
}

fn measure<R>(f: impl FnOnce() -> R) -> (R, Counts) {
    ALLOCS.with(|c| c.set(0));
    BYTES.with(|c| c.set(0));
    let out = f();
    let counts = Counts {
        allocs: ALLOCS.with(|c| c.get()),
        bytes: BYTES.with(|c| c.get()),
    };
    (out, counts)
}

const OPS: usize = 20_000;
const VALUE_LEN: usize = 256;

fn key_at(i: usize) -> String {
    format!("key{:08}", i)
}

fn missing_key_at(i: usize) -> String {
    format!("nope{:08}", i)
}

/// A database holding `OPS` keys with 256-byte values, plus the temp
/// directory keeping it alive.
struct Fixture {
    db: Db,
    _dir: TempDir,
}

fn fill(flush_to_sstables: bool) -> Fixture {
    let dir = TempDir::new().expect("tempdir");
    let opts = Options::default()
        // Comfortably larger than the whole data set so the warm case
        // is genuinely warm and eviction never re-reads a block.
        .block_cache_size(256 * 1024 * 1024);
    let db = Db::open(dir.path(), opts).expect("open");
    let value = vec![b'v'; VALUE_LEN];
    for i in 0..OPS {
        db.put(key_at(i).as_bytes(), &value).expect("put");
    }
    if flush_to_sstables {
        db.compact_range(None, None).wait().expect("compact");
    }
    Fixture { db, _dir: dir }
}

/// Report a case and assert its budget. Printed with `--nocapture`.
fn report(case: &str, counts: Counts, ops: u64, budget: f64) {
    let (allocs, bytes) = counts.per_op(ops);
    println!("{case:<44} {allocs:>6.2} allocs/op {bytes:>8.1} B/op  (budget <= {budget})");
    assert!(
        allocs <= budget,
        "{case}: {allocs:.2} allocs/op exceeds the budget of {budget}"
    );
}

/// Report a case whose cost is a fixed number of bytes per op rather than a
/// count: a blob read allocates its value, so the bytes column is the cost.
fn report_bytes(case: &str, counts: Counts, ops: u64, budget: f64) {
    let (allocs, bytes) = counts.per_op(ops);
    println!("{case:<44} {allocs:>6.2} allocs/op {bytes:>8.1} B/op  (budget <= {budget})");
    assert!(
        bytes <= budget,
        "{case}: {bytes:.1} B/op exceeds the budget of {budget}"
    );
}

#[test]
fn get_from_warm_sstable_is_within_budget() {
    let f = fill(true);
    let keys: Vec<String> = (0..OPS).map(key_at).collect();
    // Warm every block into the cache before measuring.
    for k in &keys {
        assert!(f.db.get(k.as_bytes()).expect("get").is_some());
    }

    let (_, harness) = measure(|| {
        for i in 0..OPS {
            let got = f.db.get(key_at(i).as_bytes()).expect("get");
            assert!(got.is_some());
        }
    });
    report("get, warm SSTable (format! key)", harness, OPS as u64, 3.0);

    let (_, prebuilt) = measure(|| {
        for k in &keys {
            let got = f.db.get(k.as_bytes()).expect("get");
            assert!(got.is_some());
        }
    });
    report(
        "get, warm SSTable (prebuilt key)",
        prebuilt,
        OPS as u64,
        3.0,
    );
}

#[test]
fn get_slice_from_warm_sstable_is_within_budget() {
    let f = fill(true);
    let keys: Vec<String> = (0..OPS).map(key_at).collect();
    for k in &keys {
        assert!(f.db.get_slice(k.as_bytes()).expect("get_slice").is_some());
    }

    let (_, prebuilt) = measure(|| {
        for k in &keys {
            let got = f.db.get_slice(k.as_bytes()).expect("get_slice");
            assert_eq!(got.expect("present").len(), VALUE_LEN);
        }
    });
    report("get_slice, warm SSTable", prebuilt, OPS as u64, 1.0);
}

#[test]
fn get_from_memtable_is_within_budget() {
    let f = fill(false);
    let keys: Vec<String> = (0..OPS).map(key_at).collect();

    let (_, harness) = measure(|| {
        for i in 0..OPS {
            assert!(f.db.get(key_at(i).as_bytes()).expect("get").is_some());
        }
    });
    report("get, memtable (format! key)", harness, OPS as u64, 3.0);

    let (_, prebuilt) = measure(|| {
        for k in &keys {
            assert!(f.db.get(k.as_bytes()).expect("get").is_some());
        }
    });
    report("get, memtable (prebuilt key)", prebuilt, OPS as u64, 3.0);
}

#[test]
fn get_miss_is_within_budget() {
    let f = fill(true);
    let keys: Vec<String> = (0..OPS).map(missing_key_at).collect();
    for k in &keys {
        assert!(f.db.get(k.as_bytes()).expect("get").is_none());
    }

    let (_, harness) = measure(|| {
        for i in 0..OPS {
            assert!(
                f.db.get(missing_key_at(i).as_bytes())
                    .expect("get")
                    .is_none()
            );
        }
    });
    report("get, miss (format! key)", harness, OPS as u64, 2.0);

    let (_, prebuilt) = measure(|| {
        for k in &keys {
            assert!(f.db.get(k.as_bytes()).expect("get").is_none());
        }
    });
    report("get, miss (prebuilt key)", prebuilt, OPS as u64, 2.0);

    let (_, slice) = measure(|| {
        for k in &keys {
            assert!(f.db.get_slice(k.as_bytes()).expect("get_slice").is_none());
        }
    });
    report("get_slice, miss (prebuilt key)", slice, OPS as u64, 1.0);
}

#[test]
fn has_and_get_size_are_within_budget() {
    let f = fill(true);
    let keys: Vec<String> = (0..OPS).map(key_at).collect();
    let missing: Vec<String> = (0..OPS).map(missing_key_at).collect();
    for k in &keys {
        assert!(f.db.has(k.as_bytes()).expect("has"));
    }

    let (_, has_hit) = measure(|| {
        for k in &keys {
            assert!(f.db.has(k.as_bytes()).expect("has"));
        }
    });
    report("has, warm SSTable hit", has_hit, OPS as u64, 1.0);

    let (_, has_miss) = measure(|| {
        for k in &missing {
            assert!(!f.db.has(k.as_bytes()).expect("has"));
        }
    });
    report("has, miss", has_miss, OPS as u64, 1.0);

    let (_, size) = measure(|| {
        for k in &keys {
            assert_eq!(
                f.db.get_size(k.as_bytes()).expect("get_size"),
                Some(VALUE_LEN)
            );
        }
    });
    report("get_size, warm SSTable hit", size, OPS as u64, 1.0);
}

#[test]
fn iterator_step_is_within_budget() {
    let f = fill(true);

    // Warm the block cache with one full pass.
    let mut warm = f.db.iter();
    warm.seek_to_first();
    let mut seen = 0usize;
    while warm.valid() {
        seen += 1;
        warm.next();
    }
    drop(warm);
    assert_eq!(seen, OPS);

    let (steps, counts) = measure(|| {
        let mut it = f.db.iter();
        it.seek_to_first();
        let mut steps = 0u64;
        while it.valid() {
            // Touch both halves so the compiler cannot elide the read.
            assert!(!it.key().expect("key").is_empty());
            assert_eq!(it.value().expect("value").len(), VALUE_LEN);
            steps += 1;
            it.next();
        }
        steps
    });
    assert_eq!(steps, OPS as u64);
    report("iterator step, SSTable", counts, steps, 1.0);
}

#[test]
fn iterator_step_over_memtable_is_within_budget() {
    let f = fill(false);

    let mut warm = f.db.iter();
    warm.seek_to_first();
    while warm.valid() {
        warm.next();
    }
    drop(warm);

    let (steps, counts) = measure(|| {
        let mut it = f.db.iter();
        it.seek_to_first();
        let mut steps = 0u64;
        while it.valid() {
            assert!(!it.key().expect("key").is_empty());
            assert_eq!(it.value().expect("value").len(), VALUE_LEN);
            steps += 1;
            it.next();
        }
        steps
    });
    assert_eq!(steps, OPS as u64);
    report("iterator step, memtable", counts, steps, 1.0);
}

// ---- separated values -------------------------------------------------------
//
// A separated value is read from a blob file rather than from a cached block,
// so its cost is the blob read: the buffers it allocates and the bytes it
// copies. Fewer keys than the inline cases, because every one of them is a
// device read, and the block cache is still large enough that the tables
// themselves never miss.

const VSEP_OPS: usize = 1_000;
const VSEP_VALUE_LEN: usize = 4096;
/// Every value of this length and up goes to a blob file, so every case here
/// resolves a pointer.
const VSEP_THRESHOLD: usize = 64;

fn vsep_fill() -> Fixture {
    let dir = TempDir::new().expect("tempdir");
    let opts = Options::default()
        .block_cache_size(256 * 1024 * 1024)
        .value_separation(true)
        .value_separation_threshold(VSEP_THRESHOLD);
    let db = Db::open(dir.path(), opts).expect("open");
    let value = vec![b'v'; VSEP_VALUE_LEN];
    for i in 0..VSEP_OPS {
        db.put(key_at(i).as_bytes(), &value).expect("put");
    }
    db.compact_range(None, None).wait().expect("compact");
    Fixture { db, _dir: dir }
}

fn vsep_keys() -> Vec<String> {
    (0..VSEP_OPS).map(key_at).collect()
}

#[test]
fn get_of_a_separated_value_is_within_budget() {
    let f = vsep_fill();
    let keys = vsep_keys();
    for k in &keys {
        assert_eq!(
            f.db.get(k.as_bytes()).expect("get").expect("present").len(),
            VSEP_VALUE_LEN
        );
    }

    let (_, counts) = measure(|| {
        for k in &keys {
            let got = f.db.get(k.as_bytes()).expect("get");
            assert_eq!(got.expect("present").len(), VSEP_VALUE_LEN);
        }
    });
    report("get, separated value", counts, VSEP_OPS as u64, 2.5);
    // The value and the `Arc` header that keeps it alive, nothing else.
    report_bytes("get, separated value", counts, VSEP_OPS as u64, 4500.0);
}

#[test]
fn get_slice_of_a_separated_value_is_within_budget() {
    let f = vsep_fill();
    let keys = vsep_keys();
    for k in &keys {
        assert_eq!(
            f.db.get_slice(k.as_bytes())
                .expect("get_slice")
                .expect("present")
                .len(),
            VSEP_VALUE_LEN
        );
    }

    let (_, counts) = measure(|| {
        for k in &keys {
            let got = f.db.get_slice(k.as_bytes()).expect("get_slice");
            assert_eq!(got.expect("present").len(), VSEP_VALUE_LEN);
        }
    });
    report("get_slice, separated value", counts, VSEP_OPS as u64, 2.5);
    report_bytes(
        "get_slice, separated value",
        counts,
        VSEP_OPS as u64,
        4500.0,
    );
}

#[test]
fn has_and_get_size_of_a_separated_value_are_within_budget() {
    let f = vsep_fill();
    let keys = vsep_keys();
    for k in &keys {
        assert!(f.db.has(k.as_bytes()).expect("has"));
    }

    let (_, size) = measure(|| {
        for k in &keys {
            assert_eq!(
                f.db.get_size(k.as_bytes()).expect("get_size"),
                Some(VSEP_VALUE_LEN)
            );
        }
    });
    // A length-only read asks the record's header, never its bytes.
    report("get_size, separated value", size, VSEP_OPS as u64, 0.5);
    // A length-only read touches the record's header, never its value.
    report_bytes("get_size, separated value", size, VSEP_OPS as u64, 64.0);

    let (_, has) = measure(|| {
        for k in &keys {
            assert!(f.db.has(k.as_bytes()).expect("has"));
        }
    });
    report("has, separated value", has, VSEP_OPS as u64, 0.5);
}

#[test]
fn multi_get_of_separated_values_is_within_budget() {
    let f = vsep_fill();
    let keys = vsep_keys();
    let refs: Vec<&[u8]> = keys.iter().map(|k| k.as_bytes()).collect();

    let (_, counts) = measure(|| {
        let got = f.db.multi_get(&refs).expect("multi_get");
        assert_eq!(got.len(), VSEP_OPS);
        for value in &got {
            assert_eq!(value.as_ref().expect("present").len(), VSEP_VALUE_LEN);
        }
    });
    report("multi_get, separated values", counts, VSEP_OPS as u64, 7.0);
    report_bytes(
        "multi_get, separated values",
        counts,
        VSEP_OPS as u64,
        9000.0,
    );
}

#[test]
fn forward_scan_over_separated_values_is_within_budget() {
    let f = vsep_fill();

    // Warm the block cache with one full pass.
    let mut warm = f.db.iter();
    warm.seek_to_first();
    while warm.valid() {
        warm.next();
    }
    drop(warm);

    let (steps, counts) = measure(|| {
        let mut it = f.db.iter();
        it.seek_to_first();
        let mut steps = 0u64;
        while it.valid() {
            assert_eq!(it.value().expect("value").len(), VSEP_VALUE_LEN);
            steps += 1;
            it.next();
        }
        it.status().expect("scan status");
        steps
    });
    assert_eq!(steps, VSEP_OPS as u64);
    report("forward scan, separated values", counts, steps, 2.5);
    report_bytes("forward scan, separated values", counts, steps, 4500.0);
}

/// A forward scan that never asks for a value still reads every record,
/// because resolution is eager. This pins that cost so making the read lazy
/// shows up here, and the budgets drop to zero with it.
#[test]
fn key_only_forward_scan_reads_every_record() {
    let f = vsep_fill();

    let mut warm = f.db.iter();
    warm.seek_to_first();
    while warm.valid() {
        warm.next();
    }
    drop(warm);

    let (steps, counts) = measure(|| {
        let mut it = f.db.iter();
        it.seek_to_first();
        let mut steps = 0u64;
        while it.valid() {
            assert!(!it.key().expect("key").is_empty());
            steps += 1;
            it.next();
        }
        it.status().expect("scan status");
        steps
    });
    assert_eq!(steps, VSEP_OPS as u64);
    report(
        "forward scan, separated values, keys only",
        counts,
        steps,
        2.5,
    );
    report_bytes(
        "forward scan, separated values, keys only",
        counts,
        steps,
        4500.0,
    );
}

#[test]
fn reverse_scan_over_separated_values_is_within_budget() {
    let f = vsep_fill();

    let mut warm = f.db.iter();
    warm.seek_to_last();
    while warm.valid() {
        warm.prev();
    }
    drop(warm);

    let (steps, counts) = measure(|| {
        let mut it = f.db.iter();
        it.seek_to_last();
        let mut steps = 0u64;
        while it.valid() {
            assert_eq!(it.value().expect("value").len(), VSEP_VALUE_LEN);
            steps += 1;
            it.prev();
        }
        it.status().expect("scan status");
        steps
    });
    assert_eq!(steps, VSEP_OPS as u64);
    report("reverse scan, separated values", counts, steps, 4.5);
    report_bytes("reverse scan, separated values", counts, steps, 4600.0);
}

/// Versions per key in the rewritten-key cases: more than the iterator's
/// sequential steps before it skips, so a forward step over the memtable takes the
/// skip path. A flushed key's versions live only in a table, where the
/// iterator steps them one at a time as before; that case checks the step
/// still allocates nothing.
const VERSIONS: usize = 12;

/// `OPS / VERSIONS` keys, each written `VERSIONS` times, left in the
/// memtable or flushed (not compacted, so the table keeps every version).
fn fill_rewritten(flush: bool) -> (Fixture, usize) {
    let dir = TempDir::new().expect("tempdir");
    let opts = Options::default()
        .block_cache_size(256 * 1024 * 1024)
        .max_background_compactions(0);
    let db = Db::open(dir.path(), opts).expect("open");
    let value = vec![b'v'; VALUE_LEN];
    let keys = OPS / VERSIONS;
    for _ in 0..VERSIONS {
        for i in 0..keys {
            db.put(key_at(i).as_bytes(), &value).expect("put");
        }
    }
    if flush {
        db.flush().expect("flush");
    }
    (Fixture { db, _dir: dir }, keys)
}

fn rewritten_step_budget(flush: bool, case: &str) {
    let (f, keys) = fill_rewritten(flush);
    let scan = || {
        let mut it = f.db.iter();
        it.seek_to_first();
        let mut steps = 0u64;
        while it.valid() {
            assert!(!it.key().expect("key").is_empty());
            assert_eq!(it.value().expect("value").len(), VALUE_LEN);
            steps += 1;
            it.next();
        }
        it.status().expect("status");
        steps
    };
    assert_eq!(scan(), keys as u64);
    let (steps, counts) = measure(scan);
    assert_eq!(steps, keys as u64);
    report(case, counts, steps, 1.0);
}

#[test]
fn iterator_step_over_rewritten_memtable_keys_is_within_budget() {
    rewritten_step_budget(false, "iterator step, memtable, 12 versions");
}

#[test]
fn iterator_step_over_rewritten_table_keys_is_within_budget() {
    rewritten_step_budget(true, "iterator step, SSTable, 12 versions");
}

/// A merge operator that sums one `u64` a merge and ignores any base, so a
/// fold over a run is a `u64` whatever the key's value is.
struct Sum;

impl regolith::MergeOperator for Sum {
    fn name(&self) -> &'static str {
        "sum"
    }

    fn full_merge(&self, _key: &[u8], base: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
        let _ = base;
        let mut total = 0u64;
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

/// `OPS` keys, `HOT` of them carrying `FOLD_OPERANDS` merged operands each:
/// more than a fold covers, so the first read folds the run and every later
/// one steps over it. All of it stays in the memtable.
const FOLD_OPERANDS: usize = 16;

fn fill_folded() -> Fixture {
    let dir = TempDir::new().expect("tempdir");
    let opts = Options::default()
        .merge_operator(Some(std::sync::Arc::new(Sum)))
        .memtable_merge_fold(std::num::NonZeroUsize::new(FOLD_OPERANDS))
        .block_cache_size(256 * 1024 * 1024);
    let db = Db::open(dir.path(), opts).expect("open");
    let value = vec![b'v'; VALUE_LEN];
    for i in 0..OPS {
        db.put(key_at(i).as_bytes(), &value).expect("put");
        // The hottest keys get a run a fold covers and then some.
        if i % 64 == 0 {
            for _ in 0..(FOLD_OPERANDS + 4) {
                db.merge(key_at(i).as_bytes(), &1u64.to_be_bytes())
                    .expect("merge");
            }
        }
    }
    Fixture { db, _dir: dir }
}

#[test]
fn get_of_a_folded_key_is_within_budget() {
    let f = fill_folded();
    let hot: Vec<String> = (0..OPS).step_by(64).map(key_at).collect();
    // The first read walks the run and records its fold; the ones after it
    // step over the operands.
    for k in &hot {
        assert!(f.db.get(k.as_bytes()).expect("get").is_some());
    }
    let (_, prebuilt) = measure(|| {
        for k in &hot {
            assert!(f.db.get(k.as_bytes()).expect("get").is_some());
        }
    });
    report(
        "get, memtable, folded hot key",
        prebuilt,
        hot.len() as u64,
        3.0,
    );

    let cold: Vec<String> = (1..OPS).step_by(64).map(key_at).collect();
    let (_, cold_hit) = measure(|| {
        for k in &cold {
            assert!(f.db.get(k.as_bytes()).expect("get").is_some());
        }
    });
    report(
        "get, memtable, cold key beside folds",
        cold_hit,
        cold.len() as u64,
        3.0,
    );
}

#[test]
fn iterator_step_over_a_folded_memtable_is_within_budget() {
    let f = fill_folded();
    let hot: Vec<String> = (0..OPS).step_by(64).map(key_at).collect();
    // Scans never record folds: only a point read of a long run does. Fold
    // every hot key before measuring, and check the memtable really holds
    // folds, so an unfolded cursor cannot pass this test by walking operands.
    assert_eq!(
        f.db.get_int_property("regolith.memtable-folds"),
        Some(0),
        "the fixture must start with no fold recorded"
    );
    for k in &hot {
        assert!(f.db.get(k.as_bytes()).expect("get").is_some());
    }
    let folds = f.db.get_int_property("regolith.memtable-folds").unwrap();
    assert!(
        folds >= hot.len() as u64,
        "only {folds} folds were recorded for {} hot keys",
        hot.len()
    );
    let scan = || {
        let mut it = f.db.iter();
        it.seek_to_first();
        let mut steps = 0u64;
        while it.valid() {
            assert!(!it.key().expect("key").is_empty());
            assert!(!it.value().expect("value").is_empty());
            steps += 1;
            it.next();
        }
        it.status().expect("status");
        steps
    };
    let keys = scan();
    assert_eq!(keys, OPS as u64);
    let (steps, counts) = measure(scan);
    assert_eq!(steps, OPS as u64);
    // A served fold is stepped over with no allocation at all; walking the
    // 20 entries under each hot key instead costs about 0.45 allocs/op, so
    // the one-alloc budget the plain scan uses would let a broken cursor
    // pass. Keep this tight enough to require the folded path.
    report(
        "iterator step, memtable, folded hot keys",
        counts,
        steps,
        0.01,
    );
}
