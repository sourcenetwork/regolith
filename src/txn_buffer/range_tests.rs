//! Differential, rollback, and concurrency tests for `TxnBuffer::chains_in_range`.

use core::borrow::Borrow;
use std::ops::Bound;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Barrier};

use proptest::prelude::*;

use super::TxnBuffer;
#[cfg(not(loom))]
use super::range_index::RangeIndex;

#[cfg(not(loom))]
fn assert_send_sync<T>()
where
    T: Send + Sync,
{
}

#[cfg(not(loom))]
#[test]
fn range_index_is_send_and_sync() {
    assert_send_sync::<RangeIndex<Vec<u8>>>();
    assert_send_sync::<kovan::AtomOption<RangeIndex<Vec<u8>>>>();
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum OpVal {
    Put(u32),
    Delete,
    Merge(u32),
}

impl OpVal {
    fn is_terminator(&self) -> bool {
        !matches!(self, Self::Merge(_))
    }
}

/// Reference implementation built directly on the linear `chains_matching` walk.
fn reference_chains_in_range<K, V, Q, F>(
    buffer: &TxnBuffer<K, V>,
    bounds: (Bound<&Q>, Bound<&Q>),
    reverse: bool,
    done: F,
) -> Vec<(K, V)>
where
    K: core::hash::Hash + Eq + Ord + Clone + Send + Sync + Borrow<Q> + 'static,
    V: Clone + Send + Sync + 'static,
    Q: Ord + ?Sized,
    F: Fn(&V) -> bool,
{
    let (start, end) = bounds;
    let mut out = buffer.chains_matching(
        |key| {
            let key = key.borrow();
            let above_start = match start {
                Bound::Included(lo) => key >= lo,
                Bound::Excluded(lo) => key > lo,
                Bound::Unbounded => true,
            };
            let below_end = match end {
                Bound::Included(hi) => key <= hi,
                Bound::Excluded(hi) => key < hi,
                Bound::Unbounded => true,
            };
            above_start && below_end
        },
        done,
    );
    out.sort_by(|a, b| {
        if reverse {
            b.0.cmp(&a.0)
        } else {
            a.0.cmp(&b.0)
        }
    });
    out
}

#[test]
fn small_write_only_and_disabled_buffers_never_allocate_range_index() {
    // Small buffer (len <= spill_at): range scans stay inline.
    let small = TxnBuffer::new(32);
    for key in 0..32usize {
        small.insert(key, key);
    }
    let got = small.chains_in_range((Bound::Included(&5), Bound::Excluded(&10)), false, |_| true);
    assert_eq!(got, vec![(5, 5), (6, 6), (7, 7), (8, 8), (9, 9)]);
    assert!(!small.is_range_indexed());

    // Write-only large buffer: hash spill builds, range index never does.
    let write_only = TxnBuffer::new(32);
    for key in 0..200usize {
        write_only.insert(key, key);
    }
    assert!(write_only.is_indexed());
    assert!(!write_only.is_range_indexed());

    // spill_at == 0 never indexes at all.
    let disabled = TxnBuffer::new(0);
    for key in 0..100usize {
        disabled.insert(key, key);
    }
    let got =
        disabled.chains_in_range((Bound::Included(&10), Bound::Included(&12)), true, |_| true);
    assert_eq!(got, vec![(12, 12), (11, 11), (10, 10)]);
    assert!(!disabled.is_indexed());
    assert!(!disabled.is_range_indexed());

    // Past spill_at, the first range scan builds the range index and drain clears it.
    let mut large = TxnBuffer::new(32);
    for key in 0..64usize {
        large.insert(key, key);
    }
    assert!(!large.is_range_indexed());
    let got = large.chains_in_range((Bound::Included(&1), Bound::Included(&3)), false, |_| true);
    assert_eq!(got, vec![(1, 1), (2, 2), (3, 3)]);
    #[cfg(not(loom))]
    assert!(large.is_range_indexed());
    large.drain();
    assert!(!large.is_range_indexed());
}

#[test]
fn empty_and_inverted_bounds_never_panic() {
    for spill_at in [0, 4] {
        let buffer = TxnBuffer::new(spill_at);
        for key in 0..20usize {
            buffer.insert(key, key);
        }
        let empty_cases = [
            (Bound::Included(&10), Bound::Included(&5)),
            (Bound::Included(&5), Bound::Excluded(&5)),
            (Bound::Excluded(&5), Bound::Included(&5)),
            (Bound::Excluded(&5), Bound::Excluded(&5)),
            (Bound::Excluded(&10), Bound::Excluded(&5)),
            (Bound::Included(&20), Bound::Unbounded),
            (Bound::Unbounded, Bound::Excluded(&0)),
        ];
        for bounds in empty_cases {
            for reverse in [false, true] {
                assert!(
                    buffer.chains_in_range(bounds, reverse, |_| true).is_empty(),
                    "spill_at={spill_at} bounds={bounds:?} reverse={reverse}"
                );
            }
        }
    }
}

#[test]
fn narrow_indexed_range_copies_only_matching_values() {
    struct Counted {
        val: usize,
        copies: Arc<AtomicUsize>,
    }

    impl Clone for Counted {
        fn clone(&self) -> Self {
            self.copies.fetch_add(1, Ordering::Relaxed);
            Self {
                val: self.val,
                copies: Arc::clone(&self.copies),
            }
        }
    }

    #[cfg(not(miri))]
    const COUNT: usize = 1_000;
    #[cfg(miri)]
    const COUNT: usize = 80;
    #[cfg(not(miri))]
    const START: usize = 500;
    #[cfg(miri)]
    const START: usize = 40;

    let copies = Arc::new(AtomicUsize::new(0));
    let buffer = TxnBuffer::new(16);
    for key in 0..COUNT {
        buffer.insert(
            format!("k/{key:04}").into_bytes(),
            Counted {
                val: key,
                copies: Arc::clone(&copies),
            },
        );
    }
    copies.store(0, Ordering::Relaxed);
    let lo = format!("k/{START:04}").into_bytes();
    let hi = format!("k/{:04}", START + 3).into_bytes();
    let got = buffer.chains_in_range(
        (
            Bound::Included(lo.as_slice()),
            Bound::Excluded(hi.as_slice()),
        ),
        false,
        |_| true,
    );
    #[cfg(not(loom))]
    assert!(buffer.is_range_indexed());
    assert_eq!(got.len(), 3);
    assert_eq!(got[0].1.val, START);
    assert_eq!(got[1].1.val, START + 1);
    assert_eq!(got[2].1.val, START + 2);
    assert_eq!(copies.load(Ordering::Relaxed), 3);

    // Misses copy zero values.
    let miss = buffer.chains_in_range(
        (
            Bound::Included(&b"z/0000"[..]),
            Bound::Excluded(&b"z/9999"[..]),
        ),
        true,
        |_| true,
    );
    assert!(miss.is_empty());
    assert_eq!(copies.load(Ordering::Relaxed), 3);
}

#[test]
fn merge_chains_span_pre_spill_post_spill_and_incremental_catch_up() {
    let buffer = TxnBuffer::new(4);
    // Written before spill is built (no `prev` back-links).
    buffer.insert(b"k1".to_vec(), OpVal::Merge(1));
    buffer.insert(b"k1".to_vec(), OpVal::Merge(2));
    buffer.insert(b"k2".to_vec(), OpVal::Put(10));
    buffer.insert(b"k2".to_vec(), OpVal::Merge(11));

    // Push past spill_at = 4 so hash spill seeds.
    for i in 0..10u32 {
        buffer.insert(format!("z{i:02}").into_bytes(), OpVal::Put(i));
    }
    assert!(buffer.is_indexed());

    // First range scan builds the range index.
    let first = buffer.chains_in_range(
        (Bound::Included(&b"k0"[..]), Bound::Excluded(&b"k9"[..])),
        false,
        OpVal::is_terminator,
    );
    #[cfg(not(loom))]
    assert!(buffer.is_range_indexed());
    assert_eq!(
        first,
        vec![
            (b"k1".to_vec(), OpVal::Merge(2)),
            (b"k1".to_vec(), OpVal::Merge(1)),
            (b"k2".to_vec(), OpVal::Merge(11)),
            (b"k2".to_vec(), OpVal::Put(10)),
        ]
    );

    // Add more merges and a terminator after range_index exists (incremental catch-up).
    buffer.insert(b"k1".to_vec(), OpVal::Merge(3));
    buffer.insert(b"k2".to_vec(), OpVal::Delete);
    buffer.insert(b"k2".to_vec(), OpVal::Merge(12));
    buffer.insert(b"k3".to_vec(), OpVal::Merge(20));

    for reverse in [false, true] {
        let bounds = (Bound::Included(&b"k1"[..]), Bound::Included(&b"k3"[..]));
        assert_eq!(
            buffer.chains_in_range(bounds, reverse, OpVal::is_terminator),
            reference_chains_in_range(&buffer, bounds, reverse, OpVal::is_terminator),
            "reverse={reverse}"
        );
    }
}

#[test]
fn savepoint_truncate_above_onto_and_below_covered() {
    let mut buffer = TxnBuffer::new(4);
    // Pre-spill writes (orders 0..4, no back-links).
    buffer.insert(b"a".to_vec(), OpVal::Put(1));
    buffer.insert(b"b".to_vec(), OpVal::Merge(1));
    buffer.insert(b"a".to_vec(), OpVal::Merge(2));
    buffer.insert(b"c".to_vec(), OpVal::Put(1));
    // Post-spill writes (orders 4..7).
    buffer.insert(b"d".to_vec(), OpVal::Put(1));
    buffer.insert(b"a".to_vec(), OpVal::Merge(3));
    buffer.insert(b"b".to_vec(), OpVal::Merge(2));
    assert_eq!(buffer.len(), 7);

    // Scan at len = 7 -> range index covers orders 0..7 (`covered = 7`).
    let check_all = |buf: &TxnBuffer<Vec<u8>, OpVal>| {
        let bounds = (Bound::Unbounded::<&[u8]>, Bound::Unbounded::<&[u8]>);
        for reverse in [false, true] {
            assert_eq!(
                buf.chains_in_range(bounds, reverse, OpVal::is_terminator),
                reference_chains_in_range(buf, bounds, reverse, OpVal::is_terminator),
            );
            assert_eq!(
                buf.chains_in_range(bounds, reverse, |_| false),
                reference_chains_in_range(buf, bounds, reverse, |_| false),
            );
        }
    };
    check_all(&buffer);
    #[cfg(not(loom))]
    assert!(buffer.is_range_indexed());

    // Push 3 unindexed writes (orders 7, 8, 9).
    buffer.insert(b"a".to_vec(), OpVal::Put(99));
    buffer.insert(b"e".to_vec(), OpVal::Put(5));
    buffer.insert(b"f".to_vec(), OpVal::Put(6));
    assert_eq!(buffer.len(), 10);

    // Case 1: truncate strictly ABOVE covered (10 -> 8); snapshot survives.
    buffer.truncate(8);
    assert_eq!(buffer.len(), 8);
    #[cfg(not(loom))]
    assert!(buffer.is_range_indexed());
    check_all(&buffer);

    // Push 2 more unindexed writes (orders 8, 9) without scanning.
    buffer.insert(b"g".to_vec(), OpVal::Put(7));
    buffer.insert(b"h".to_vec(), OpVal::Put(8));
    // Case 2: truncate ONTO exact covered boundary (10 -> 7); snapshot survives.
    buffer.truncate(7);
    assert_eq!(buffer.len(), 7);
    #[cfg(not(loom))]
    assert!(buffer.is_range_indexed());
    check_all(&buffer);

    // Case 3: truncate BELOW covered across post-spill and pre-spill nodes (7 -> 2).
    buffer.truncate(2);
    assert_eq!(buffer.len(), 2);
    assert!(!buffer.is_range_indexed());
    check_all(&buffer);

    // Re-insert past spill_at again and verify catch-up after rollback.
    for i in 0..8u32 {
        buffer.insert(format!("k{i}").into_bytes(), OpVal::Put(i));
    }
    buffer.insert(b"a".to_vec(), OpVal::Merge(50));
    buffer.insert(b"b".to_vec(), OpVal::Merge(51));
    check_all(&buffer);

    // Case 4: truncate_into and restore puts the buffer back identically.
    let all = (Bound::Unbounded::<&[u8]>, Bound::Unbounded::<&[u8]>);
    let before_truncate = buffer.chains_in_range(all, false, OpVal::is_terminator);
    let mut taken = Vec::new();
    buffer.truncate_into(4, |entry| taken.push(entry));
    check_all(&buffer);
    for (k, v) in taken.into_iter().rev() {
        buffer.insert(k, v);
    }
    assert_eq!(
        buffer.chains_in_range(all, false, OpVal::is_terminator),
        before_truncate
    );
    check_all(&buffer);

    // Case 5: truncate all the way to 0, then repopulate.
    buffer.truncate(0);
    assert_eq!(buffer.len(), 0);
    check_all(&buffer);
    for i in 0..10u32 {
        buffer.insert(format!("n{i}").into_bytes(), OpVal::Put(i));
    }
    check_all(&buffer);
}

#[test]
fn large_randomized_differential_with_savepoints_and_merges() {
    // Simple deterministic xorshift64 so the test reproduces identically.
    let mut state: u64 = 0x9E37_79B9_7F4A_7C15;
    let mut next_u64 = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };

    let keys: Vec<Vec<u8>> = (0..64u8)
        .map(|i| format!("ns/{:02}/key_{:02}", i / 8, i).into_bytes())
        .collect();

    #[cfg(not(miri))]
    const STEPS: u32 = 600;
    #[cfg(miri)]
    const STEPS: u32 = 80;
    #[cfg(not(miri))]
    let thresholds = [0usize, 4, 16, 32];
    #[cfg(miri)]
    let thresholds = [0usize, 4, 16];

    for spill_at in thresholds {
        let mut buffer = TxnBuffer::new(spill_at);
        let mut savepoints: Vec<usize> = Vec::new();

        for step in 0..STEPS {
            let pick = next_u64() % 100;
            if pick < 55 {
                let key = keys[(next_u64() as usize) % keys.len()].clone();
                let val = match next_u64() % 3 {
                    0 => OpVal::Put(step),
                    1 => OpVal::Delete,
                    _ => OpVal::Merge(step),
                };
                buffer.insert(key, val);
            } else if pick < 65 {
                savepoints.push(buffer.len());
            } else if pick < 75 {
                if let Some(mark) = savepoints.pop() {
                    buffer.truncate(mark);
                }
            } else if pick < 78 {
                let target = if buffer.len() == 0 {
                    0
                } else {
                    (next_u64() as usize) % (buffer.len() + 1)
                };
                buffer.truncate(target);
                savepoints.retain(|&mark| mark <= target);
            } else {
                // Range scan with varied bounds, directions, and done predicates.
                let a = (next_u64() as usize) % keys.len();
                let b = (next_u64() as usize) % keys.len();
                let start = match next_u64() % 3 {
                    0 => Bound::Unbounded,
                    1 => Bound::Included(keys[a].as_slice()),
                    _ => Bound::Excluded(keys[a].as_slice()),
                };
                let end = match next_u64() % 3 {
                    0 => Bound::Unbounded,
                    1 => Bound::Included(keys[b].as_slice()),
                    _ => Bound::Excluded(keys[b].as_slice()),
                };
                let reverse = (next_u64() & 1) == 1;
                let terminator_only = (next_u64() & 2) == 0;
                let got = if terminator_only {
                    buffer.chains_in_range((start, end), reverse, OpVal::is_terminator)
                } else {
                    buffer.chains_in_range((start, end), reverse, |_| false)
                };
                let want = if terminator_only {
                    reference_chains_in_range(&buffer, (start, end), reverse, OpVal::is_terminator)
                } else {
                    reference_chains_in_range(&buffer, (start, end), reverse, |_| false)
                };
                assert_eq!(
                    got, want,
                    "spill_at={spill_at} step={step} reverse={reverse} start={start:?} end={end:?}"
                );
            }
        }

        // Final full forward and reverse check.
        let all = (Bound::Unbounded::<&[u8]>, Bound::Unbounded::<&[u8]>);
        for reverse in [false, true] {
            assert_eq!(
                buffer.chains_in_range(all, reverse, OpVal::is_terminator),
                reference_chains_in_range(&buffer, all, reverse, OpVal::is_terminator),
            );
        }
    }
}

#[derive(Debug, Clone)]
enum PropOp {
    Put(u8, u32),
    Delete(u8),
    Merge(u8, u32),
    Truncate(usize),
    Scan {
        lo: Option<(u8, bool)>,
        hi: Option<(u8, bool)>,
        reverse: bool,
        stop_at_term: bool,
    },
    Drain,
}

fn prop_ops() -> impl Strategy<Value = Vec<PropOp>> {
    let bound = prop::option::of((0u8..16, any::<bool>()));
    prop::collection::vec(
        prop_oneof![
            5 => (0u8..16, any::<u32>()).prop_map(|(k, v)| PropOp::Put(k, v)),
            2 => (0u8..16).prop_map(PropOp::Delete),
            5 => (0u8..16, any::<u32>()).prop_map(|(k, v)| PropOp::Merge(k, v)),
            3 => (0usize..80).prop_map(PropOp::Truncate),
            6 => (bound.clone(), bound, any::<bool>(), any::<bool>()).prop_map(
                |(lo, hi, reverse, stop_at_term)| PropOp::Scan {
                    lo,
                    hi,
                    reverse,
                    stop_at_term,
                }
            ),
            1 => Just(PropOp::Drain),
        ],
        0..150,
    )
}

proptest! {
    #[test]
    fn chains_in_range_matches_chains_matching_under_arbitrary_ops(
        spill_at in prop_oneof![Just(0usize), Just(1), Just(4), Just(16)],
        ops in prop_ops(),
    ) {
        let mut buffer = TxnBuffer::new(spill_at);
        for op in ops {
            match op {
                PropOp::Put(k, v) => buffer.insert(vec![k], OpVal::Put(v)),
                PropOp::Delete(k) => buffer.insert(vec![k], OpVal::Delete),
                PropOp::Merge(k, v) => buffer.insert(vec![k], OpVal::Merge(v)),
                PropOp::Truncate(len) => buffer.truncate(len),
                PropOp::Drain => {
                    buffer.drain();
                }
                PropOp::Scan { lo, hi, reverse, stop_at_term } => {
                    let lo_vec = lo.map(|(k, inc)| (vec![k], inc));
                    let hi_vec = hi.map(|(k, inc)| (vec![k], inc));
                    let start = match &lo_vec {
                        None => Bound::Unbounded,
                        Some((k, true)) => Bound::Included(k.as_slice()),
                        Some((k, false)) => Bound::Excluded(k.as_slice()),
                    };
                    let end = match &hi_vec {
                        None => Bound::Unbounded,
                        Some((k, true)) => Bound::Included(k.as_slice()),
                        Some((k, false)) => Bound::Excluded(k.as_slice()),
                    };
                    let got = if stop_at_term {
                        buffer.chains_in_range((start, end), reverse, OpVal::is_terminator)
                    } else {
                        buffer.chains_in_range((start, end), reverse, |_| false)
                    };
                    let want = if stop_at_term {
                        reference_chains_in_range(&buffer, (start, end), reverse, OpVal::is_terminator)
                    } else {
                        reference_chains_in_range(&buffer, (start, end), reverse, |_| false)
                    };
                    prop_assert_eq!(got, want);
                }
            }
        }
    }
}

#[test]
fn concurrent_writers_and_range_scanners_stay_consistent() {
    #[cfg(not(miri))]
    const WRITERS: usize = 3;
    #[cfg(miri)]
    const WRITERS: usize = 2;
    #[cfg(not(miri))]
    const READERS: usize = 3;
    #[cfg(miri)]
    const READERS: usize = 2;
    #[cfg(not(miri))]
    const WRITES_PER_THREAD: usize = 150;
    #[cfg(miri)]
    const WRITES_PER_THREAD: usize = 25;

    for spill_at in [2usize, 16] {
        let buffer = TxnBuffer::<usize, (usize, usize)>::new(spill_at);
        // Seed a completed in-range key before concurrency starts so every
        // overlapping reader scan can verify completed-write visibility live.
        buffer.insert(5, (usize::MAX, 0));
        let start = Barrier::new(WRITERS + READERS);
        let writers_done = AtomicUsize::new(0);

        struct DoneGuard<'a>(&'a AtomicUsize);
        impl Drop for DoneGuard<'_> {
            fn drop(&mut self) {
                self.0.fetch_add(1, Ordering::Release);
            }
        }

        std::thread::scope(|scope| {
            for writer in 0..WRITERS {
                let (buffer, start, writers_done) = (&buffer, &start, &writers_done);
                scope.spawn(move || {
                    let _done = DoneGuard(writers_done);
                    start.wait();
                    for step in 0..WRITES_PER_THREAD {
                        // Mix contested keys (0..8) with unique keys.
                        buffer.insert(step % 8, (writer, step));
                        buffer.insert(100 + writer * WRITES_PER_THREAD + step, (writer, step));
                    }
                });
            }

            for reader in 0..READERS {
                let (buffer, start, writers_done) = (&buffer, &start, &writers_done);
                scope.spawn(move || {
                    start.wait();
                    let mut scans = 0usize;
                    loop {
                        let done_before = writers_done.load(Ordering::Acquire) >= WRITERS;
                        let reverse = ((reader + scans) & 1) == 1;
                        let lo = (scans * 3) % 20;
                        let hi = lo + 40;
                        let rows = buffer.chains_in_range(
                            (Bound::Included(&lo), Bound::Excluded(&hi)),
                            reverse,
                            |_| true,
                        );
                        // With `done = |_| true`, keys must be strictly ordered and in range.
                        for (key, _) in &rows {
                            assert!(*key >= lo && *key < hi);
                        }
                        for pair in rows.windows(2) {
                            if reverse {
                                assert!(pair[0].0 > pair[1].0);
                            } else {
                                assert!(pair[0].0 < pair[1].0);
                            }
                        }
                        // Also exercise full-chain scans on contested keys and
                        // verify the pre-seeded completed key 5 is always seen.
                        let contested = buffer.chains_in_range(
                            (Bound::Included(&0), Bound::Excluded(&8)),
                            reverse,
                            |_| false,
                        );
                        assert!(
                            contested
                                .iter()
                                .any(|(k, v)| *k == 5 && *v == (usize::MAX, 0))
                        );
                        for pair in contested.windows(2) {
                            if reverse {
                                assert!(pair[0].0 >= pair[1].0);
                            } else {
                                assert!(pair[0].0 <= pair[1].0);
                            }
                        }
                        scans += 1;
                        if done_before {
                            break;
                        }
                    }
                });
            }
        });

        assert_eq!(buffer.len(), 1 + WRITERS * WRITES_PER_THREAD * 2);
        #[cfg(not(loom))]
        assert!(buffer.is_range_indexed());

        // Once all writers finish, `chains_in_range` must match `chains_matching`
        // across every bound and direction, including full chains on contested keys.
        let bounds_list = [
            (Bound::Unbounded, Bound::Unbounded),
            (Bound::Included(&0), Bound::Excluded(&8)),
            (Bound::Included(&100), Bound::Included(&300)),
            (Bound::Excluded(&5), Bound::Excluded(&250)),
        ];
        for bounds in bounds_list {
            for reverse in [false, true] {
                assert_eq!(
                    buffer.chains_in_range(bounds, reverse, |_| true),
                    reference_chains_in_range(&buffer, bounds, reverse, |_| true),
                );
                assert_eq!(
                    buffer.chains_in_range(bounds, reverse, |_| false),
                    reference_chains_in_range(&buffer, bounds, reverse, |_| false),
                );
            }
        }
    }
}

#[test]
fn truncate_into_panic_in_callback_leaves_buffer_valid_without_double_free() {
    let mut buffer = TxnBuffer::new(2);
    for key in 0..6u32 {
        buffer.insert(key, key);
    }
    let _ = buffer.chains_in_range((Bound::Unbounded, Bound::Unbounded), false, |_| true);
    #[cfg(not(loom))]
    assert!(buffer.is_range_indexed());

    let mut seen = 0usize;
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        buffer.truncate_into(0, |_| {
            seen += 1;
            if seen == 2 {
                panic!("callback panic");
            }
        });
    }));
    assert!(res.is_err());
    assert_eq!(buffer.len(), 4);
    assert_eq!(
        buffer.chains_in_range((Bound::Unbounded, Bound::Unbounded), false, |_| true),
        vec![(0, 0), (1, 1), (2, 2), (3, 3)]
    );
}

#[cfg(not(loom))]
#[test]
fn rebuild_panic_on_key_clone_releases_gate_and_preserves_index() {
    use core::cmp::Ordering as CmpOrdering;
    use core::hash::{Hash, Hasher};
    use std::sync::atomic::AtomicBool;

    #[derive(Debug)]
    struct FallibleKey {
        id: u32,
        fail_clone: Arc<AtomicBool>,
    }

    impl PartialEq for FallibleKey {
        fn eq(&self, other: &Self) -> bool {
            self.id == other.id
        }
    }

    impl Eq for FallibleKey {}

    impl PartialOrd for FallibleKey {
        fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
            Some(self.cmp(other))
        }
    }

    impl Ord for FallibleKey {
        fn cmp(&self, other: &Self) -> CmpOrdering {
            self.id.cmp(&other.id)
        }
    }

    impl Hash for FallibleKey {
        fn hash<H>(&self, state: &mut H)
        where
            H: Hasher,
        {
            self.id.hash(state);
        }
    }

    impl Clone for FallibleKey {
        fn clone(&self) -> Self {
            if self.id == 10 && self.fail_clone.swap(false, Ordering::AcqRel) {
                panic!("clone failed during rebuild");
            }
            Self {
                id: self.id,
                fail_clone: Arc::clone(&self.fail_clone),
            }
        }
    }

    let fail_clone = Arc::new(AtomicBool::new(false));
    let key = |id| FallibleKey {
        id,
        fail_clone: Arc::clone(&fail_clone),
    };

    let mut buffer = TxnBuffer::new(2);
    for id in 0..4u32 {
        buffer.insert(key(id), id);
    }
    let _ = buffer.chains_in_range((Bound::Unbounded, Bound::Unbounded), false, |_| true);
    assert!(buffer.is_range_indexed());
    assert_eq!(buffer.range_covered_for_test(), 4);

    // Push past REBUILD_DELTA above covered; make cloning one of the new keys
    // panic during the rebuild and confirm `RebuildGuard` releases cleanly.
    for id in 10..45u32 {
        buffer.insert(key(id), id);
    }
    fail_clone.store(true, Ordering::Release);

    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        buffer.chains_in_range((Bound::Unbounded, Bound::Unbounded), false, |_| true)
    }));
    assert!(res.is_err());

    // Subsequent scan must advance coverage (proving the rebuild gate was released)
    // and truncate back to the pre-panic mark must leave exact surviving entries.
    let all = buffer.chains_in_range((Bound::Unbounded, Bound::Unbounded), false, |_| true);
    assert_eq!(all.len(), 39);
    assert_eq!(buffer.range_covered_for_test(), 39);
    buffer.truncate(4);
    let rows = buffer.chains_in_range((Bound::Unbounded, Bound::Unbounded), false, |_| true);
    let ids: Vec<u32> = rows.into_iter().map(|(k, _)| k.id).collect();
    assert_eq!(ids, vec![0, 1, 2, 3]);
}

#[test]
fn reentrant_done_callback_succeeds_without_deadlock() {
    let buffer = TxnBuffer::new(2);
    for key in 0..8usize {
        buffer.insert(key, key);
    }
    // Lock-free kovan reads allow nested `chains_in_range` calls inside `done`.
    let outer = buffer.chains_in_range((Bound::Included(&2), Bound::Included(&5)), false, |v| {
        if *v == 3 {
            let inner =
                buffer.chains_in_range((Bound::Included(&0), Bound::Included(&1)), false, |_| true);
            assert_eq!(inner, vec![(0, 0), (1, 1)]);
        }
        true
    });
    assert_eq!(outer, vec![(2, 2), (3, 3), (4, 4), (5, 5)]);
    #[cfg(not(loom))]
    assert!(buffer.is_range_indexed());
}

#[test]
fn inconsistent_eq_and_ord_keys_remain_memory_safe_on_truncate() {
    use core::cmp::Ordering as CmpOrdering;
    use core::hash::{Hash, Hasher};

    #[derive(Clone, Debug)]
    struct SkewedKey {
        id: u32,
        tag: u32,
    }

    impl PartialEq for SkewedKey {
        fn eq(&self, other: &Self) -> bool {
            self.id == other.id
        }
    }

    impl Eq for SkewedKey {}

    impl Hash for SkewedKey {
        fn hash<H>(&self, state: &mut H)
        where
            H: Hasher,
        {
            self.id.hash(state);
        }
    }

    impl PartialOrd for SkewedKey {
        fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
            Some(self.cmp(other))
        }
    }

    impl Ord for SkewedKey {
        fn cmp(&self, other: &Self) -> CmpOrdering {
            (self.id, self.tag).cmp(&(other.id, other.tag))
        }
    }

    let mut buffer = TxnBuffer::new(2);
    for id in 10..14u32 {
        buffer.insert(SkewedKey { id, tag: 0 }, id);
    }
    buffer.insert(SkewedKey { id: 1, tag: 1 }, 101);
    buffer.insert(SkewedKey { id: 1, tag: 2 }, 102);

    let _ = buffer.chains_in_range((Bound::Unbounded, Bound::Unbounded), false, |_| true);
    buffer.truncate(4);
    let rows = buffer.chains_in_range((Bound::Unbounded, Bound::Unbounded), false, |_| true);
    let vals: Vec<u32> = rows.into_iter().map(|(_, v)| v).collect();
    assert_eq!(vals, vec![10, 11, 12, 13]);
}

#[test]
fn indexed_scan_caps_walks_at_sampled_head_order() {
    let buffer = TxnBuffer::<usize, usize>::new(2);
    for key in 0..8usize {
        buffer.insert(key, key);
    }
    let _ = buffer.chains_in_range((Bound::Unbounded, Bound::Unbounded), false, |_| true);
    #[cfg(not(loom))]
    assert!(buffer.is_range_indexed());

    // Insert a newer write for key 5 while scanning keys 0..=7; the cutoff
    // sampled from `head` must keep key 5's walk at its pre-insert value.
    let rows = buffer.chains_in_range((Bound::Included(&0), Bound::Included(&7)), false, |value| {
        if *value == 2 {
            buffer.insert(5, 500);
        }
        true
    });
    assert_eq!(rows, (0..8usize).map(|key| (key, key)).collect::<Vec<_>>());
    // A subsequent scan sees the newly inserted write.
    let after = buffer.chains_in_range((Bound::Included(&5), Bound::Included(&5)), false, |_| true);
    assert_eq!(after, vec![(5, 500)]);
}

#[cfg(not(loom))]
#[test]
fn range_index_maintains_sorted_deduped_geometric_runs() {
    let mut index = RangeIndex::with_merged(0, &[], Vec::new());
    let mut expected = std::collections::HashSet::new();
    let mut covered = 0usize;

    // Feed varied batch sizes (including overlapping keys) to trigger multiple
    // cascades in `with_merged`.
    let batches: &[Vec<usize>] = &[
        (0..10).collect(),
        (5..12).collect(),
        (20..25).collect(),
        (0..40).step_by(2).collect(),
        (1..60).step_by(3).collect(),
        (100..104).collect(),
        (104..108).collect(),
        (108..112).collect(),
        (0..200).step_by(5).collect(),
        (150..153).collect(),
    ];

    for batch in batches {
        let mut fresh = batch.clone();
        fresh.sort();
        fresh.dedup();
        expected.extend(fresh.iter().copied());
        covered += fresh.len();
        index = RangeIndex::with_merged(covered, index.runs(), fresh);

        assert_eq!(index.covered(), covered);
        let runs = index.runs();
        for run in runs {
            for pair in run.windows(2) {
                assert!(pair[0] < pair[1], "run must be strictly sorted and deduped");
            }
        }
        for pair in runs.windows(2) {
            assert!(
                pair[0].len() > 2 * pair[1].len(),
                "geometric 2x invariant violated: {} <= 2 * {}",
                pair[0].len(),
                pair[1].len()
            );
        }

        // Verify `collect_matching_keys` matches the exact in-bounds union.
        let mut got_keys = Vec::new();
        index.collect_matching_keys(Bound::Included(&10), Bound::Excluded(&110), &mut got_keys);
        let mut got: Vec<usize> = got_keys.iter().map(|k| *k.as_key()).collect();
        got.sort_unstable();
        got.dedup();
        let mut want: Vec<usize> = expected
            .iter()
            .copied()
            .filter(|k| *k >= 10 && *k < 110)
            .collect();
        want.sort_unstable();
        assert_eq!(got, want);
    }
}
