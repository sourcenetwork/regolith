//! Lazy lock-free ordered key index over a [`TxnBuffer`] for range scans.
//!
//! Built on the first range scan once the buffer outgrows `spill_at` and its
//! hash spill is seeded, so small and write-only transactions allocate no
//! ordered range index. Writes stay lock-free on the buffer's list; scans read
//! an immutable snapshot of geometrically sized sorted key runs through
//! [`kovan::AtomOption`], drop the kovan guard once matching key handles are
//! gathered, union with the short unindexed tail past `covered`, and read each
//! matching key's chain through [`TxnBuffer::walk_chain_placed`] capped at the
//! sampled head order.

#![forbid(unsafe_code)]

use core::borrow::Borrow;
#[cfg(not(loom))]
use core::cmp::Ordering as CmpOrdering;
use std::ops::Bound;
#[cfg(not(loom))]
use std::sync::Arc;
#[cfg(not(loom))]
use std::sync::atomic::{AtomicBool, Ordering};

/// Unindexed entries gathered past `covered` before a range scan publishes an
/// updated sorted snapshot.
#[cfg(not(loom))]
pub(super) const REBUILD_DELTA: usize = 32;

/// Immutable sorted key runs covering every buffered entry with
/// `Node::order < covered`.
///
/// Runs stay ordered largest to smallest with `runs[i].len() > 2 * runs[i + 1].len()`,
/// bounding the run count to `O(log U)`. Each newly covered key in a rebuild
/// batch is cloned into an `Arc<K>` once (rewritten keys may appear in a newer
/// run until merged and are deduplicated on scans); merging trailing runs only
/// increments reference counts without re-copying key bytes, and unchanged
/// large runs are shared across snapshots via `Arc`.
#[cfg(not(loom))]
pub(super) struct RangeIndex<K>
where
    K: Send + Sync + 'static,
{
    covered: usize,
    runs: Box<[Arc<[Arc<K>]>]>,
}

#[cfg(not(loom))]
impl<K> RangeIndex<K>
where
    K: Send + Sync + 'static,
{
    /// Number of list entries (`order < covered`) absorbed into this snapshot.
    pub(super) fn covered(&self) -> usize {
        self.covered
    }

    /// Existing sorted runs in this snapshot.
    pub(super) fn runs(&self) -> &[Arc<[Arc<K>]>] {
        &self.runs
    }

    /// Merge a sorted, deduplicated delta `fresh` into `prev_runs`, keeping
    /// unchanged large runs shared by `Arc` and maintaining geometric sizing.
    pub(super) fn with_merged(covered: usize, prev_runs: &[Arc<[Arc<K>]>], fresh: Vec<K>) -> Self
    where
        K: Ord,
    {
        let mut merged: Vec<Arc<K>> = fresh.into_iter().map(Arc::new).collect();
        let mut keep = prev_runs.len();
        while keep > 0 && prev_runs[keep - 1].len() <= merged.len().saturating_mul(2) {
            keep -= 1;
            merged = merge_sorted_dedup(&prev_runs[keep], &merged);
        }
        let mut runs = Vec::with_capacity(keep + 1);
        runs.extend(prev_runs[..keep].iter().cloned());
        runs.push(Arc::from(merged));
        Self {
            covered,
            runs: runs.into_boxed_slice(),
        }
    }

    /// Append owned `Arc<K>` handles for all indexed keys falling in
    /// `(start, end)` so the caller can drop the kovan guard before walking
    /// chains or invoking user callbacks.
    pub(super) fn collect_matching_keys<'a, Q>(
        &self,
        start: Bound<&Q>,
        end: Bound<&Q>,
        out: &mut Vec<MatchedKey<'a, K>>,
    ) where
        K: Borrow<Q>,
        Q: Ord + ?Sized,
    {
        for run in &self.runs {
            let lo = match start {
                Bound::Unbounded => 0,
                Bound::Included(bound) => run.partition_point(|k| (**k).borrow() < bound),
                Bound::Excluded(bound) => run.partition_point(|k| (**k).borrow() <= bound),
            };
            if lo == run.len() {
                continue;
            }
            let hi = match end {
                Bound::Unbounded => run.len(),
                Bound::Included(bound) => {
                    lo + run[lo..].partition_point(|k| (**k).borrow() <= bound)
                }
                Bound::Excluded(bound) => {
                    lo + run[lo..].partition_point(|k| (**k).borrow() < bound)
                }
            };
            if lo < hi {
                out.extend(
                    run[lo..hi]
                        .iter()
                        .map(|key| MatchedKey::Indexed(Arc::clone(key))),
                );
            }
        }
    }
}

/// A matching key collected either from an indexed snapshot (detached from the
/// kovan guard via `Arc`) or borrowed directly from the unindexed list tail.
#[cfg(not(loom))]
pub(super) enum MatchedKey<'a, K> {
    Indexed(Arc<K>),
    Tail(&'a K),
}

#[cfg(not(loom))]
impl<K> MatchedKey<'_, K> {
    pub(super) fn as_key(&self) -> &K {
        match self {
            Self::Indexed(key) => key.as_ref(),
            Self::Tail(key) => key,
        }
    }
}

#[cfg(not(loom))]
impl<K> PartialEq for MatchedKey<'_, K>
where
    K: Eq,
{
    fn eq(&self, other: &Self) -> bool {
        self.as_key() == other.as_key()
    }
}

#[cfg(not(loom))]
impl<K> Eq for MatchedKey<'_, K> where K: Eq {}

#[cfg(not(loom))]
impl<K> PartialOrd for MatchedKey<'_, K>
where
    K: Ord,
{
    fn partial_cmp(&self, other: &Self) -> Option<CmpOrdering> {
        Some(self.cmp(other))
    }
}

#[cfg(not(loom))]
impl<K> Ord for MatchedKey<'_, K>
where
    K: Ord,
{
    fn cmp(&self, other: &Self) -> CmpOrdering {
        self.as_key().cmp(other.as_key())
    }
}

/// Clears the single-builder gate on normal return or unwind.
#[cfg(not(loom))]
pub(super) struct RebuildGuard<'a>(pub(super) &'a AtomicBool);

#[cfg(not(loom))]
impl Drop for RebuildGuard<'_> {
    fn drop(&mut self) {
        self.0.store(false, Ordering::Release);
    }
}

/// Two-way merge of two strictly sorted, deduplicated slices, sharing key
/// handles via `Arc::clone` without copying key bytes.
#[cfg(not(loom))]
fn merge_sorted_dedup<K>(left: &[Arc<K>], right: &[Arc<K>]) -> Vec<Arc<K>>
where
    K: Ord,
{
    let mut out = Vec::with_capacity(left.len() + right.len());
    let (mut i, mut j) = (0, 0);
    while i < left.len() && j < right.len() {
        match left[i].cmp(&right[j]) {
            CmpOrdering::Less => {
                out.push(Arc::clone(&left[i]));
                i += 1;
            }
            CmpOrdering::Greater => {
                out.push(Arc::clone(&right[j]));
                j += 1;
            }
            CmpOrdering::Equal => {
                out.push(Arc::clone(&left[i]));
                i += 1;
                j += 1;
            }
        }
    }
    out.extend(left[i..].iter().map(Arc::clone));
    out.extend(right[j..].iter().map(Arc::clone));
    out
}

/// Whether `(start, end)` cannot match any key.
pub(super) fn is_empty_range<Q>(start: Bound<&Q>, end: Bound<&Q>) -> bool
where
    Q: Ord + ?Sized,
{
    match (start, end) {
        (Bound::Included(lo), Bound::Included(hi)) => lo > hi,
        (Bound::Included(lo), Bound::Excluded(hi))
        | (Bound::Excluded(lo), Bound::Included(hi))
        | (Bound::Excluded(lo), Bound::Excluded(hi)) => lo >= hi,
        _ => false,
    }
}

/// Whether `key` falls within `(start, end)`.
pub(super) fn in_bounds<K, Q>(key: &K, start: Bound<&Q>, end: Bound<&Q>) -> bool
where
    K: Borrow<Q>,
    Q: Ord + ?Sized,
{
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
}
