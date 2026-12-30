//! Streaming iterator: merges memtable + frozen memtables + all SSTable
//! levels into a single cursor honoring MVCC snapshot visibility and
//! tombstone suppression, supporting both forward and reverse iteration.
//!
//! # Sources
//!
//! The iterator is built from a priority-ordered list of **level iterators**:
//!
//! 1. The active memtable (newest data)
//! 2. Frozen memtables (newest first)
//! 3. L0 SSTables (newest first; L0 files may overlap)
//! 4. L1..Ln SSTables (one level at a time; point files within a level
//!    are non-overlapping, and RT-only files carry no point entries)
//!
//! Each level iterator yields `(internal_key, value)` pairs in sorted
//! internal-key order. Because the internal key encodes `!seq`, newer
//! versions of the same user key precede older ones in forward order.
//!
//! # Merging
//!
//! [`MergingIter`] holds one [`LevelIter`] per source. In forward mode it
//! picks the smallest internal key across all valid sources; in reverse
//! mode it picks the largest. The top-level [`RegolithIterator`] then:
//!
//! - Drops entries with `seq > snapshot_seq` (not visible at the captured
//!   snapshot).
//! - Deduplicates by user key, keeping only the newest visible version.
//! - Treats a tombstone as "this user key is deleted" - the whole group
//!   is skipped, and any older versions in lower levels are suppressed.
//!
//! # Forward vs reverse materialization
//!
//! In **forward** mode, entries within a user-key group are visited newest-
//! seq first, so the first visible entry we see is the answer - the rest
//! of the group can be consumed quickly. After
//! [`MAX_SEQUENTIAL_VERSION_SKIPS`] older versions, memtable levels seek
//! past the rest of the group; table levels keep stepping inside their
//! decoded block.
//!
//! In **reverse** mode, entries within a user-key group are visited
//! oldest-seq first (because internal keys are `!seq`-sorted). We must
//! scan the *entire* group before we know the latest visible version, so
//! [`RegolithIterator::materialize_prev_visible`] accumulates the most recent
//! visible entry seen and emits it once the group ends. It still steps
//! through every version of a rewritten key: a known gap, since it must
//! see the group's newest visible entry, which sorts last.
//!
//! # Known O(N) gaps in forward and reverse walks
//!
//! A forward or reverse walk still visits one internal entry per older
//! version for:
//!
//! - **Reverse iteration**: every version of a rewritten key, because
//!   [`RegolithIterator::materialize_prev_visible`] must see the group's
//!   newest visible entry, which sorts last.
//! - **Versions newer than the snapshot**: [`RegolithIterator::materialize_next_visible`]
//!   and [`RegolithIterator::collapse_merge_chain_forward`] step each
//!   invisible version one at a time instead of seeking with
//!   [`LookupKey::from_prefixed`].
//! - **Merge-operand chains**: [`RegolithIterator::collapse_merge_chain_forward`]
//!   visits every operand in a rewritten key's chain.
//! - **Table-only versions**: [`RegolithIterator::skip_user_key`] runs only
//!   while the current entry is in a memtable; versions that live only in
//!   SSTables are stepped one at a time, as on main.
//!
//! # Direction changes
//!
//! Calling `next()` while in reverse mode (or vice versa) flips the
//! direction. To avoid yielding the already-emitted user key again, the
//! iterator re-seeks every level to the position just past the current
//! user key in the new direction - see [`RegolithIterator::flip_to_forward`]
//! and [`RegolithIterator::flip_to_reverse`].
//!
//! # Safety against concurrent compaction
//!
//! The iterator holds an [`Arc<Version>`](super::manifest::Version) and an
//! `Arc<SsTableReader>` per file. Each reader keeps its SSTable file
//! handle open for the reader's lifetime, so even if compaction unlinks
//! the path the OS preserves the bytes via file-descriptor refcounting.

use std::cell::OnceCell;
use std::io;
use std::ops::Bound;
use std::sync::Arc;

use super::KeyVersion;
use super::block::encoded_entry_size;
use super::block::{Block, decode_entry_at};
use super::block_cache::BlockCache;
use super::internal_key::{
    INTERNAL_KEY_SUFFIX_LEN, VALUE_TYPE_BLOB_INDEX, VALUE_TYPE_DELETION, VALUE_TYPE_MERGE,
    VALUE_TYPE_VALUE, compare_internal_keys, decode_internal_key, encode_internal_key,
    is_live_value, user_key_of,
};
use super::lookup_key::LookupKey;
use super::manifest::Version;
use super::memtable::MemTable;
use super::memtable::fold;
use super::merge_call::apply_merge;
use super::prefix_call::PrefixProbe;
use super::scan_tombstones::ScanTombstones;
use super::sstable::{LiveSst, SsTableBlockCursor, SsTableReader};
use crate::DbSlice;
use crate::io_queue::wait::is_would_block;
use crate::options::MergeOperator;
use crate::options::PrefixExtractor;

/// Scan direction for [`RegolithIterator`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Direction {
    Forward,
    Reverse,
}

/// Older versions of one user key a forward step walks before it skips past
/// the rest. Each step in a memtable is already a fresh skiplist seek, as
/// costly as the skip's own seek, so the skip pays off from the first older
/// version: on a Linux VM, one step against eight scans keys with 4 to 12
/// versions 24-70% faster and leaves 2 and 3 versions and table scans within
/// 3%.
const MAX_SEQUENTIAL_VERSION_SKIPS: usize = 1;

/// Write the internal-key probe strictly greater than every real entry for
/// `user_key` into `buf`: `user_key` followed by
/// [`INTERNAL_KEY_SUFFIX_LEN`] `0xff` bytes. Under the internal-key order
/// this probe sits above every version of `user_key` and below every version
/// of any greater user key, as proved in
/// `proofs/lean/Regolith/IteratorSkipVersions.lean`.
fn above_all_versions_into(buf: &mut Vec<u8>, user_key: &[u8]) {
    buf.clear();
    buf.reserve(user_key.len() + INTERNAL_KEY_SUFFIX_LEN);
    buf.extend_from_slice(user_key);
    buf.extend_from_slice(&[0xff; INTERNAL_KEY_SUFFIX_LEN]);
}

/// Build an internal-key probe strictly greater than every real entry for
/// `user_key`. Used to seek past the last version of a user key when
/// switching from reverse to forward iteration.
fn above_all_versions(user_key: &[u8]) -> Vec<u8> {
    let mut buf = Vec::new();
    above_all_versions_into(&mut buf, user_key);
    buf
}

/// A cursor into one ordered source that yields `(internal_key, value)`
/// pairs. Used by the merging iterator.
enum LevelIter {
    Memtable(MemtableLevelIter),
    SsTable(SsTableLevelIter),
    LevelConcat(LevelConcatIter),
}

impl LevelIter {
    fn seek_to_first(&mut self) -> io::Result<()> {
        match self {
            Self::Memtable(it) => {
                it.seek_to_first();
                Ok(())
            }
            Self::SsTable(it) => it.seek_to_first(),
            Self::LevelConcat(it) => it.seek_to_first(),
        }
    }

    fn seek_to_last(&mut self) -> io::Result<()> {
        match self {
            Self::Memtable(it) => {
                it.seek_to_last();
                Ok(())
            }
            Self::SsTable(it) => it.seek_to_last(),
            Self::LevelConcat(it) => it.seek_to_last(),
        }
    }

    fn seek(&mut self, target: &[u8]) -> io::Result<()> {
        match self {
            Self::Memtable(it) => {
                it.seek(target);
                Ok(())
            }
            Self::SsTable(it) => it.seek(target),
            Self::LevelConcat(it) => it.seek(target),
        }
    }

    /// Like [`seek`], but additionally consults the prefix bloom filter
    /// (when present) of each SSTable the seek would read, and leaves the
    /// level iterator empty if no table of it can contain a key with the
    /// prefix `probe` is for. A table ruled out this way is counted as a
    /// useful bloom check. Memtable levels always perform a normal seek.
    fn seek_with_prefix_skip(&mut self, target: &[u8], probe: &PrefixProbe) -> io::Result<()> {
        match self {
            Self::Memtable(it) => {
                it.seek(target);
                Ok(())
            }
            Self::SsTable(it) => {
                if !it.reader.may_have_prefix(probe, &it.cache)? {
                    it.cache.record_bloom_useful();
                    it.valid = false;
                    return Ok(());
                }
                it.seek(target)
            }
            Self::LevelConcat(it) => it.seek_with_prefix_skip(target, probe),
        }
    }

    fn seek_for_prev(&mut self, target: &[u8]) -> io::Result<()> {
        match self {
            Self::Memtable(it) => {
                it.seek_for_prev(target);
                Ok(())
            }
            Self::SsTable(it) => it.seek_for_prev(target),
            Self::LevelConcat(it) => it.seek_for_prev(target),
        }
    }

    fn advance(&mut self) -> io::Result<()> {
        match self {
            Self::Memtable(it) => {
                it.advance();
                Ok(())
            }
            Self::SsTable(it) => it.advance(),
            Self::LevelConcat(it) => it.advance(),
        }
    }

    fn advance_backward(&mut self) -> io::Result<()> {
        match self {
            Self::Memtable(it) => {
                it.advance_backward();
                Ok(())
            }
            Self::SsTable(it) => it.advance_backward(),
            Self::LevelConcat(it) => it.advance_backward(),
        }
    }

    fn key(&self) -> Option<&[u8]> {
        match self {
            Self::Memtable(it) => it.curr.as_ref().map(|(k, _)| k.as_slice()),
            Self::SsTable(it) => it.valid.then(|| it.current_key()),
            Self::LevelConcat(it) => it.key(),
        }
    }

    fn value(&self) -> Option<&[u8]> {
        match self {
            Self::Memtable(it) => it.curr.as_ref().map(|(_, v)| v.as_slice()),
            Self::SsTable(it) => it.value(),
            Self::LevelConcat(it) => it.value(),
        }
    }

    /// The current value as an owning view, so it survives the cursor
    /// moving on. Free for an SSTable source (one reference count on
    /// the block already in memory); a copy for a memtable source,
    /// whose values are separately owned buffers.
    fn value_slice(&self) -> Option<DbSlice> {
        match self {
            Self::Memtable(it) => it.curr.as_ref().map(|(_, v)| v.clone()),
            Self::SsTable(it) => it.value_slice(),
            Self::LevelConcat(it) => it.value_slice(),
        }
    }
}

/// Cursor over one memtable.
///
/// The skip list has no back pointers, so every step is a fresh
/// `O(log N)` seek from the current key. Both halves of `curr` are
/// arena-backed views rather than copies, so a step costs two reference
/// counts and no allocation; the previous step's views are dropped only
/// after the new seek has read the key it seeks from.
struct MemtableLevelIter {
    mt: Arc<MemTable>,
    curr: Option<(DbSlice, DbSlice)>,
    /// Whether the memtable held a fold when this scan started. A memtable
    /// with no fold takes the plain entry path, which is what a scan over a
    /// database that never folded pays: one relaxed load here, and none of
    /// the plan, buffer or lookup work below (`#323`'s scan regression).
    ///
    /// Sampled once, at the start of the scan, and never raised: a fold
    /// recorded by a concurrent read mid-scan is not served by this scan,
    /// which reads the operands instead - the same answer at the cost the
    /// scan was already paying.
    folded: bool,
    /// The sequence a scan reads at: a fold above it is not this scan's.
    snapshot_seq: u64,
    /// Every range tombstone the iterator must honor, from every source,
    /// held only when this memtable has folds. A tombstone reaching into a
    /// fold hides entries its bytes hold, so the fold is not served while
    /// one covers the key. Shared with the iterator's own visibility checks,
    /// not copied, and absent when there are no folds or no tombstones.
    tombstones: Option<Arc<ScanTombstones>>,
    /// The user key `curr` is on, kept for the next step's bound. Reused, so
    /// a step over a memtable with no fold allocates nothing.
    key: Vec<u8>,
    /// The user key `plan` was decided for.
    plan_key: Vec<u8>,
    /// The fold this scan serves for `plan_key`, `None` when it serves none.
    /// Decided at the key's first entry and kept until the cursor moves to
    /// another key, so a fold recorded mid-scan can never be served after the
    /// operands above it were walked - which would apply those operands
    /// twice.
    plan: Option<fold::Fold>,
    /// Whether `plan` holds the decision for `plan_key`.
    planned: bool,
    /// Whether `plan`'s fold has been served in place of the entries it
    /// covers. The fold sits *before* the operand at its own sequence, so a
    /// seek can land inside the run it covers without having served it; this
    /// is what keeps the fold served once and the covered entries dropped.
    served: bool,
    /// The bound of the step in progress. Reused, so a step allocates
    /// nothing.
    bound: Vec<u8>,
    /// The bound a step in progress rewrites as it skips covered entries.
    /// Reused, and separate from `bound`: a step receives `bound` by
    /// reference and shifts its own copy, so neither allocates.
    after: Vec<u8>,
}

impl MemtableLevelIter {
    fn new(mt: Arc<MemTable>, snapshot_seq: u64, tombstones: Option<&Arc<ScanTombstones>>) -> Self {
        let folded = mt.has_folds();
        Self {
            mt,
            curr: None,
            folded,
            snapshot_seq,
            tombstones: tombstones.filter(|_| folded).cloned(),
            key: Vec::new(),
            plan_key: Vec::new(),
            plan: None,
            planned: false,
            served: false,
            bound: Vec::new(),
            after: Vec::new(),
        }
    }

    /// Forget the key's plan: called by a seek, and by a step onto another
    /// key.
    #[inline]
    fn reset_plan(&mut self) {
        self.planned = false;
        self.served = false;
    }

    fn seek_to_first(&mut self) {
        // No fold held: the plain seek, and nothing else.
        if !self.folded {
            self.curr = self.mt.first_slice_from(Bound::Unbounded);
            return;
        }
        self.reset_plan();
        self.step_forward(None);
    }

    fn seek_to_last(&mut self) {
        if !self.folded {
            self.curr = self.mt.last_slice_before(Bound::Unbounded);
            return;
        }
        self.reset_plan();
        self.step_backward(None);
    }

    fn seek(&mut self, target: &[u8]) {
        if !self.folded {
            self.curr = self.mt.first_slice_from(Bound::Included(target));
            return;
        }
        self.reset_plan();
        self.step_forward(Some((target, true)));
    }

    fn seek_for_prev(&mut self, target: &[u8]) {
        if !self.folded {
            self.curr = self.mt.last_slice_before(Bound::Included(target));
            return;
        }
        self.reset_plan();
        self.step_backward(Some((target, true)));
    }

    fn advance(&mut self) {
        // No fold held: the plain step past the entry, which borrows the
        // key `curr` already holds and copies nothing.
        if !self.folded {
            let Some((key, _)) = self.curr.take() else {
                return;
            };
            self.curr = self.mt.first_slice_from(Bound::Excluded(key.as_slice()));
            return;
        }
        // A forward step from a served fold skips the rest of its key: every
        // entry at or below the fold is in its bytes.
        if self.served && self.copy_curr_user_key() {
            self.step_past_key();
            return;
        }
        // The entry's own internal key is the exact bound to step past, and
        // it is already in `curr`: the step needs no copy.
        let mut bound = std::mem::take(&mut self.bound);
        bound.clear();
        let Some((entry_key, _)) = self.curr.as_ref() else {
            self.bound = bound;
            return;
        };
        bound.extend_from_slice(entry_key.as_slice());
        self.step_forward(Some((&bound, false)));
        self.bound = bound;
    }

    fn advance_backward(&mut self) {
        if !self.folded {
            let Some((key, _)) = self.curr.take() else {
                return;
            };
            self.curr = self.mt.last_slice_before(Bound::Excluded(key.as_slice()));
            return;
        }
        // Reverse, the fold comes after the entries it covers and before the
        // operands above it: the last entry strictly below the fold's own key
        // is the newest of those. The key is the one `curr` already holds.
        let mut bound = std::mem::take(&mut self.bound);
        bound.clear();
        let Some((entry_key, _)) = self.curr.as_ref() else {
            self.bound = bound;
            return;
        };
        bound.extend_from_slice(entry_key.as_slice());
        self.step_backward(Some((&bound, false)));
        self.bound = bound;
    }

    /// Copy the user key `curr` is on into `self.key`. Allocates nothing once
    /// the buffer has grown to the widest key the scan met.
    #[inline]
    fn copy_curr_user_key(&mut self) -> bool {
        let Some((entry_key, _)) = self.curr.as_ref() else {
            return false;
        };
        let user_key = decode_internal_key(entry_key.as_slice()).0;
        self.key.clear();
        self.key.extend_from_slice(user_key);
        true
    }

    /// Step forward past every version of the key in `self.key`, which a
    /// served fold stands for whole.
    fn step_past_key(&mut self) {
        let mut bound = std::mem::take(&mut self.bound);
        bound.clear();
        bound.extend_from_slice(&self.key);
        bound.extend_from_slice(&[0xff; INTERNAL_KEY_SUFFIX_LEN]);
        self.step_forward(Some((&bound, true)));
        self.bound = bound;
    }

    /// The fold this cursor uses for the key in `self.key`, or `None`.
    ///
    /// The fold is decided at the key's first entry of this scan and kept
    /// until the cursor moves to another key. It answers only when it sits at
    /// or after the step's `from` in the step's direction: a seek can land
    /// below it, and serving it there would hand out a newer state than the
    /// seek asked for.
    fn fold_of(&mut self, seq: u64, from: Option<&[u8]>, forward: bool) -> Option<fold::Fold> {
        if !self.planned || self.plan_key.as_slice() != self.key.as_slice() {
            // The fold lookup first: a key without one needs no tombstone
            // search, which is most keys of a memtable that folds a hot one.
            let held = self
                .mt
                .fold_at_or_below_held(&self.key, self.snapshot_seq)
                .filter(|fold| fold.survives(self.hidden()));
            let usable = held.filter(|fold| {
                from.is_none_or(|from| {
                    let ordering = compare_internal_keys(fold.internal(), from);
                    if forward {
                        ordering.is_ge()
                    } else {
                        ordering.is_le()
                    }
                })
            });
            self.plan = usable;
            self.plan_key.clear();
            self.plan_key.extend_from_slice(&self.key);
            self.planned = true;
            self.served = false;
        }
        let fold = self.plan.as_ref()?;
        // An entry above the fold: the reader sees it first, and the fold is
        // still this key's once the walk reaches it.
        (seq <= fold.seq).then(|| fold.clone())
    }

    /// The newest sequence of a range tombstone covering the current key that
    /// this scan can see: a fold it reaches into is not served.
    fn hidden(&self) -> u64 {
        self.tombstones.as_ref().map_or(0, |tombstones| {
            tombstones.max_covering_seq(&self.key, self.snapshot_seq)
        })
    }

    /// Move forward to the first entry at or after `bound`, serving a key's
    /// fold in place of the entries the fold covers. `bound` is `None` for the
    /// first entry of all, or a key and whether it is included.
    fn step_forward(&mut self, from: Option<(&[u8], bool)>) {
        // Whether a bound is in force, and whether it is included: both
        // change inside the loop as covered entries are skipped.
        let mut bounded = from.is_some();
        let mut inclusive = from.is_some_and(|(_, included)| included);
        let mut after = std::mem::take(&mut self.after);
        after.clear();
        if let Some((key, _)) = from {
            after.extend_from_slice(key);
        }
        loop {
            self.curr = match (bounded, inclusive) {
                (false, _) => self.mt.first_slice_from(Bound::Unbounded),
                (true, true) => self.mt.first_slice_from(Bound::Included(after.as_slice())),
                (true, false) => self.mt.first_slice_from(Bound::Excluded(after.as_slice())),
            };
            if !self.copy_curr_user_key() {
                self.after = after;
                return;
            }
            let (_, seq, _) =
                decode_internal_key(self.curr.as_ref().expect("current").0.as_slice());
            let start = bounded.then_some(after.as_slice());
            let Some(fold) = self.fold_of(seq, start, true) else {
                self.after = after;
                return;
            };
            if !self.served {
                self.set_fold(&fold);
                self.after = after;
                return;
            }
            // The fold was served and this entry is one it covers: the rest
            // of the key goes whole.
            after.clear();
            after.extend_from_slice(&self.key);
            after.extend_from_slice(&[0xff; INTERNAL_KEY_SUFFIX_LEN]);
            bounded = true;
            inclusive = true;
        }
    }

    /// The reverse of [`Self::step_forward`]: to the last entry at or before
    /// `bound`, serving a key's fold once in place of the entries it covers.
    ///
    /// Reverse visits a key's entries oldest first, so the entries the fold
    /// covers come before the fold and the operands above it come after it.
    /// A covered entry the cursor meets once the fold is served skips the
    /// rest of the key: the scan resumes strictly below the key's smallest
    /// internal key, at the previous user key.
    fn step_backward(&mut self, from: Option<(&[u8], bool)>) {
        let mut bounded = from.is_some();
        let mut inclusive = from.is_some_and(|(_, included)| included);
        let mut below = std::mem::take(&mut self.after);
        below.clear();
        if let Some((key, _)) = from {
            below.extend_from_slice(key);
        }
        loop {
            self.curr = match (bounded, inclusive) {
                (false, _) => self.mt.last_slice_before(Bound::Unbounded),
                (true, true) => self.mt.last_slice_before(Bound::Included(below.as_slice())),
                (true, false) => self.mt.last_slice_before(Bound::Excluded(below.as_slice())),
            };
            if !self.copy_curr_user_key() {
                self.after = below;
                return;
            }
            let (_, seq, _) =
                decode_internal_key(self.curr.as_ref().expect("current").0.as_slice());
            let start = bounded.then_some(below.as_slice());
            let Some(fold) = self.fold_of(seq, start, false) else {
                self.after = below;
                return;
            };
            if !self.served {
                self.set_fold(&fold);
                self.after = below;
                return;
            }
            // The fold was served and this entry is one it covers. Every
            // entry below the fold is covered too - a value fold holds its
            // base, and an operand fold's run reaches the end of the key's
            // entries - so the key goes whole and the scan resumes at the
            // previous user key.
            below.clear();
            below.extend_from_slice(&self.key);
            // The smallest internal key of this user key (sequence u64::MAX,
            // kind 0) sorts before every entry of it, so excluding it lands
            // on the previous user key.
            below.extend_from_slice(&[0x00; INTERNAL_KEY_SUFFIX_LEN]);
            bounded = true;
            inclusive = false;
        }
    }

    /// Point `curr` at `user_key`'s fold, as its synthetic entry. The key and
    /// value are the index's own buffers, shared rather than copied.
    fn set_fold(&mut self, fold: &fold::Fold) {
        self.mt.note_fold_served();
        self.curr = Some((fold.internal_slice(), fold.value_slice()));
        self.served = true;
    }
}

struct SsTableLevelIter {
    reader: Arc<SsTableReader>,
    cache: Arc<BlockCache>,
    block: Option<Arc<Block>>,
    block_cursor: Option<SsTableBlockCursor>,
    /// Byte offset of the current entry within `block.entry_data()`.
    entry_pos: usize,
    /// Byte offset just past the current entry (start of the next).
    next_entry_pos: usize,
    cached_key: Vec<u8>,
    /// The current key as a reader sees it, for a block of an ingested
    /// table, whose entries read with the block's stamp; `cached_key` stays
    /// the stored key the next entry is reconstructed from.
    stamped_key: Vec<u8>,
    /// Whether the loaded block is stamped. Held here so the merge's every
    /// key comparison reads one flag rather than the block.
    stamped: bool,
    cached_value_offset: usize,
    cached_value_len: usize,
    valid: bool,
    current_entry_index: Option<usize>,
    /// Lazily built on the first backward step; maps entry index to
    /// byte offset in entry_data.
    entry_offsets: Option<Vec<usize>>,
    /// A span of the data area held for the forward walk, and the offset
    /// it starts at. Empty until this iterator has actually stepped from
    /// one block to the next, so a seek that reads a single block still
    /// costs a single block-sized read.
    span: Vec<u8>,
    span_start: u64,
    /// Ceiling on this iterator's span, its share of the scan-wide budget.
    /// A merging scan holds one `SsTableLevelIter` per L0 file plus one per
    /// level below it, so a fixed per-iterator ceiling would let the total
    /// grow with L0 depth. The budget is divided at construction instead,
    /// which bounds the bytes a scan holds rather than the bytes one
    /// iterator holds.
    span_cap: u64,
    /// Blocks the next span will try to cover. Doubles per refill.
    span_blocks: u64,
    /// Set once the iterator walks off the end of a block into the next
    /// one. From then on its reads are known to be sequential and worth
    /// reading ahead for.
    sequential: bool,
}

/// Blocks a sequential walk pulls per read, and the ceiling on that.
///
/// One positional read per block makes a scan pay one round trip per
/// block, which on a network-backed volume is nearly all of what it
/// spends its time on. Reading a span of adjacent blocks amortizes the
/// trip over many of them.
///
/// The span is sized from the block it starts at rather than fixed, so
/// the memory follows the configuration that chose the block size: the
/// embedded and wasm profiles use 4 KiB blocks and so read 64 KiB, while
/// a server profile with 64 KiB blocks reads the full megabyte. The
/// ceiling is per level iterator, and levels below L0 are walked one file
/// at a time, so a cursor holds one span per level rather than one per
/// file. Nothing is allocated until the iterator has actually stepped
/// from one block into the next, and the buffer is released as soon as it
/// stops walking forward, so a point lookup and a seek-driven workload
/// both hold none of it.
const SCAN_SPAN_BLOCKS: u64 = 16;
const SCAN_SPAN_MAX: u64 = 1 << 20;

/// Blocks the first span covers, before the ramp widens it.
///
/// A walk that reads two blocks and stops must not pay for sixteen. The
/// span starts here and doubles per refill up to [`SCAN_SPAN_BLOCKS`], so a
/// scan that ends early reads about what it used and a long one reaches the
/// ceiling after a few refills. The only evidence that a walk is long is
/// that it has already been long.
const SCAN_SPAN_BLOCKS_INITIAL: u64 = 2;

impl SsTableLevelIter {
    fn new(reader: Arc<SsTableReader>, cache: Arc<BlockCache>, span_cap: u64) -> Self {
        Self {
            reader,
            cache,
            block: None,
            block_cursor: None,
            entry_pos: 0,
            next_entry_pos: 0,
            cached_key: Vec::new(),
            stamped_key: Vec::new(),
            stamped: false,
            cached_value_offset: 0,
            cached_value_len: 0,
            valid: false,
            current_entry_index: None,
            entry_offsets: None,
            span: Vec::new(),
            span_start: 0,
            span_cap,
            span_blocks: SCAN_SPAN_BLOCKS_INITIAL,
            sequential: false,
        }
    }

    /// The block a handle points at, read ahead when the walk is known to
    /// be sequential.
    ///
    /// Falls back to a single block-sized read whenever reading ahead
    /// cannot serve the block: before the first block-to-block step, for a
    /// block larger than one span, and at the end of the data area where
    /// the span comes back short.
    fn block_for(&mut self, handle: super::block::BlockHandle) -> io::Result<Arc<Block>> {
        // `read_block` consults the cache itself, so the non-span path must
        // not look first: a second lookup would double every miss the block
        // cache and `PerfContext` count.
        if !self.sequential || handle.size > self.span_cap {
            return self.reader.read_block(handle, &self.cache);
        }
        if let Some(block) = self.cache.get(self.reader.file_id, handle.offset) {
            return Ok(block);
        }
        if super::io::scope::current().is_some() {
            // A `CacheOnly` walk reads no span: the block alone goes to the
            // walk's queue.
            return self.reader.fetch_block(handle, &self.cache, None);
        }

        // A handle comes out of the index, and an index read off a damaged
        // file can say anything: an offset near u64::MAX, a size that runs
        // past the end of the address space. Every bound below is therefore
        // checked, and anything that does not add up falls back to
        // `read_block`, which validates the region against `data_end` and
        // returns an error. A corrupt file must fail the read, not the
        // process.
        let Some(handle_end) = handle.offset.checked_add(handle.size) else {
            return self.reader.read_block(handle, &self.cache);
        };
        let span_end = self.span_start.saturating_add(self.span.len() as u64);
        let held =
            !self.span.is_empty() && handle.offset >= self.span_start && handle_end <= span_end;
        if !held {
            let want = handle
                .size
                .saturating_mul(self.span_blocks)
                .clamp(handle.size, self.span_cap.max(handle.size));
            // Widen the next one: a walk earns its readahead by continuing.
            self.span_blocks = (self.span_blocks * 2).min(SCAN_SPAN_BLOCKS);
            self.span = self.reader.read_span(handle, want, &self.cache)?;
            self.span_start = handle.offset;
            if (self.span.len() as u64) < handle.size {
                // Ran into the end of the data area; the block is not
                // wholly inside the span, so read it on its own.
                self.span.clear();
                return self.reader.read_block(handle, &self.cache);
            }
        }

        // Slice by lookup rather than by index: on a 32-bit target the
        // casts below can truncate, and the span is the caller's buffer,
        // not something a damaged file gets to index freely.
        let frame = usize::try_from(handle.offset - self.span_start)
            .ok()
            .zip(usize::try_from(handle.size).ok())
            .and_then(|(lo, len)| lo.checked_add(len).map(|hi| (lo, hi)))
            .and_then(|(lo, hi)| self.span.get(lo..hi));
        let Some(frame) = frame else {
            return self.reader.read_block(handle, &self.cache);
        };
        self.reader.decode_block_frame(handle, frame, &self.cache)
    }

    /// Forget the span. A seek can land anywhere, so what was read ahead
    /// for the previous position says nothing about the new one.
    ///
    /// Releases the buffer rather than keeping its capacity: an iterator
    /// that is not walking forward should hold no readahead memory at all,
    /// and one that resumes walking pays a single allocation to say so.
    fn reset_readahead(&mut self) {
        self.span = Vec::new();
        self.span_start = 0;
        self.span_blocks = SCAN_SPAN_BLOCKS_INITIAL;
        self.sequential = false;
    }

    /// The current key as a reader sees it.
    fn current_key(&self) -> &[u8] {
        if self.stamped {
            &self.stamped_key
        } else {
            &self.cached_key
        }
    }

    /// Bring `stamped_key` up to the entry `cached_key` holds, for a stamped
    /// block.
    fn restamp(&mut self) {
        if self.stamped
            && let Some(block) = &self.block
        {
            block.read_key(&self.cached_key, &mut self.stamped_key);
        }
    }

    /// The current value, borrowed from the decoded block holding it.
    fn value(&self) -> Option<&[u8]> {
        if !self.valid {
            return None;
        }
        let data = self.block.as_ref()?.entry_data();
        let end = self
            .cached_value_offset
            .checked_add(self.cached_value_len)?;
        data.get(self.cached_value_offset..end)
    }

    /// The current value as an owning view over the block holding it.
    fn value_slice(&self) -> Option<DbSlice> {
        if !self.valid {
            return None;
        }
        let block = Arc::clone(self.block.as_ref()?);
        DbSlice::from_block(block, self.cached_value_offset, self.cached_value_len)
    }

    fn load_block(&mut self, cursor: SsTableBlockCursor) -> io::Result<()> {
        let handle = self.reader.cursor_handle(&cursor, &self.cache)?;
        let block = self.block_for(handle)?;
        self.stamped = block.stamp().is_some();
        self.block = Some(block);
        self.block_cursor = Some(cursor);
        self.entry_pos = 0;
        self.next_entry_pos = 0;
        self.entry_offsets = None;
        self.current_entry_index = None;
        self.cached_key.clear();
        Ok(())
    }

    fn decode_current(&mut self) {
        let data = self.block.as_ref().unwrap().entry_data();
        if self.entry_pos >= data.len() {
            self.valid = false;
            return;
        }
        let (consumed, val_off, val_len) =
            decode_entry_at(data, self.entry_pos, &mut self.cached_key);
        self.next_entry_pos = self.entry_pos + consumed;
        self.cached_value_offset = val_off;
        self.cached_value_len = val_len;
        self.current_entry_index = self
            .entry_offsets
            .as_ref()
            .and_then(|offsets| offsets.binary_search(&self.entry_pos).ok());
        self.valid = true;
        self.restamp();
    }

    fn seek_to_first(&mut self) -> io::Result<()> {
        self.reset_readahead();
        let Some(cursor) = self.reader.first_block_cursor(&self.cache)? else {
            self.valid = false;
            return Ok(());
        };
        self.load_block(cursor)?;
        self.decode_current();
        Ok(())
    }

    fn seek(&mut self, target: &[u8]) -> io::Result<()> {
        self.reset_readahead();
        let cursor = match self.reader.seek_block_cursor(target, &self.cache)? {
            Some(cursor) => cursor,
            None => {
                self.valid = false;
                return Ok(());
            }
        };
        self.load_block(cursor)?;
        let block = self.block.as_ref().unwrap();
        let data = block.entry_data();
        self.entry_pos = 0;
        self.cached_key.clear();
        while self.entry_pos < data.len() {
            let (consumed, val_off, val_len) =
                decode_entry_at(data, self.entry_pos, &mut self.cached_key);
            self.next_entry_pos = self.entry_pos + consumed;
            self.cached_value_offset = val_off;
            self.cached_value_len = val_len;
            if block.compare_entry(&self.cached_key, target).is_ge() {
                self.valid = true;
                self.restamp();
                return Ok(());
            }
            self.entry_pos = self.next_entry_pos;
        }
        // Fell off end of block - try next block.
        let next = self
            .reader
            .next_block_cursor(self.block_cursor.as_ref().unwrap(), &self.cache)?;
        let Some(next) = next else {
            self.valid = false;
            return Ok(());
        };
        self.sequential = true;
        self.load_block(next)?;
        self.decode_current();
        Ok(())
    }

    fn seek_for_prev(&mut self, target: &[u8]) -> io::Result<()> {
        self.reset_readahead();
        let cursor = match self.reader.seek_block_cursor(target, &self.cache)? {
            Some(cursor) => cursor,
            None => match self.reader.last_block_cursor(&self.cache)? {
                Some(cursor) => cursor,
                None => {
                    self.valid = false;
                    return Ok(());
                }
            },
        };
        self.load_block(cursor)?;
        self.build_entry_offsets();
        let offsets = self.entry_offsets.as_ref().unwrap();
        let block = self.block.as_ref().unwrap();
        let data = block.entry_data();
        let mut best: Option<usize> = None;
        let mut temp_key = Vec::new();
        for (i, &off) in offsets.iter().enumerate() {
            let (_consumed, _vo, _vl) = decode_entry_at(data, off, &mut temp_key);
            if block.compare_entry(&temp_key, target).is_le() {
                best = Some(i);
            } else {
                break;
            }
        }
        match best {
            Some(idx) => {
                self.replay_key_to_index(idx);
                self.valid = true;
            }
            None => {
                let prev = self
                    .reader
                    .prev_block_cursor(self.block_cursor.as_ref().unwrap(), &self.cache)?;
                let Some(prev) = prev else {
                    self.valid = false;
                    return Ok(());
                };
                self.load_block(prev)?;
                self.build_entry_offsets();
                let Some(last) = self.last_entry_index() else {
                    self.valid = false;
                    return Ok(());
                };
                self.replay_key_to_index(last);
                self.valid = true;
            }
        }
        Ok(())
    }

    fn advance(&mut self) -> io::Result<()> {
        if !self.valid {
            return Ok(());
        }
        self.entry_pos = self.next_entry_pos;
        let data = self.block.as_ref().unwrap().entry_data();
        if self.entry_pos >= data.len() {
            let next = self
                .reader
                .next_block_cursor(self.block_cursor.as_ref().unwrap(), &self.cache)?;
            self.sequential = true;
            let Some(next) = next else {
                self.valid = false;
                return Ok(());
            };
            self.load_block(next)?;
        }
        self.decode_current();
        Ok(())
    }

    fn seek_to_last(&mut self) -> io::Result<()> {
        self.reset_readahead();
        let Some(cursor) = self.reader.last_block_cursor(&self.cache)? else {
            self.valid = false;
            return Ok(());
        };
        self.load_block(cursor)?;
        self.build_entry_offsets();
        let Some(last) = self.last_entry_index() else {
            self.valid = false;
            return Ok(());
        };
        self.replay_key_to_index(last);
        self.valid = true;
        Ok(())
    }

    fn advance_backward(&mut self) -> io::Result<()> {
        if !self.valid {
            return Ok(());
        }
        if self.entry_offsets.is_none() {
            self.build_entry_offsets();
        }
        let offsets = self.entry_offsets.as_ref().unwrap();
        let cur_idx = self.current_entry_index.unwrap_or_else(|| {
            offsets
                .binary_search(&self.entry_pos)
                .unwrap_or_else(|idx| idx.saturating_sub(1))
        });
        if cur_idx == 0 {
            let prev = self
                .reader
                .prev_block_cursor(self.block_cursor.as_ref().unwrap(), &self.cache)?;
            let Some(prev) = prev else {
                self.valid = false;
                return Ok(());
            };
            self.load_block(prev)?;
            self.build_entry_offsets();
            let Some(last) = self.last_entry_index() else {
                self.valid = false;
                return Ok(());
            };
            self.replay_key_to_index(last);
            self.valid = true;
            return Ok(());
        }
        self.replay_key_to_index(cur_idx - 1);
        self.valid = true;
        Ok(())
    }

    fn build_entry_offsets(&mut self) {
        let data = self.block.as_ref().unwrap().entry_data();
        let mut offsets = Vec::new();
        let mut pos = 0;
        while pos < data.len() {
            offsets.push(pos);
            pos += encoded_entry_size(data, pos);
        }
        self.entry_offsets = Some(offsets);
    }

    /// Index of the last entry in the currently loaded block, or `None`
    /// when that block holds no entries.
    ///
    /// A range-tombstone-only SSTable has zero data entries, so every
    /// reverse-stepping path has to treat an empty block as "keep
    /// walking back" rather than indexing one before the start.
    fn last_entry_index(&self) -> Option<usize> {
        self.entry_offsets.as_ref()?.len().checked_sub(1)
    }

    /// Replay key reconstruction from the nearest restart point up to
    /// `target_idx` in `entry_offsets`. After this call `cached_key`,
    /// `entry_pos`, `next_entry_pos`, and cached value metadata are
    /// all consistent with the entry at `target_idx`.
    fn replay_key_to_index(&mut self, target_idx: usize) {
        // Find where to replay from by asking the block, not by assuming how
        // it was written.
        //
        // The obvious form of this divides `target_idx` by `RESTART_INTERVAL`
        // and trusts that restart `n` sits at entry `n * RESTART_INTERVAL`.
        // Nothing enforces that pairing: `validate_restarts_and_entries`
        // checks only that restart offsets increase, land on entry
        // boundaries, and share no prefix. A block whose second restart
        // points one entry further along passes validation, and the replay
        // then starts past the entry it counts from, walks off the end of the
        // entry region, and panics inside `decode_entry_at`. Where it happens
        // to stay in bounds it returns the wrong entry and says nothing.
        //
        // Both are the same mistake, so neither is fixed by tightening the
        // format. `entry_offsets` is already built by every caller, and the
        // restart array is already known to be strictly increasing, so the
        // covering restart can simply be looked up. `start_offset` is then an
        // entry boundary at or before the target by construction, and the
        // replay cannot leave the block whatever the file claims.
        let block = self.block.as_ref().unwrap();
        let data = block.entry_data();
        let Some(offsets) = self.entry_offsets.as_ref() else {
            return;
        };
        let Some(&target_off) = offsets.get(target_idx) else {
            return;
        };

        // Largest restart offset at or before the target.
        let (mut lo, mut hi) = (0usize, block.restart_count());
        while lo < hi {
            let mid = lo + (hi - lo) / 2;
            if block.restart_offset(mid) <= target_off {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        let start_offset = if lo > 0 {
            block.restart_offset(lo - 1)
        } else {
            0
        };
        // A restart offset is an entry boundary, so this resolves; a file
        // that says otherwise replays from the start of the block, which is
        // correct if slower rather than out of bounds.
        let start_entry_idx = offsets.binary_search(&start_offset).unwrap_or(0);

        self.cached_key.clear();
        let mut pos = start_offset;
        for idx in start_entry_idx..=target_idx {
            let (consumed, val_off, val_len) = decode_entry_at(data, pos, &mut self.cached_key);
            if idx == target_idx {
                self.entry_pos = pos;
                self.next_entry_pos = pos + consumed;
                self.cached_value_offset = val_off;
                self.cached_value_len = val_len;
                self.current_entry_index = Some(target_idx);
            }
            pos += consumed;
        }
        self.restamp();
    }
}

// ─── LevelConcatIter ───────────────────────────────────────────────────────

/// Concatenation iterator for a sorted L1+ level. Opens one SSTable at a
/// time, skipping RT-only files whose metadata can overlap point files at
/// range boundaries.
struct LevelConcatIter {
    files: Arc<[Arc<LiveSst>]>,
    cache: Arc<BlockCache>,
    file_idx: usize,
    current: Option<SsTableLevelIter>,
    span_cap: u64,
}

impl LevelConcatIter {
    fn new(files: Arc<[Arc<LiveSst>]>, cache: Arc<BlockCache>, span_cap: u64) -> Self {
        Self {
            files,
            cache,
            file_idx: 0,
            current: None,
            span_cap,
        }
    }

    fn open_current(&mut self) -> io::Result<()> {
        if self.file_idx < self.files.len() {
            self.current = Some(SsTableLevelIter::new(
                Arc::clone(&self.files[self.file_idx].reader),
                Arc::clone(&self.cache),
                self.span_cap,
            ));
        } else {
            self.current = None;
        }
        Ok(())
    }

    fn seek_to_first(&mut self) -> io::Result<()> {
        if self.files.is_empty() {
            self.current = None;
            return Ok(());
        }

        self.file_idx = 0;
        loop {
            self.open_current()?;
            self.current.as_mut().unwrap().seek_to_first()?;
            if self.current.as_ref().is_some_and(|it| it.valid) {
                return Ok(());
            }
            self.file_idx += 1;
            if self.file_idx >= self.files.len() {
                self.current = None;
                return Ok(());
            }
        }
    }

    fn seek_to_last(&mut self) -> io::Result<()> {
        if self.files.is_empty() {
            self.current = None;
            return Ok(());
        }

        self.file_idx = self.files.len() - 1;
        loop {
            self.open_current()?;
            self.current.as_mut().unwrap().seek_to_last()?;
            if self.current.as_ref().is_some_and(|it| it.valid) {
                return Ok(());
            }
            if self.file_idx == 0 {
                self.current = None;
                return Ok(());
            }
            self.file_idx -= 1;
        }
    }

    fn seek(&mut self, target: &[u8]) -> io::Result<()> {
        let uk = user_key_of(target);
        let idx = self
            .files
            .partition_point(|f| f.meta.largest_key.as_slice() < uk);
        self.seek_from(idx, target)
    }

    /// [`seek`](Self::seek) for a prefix seek, whose `target` is the
    /// smallest key of the prefix: a table whose prefix bloom rules the
    /// prefix out is passed over unread, and counted as a useful bloom
    /// check.
    ///
    /// The walk is bounded by the tables the prefix can be in. A level's
    /// tables are in key order, so it ends at the first one that can hold
    /// the prefix, and at the first one that starts past it, after which no
    /// table holds it and the level is left empty.
    fn seek_with_prefix_skip(&mut self, target: &[u8], probe: &PrefixProbe) -> io::Result<()> {
        let prefix = user_key_of(target);
        let mut idx = self
            .files
            .partition_point(|f| f.meta.largest_key.as_slice() < prefix);
        while let Some(file) = self.files.get(idx) {
            let smallest = file.meta.smallest_key.as_slice();
            if smallest > prefix && !smallest.starts_with(prefix) {
                idx = self.files.len();
            } else if file.reader.may_have_prefix(probe, &self.cache)? {
                break;
            } else {
                self.cache.record_bloom_useful();
                idx += 1;
            }
        }
        self.seek_from(idx, target)
    }

    /// Position at the first entry at or after `target` in the tables from
    /// `idx` on.
    fn seek_from(&mut self, idx: usize, target: &[u8]) -> io::Result<()> {
        if idx >= self.files.len() {
            self.current = None;
            return Ok(());
        }
        self.file_idx = idx;
        loop {
            self.open_current()?;
            self.current.as_mut().unwrap().seek(target)?;
            if self.current.as_ref().is_some_and(|it| it.valid) {
                return Ok(());
            }
            self.file_idx += 1;
            if self.file_idx >= self.files.len() {
                self.current = None;
                return Ok(());
            }
        }
    }

    fn seek_for_prev(&mut self, target: &[u8]) -> io::Result<()> {
        if self.files.is_empty() {
            self.current = None;
            return Ok(());
        }
        let uk = user_key_of(target);
        let idx = self
            .files
            .partition_point(|f| f.meta.largest_key.as_slice() < uk);
        let idx = if idx >= self.files.len() {
            self.files.len() - 1
        } else {
            idx
        };
        self.file_idx = idx;
        loop {
            self.open_current()?;
            self.current.as_mut().unwrap().seek_for_prev(target)?;
            if self.current.as_ref().is_some_and(|it| it.valid) {
                return Ok(());
            }
            if self.file_idx == 0 {
                self.current = None;
                return Ok(());
            }
            self.file_idx -= 1;
        }
    }

    fn advance(&mut self) -> io::Result<()> {
        if let Some(ref mut it) = self.current {
            it.advance()?;
            if it.valid {
                return Ok(());
            }
        }
        self.file_idx += 1;
        if self.file_idx >= self.files.len() {
            self.current = None;
            return Ok(());
        }
        loop {
            self.open_current()?;
            self.current.as_mut().unwrap().seek_to_first()?;
            if self.current.as_ref().is_some_and(|it| it.valid) {
                return Ok(());
            }
            self.file_idx += 1;
            if self.file_idx >= self.files.len() {
                self.current = None;
                return Ok(());
            }
        }
    }

    fn advance_backward(&mut self) -> io::Result<()> {
        if let Some(ref mut it) = self.current {
            it.advance_backward()?;
            if it.valid {
                return Ok(());
            }
        }
        if self.file_idx == 0 {
            self.current = None;
            return Ok(());
        }
        self.file_idx -= 1;
        loop {
            self.open_current()?;
            self.current.as_mut().unwrap().seek_to_last()?;
            if self.current.as_ref().is_some_and(|it| it.valid) {
                return Ok(());
            }
            if self.file_idx == 0 {
                self.current = None;
                return Ok(());
            }
            self.file_idx -= 1;
        }
    }

    fn key(&self) -> Option<&[u8]> {
        self.current
            .as_ref()
            .and_then(|it| it.valid.then(|| it.current_key()))
    }

    fn value(&self) -> Option<&[u8]> {
        self.current.as_ref().and_then(|it| it.value())
    }

    fn value_slice(&self) -> Option<DbSlice> {
        self.current.as_ref().and_then(|it| it.value_slice())
    }
}

/// Merges multiple `LevelIter`s into a single stream of internal-key /
/// value pairs in ascending internal-key order. Picks the winning source
/// on every step via linear scan - for the small number of levels regolith
/// produces (≤ 30 in worst case) this beats a heap's overhead.
struct MergingIter {
    levels: Vec<LevelIter>,
    current_idx: Option<usize>,
    /// The probe [`Self::skip_user_key`] seeks memtable levels to, reused
    /// so a skip allocates nothing once it has grown to the key's size.
    skip_target: Vec<u8>,
    /// Table-level steps taken inside [`Self::skip_user_key`], so a test can
    /// tell a stepped table level from a sought one.
    #[cfg(test)]
    skip_table_steps: usize,
    /// Memtable levels a [`Self::skip_user_key`] seek moved past their key,
    /// so a test can tell a skip fired.
    #[cfg(test)]
    skip_memtable_seeks: usize,
}

impl MergingIter {
    fn new(levels: Vec<LevelIter>) -> Self {
        Self {
            levels,
            current_idx: None,
            skip_target: Vec::new(),
            #[cfg(test)]
            skip_table_steps: 0,
            #[cfg(test)]
            skip_memtable_seeks: 0,
        }
    }

    fn seek_to_first(&mut self) -> io::Result<()> {
        for lvl in &mut self.levels {
            lvl.seek_to_first()?;
        }
        self.pick_smallest();
        Ok(())
    }

    fn seek_to_last(&mut self) -> io::Result<()> {
        for lvl in &mut self.levels {
            lvl.seek_to_last()?;
        }
        self.pick_largest();
        Ok(())
    }

    fn seek(&mut self, target: &[u8]) -> io::Result<()> {
        for lvl in &mut self.levels {
            lvl.seek(target)?;
        }
        self.pick_smallest();
        Ok(())
    }

    /// Whether the level holding the current entry is a memtable.
    fn current_is_memtable(&self) -> bool {
        self.current_idx
            .is_some_and(|i| matches!(self.levels[i], LevelIter::Memtable(_)))
    }

    /// Moves every level past all versions of `user_key`.
    ///
    /// # Contract
    ///
    /// Guarantees: when the merged stream is on `user_key`, each level
    /// positioned on one of its versions ends at the first key of a strictly
    /// greater user key (or at the end), and every level not positioned on
    /// `user_key` keeps its key, its pruning and its readahead. After
    /// [`Self::pick_smallest`], the merged cursor therefore sits where one
    /// `advance` per remaining version of `user_key` would put it, and it
    /// never yields a version of `user_key` that the caller did not see.
    ///
    /// Caller must uphold: `user_key` is the full CF-prefixed user key of
    /// the entries to skip, and every level yields keys sorted by
    /// [`compare_internal_keys`]. Under that order the probe
    /// `user_key ++ [0xff; INTERNAL_KEY_SUFFIX_LEN]` is above every version
    /// of `user_key` and below every version of a greater user key, and
    /// seeking memtable levels to it while table levels step off `user_key`
    /// lands where repeatedly advancing past the group lands. Both laws are
    /// proved for every list in
    /// `proofs/lean/Regolith/IteratorSkipVersions.lean`.
    ///
    /// Misuse breaks: passing a `user_key` other than the current group's
    /// skips that key's versions without the caller seeing its newest entry;
    /// a broken comparator that orders the probe at or below one of the
    /// key's versions is reported as `InvalidData` instead of looping.
    ///
    /// A memtable level seeks, since each of its steps is a skiplist seek
    /// anyway. A table level steps: inside a decoded block a step is a cheap
    /// decode, while a seek resets the readahead span and decodes the block
    /// again from its start. Callers skip only while the current entry is
    /// in a memtable: versions that live only in tables are stepped by the
    /// caller's own loop, which costs what it did before.
    fn skip_user_key(&mut self, user_key: &[u8]) -> io::Result<()> {
        let on_key = |lvl: &LevelIter| {
            lvl.key()
                .is_some_and(|ik| decode_internal_key(ik).0 == user_key)
        };
        for lvl in &mut self.levels {
            if !on_key(lvl) {
                continue;
            }
            if matches!(lvl, LevelIter::Memtable(_)) {
                above_all_versions_into(&mut self.skip_target, user_key);
                lvl.seek(&self.skip_target)?;
                if on_key(lvl) {
                    return Err(io::Error::new(
                        io::ErrorKind::InvalidData,
                        "the internal-key comparator ordered a key's seek probe at or below one of its versions; check compare_internal_keys",
                    ));
                }
                #[cfg(test)]
                {
                    self.skip_memtable_seeks += 1;
                }
            } else {
                while on_key(lvl) {
                    lvl.advance()?;
                    #[cfg(test)]
                    {
                        self.skip_table_steps += 1;
                    }
                }
            }
        }
        self.pick_smallest();
        Ok(())
    }

    fn seek_with_prefix_skip(&mut self, target: &[u8], probe: &PrefixProbe) -> io::Result<()> {
        for lvl in &mut self.levels {
            lvl.seek_with_prefix_skip(target, probe)?;
        }
        self.pick_smallest();
        Ok(())
    }

    fn seek_for_prev(&mut self, target: &[u8]) -> io::Result<()> {
        // For seek_for_prev, each level positions at the largest key ≤
        // target, and the merging step picks the *largest* across all
        // levels (because ≤ target means "closest to target from below").
        for lvl in &mut self.levels {
            lvl.seek_for_prev(target)?;
        }
        self.pick_largest();
        Ok(())
    }

    fn advance(&mut self) -> io::Result<()> {
        if let Some(idx) = self.current_idx {
            self.levels[idx].advance()?;
        }
        self.pick_smallest();
        Ok(())
    }

    fn advance_backward(&mut self) -> io::Result<()> {
        if let Some(idx) = self.current_idx {
            self.levels[idx].advance_backward()?;
        }
        self.pick_largest();
        Ok(())
    }

    fn key(&self) -> Option<&[u8]> {
        self.current_idx.and_then(|i| self.levels[i].key())
    }

    fn value(&self) -> Option<&[u8]> {
        self.current_idx.and_then(|i| self.levels[i].value())
    }

    fn value_slice(&self) -> Option<DbSlice> {
        self.current_idx.and_then(|i| self.levels[i].value_slice())
    }

    fn pick_smallest(&mut self) {
        let mut best: Option<usize> = None;
        for (i, lvl) in self.levels.iter().enumerate() {
            let Some(k) = lvl.key() else { continue };
            match best {
                None => best = Some(i),
                Some(bi) => {
                    // Safe: best is set so bi has Some key too.
                    let bk = self.levels[bi].key().unwrap();
                    if compare_internal_keys(k, bk).is_lt() {
                        best = Some(i);
                    }
                }
            }
        }
        self.current_idx = best;
    }

    fn pick_largest(&mut self) {
        let mut best: Option<usize> = None;
        for (i, lvl) in self.levels.iter().enumerate() {
            let Some(k) = lvl.key() else { continue };
            match best {
                None => best = Some(i),
                Some(bi) => {
                    let bk = self.levels[bi].key().unwrap();
                    if compare_internal_keys(k, bk).is_gt() {
                        best = Some(i);
                    }
                }
            }
        }
        self.current_idx = best;
    }
}

/// Streaming iterator over a consistent view of the database at a given
/// snapshot sequence. Wraps [`MergingIter`] and adds user-key
/// deduplication, snapshot visibility filtering, tombstone suppression,
/// and bidirectional iteration.
pub(crate) struct RegolithIterator {
    inner: MergingIter,
    snapshot_seq: u64,
    /// Current scan direction. `next()` / `prev()` honor this; calling
    /// the opposite-direction method flips it and re-seeks the merging
    /// iterator so the first move in the new direction lands on the
    /// correct neighbor of `curr_user`.
    direction: Direction,
    /// True when the forward path has positioned the MergingIter on
    /// a visible entry. key()/value() delegate through to the inner
    /// iterator in this state.
    valid_entry: bool,
    /// True once any seek has run, whether or not it landed on a key.
    ///
    /// Distinct from `valid_entry`, which is also false for a cursor that was
    /// seeked past the end of the range. Anything that seeks on a caller's
    /// behalf has to tell those two apart, or it undoes a deliberate seek.
    /// Sits next to the other one-byte state so it costs no extra bytes.
    positioned: bool,
    /// Reusable buffer holding the user key of the current entry.
    /// Used by consume_curr_user_key_forward and covering_rt_seq
    /// during materialization. NOT used by key()/value().
    curr_user_key: Vec<u8>,
    /// Owned storage used only by the reverse iteration path
    /// (materialize_prev_visible), which must accumulate multiple
    /// entries before deciding which one to yield.
    /// The user key and value the reverse cursor is parked on.
    ///
    /// A [`DbSlice`] rather than a `Vec<u8>`: the value is already
    /// resident in a decompressed block or an arena chunk, and holding a
    /// reference to it costs one refcount where copying it costs the
    /// whole value. A reverse scan over large rows is exactly the read
    /// shape chosen to avoid materialising, so paying a copy per row
    /// here would defeat the reason the caller asked for it.
    reverse_curr: Option<(Vec<u8>, u8, DbSlice)>,
    /// Owned storage for the rare merge-result case, where the
    /// value is computed rather than borrowed from a block.
    merge_result: Option<(Vec<u8>, Vec<u8>)>,

    /// The current entry's value when it lives in a blob file, resolved on
    /// the first read of the entry and kept until the cursor lands on the
    /// next one. Empty while the entry's own bytes are the value.
    resolved_value: OnceCell<io::Result<DbSlice>>,
    /// Every range tombstone the iterator must honor, `None` when its
    /// sources hold none. Shared with the memtable levels that hold folds.
    range_tombstones: Option<Arc<ScanTombstones>>,
    /// Pinning handle - keeping this alive guarantees compaction cannot
    /// drop SSTable metadata out from under us. The SsTableReaders owned
    /// by the level iterators similarly keep file handles live.
    _version: Arc<Version>,
    /// Sticky error from the most recent I/O attempt, if any. Cleared on
    /// the next successful seek.
    error: Option<io::Error>,
    /// True when `error` represents a terminal iterator state, such as
    /// constructing an iterator from a closed engine. Terminal errors
    /// are reported by `status` and are not cleared by later seeks.
    terminal_error: bool,
    /// Exclusive upper bound set by [`RegolithIterator::seek_prefix`]. When
    /// `Some`, forward iteration stops as soon as the next visible key
    /// is `>= upper_bound`, confining the scan to the originally seeked
    /// prefix. Cleared by any other seek.
    upper_bound: Option<Vec<u8>>,
    /// Internal entries the forward walk has examined, for tests that bound
    /// how far a seek looks.
    #[cfg(test)]
    visited: usize,
    /// Prefix extractor captured at construction. Used by
    /// [`RegolithIterator::seek_prefix`] to derive the bloom probe for
    /// the caller's query prefix. If the extractor cannot produce a
    /// prefix from the query itself, the scan is a plain upper-bound
    /// scan that rules no table out.
    prefix_extractor: Option<Arc<dyn PrefixExtractor>>,
    /// Optional merge operator. When `Some`, the iterator collapses
    /// merge chains encountered during materialization into a
    /// single final value via [`MergeOperator::full_merge`].
    merge_operator: Option<Arc<dyn MergeOperator>>,
    /// When `true`, the MergingIter is still positioned at the
    /// entry we last yielded (or an older version of the same user
    /// key). The next `next()` must consume the rest of that
    /// user-key group before materializing a new visible entry.
    /// This defers the `consume_curr_user_key_forward` work from
    /// the end of one `next()` to the start of the following one,
    /// halving the number of `advance() + pick_smallest()` cycles
    /// per visible entry in a single-version sequential scan.
    pending_consume: bool,
    /// Last user key handed to the caller during forward iteration.
    /// A sorted merge must yield strictly increasing user keys; a file
    /// whose index has been corrupted into pointing back at a block
    /// already visited would otherwise stream duplicate keys forever,
    /// so a violation is reported as corruption instead of scanned.
    last_forward_user_key: Option<Vec<u8>>,
    /// Keep what [`RegolithIterator::resume`] needs: set for a walk whose
    /// reads can return `WouldBlock` (a `CacheOnly` one), so a `Blocking`
    /// walk pays nothing for it.
    track: bool,
    /// The key the cursor sat on when the step in flight began, kept only
    /// while `track` is set and reused across steps.
    step_from: Vec<u8>,
    /// The operation a `WouldBlock` interrupted, to run again on `resume`.
    resume: Option<Resume>,
}

/// What [`RegolithIterator::resume`] runs again. A seek is run as it was
/// called. A step is run as the seek that lands where the step would have:
/// past the key the cursor sat on, keeping the forward bound the step kept.
/// The view is pinned, so either lands exactly where the interrupted call
/// would have, and nothing is skipped or seen twice.
enum Resume {
    First,
    Last,
    Seek {
        target: Vec<u8>,
        upper: Option<Vec<u8>>,
    },
    ForPrev(Vec<u8>),
    LastBefore(Vec<u8>),
    Prefix(Vec<u8>),
    /// `next()` from the key held: the first visible key above it.
    After {
        key: Vec<u8>,
        upper: Option<Vec<u8>>,
    },
    /// `prev()` from the key held: the last visible key below it.
    Before {
        key: Vec<u8>,
        upper: Option<Vec<u8>>,
    },
}

/// Compute the exclusive upper bound of all keys that start with
/// `prefix`: the shortest byte string strictly greater than every
/// `prefix || ...` key. Returns `None` if `prefix` is empty or
/// consists entirely of `0xff` bytes, in which case every key `>=
/// prefix` is in-bounds.
fn prefix_upper_bound(prefix: &[u8]) -> Option<Vec<u8>> {
    let mut out = prefix.to_vec();
    while let Some(last) = out.last_mut() {
        if *last != 0xff {
            *last += 1;
            return Some(out);
        }
        out.pop();
    }
    None
}

impl RegolithIterator {
    /// Build an iterator over `(active_memtable, frozen_memtables, version)`
    /// at the given snapshot sequence. SSTable readers come directly from
    /// the pinned `Version`, which holds `Arc<LiveSst>`s whose file
    /// descriptors are guaranteed to stay open for the lifetime of any
    /// version that still references them - so the iterator is immune to
    /// concurrent compaction unlinking files.
    pub(crate) fn new(
        active: Arc<MemTable>,
        frozen: Vec<Arc<MemTable>>,
        version: Arc<Version>,
        cache: Arc<BlockCache>,
        snapshot_seq: u64,
        prefix_extractor: Option<Arc<dyn PrefixExtractor>>,
        merge_operator: Option<Arc<dyn MergeOperator>>,
    ) -> Self {
        let mut levels: Vec<LevelIter> = Vec::new();

        // Split the readahead budget before building anything. L0 gets one
        // iterator per file and every level below it gets one, so a fixed
        // ceiling per iterator would let a scan's readahead grow with L0
        // depth, which `level0_stop_writes_trigger` does not bound when it
        // is zero. Dividing a scan-wide budget bounds the total instead. A
        // share smaller than one block simply reads a block at a time,
        // because the span is clamped to at least the block it starts at.
        let sstable_sources = version.plan[0].points.len()
            + version.plan[1..]
                .iter()
                .filter(|l| !l.points.is_empty())
                .count();
        let span_cap = SCAN_SPAN_MAX / (sstable_sources.max(1) as u64);

        // Gathered before the levels are built: a memtable level needs them to
        // decide whether a fold it holds is still the key's state.
        let range_tombstones = Some(ScanTombstones::new(&active, &frozen, &version))
            .filter(|tombstones| !tombstones.is_empty())
            .map(Arc::new);

        levels.push(LevelIter::Memtable(MemtableLevelIter::new(
            active,
            snapshot_seq,
            range_tombstones.as_ref(),
        )));
        for mt in frozen.iter().rev() {
            levels.push(LevelIter::Memtable(MemtableLevelIter::new(
                Arc::clone(mt),
                snapshot_seq,
                range_tombstones.as_ref(),
            )));
        }
        // L0: newest first.
        for file in version.plan[0].points.iter().rev() {
            levels.push(LevelIter::SsTable(SsTableLevelIter::new(
                Arc::clone(&file.reader),
                Arc::clone(&cache),
                span_cap,
            )));
        }
        // L1+: one concatenation iterator per level rather than one
        // LevelIter per file, which `LevelConcatIter` may do only because
        // the files it is handed are sorted and non-overlapping. The plan
        // leaves out the tables holding range tombstones alone: such a table
        // can end on the first key of the data file after it, and
        // `seek_for_prev` would then bisect onto it and report no key while
        // a live one sits in the file after it.
        for files in version.plan.iter().skip(1).map(|plan| &plan.points) {
            if files.is_empty() {
                continue;
            }
            levels.push(LevelIter::LevelConcat(LevelConcatIter::new(
                Arc::clone(files),
                Arc::clone(&cache),
                span_cap,
            )));
        }

        Self {
            inner: MergingIter::new(levels),
            snapshot_seq,
            direction: Direction::Forward,
            valid_entry: false,
            positioned: false,
            curr_user_key: Vec::new(),
            reverse_curr: None,
            merge_result: None,
            resolved_value: OnceCell::new(),
            range_tombstones,
            _version: version,
            error: None,
            terminal_error: false,
            upper_bound: None,
            #[cfg(test)]
            visited: 0,
            prefix_extractor,
            merge_operator,
            pending_consume: false,
            last_forward_user_key: None,
            track: false,
            step_from: Vec::new(),
            resume: None,
        }
    }

    /// Keep what a resume needs from now on, for a walk whose reads can
    /// return `WouldBlock`.
    pub(crate) fn track_resume(&mut self, on: bool) {
        self.track = on;
    }

    /// The last operation stopped on a `WouldBlock`.
    fn blocked(&self) -> bool {
        self.error.as_ref().is_some_and(is_would_block)
    }

    /// When the operation that just ran stopped on a `WouldBlock`, keep what
    /// runs it again.
    fn note(&mut self, resume: impl FnOnce(&Self) -> Resume) {
        self.resume = self.blocked().then(|| resume(self));
    }

    /// Hold the key the cursor sits on before a step, for a walk that
    /// tracks resumes.
    fn mark_step(&mut self) {
        if !self.track {
            return;
        }
        let mut from = std::mem::take(&mut self.step_from);
        from.clear();
        if let Some(key) = self.key() {
            from.extend_from_slice(key);
        }
        self.step_from = from;
    }

    /// Run again the operation a `WouldBlock` interrupted, after its queue
    /// was polled. The walk continues exactly where the interrupted call
    /// would have left it. Does nothing when the last operation did not stop
    /// on a `WouldBlock`.
    pub(crate) fn resume(&mut self) {
        // A value that had to wait is read again when it is asked for: the
        // cursor never left its entry.
        if self
            .resolved_value
            .get()
            .is_some_and(|value| value.as_ref().is_err_and(is_would_block))
        {
            self.resolved_value.take();
            return;
        }
        if !self.blocked() {
            return;
        }
        let Some(resume) = self.resume.take() else {
            return;
        };
        match resume {
            Resume::First => self.seek_to_first(),
            Resume::Last => self.seek_to_last(),
            Resume::Seek { target, upper } => self.seek_below(&target, upper),
            Resume::ForPrev(target) => self.seek_for_prev(&target),
            Resume::LastBefore(bound) => self.seek_to_last_before(&bound),
            Resume::Prefix(prefix) => self.seek_prefix(&prefix),
            Resume::After { key, upper } => self.resume_after(key, upper),
            Resume::Before { key, upper } => {
                self.seek_to_last_before(&key);
                // A step keeps the bound a seek clears.
                self.upper_bound = upper.clone();
                self.note(|_| Resume::Before { key, upper });
            }
        }
    }

    /// Land on the first visible key above `key`, as a `next()` from `key`
    /// does, keeping the forward bound `upper`.
    fn resume_after(&mut self, key: Vec<u8>, upper: Option<Vec<u8>>) {
        self.error = None;
        self.valid_entry = false;
        self.merge_result = None;
        self.reverse_curr = None;
        self.pending_consume = false;
        self.upper_bound = upper;
        self.direction = Direction::Forward;
        if let Err(e) = self.inner.seek(&above_all_versions(&key)) {
            self.error = Some(e);
        } else {
            // Armed with the last key handed out, as after a step.
            self.last_forward_user_key = Some(key.clone());
            self.materialize_next_visible();
        }
        self.note(|it| Resume::After {
            key,
            upper: it.upper_bound.clone(),
        });
    }

    /// Largest seq of any range tombstone covering `user_key` that is
    /// visible at this iterator's snapshot. Returns 0 when none.
    fn covering_rt_seq(&self, user_key: &[u8]) -> u64 {
        self.range_tombstones.as_ref().map_or(0, |tombstones| {
            tombstones.max_covering_seq(user_key, self.snapshot_seq)
        })
    }

    /// Whether any seek has run on this cursor. See the field.
    pub(crate) fn positioned(&self) -> bool {
        self.positioned
    }

    pub(crate) fn seek_to_first(&mut self) {
        self.positioned = true;
        if self.terminal_error {
            return;
        }
        self.error = None;
        self.valid_entry = false;
        self.last_forward_user_key = None;
        self.merge_result = None;
        self.reverse_curr = None;
        self.pending_consume = false;
        self.upper_bound = None;
        self.direction = Direction::Forward;
        if let Err(e) = self.inner.seek_to_first() {
            self.error = Some(e);
        } else {
            self.materialize_next_visible();
        }
        self.note(|_| Resume::First);
    }

    pub(crate) fn seek_to_last(&mut self) {
        self.positioned = true;
        if self.terminal_error {
            return;
        }
        self.error = None;
        self.valid_entry = false;
        self.last_forward_user_key = None;
        self.merge_result = None;
        self.reverse_curr = None;
        self.pending_consume = false;
        self.upper_bound = None;
        self.direction = Direction::Reverse;
        if let Err(e) = self.inner.seek_to_last() {
            self.error = Some(e);
        } else {
            self.materialize_prev_visible();
        }
        self.note(|_| Resume::Last);
    }

    pub(crate) fn seek(&mut self, target: &[u8]) {
        self.seek_below(target, None);
    }

    /// [`seek`](Self::seek), then stop forward iteration before the first
    /// user key `>= upper_bound`. The bound also stops the walk over entries
    /// the snapshot cannot see, so a range scan does not pay for tombstones
    /// and newer versions stored past its end.
    pub(crate) fn seek_bounded(&mut self, target: &[u8], upper_bound: &[u8]) {
        self.seek_below(target, Some(upper_bound.to_vec()));
    }

    fn seek_below(&mut self, target: &[u8], upper_bound: Option<Vec<u8>>) {
        self.positioned = true;
        if self.terminal_error {
            return;
        }
        self.error = None;
        self.valid_entry = false;
        self.last_forward_user_key = None;
        self.merge_result = None;
        self.reverse_curr = None;
        self.pending_consume = false;
        self.upper_bound = upper_bound;
        self.direction = Direction::Forward;
        // Smallest internal key for `target` at any seq: `target || !u64::MAX || 0`.
        // This positions the merging iterator at the newest version of the
        // target user key, or the first user key > target if none exists.
        let search_key = LookupKey::from_prefixed(target, u64::MAX);
        if let Err(e) = self.inner.seek(search_key.internal()) {
            self.error = Some(e);
        } else {
            self.materialize_next_visible();
        }
        self.note(|it| Resume::Seek {
            target: target.to_vec(),
            upper: it.upper_bound.clone(),
        });
    }

    pub(crate) fn seek_for_prev(&mut self, target: &[u8]) {
        self.positioned = true;
        if self.terminal_error {
            return;
        }
        self.error = None;
        self.valid_entry = false;
        self.last_forward_user_key = None;
        self.merge_result = None;
        self.reverse_curr = None;
        self.pending_consume = false;
        self.upper_bound = None;
        self.direction = Direction::Reverse;
        // Reverse-seek to the largest internal key ≤ `target`. Probe with
        // `above_all_versions(target)` so `seek_for_prev` lands at the
        // oldest-seq entry of `target` itself (or of the preceding user
        // key if `target` isn't present). Walking reverse through a
        // user-key group visits entries in ascending seq order, which is
        // exactly what `materialize_prev_visible` expects.
        let probe = above_all_versions(target);
        if let Err(e) = self.inner.seek_for_prev(&probe) {
            self.error = Some(e);
        } else {
            self.materialize_prev_visible();
        }
        self.note(|_| Resume::ForPrev(target.to_vec()));
    }

    /// Position the iterator at the first user key `>= prefix` and
    /// confine forward iteration to keys that start with `prefix`. When
    /// the underlying SSTables have a matching prefix bloom filter,
    /// files that demonstrably cannot contain `prefix` are skipped
    /// entirely; files built without a prefix bloom are consulted
    /// normally (safe superset).
    /// Position the cursor at the newest visible entry whose user key
    /// is strictly below `exclusive_upper`, and switch to reverse
    /// iteration.
    ///
    /// This is the primitive a bounded reverse scan needs.
    /// [`Self::seek_for_prev`] takes an **inclusive** bound, and a
    /// caller holding an exclusive one cannot build an inclusive probe
    /// from it: byte strings have no predecessor, so no suffix of
    /// `0xff` bytes is an upper bound for user keys of every length.
    pub(crate) fn seek_to_last_before(&mut self, exclusive_upper: &[u8]) {
        self.positioned = true;
        if self.terminal_error {
            return;
        }
        self.error = None;
        self.valid_entry = false;
        self.last_forward_user_key = None;
        self.merge_result = None;
        self.reverse_curr = None;
        self.pending_consume = false;
        self.upper_bound = None;
        self.direction = Direction::Reverse;
        // `lookup_key(bound, u64::MAX)` encodes as `bound || 00*8 ||
        // 00`, the smallest internal key any entry for user key `bound`
        // could carry. Every internal key strictly below it belongs to
        // a user key strictly below `bound`, whatever its length.
        self.seek_last_below(exclusive_upper);
        self.note(|_| Resume::LastBefore(exclusive_upper.to_vec()));
    }

    fn seek_last_below(&mut self, exclusive_upper: &[u8]) {
        let probe = encode_internal_key(exclusive_upper, u64::MAX, VALUE_TYPE_DELETION);
        if let Err(e) = self.inner.seek_for_prev(&probe) {
            self.error = Some(e);
            return;
        }
        // `seek_for_prev` is inclusive, so step back over the one entry
        // shape that can equal the probe: user key `bound` at seq
        // `u64::MAX`. The engine never allocates that sequence, so this
        // normally runs zero times; the loop makes the bound exact
        // rather than exact in practice.
        while let Some(k) = self.inner.key() {
            if user_key_of(k) < exclusive_upper {
                break;
            }
            if let Err(e) = self.inner.advance_backward() {
                self.error = Some(e);
                return;
            }
        }
        self.materialize_prev_visible();
    }

    pub(crate) fn seek_prefix(&mut self, prefix: &[u8]) {
        self.positioned = true;
        if self.terminal_error {
            return;
        }
        self.error = None;
        self.valid_entry = false;
        self.last_forward_user_key = None;
        self.merge_result = None;
        self.reverse_curr = None;
        self.pending_consume = false;
        self.direction = Direction::Forward;
        self.upper_bound = prefix_upper_bound(prefix);

        // Consult per-SSTable prefix blooms when the extractor can
        // derive the same kind of bloom key from the query prefix that
        // was indexed for table keys. This lets a fixed-length
        // extractor skip whole files for longer prefixes that share
        // the indexed stem. Each table is asked in the form its own
        // prefix bloom was built in.
        let search_key = LookupKey::from_prefixed(prefix, u64::MAX);
        let res = match self.prefix_extractor.as_deref() {
            Some(extractor) => self
                .inner
                .seek_with_prefix_skip(search_key.internal(), &PrefixProbe::new(extractor, prefix)),
            None => self.inner.seek(search_key.internal()),
        };
        if let Err(e) = res {
            self.error = Some(e);
        } else {
            self.materialize_next_visible();
        }
        self.note(|_| Resume::Prefix(prefix.to_vec()));
    }

    pub(crate) fn next(&mut self) {
        if !self.valid() {
            return;
        }
        self.mark_step();
        self.step_forward();
        self.note(|it| Resume::After {
            key: it.step_from.clone(),
            upper: it.upper_bound.clone(),
        });
    }

    /// The body of `next`. Each part stops at the first failed read: the
    /// merge is then half moved, and walking on would report the wreck (a
    /// key seen twice reads as corruption) instead of the failure.
    fn step_forward(&mut self) {
        if self.direction == Direction::Reverse {
            self.flip_to_forward();
            if self.stopped() {
                return;
            }
        }
        self.merge_result = None;
        if self.pending_consume {
            self.consume_curr_user_key_forward();
            self.pending_consume = false;
            if self.stopped() {
                return;
            }
        }
        self.materialize_next_visible();
    }

    /// Whether the last read failed. If so the cursor leaves its entry, so
    /// nothing reads the half-moved merge as a position.
    fn stopped(&mut self) -> bool {
        if self.error.is_none() {
            return false;
        }
        self.valid_entry = false;
        self.merge_result = None;
        self.reverse_curr = None;
        true
    }

    pub(crate) fn prev(&mut self) {
        if !self.valid() {
            return;
        }
        self.mark_step();
        self.step_backward();
        self.note(|it| Resume::Before {
            key: it.step_from.clone(),
            upper: it.upper_bound.clone(),
        });
    }

    /// The body of `prev`, stopping at the first failed read as
    /// `step_forward` does.
    fn step_backward(&mut self) {
        if self.pending_consume {
            self.consume_curr_user_key_forward();
            self.pending_consume = false;
            if self.stopped() {
                return;
            }
        }
        self.merge_result = None;
        if self.direction == Direction::Forward {
            self.flip_to_reverse();
            if self.stopped() {
                return;
            }
        }
        self.reverse_curr = None;
        self.materialize_prev_visible();
    }

    pub(crate) fn valid(&self) -> bool {
        if self.error.is_some() || self.resolved_failed() {
            return false;
        }
        match self.direction {
            Direction::Forward => self.valid_entry || self.merge_result.is_some(),
            Direction::Reverse => self.reverse_curr.is_some(),
        }
    }

    pub(crate) fn key(&self) -> Option<&[u8]> {
        match self.direction {
            Direction::Forward => {
                if let Some((k, _)) = &self.merge_result {
                    return Some(k.as_slice());
                }
                if !self.valid_entry {
                    return None;
                }
                self.inner.key().map(user_key_of)
            }
            Direction::Reverse => self.reverse_curr.as_ref().map(|(k, _, _)| k.as_slice()),
        }
    }

    pub(crate) fn value(&self) -> Option<&[u8]> {
        match self.direction {
            Direction::Forward => {
                if let Some((_, v)) = &self.merge_result {
                    return Some(v.as_slice());
                }
                if !self.valid_entry {
                    return None;
                }
                match self.resolved_body() {
                    Some(body) => match body {
                        Ok(bytes) => Some(bytes.as_slice()),
                        Err(_) => None,
                    },
                    None => self.inner.value(),
                }
            }
            Direction::Reverse => {
                let (_, vt, body) = self.reverse_curr.as_ref()?;
                if *vt != VALUE_TYPE_BLOB_INDEX {
                    return Some(body.as_slice());
                }
                match self.resolved_reverse() {
                    Ok(bytes) => Some(bytes.as_slice()),
                    Err(_) => None,
                }
            }
        }
    }

    /// The current value as an owning view over whatever already holds
    /// it. Zero-copy in both directions while iterating SSTables; a copy
    /// for a memtable-resident entry and for a merge result, both of
    /// which own their bytes separately.
    pub(crate) fn value_slice(&self) -> Option<DbSlice> {
        match self.direction {
            Direction::Forward => {
                if let Some((_, v)) = &self.merge_result {
                    return Some(DbSlice::from_vec(v.clone()));
                }
                if !self.valid_entry {
                    return None;
                }
                match self.resolved_body() {
                    Some(Ok(bytes)) => Some(bytes.clone()),
                    Some(Err(_)) => None,
                    None => self.inner.value_slice(),
                }
            }
            Direction::Reverse => {
                let (_, vt, body) = self.reverse_curr.as_ref()?;
                if *vt != VALUE_TYPE_BLOB_INDEX {
                    return Some(body.clone());
                }
                match self.resolved_reverse() {
                    Ok(bytes) => Some(bytes.clone()),
                    Err(_) => None,
                }
            }
        }
    }

    /// The forward entry's value when it is a blob pointer, resolved on the
    /// first read of the entry and kept until the cursor moves. `None` when
    /// the entry's own bytes are the value, so no cache is touched on the
    /// hot inline path.
    fn resolved_body(&self) -> Option<&io::Result<DbSlice>> {
        let ik = self.inner.key()?;
        let (uk, _, vt) = decode_internal_key(ik);
        if vt != VALUE_TYPE_BLOB_INDEX {
            return None;
        }
        Some(self.resolved_value.get_or_init(|| {
            let body = self.inner.value_slice().unwrap_or_else(DbSlice::empty);
            match self.resolve_body(uk, vt, body.as_slice())? {
                Some(bytes) => Ok(bytes),
                None => Ok(body),
            }
        }))
    }

    /// The reverse entry's value when it is a blob pointer, resolved on the
    /// first read of the entry and kept until the cursor moves.
    fn resolved_reverse(&self) -> &io::Result<DbSlice> {
        self.resolved_value.get_or_init(|| {
            let Some((group, vt, body)) = self.reverse_curr.as_ref() else {
                return Ok(DbSlice::empty());
            };
            match self.resolve_body(group, *vt, body.as_slice())? {
                Some(bytes) => Ok(bytes),
                None => Ok(body.clone()),
            }
        })
    }

    /// Whether the current entry's lazy resolve failed.
    fn resolved_failed(&self) -> bool {
        matches!(self.resolved_value.get(), Some(Err(_)))
    }

    pub(crate) fn status(&self) -> io::Result<()> {
        if let Some(e) = &self.error {
            return Err(crate::Error::clone_io(e));
        }
        // A lazy resolve's failure is only reached by reading the value, and
        // is reported here as a block read's failure is.
        if let Some(Err(e)) = self.resolved_value.get() {
            return Err(crate::Error::clone_io(e));
        }
        Ok(())
    }

    pub(crate) fn set_error(&mut self, err: io::Error) {
        self.error = Some(err);
        self.terminal_error = true;
        self.valid_entry = false;
        self.merge_result = None;
        self.reverse_curr = None;
    }

    /// Walk the merging iterator forward until the first user key whose
    /// most-recent visible version is a live value; set `curr_user` to it
    /// and advance the inner iterator past every remaining entry in that
    /// user-key group. If no live user key remains, `curr_user` stays
    /// `None` and the iterator becomes invalid.
    /// Consume all remaining entries with the same user key as
    /// `self.curr_user`. Borrows `self.inner` and `self.curr_user`
    /// in non-overlapping scopes so the borrow checker is satisfied.
    fn consume_curr_user_key_forward(&mut self) {
        // The inner iterator is positioned at the entry we just
        // yielded. Advance past it unconditionally - we know it
        // matches curr_user_key, so the first-iteration check is
        // wasted work. This saves one decode_internal_key +
        // one comparison per visible entry in the common case.
        if let Err(e) = self.inner.advance() {
            self.error = Some(e);
            return;
        }
        // Advance past the older versions of the same user key; after
        // MAX_SEQUENTIAL_VERSION_SKIPS of them, one seek skips the rest.
        let mut steps = 0;
        loop {
            let matches = {
                let Some(ik) = self.inner.key() else {
                    return;
                };
                let (uk, _, _) = decode_internal_key(ik);
                uk == self.curr_user_key.as_slice()
            };
            if !matches {
                return;
            }
            #[cfg(test)]
            {
                self.visited += 1;
            }
            if steps >= MAX_SEQUENTIAL_VERSION_SKIPS && self.inner.current_is_memtable() {
                if let Err(e) = self.inner.skip_user_key(&self.curr_user_key) {
                    self.error = Some(e);
                }
                return;
            }
            steps += 1;
            if let Err(e) = self.inner.advance() {
                self.error = Some(e);
                return;
            }
        }
    }

    /// The value the cursor's body must be handed back as: `None` when the
    /// body is the value itself, which is every body whose entry is not a
    /// blob index.
    fn resolve_current_body(&self, user_key: &[u8], value_type: u8) -> io::Result<Option<DbSlice>> {
        let Some(value) = self.inner.value_slice() else {
            return Ok(None);
        };
        self.resolve_body(user_key, value_type, value.as_slice())
    }

    fn resolve_body(
        &self,
        user_key: &[u8],
        value_type: u8,
        value: &[u8],
    ) -> io::Result<Option<DbSlice>> {
        if value_type != VALUE_TYPE_BLOB_INDEX {
            return Ok(None);
        }
        match super::blob::resolve::body(
            &self._version,
            user_key,
            value_type,
            value,
            super::blob::resolve::Want::Bytes,
        )? {
            super::blob::resolve::Body::Inline => Ok(None),
            super::blob::resolve::Body::Bytes(bytes) => Ok(Some(bytes)),
            // A `Bytes` request never answers with a length: reading one as
            // the value would hand back the pointer's 29 bytes.
            super::blob::resolve::Body::Length(len) => Err(super::blob::corrupt(format!(
                "the body for a {}-byte key resolved to {len} bytes instead of its bytes",
                user_key.len()
            ))),
        }
    }

    fn materialize_next_visible(&mut self) {
        self.valid_entry = false;
        self.resolved_value.take();
        loop {
            let Some(ik) = self.inner.key() else {
                return;
            };
            #[cfg(test)]
            {
                self.visited += 1;
            }
            let (uk, seq, vt) = decode_internal_key(ik);

            let went_backwards = self
                .last_forward_user_key
                .as_deref()
                .is_some_and(|last| uk <= last);
            if went_backwards {
                self.error = Some(io::Error::new(
                    io::ErrorKind::InvalidData,
                    "SSTable iteration went backwards: file index or data block is corrupt",
                ));
                return;
            }

            if let Some(ub) = self.upper_bound.as_deref()
                && uk >= ub
            {
                return;
            }

            if seq > self.snapshot_seq {
                if let Err(e) = self.inner.advance() {
                    self.error = Some(e);
                    return;
                }
                continue;
            }

            // Inline the RT check: skip the function call when
            // there are no range tombstones (the common case in
            // sequential scans). This saves ~5ns per entry.
            let rt_seq = if self.range_tombstones.is_none() {
                0
            } else {
                self.covering_rt_seq(uk)
            };
            if rt_seq > seq {
                self.curr_user_key.clear();
                self.curr_user_key.extend_from_slice(uk);
                self.consume_curr_user_key_forward();
                if self.error.is_some() {
                    return;
                }
                continue;
            }
            match vt {
                VALUE_TYPE_DELETION => {
                    self.curr_user_key.clear();
                    self.curr_user_key.extend_from_slice(uk);
                    self.consume_curr_user_key_forward();
                    if self.error.is_some() {
                        return;
                    }
                    continue;
                }
                VALUE_TYPE_MERGE => {
                    let uk_owned = uk.to_vec();
                    match self.collapse_merge_chain_forward(&uk_owned, rt_seq) {
                        // A read under the chain failed part way.
                        Ok(_) if self.error.is_some() => return,
                        Ok(Some(v)) => {
                            self.curr_user_key.clear();
                            self.curr_user_key.extend_from_slice(&uk_owned);
                            self.last_forward_user_key = Some(uk_owned.clone());
                            self.merge_result = Some((uk_owned, v));
                            self.pending_consume = false;
                            return;
                        }
                        Ok(None) => continue,
                        Err(e) => {
                            self.error = Some(e);
                            return;
                        }
                    }
                }
                _vt => {
                    // A pointer's bytes are resolved on the first read of the
                    // entry, so a keys-only scan reads no blob file.
                    // Zero-copy hot path: record the user key for
                    // consume/dedup logic and mark the entry valid.
                    // key()/value() delegate to self.inner.
                    self.curr_user_key.clear();
                    self.curr_user_key.extend_from_slice(uk);
                    match self.last_forward_user_key.as_mut() {
                        Some(last) => {
                            last.clear();
                            last.extend_from_slice(uk);
                        }
                        None => self.last_forward_user_key = Some(uk.to_vec()),
                    }
                    self.valid_entry = true;
                    self.pending_consume = true;
                    return;
                }
            }
        }
    }

    /// Collect every visible entry for `user_key` starting from the
    /// iterator's current forward position, expecting the newest
    /// entry to be a merge operand. Walks through successive older
    /// entries in the same user-key group (which sort after the
    /// merge in internal-key order) until a terminator (Value or
    /// Deletion) is reached, the user key changes, or we run off
    /// the end. Calls the merge operator to materialize the final
    /// value and advances the inner iterator past the entire group.
    ///
    /// Returns `Ok(Some(value))` on success, `Ok(None)` when the
    /// chain collapses to a deletion (caller should try the next
    /// user key), or `Err` when the merge operator fails.
    ///
    /// `rt_seq` is the covering range-tombstone seq; entries with
    /// `seq <= rt_seq` are hidden by it and terminate the walk as
    /// if a deletion had been reached.
    fn collapse_merge_chain_forward(
        &mut self,
        user_key: &[u8],
        rt_seq: u64,
    ) -> io::Result<Option<Vec<u8>>> {
        let merge_op = match self.merge_operator.clone() {
            Some(op) => op,
            None => {
                // No merge operator - can't collapse. Treat
                // merges as invisible: without an operator there
                // is no way to produce a value from the chain, so
                // reads see the key as missing.
                self.consume_user_key_forward(user_key);
                return Ok(None);
            }
        };

        // Operands collected oldest-first so we can pass them to
        // `full_merge` in the expected order. We build newest-first
        // while walking forward and reverse at the end.
        let mut operands_newest_first: Vec<Vec<u8>> = Vec::new();
        let mut base: Option<Vec<u8>> = None;
        let mut had_terminator = false;

        #[allow(clippy::while_let_loop)]
        loop {
            let Some(ik) = self.inner.key() else { break };
            let (uk, seq, vt) = decode_internal_key(ik);
            if uk != user_key {
                break;
            }
            #[cfg(test)]
            {
                self.visited += 1;
            }
            if seq > self.snapshot_seq {
                // Invisible: skip without adding to chain.
                self.inner.advance()?;
                continue;
            }
            if rt_seq > 0 && seq <= rt_seq {
                // Range tombstone hides this and every older entry
                // for the same user key - synthesize a deletion
                // terminator and stop.
                base = None;
                had_terminator = true;
                self.consume_user_key_forward(user_key);
                break;
            }
            // A merge operator may not fold a pointer's 29 bytes in place of
            // the value it names, so a base is resolved before it joins.
            let value = if vt == VALUE_TYPE_BLOB_INDEX {
                match self.resolve_current_body(uk, vt) {
                    Ok(Some(resolved)) => resolved.into_vec(),
                    Ok(None) => self.inner.value().map(|s| s.to_vec()).unwrap_or_default(),
                    // The caller reads the error off `self`, as it does for
                    // every other failure inside this walk.
                    Err(e) => return Err(e),
                }
            } else {
                self.inner.value().map(|s| s.to_vec()).unwrap_or_default()
            };
            match vt {
                VALUE_TYPE_MERGE => {
                    operands_newest_first.push(value);
                    self.inner.advance()?;
                }
                VALUE_TYPE_DELETION => {
                    base = None;
                    had_terminator = true;
                    self.consume_user_key_forward(user_key);
                    break;
                }
                vt if is_live_value(vt) => {
                    base = Some(value);
                    had_terminator = true;
                    self.consume_user_key_forward(user_key);
                    break;
                }
                _ => {
                    self.inner.advance()?;
                }
            }
        }
        let _ = had_terminator;

        if operands_newest_first.is_empty() {
            // No merges - shouldn't happen because caller saw a
            // merge at the head, but handle it safely.
            return Ok(base);
        }

        let operand_refs: Vec<&[u8]> = operands_newest_first
            .iter()
            .rev()
            .map(|v| v.as_slice())
            .collect();
        apply_merge(merge_op.as_ref(), user_key, base.as_deref(), &operand_refs).map(Some)
    }

    /// Walk the merging iterator **backward** until we find a user key
    /// whose newest visible version (at `snapshot_seq`) is a live value.
    ///
    /// In reverse walk, a user-key group is visited in *ascending* seq
    /// order (because higher seq produces a smaller internal key, which
    /// comes later in reverse order). We scan the whole group, keeping
    /// track of the highest visible seq we see - that is the winning
    /// version. If it's a tombstone the group is skipped; otherwise it
    /// is emitted.
    ///
    /// The group is collected raw: only the version the scan hands back,
    /// and the operands folded onto it, are resolved out of their blob
    /// files, so a version something newer shadows is never read.
    fn materialize_prev_visible(&mut self) {
        self.resolved_value.take();
        loop {
            let Some(ik) = self.inner.key() else {
                self.reverse_curr = None;
                return;
            };
            let (uk, _, _) = decode_internal_key(ik);
            let group = uk.to_vec();

            let rt_seq = self.covering_rt_seq(&group);
            let mut collected: Vec<KeyVersion> = Vec::new();

            while let Some(ik2) = self.inner.key() {
                let (uk2, seq, vt) = decode_internal_key(ik2);
                if uk2 != group.as_slice() {
                    break;
                }
                if seq <= self.snapshot_seq && (rt_seq == 0 || seq > rt_seq) {
                    collected.push((
                        seq,
                        vt,
                        self.inner.value_slice().unwrap_or_else(DbSlice::empty),
                    ));
                }
                if let Err(e) = self.inner.advance_backward() {
                    self.error = Some(e);
                    self.reverse_curr = None;
                    return;
                }
            }

            if collected.is_empty() {
                continue;
            }

            let mut terminator_idx: Option<usize> = None;
            for (i, (_, vt, _)) in collected.iter().enumerate().rev() {
                if *vt != VALUE_TYPE_MERGE {
                    terminator_idx = Some(i);
                    break;
                }
            }

            let (base, operand_range_start) = match terminator_idx {
                Some(i) if is_live_value(collected[i].1) => (Some(i), i + 1),
                Some(i) => (None, i + 1),
                None => (None, 0),
            };

            let operand_slice = &collected[operand_range_start..];
            if operand_slice.is_empty() {
                // The one version the scan returns keeps its stored body; a
                // pointer is resolved on the first read of the entry.
                match base {
                    Some(i) => {
                        self.reverse_curr = Some((group, collected[i].1, collected[i].2.clone()));
                        return;
                    }
                    None => continue,
                }
            }

            let base = match base {
                Some(i) => {
                    match self.resolve_body(&group, collected[i].1, collected[i].2.as_slice()) {
                        Ok(Some(resolved)) => Some(resolved),
                        Ok(None) => Some(collected[i].2.clone()),
                        Err(e) => {
                            self.error = Some(e);
                            self.reverse_curr = None;
                            return;
                        }
                    }
                }
                None => None,
            };

            let Some(merge_op) = self.merge_operator.clone() else {
                continue;
            };
            // Operands join the fold as bytes, resolved only here: a merge
            // operator may not fold a pointer's 29 bytes in place of the
            // value it names.
            let mut operands: Vec<DbSlice> = Vec::with_capacity(operand_slice.len());
            for (_, vt, body) in operand_slice {
                match self.resolve_body(&group, *vt, body.as_slice()) {
                    Ok(Some(resolved)) => operands.push(resolved),
                    Ok(None) => operands.push(body.clone()),
                    Err(e) => {
                        self.error = Some(e);
                        self.reverse_curr = None;
                        return;
                    }
                }
            }
            let operand_refs: Vec<&[u8]> = operands.iter().map(DbSlice::as_slice).collect();
            let base_bytes = base.as_ref().map(DbSlice::as_slice);
            match apply_merge(merge_op.as_ref(), &group, base_bytes, &operand_refs) {
                Ok(v) => {
                    self.reverse_curr = Some((group, VALUE_TYPE_VALUE, DbSlice::from_vec(v)));
                    return;
                }
                Err(declined) => {
                    self.error = Some(declined);
                    self.reverse_curr = None;
                    return;
                }
            }
        }
    }

    /// Advance the merging iterator forward past every entry whose user
    /// key matches `user_key`; after [`MAX_SEQUENTIAL_VERSION_SKIPS`] of
    /// them, one seek skips the rest.
    fn consume_user_key_forward(&mut self, user_key: &[u8]) {
        let mut steps = 0;
        loop {
            let Some(ik) = self.inner.key() else { return };
            let (uk, _, _) = decode_internal_key(ik);
            if uk != user_key {
                return;
            }
            #[cfg(test)]
            {
                self.visited += 1;
            }
            if steps >= MAX_SEQUENTIAL_VERSION_SKIPS && self.inner.current_is_memtable() {
                if let Err(e) = self.inner.skip_user_key(user_key) {
                    self.error = Some(e);
                }
                return;
            }
            steps += 1;
            if let Err(e) = self.inner.advance() {
                self.error = Some(e);
                return;
            }
        }
    }

    /// Switch from reverse to forward iteration. After a reverse pass
    /// just emitted `curr_user`, the merging iterator's level cursors
    /// are positioned in the *previous* user-key group. Re-seek every
    /// level forward to just past the last version of `curr_user` so the
    /// next forward step lands on the immediately following user key.
    fn flip_to_forward(&mut self) {
        let Some((uk, _, _)) = &self.reverse_curr else {
            return;
        };
        let probe = above_all_versions(uk);
        if let Err(e) = self.inner.seek(&probe) {
            self.error = Some(e);
        }
        self.reverse_curr = None;
        self.direction = Direction::Forward;
        self.last_forward_user_key = None;
    }

    /// Switch from forward to reverse iteration. After a forward pass
    /// just emitted `curr_user`, re-seek every level backward to just
    /// before the smallest internal key of `curr_user` so the next
    /// reverse step lands on the immediately preceding user key.
    fn flip_to_reverse(&mut self) {
        // In forward mode, the current user key is in curr_user_key
        // (for normal entries) or merge_result (for merge results).
        let uk: Vec<u8> = if let Some((k, _)) = &self.merge_result {
            k.clone()
        } else {
            self.curr_user_key.clone()
        };
        if uk.is_empty() {
            return;
        }
        let probe = LookupKey::from_prefixed(&uk, u64::MAX);
        if let Err(e) = self.inner.seek_for_prev(probe.internal()) {
            self.error = Some(e);
        }
        self.valid_entry = false;
        self.merge_result = None;
        self.direction = Direction::Reverse;
    }
}

#[cfg(test)]
mod bounded_seek_tests {
    use crate::column_family::{DEFAULT_CF_ID, prefix_key};
    use crate::{Db, Options};

    const TOMBSTONES: usize = 1_000;

    fn key(user: &[u8]) -> Vec<u8> {
        prefix_key(DEFAULT_CF_ID, user)
    }

    /// `a/1` live, `TOMBSTONES` deleted keys under `b/`, `c` live.
    fn db_with_tombstones_past_a() -> (Db, tempfile::TempDir) {
        let dir = tempfile::tempdir().unwrap();
        let db = Db::open(dir.path(), Options::default()).unwrap();
        db.put(b"a/1", b"live").unwrap();
        for i in 0..TOMBSTONES {
            let k = format!("b/{i:04}");
            db.put(k.as_bytes(), b"gone").unwrap();
            db.delete(k.as_bytes()).unwrap();
        }
        db.put(b"c", b"live").unwrap();
        (db, dir)
    }

    #[test]
    fn an_unbounded_seek_walks_the_tombstones_after_its_range() {
        let (db, _dir) = db_with_tombstones_past_a();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek(&key(b"a/"));
        assert_eq!(iter.key(), Some(key(b"a/1").as_slice()));
        iter.next();
        assert_eq!(iter.key(), Some(key(b"c").as_slice()));
        assert!(iter.visited > TOMBSTONES, "visited {}", iter.visited);
    }

    #[test]
    fn a_bounded_seek_stops_at_its_bound() {
        let (db, _dir) = db_with_tombstones_past_a();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek_bounded(&key(b"a/"), &key(b"b/"));
        assert_eq!(iter.key(), Some(key(b"a/1").as_slice()));
        iter.next();
        assert!(!iter.valid());
        assert!(iter.visited <= 3, "visited {}", iter.visited);
    }

    #[test]
    fn a_bounded_seek_past_its_bound_is_empty() {
        let (db, _dir) = db_with_tombstones_past_a();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek_bounded(&key(b"b/"), &key(b"a/2"));
        assert!(!iter.valid());
        assert!(iter.status().is_ok());
        assert!(iter.visited <= 1, "visited {}", iter.visited);
    }
}

#[cfg(test)]
mod version_skip_tests {
    use crate::column_family::{DEFAULT_CF_ID, prefix_key};
    use crate::{Db, Options};

    const VERSIONS: usize = 1_000;

    fn key(user: &[u8]) -> Vec<u8> {
        prefix_key(DEFAULT_CF_ID, user)
    }

    /// `a` rewritten `VERSIONS` times, then `b`, all in the memtable. Returns
    /// the sequence number after `a`'s first version.
    fn db_with_a_rewritten() -> (Db, tempfile::TempDir, u64) {
        let dir = tempfile::tempdir().unwrap();
        let db = Db::open(dir.path(), Options::default()).unwrap();
        db.put(b"a", b"0").unwrap();
        let first = db.engine.snapshot_seq();
        for i in 1..VERSIONS {
            db.put(b"a", i.to_string().as_bytes()).unwrap();
        }
        db.put(b"b", b"live").unwrap();
        (db, dir, first)
    }

    #[test]
    fn a_step_past_a_rewritten_key_seeks_over_its_older_versions() {
        let (db, _dir, _) = db_with_a_rewritten();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek(&key(b"a"));
        assert_eq!(iter.value(), Some(format!("{}", VERSIONS - 1).as_bytes()));
        iter.next();
        assert_eq!(iter.key(), Some(key(b"b").as_slice()));
        assert_eq!(iter.value(), Some(b"live".as_slice()));
        // Without the seek the step walks all VERSIONS - 1 older versions.
        assert!(iter.visited <= 12, "visited {}", iter.visited);
        iter.next();
        assert!(!iter.valid());
        assert!(iter.status().is_ok());
    }

    #[test]
    fn a_rewritten_then_deleted_key_is_skipped_with_a_seek() {
        let (db, _dir, _) = db_with_a_rewritten();
        db.delete(b"a").unwrap();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek(&key(b"a"));
        assert_eq!(iter.key(), Some(key(b"b").as_slice()));
        // Without the seek the deletion's group walks all VERSIONS versions.
        assert!(iter.visited <= 12, "visited {}", iter.visited);
        assert!(iter.status().is_ok());
    }

    #[test]
    fn an_older_snapshot_still_reads_its_own_version_and_moves_on() {
        let (db, _dir, first) = db_with_a_rewritten();
        let mut iter = db.engine.new_iter_at(first);
        iter.seek(&key(b"a"));
        assert_eq!(iter.value(), Some(b"0".as_slice()));
        iter.next();
        assert!(!iter.valid(), "b is newer than the snapshot");
        assert!(iter.status().is_ok());
    }

    #[test]
    fn versions_split_between_a_table_and_the_memtable_are_skipped_on_both() {
        let dir = tempfile::tempdir().unwrap();
        let db = Db::open(dir.path(), Options::default()).unwrap();
        for i in 0..VERSIONS {
            db.put(b"a", i.to_string().as_bytes()).unwrap();
        }
        db.put(b"c", b"flushed").unwrap();
        db.flush().unwrap();
        for i in VERSIONS..2 * VERSIONS {
            db.put(b"a", i.to_string().as_bytes()).unwrap();
        }
        db.put(b"b", b"live").unwrap();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek(&key(b"a"));
        assert_eq!(
            iter.value(),
            Some(format!("{}", 2 * VERSIONS - 1).as_bytes())
        );
        let mut rest = Vec::new();
        iter.next();
        while let Some(k) = iter.key() {
            rest.push(k.to_vec());
            iter.next();
        }
        assert!(iter.status().is_ok());
        assert_eq!(rest, vec![key(b"b"), key(b"c")]);
        assert!(iter.visited <= 30, "visited {}", iter.visited);
        // Table levels step through a skipped key's versions rather than
        // seek: a seek there measured 4.3% slower on cold table scans.
        assert!(
            iter.inner.skip_table_steps >= VERSIONS - 1,
            "table steps {}",
            iter.inner.skip_table_steps
        );
    }

    #[test]
    fn a_merge_chain_stops_at_its_base_and_skips_the_older_versions_below_it() {
        struct Sum;
        impl crate::options::MergeOperator for Sum {
            fn name(&self) -> &'static str {
                "sum"
            }
            fn full_merge(
                &self,
                _key: &[u8],
                base: Option<&[u8]>,
                operands: &[&[u8]],
            ) -> Option<Vec<u8>> {
                let mut total = base.map(|b| u64::from_be_bytes(b.try_into().unwrap()))?;
                for op in operands {
                    total = total.checked_add(u64::from_be_bytes((*op).try_into().unwrap()))?;
                }
                Some(total.to_be_bytes().to_vec())
            }
        }
        let dir = tempfile::tempdir().unwrap();
        let opts = Options::default().merge_operator(Some(std::sync::Arc::new(Sum) as _));
        let db = Db::open(dir.path(), opts).unwrap();
        for i in 0..VERSIONS {
            db.put(b"a", &(i as u64).to_be_bytes()).unwrap();
        }
        db.put(b"a", &100u64.to_be_bytes()).unwrap();
        for i in 1..=3u64 {
            db.merge(b"a", &i.to_be_bytes()).unwrap();
        }
        db.put(b"c", b"live").unwrap();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek(&key(b"a"));
        assert_eq!(iter.key(), Some(key(b"a").as_slice()));
        assert_eq!(iter.value(), Some(106u64.to_be_bytes().as_slice()));
        // `consume_user_key_forward` skips the base and every older version.
        assert!(iter.inner.skip_memtable_seeks >= 1, "no memtable skip");
        assert!(iter.visited <= 20, "visited {}", iter.visited);
        iter.next();
        assert_eq!(iter.key(), Some(key(b"c").as_slice()));
        assert_eq!(iter.value(), Some(b"live".as_slice()));
        assert!(iter.status().is_ok());
    }

    #[test]
    fn prev_after_a_skip_lands_on_the_rewritten_key_before_it() {
        let (db, _dir, _) = db_with_a_rewritten();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek(&key(b"a"));
        assert_eq!(iter.value(), Some(format!("{}", VERSIONS - 1).as_bytes()));
        iter.next();
        assert_eq!(iter.key(), Some(key(b"b").as_slice()));
        assert!(iter.inner.skip_memtable_seeks >= 1, "no memtable skip");
        assert!(iter.visited <= 12, "visited {}", iter.visited);
        iter.prev();
        assert_eq!(iter.key(), Some(key(b"a").as_slice()));
        assert_eq!(iter.value(), Some(format!("{}", VERSIONS - 1).as_bytes()));
        assert!(iter.status().is_ok());
    }

    #[test]
    fn a_range_tombstone_over_a_rewritten_key_skips_it_with_a_seek() {
        let dir = tempfile::tempdir().unwrap();
        let db = Db::open(dir.path(), Options::default()).unwrap();
        for i in 0..VERSIONS {
            db.put(b"a", i.to_string().as_bytes()).unwrap();
        }
        db.put(b"b", b"live").unwrap();
        db.delete_range(b"a", b"b").unwrap();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek(&key(b"a"));
        assert_eq!(iter.key(), Some(key(b"b").as_slice()));
        assert_eq!(iter.value(), Some(b"live".as_slice()));
        // `rt_seq > seq` consumes the whole rewritten group through
        // `consume_curr_user_key_forward`, which must skip past it.
        assert!(iter.inner.skip_memtable_seeks >= 1, "no memtable skip");
        assert!(iter.visited <= 15, "visited {}", iter.visited);
        assert!(iter.status().is_ok());
    }

    #[test]
    fn a_prefix_scan_skips_a_rewritten_key_inside_its_prefix() {
        let dir = tempfile::tempdir().unwrap();
        let db = Db::open(dir.path(), Options::default()).unwrap();
        for i in 0..VERSIONS {
            db.put(b"p/a", i.to_string().as_bytes()).unwrap();
        }
        db.put(b"p/b", b"live").unwrap();
        db.put(b"q", b"outside").unwrap();
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek_prefix(&key(b"p/"));
        assert_eq!(iter.key(), Some(key(b"p/a").as_slice()));
        iter.next();
        assert_eq!(iter.key(), Some(key(b"p/b").as_slice()));
        assert!(iter.status().is_ok());
        assert!(iter.visited <= 16, "visited {}", iter.visited);
    }
}

#[cfg(test)]
mod fold_scan_tests {
    use crate::column_family::{DEFAULT_CF_ID, prefix_key};
    use crate::{Db, MergeOperator, Options};
    use std::num::NonZeroUsize;
    use std::sync::Arc;

    /// Concatenates its operands, oldest first: associative, and not
    /// commutative, so a fold in the wrong order shows.
    struct Chain;

    impl MergeOperator for Chain {
        fn name(&self) -> &'static str {
            "chain"
        }

        fn full_merge(
            &self,
            _key: &[u8],
            base: Option<&[u8]>,
            operands: &[&[u8]],
        ) -> Option<Vec<u8>> {
            let mut out = base.map(<[u8]>::to_vec).unwrap_or_default();
            for operand in operands {
                out.extend_from_slice(operand);
            }
            Some(out)
        }

        fn partial_merge(&self, _key: &[u8], left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
            Some([left, right].concat())
        }
    }

    fn key(user: &[u8]) -> Vec<u8> {
        prefix_key(DEFAULT_CF_ID, user)
    }

    /// A database folding every `operands` merge operands in its memtable.
    fn open(dir: &tempfile::TempDir, operands: Option<usize>) -> Db {
        Db::open(
            dir.path(),
            Options::default()
                .merge_operator(Some(Arc::new(Chain)))
                .memtable_merge_fold(operands.and_then(NonZeroUsize::new))
                .max_background_compactions(0),
        )
        .unwrap()
    }

    /// `b` merged `MERGES` times between `a` and `c`, all in the memtable.
    fn merged_db(db: &Db) -> usize {
        const MERGES: usize = 40;
        db.put(b"a", b"A").unwrap();
        db.merge(b"b", b"0").unwrap();
        for i in 1..MERGES {
            db.merge(b"b", format!("{i}").as_bytes()).unwrap();
        }
        db.put(b"c", b"C").unwrap();
        MERGES
    }

    /// Every visible `(key, value)` a forward scan of `db` yields.
    fn forward(db: &Db) -> Vec<(Vec<u8>, Vec<u8>)> {
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek_to_first();
        let mut out = Vec::new();
        while let Some(k) = iter.key() {
            out.push((
                k.to_vec(),
                iter.value().map(<[u8]>::to_vec).unwrap_or_default(),
            ));
            iter.next();
        }
        assert!(iter.status().is_ok(), "{:?}", iter.status());
        out
    }

    /// The same, backward.
    fn backward(db: &Db) -> Vec<(Vec<u8>, Vec<u8>)> {
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek_to_last();
        let mut out = Vec::new();
        while let Some(k) = iter.key() {
            out.push((
                k.to_vec(),
                iter.value().map(<[u8]>::to_vec).unwrap_or_default(),
            ));
            iter.prev();
        }
        assert!(iter.status().is_ok(), "{:?}", iter.status());
        out
    }

    #[test]
    fn a_forward_scan_over_a_folded_key_reads_as_the_unfolded_one() {
        let reference_dir = tempfile::tempdir().unwrap();
        let folded_dir = tempfile::tempdir().unwrap();
        let reference = open(&reference_dir, None);
        let folded = open(&folded_dir, Some(4));
        assert_eq!(merged_db(&reference), merged_db(&folded));
        assert_eq!(forward(&folded), forward(&reference));
    }

    #[test]
    fn a_reverse_scan_over_a_folded_key_reads_as_the_unfolded_one() {
        let reference_dir = tempfile::tempdir().unwrap();
        let folded_dir = tempfile::tempdir().unwrap();
        let reference = open(&reference_dir, None);
        let folded = open(&folded_dir, Some(4));
        assert_eq!(merged_db(&reference), merged_db(&folded));
        assert_eq!(backward(&folded), backward(&reference));
    }

    #[test]
    fn a_seek_into_a_folded_key_serves_the_fold_once() {
        let dir = tempfile::tempdir().unwrap();
        let folded = open(&dir, Some(4));
        assert_eq!(merged_db(&folded), 40);
        // A seek lands inside the run a fold covers; the key still reads once,
        // with its value, and the next key follows.
        let mut iter = folded.engine.new_iter_at(folded.engine.snapshot_seq());
        iter.seek(&key(b"b"));
        assert_eq!(iter.key(), Some(key(b"b").as_slice()));
        // A seek into the covered run still reads the key once, as a point
        // read does.
        let point = folded.get(b"b").unwrap().expect("the merged key");
        assert_eq!(iter.value(), Some(point.as_slice()));
        iter.next();
        assert_eq!(iter.key(), Some(key(b"c").as_slice()));
        iter.next();
        assert!(!iter.valid());
        assert!(iter.status().is_ok());
    }

    /// The entries a forward scan of `db` examines up to and including `b`.
    fn visited_through_b(db: &Db) -> usize {
        let mut iter = db.engine.new_iter_at(db.engine.snapshot_seq());
        iter.seek_to_first();
        while let Some(k) = iter.key() {
            if k == key(b"b").as_slice() {
                break;
            }
            iter.next();
        }
        assert!(iter.status().is_ok(), "{:?}", iter.status());
        iter.visited
    }

    #[test]
    fn a_scan_over_a_folded_key_steps_over_its_covered_operands() {
        // The reference: with no fold, the scan collapses every operand of
        // the key, and the count sees each one.
        let plain_dir = tempfile::tempdir().unwrap();
        let plain = open(&plain_dir, Some(4));
        let merges = merged_db(&plain);
        let walked = visited_through_b(&plain);
        assert!(
            walked > merges,
            "with no fold the scan must walk all {merges} operands, counted {walked}"
        );
        // Folds are made by reads: a point read of the key records one, and
        // a scan after it steps over the operands it covers.
        let dir = tempfile::tempdir().unwrap();
        let folded = open(&dir, Some(4));
        assert_eq!(merged_db(&folded), merges);
        let _ = folded.get(b"b").unwrap().expect("the merged key");
        assert!(
            folded.engine.memtable_has_fold(&key(b"b")),
            "the point read must record a fold"
        );
        let visited = visited_through_b(&folded);
        assert!(
            visited <= merges / 2,
            "a scan walked {visited} entries over a folded key"
        );
    }

    /// The scan answers of `folded` and `reference`, compared key by key in
    /// both directions at the current horizon.
    fn assert_scans_agree(label: &str, folded: &Db, reference: &Db) {
        assert_eq!(
            forward(folded),
            forward(reference),
            "{label}: a forward scan disagreed with the unfolded one"
        );
        assert_eq!(
            backward(folded),
            backward(reference),
            "{label}: a reverse scan disagreed with the unfolded one"
        );
    }

    /// A database folding every `operands` merges, and the same history with
    /// folding off, both holding `history`.
    fn mirrored(
        operands: usize,
        history: impl Fn(&Db),
    ) -> (tempfile::TempDir, tempfile::TempDir, Db, Db) {
        let folded_dir = tempfile::tempdir().unwrap();
        let reference_dir = tempfile::tempdir().unwrap();
        let folded = open(&folded_dir, Some(operands));
        let reference = open(&reference_dir, None);
        history(&folded);
        history(&reference);
        (folded_dir, reference_dir, folded, reference)
    }

    #[test]
    fn a_value_fold_scans_as_its_operands() {
        // The fold over a run with a put under it holds the key's whole value,
        // not operands alone: a scan must treat it as the terminator it is.
        let (_fd, _rd, folded, reference) = mirrored(4, |db| {
            db.put(b"a", b"A").unwrap();
            db.put(b"b", b"base").unwrap();
            for i in 0..12u8 {
                db.merge(b"b", format!("{i}").as_bytes()).unwrap();
            }
            db.put(b"c", b"C").unwrap();
        });
        let key_b = key(b"b");
        // The read folds the run it walks; the scan alone never folds.
        assert_eq!(
            folded.get(b"b").unwrap(),
            reference.get(b"b").unwrap(),
            "the point read and the scans must agree on a value fold"
        );
        assert!(
            folded.engine().memtable_has_fold(&key_b),
            "a run over a put must have folded"
        );
        assert_scans_agree("value fold", &folded, &reference);
        assert_eq!(
            folded.get(b"b").unwrap(),
            reference.get(b"b").unwrap(),
            "the point read and the scans must agree on a value fold"
        );
    }

    #[test]
    fn trailing_operands_above_a_fold_scan_as_the_unfolded_run() {
        // `operands = 4` and a run of 14: two folds and six operands above the
        // newest, so a scan meets operands under a fold and over it.
        let (_fd, _rd, folded, reference) = mirrored(4, |db| {
            for i in 0..14u8 {
                db.merge(b"b", format!("{i}").as_bytes()).unwrap();
            }
        });
        assert_scans_agree("trailing operands", &folded, &reference);
        assert_eq!(
            folded.get(b"b").unwrap(),
            reference.get(b"b").unwrap(),
            "a point read must fold the trailing operands over the fold"
        );
    }

    #[test]
    fn a_put_over_a_fold_scan_reads_the_put() {
        // A put after the fold replaces the key's whole value: neither the
        // fold nor its operands may show through.
        let (_fd, _rd, folded, reference) = mirrored(2, |db| {
            db.put(b"a", b"A").unwrap();
            db.merge(b"b", b"1").unwrap();
            db.merge(b"b", b"2").unwrap();
            db.put(b"b", b"replaced").unwrap();
            db.put(b"c", b"C").unwrap();
        });
        assert_scans_agree("put over a fold", &folded, &reference);
        assert_eq!(folded.get(b"b").unwrap().as_deref(), Some(&b"replaced"[..]));
    }

    #[test]
    fn a_delete_over_a_fold_scan_reads_no_key() {
        let (_fd, _rd, folded, reference) = mirrored(2, |db| {
            db.put(b"a", b"A").unwrap();
            db.merge(b"b", b"1").unwrap();
            db.merge(b"b", b"2").unwrap();
            db.delete(b"b").unwrap();
            db.put(b"c", b"C").unwrap();
        });
        assert_scans_agree("delete over a fold", &folded, &reference);
        assert_eq!(folded.get(b"b").unwrap(), None);
        let keys: Vec<Vec<u8>> = forward(&folded).into_iter().map(|(k, _)| k).collect();
        assert_eq!(
            keys,
            vec![key(b"a"), key(b"c")],
            "the deleted key must not scan"
        );
    }

    #[test]
    fn a_range_delete_over_a_fold_scan_hides_the_key() {
        // A range tombstone hides entries a fold's bytes hold, so a scan at a
        // snapshot it is visible at must not serve the fold.
        let (_fd, _rd, folded, reference) = mirrored(2, |db| {
            db.put(b"a", b"A").unwrap();
            db.put(b"b", b"base").unwrap();
            // The range delete lands inside the run, between the put it hides
            // and the operands over it: a fold over the run would carry the
            // put, so the scan must not take one.
            db.delete_range(b"b", b"c").unwrap();
            for i in 0..6u8 {
                db.merge(b"b", format!("{i}").as_bytes()).unwrap();
            }
            db.put(b"d", b"D").unwrap();
        });
        assert_scans_agree("range delete inside a run", &folded, &reference);
        // The delete hides the put, so the key reads its operands alone.
        let folded_value = folded.get(b"b").unwrap();
        assert_eq!(folded_value, reference.get(b"b").unwrap());
        assert_eq!(
            folded_value.as_deref(),
            Some(b"012345".as_slice()),
            "the deleted base must not come back through a fold"
        );
        let keys: Vec<Vec<u8>> = forward(&folded).into_iter().map(|(k, _)| k).collect();
        assert_eq!(keys, vec![key(b"a"), key(b"b"), key(b"d")]);
    }

    #[test]
    fn a_scan_below_a_fold_reads_the_operands() {
        let dir = tempfile::tempdir().unwrap();
        let folded = open(&dir, Some(4));
        assert_eq!(merged_db(&folded), 40);
        // A snapshot taken before the merges landed reads the operands as they
        // were, and finds the key absent.
        let reference_dir = tempfile::tempdir().unwrap();
        let reference = open(&reference_dir, None);
        folded.put(b"before", b"the").unwrap();
        let _ = reference.put(b"before", b"the");
        let early_seq = folded.engine.snapshot_seq();
        let _early = folded.snapshot();
        for i in 0..10 {
            folded.merge(b"b", format!("x{i}").as_bytes()).unwrap();
        }
        for snapshot in [early_seq, folded.engine.snapshot_seq()] {
            let mut iter = folded.engine.new_iter_at(snapshot);
            iter.seek(&key(b"b"));
            let value = iter.value().map(<[u8]>::to_vec);
            assert_eq!(
                value,
                folded.engine.get(&key(b"b"), snapshot).unwrap(),
                "the scan and the point read disagreed at {snapshot}"
            );
        }
        // The 10 operands above the last fold are folded into the value on top
        // of the fold's bytes, and the read returns the whole run.
        let expected: usize = (0..40).map(|n| n.to_string().len()).sum::<usize>()
            + (0..10).map(|n| format!("x{n}").len()).sum::<usize>();
        assert_eq!(folded.get(b"b").unwrap().unwrap().len(), expected);
    }
}

#[cfg(test)]
mod fold_cursor_tests {
    use super::MemtableLevelIter;
    use crate::MergeOperator;
    use crate::engine::arena::ArenaProfile;
    use crate::engine::internal_key::{VALUE_TYPE_MERGE, decode_internal_key, encode_internal_key};
    use crate::engine::lookup_key::LookupKey;
    use crate::engine::memtable::{MemTable, MemTableConfig};
    use std::num::NonZeroUsize;
    use std::sync::Arc;

    /// Concatenates its operands, oldest first: associative and not
    /// commutative, so a fold in the wrong order or applied twice shows.
    struct Chain;

    impl MergeOperator for Chain {
        fn name(&self) -> &'static str {
            "chain"
        }

        fn full_merge(
            &self,
            _key: &[u8],
            base: Option<&[u8]>,
            operands: &[&[u8]],
        ) -> Option<Vec<u8>> {
            let mut out = base.map(<[u8]>::to_vec).unwrap_or_default();
            for operand in operands {
                out.extend_from_slice(operand);
            }
            Some(out)
        }

        fn partial_merge(&self, _key: &[u8], left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
            Some([left, right].concat())
        }
    }

    /// A memtable folding every `operands` merges of a key.
    fn folding(operands: usize) -> Arc<MemTable> {
        Arc::new(
            MemTable::new(
                &MemTableConfig::new(ArenaProfile::EMBEDDED, 1 << 20, 2)
                    .fold_merges(NonZeroUsize::new(operands), Some(Arc::new(Chain))),
            )
            .expect("memtable"),
        )
    }

    /// Read `key` at `snapshot` the way the engine does, recording the fold
    /// it walked. Folds are only ever made by a reader now, so a test that
    /// wants one has to read first.
    fn read_key(mt: &MemTable, key: &[u8], snapshot: u64) {
        let lk = LookupKey::from_prefixed(key, snapshot);
        let hidden = mt.covering_range_tombstone_seq(key, snapshot);
        let mut chain = crate::engine::MergeChain::default();
        let _ = mt.collect_merge_chain(&lk, hidden, &mut chain);
        mt.fold_long_run(&lk, hidden, snapshot);
    }

    /// Every entry the cursor yields until its key changes, from where it is.
    fn drain(iter: &mut MemtableLevelIter) -> Vec<u64> {
        let first = iter
            .curr
            .as_ref()
            .map(|(key, _)| decode_internal_key(key.as_slice()).0.to_vec());
        let mut out = Vec::new();
        while let Some((key, _)) = iter.curr.as_ref() {
            let (user_key, seq, _) = decode_internal_key(key.as_slice());
            if Some(user_key) != first.as_deref() {
                break;
            }
            out.push(seq);
            iter.advance();
        }
        out
    }

    #[test]
    fn a_reverse_step_takes_the_newest_operand_above_its_fold() {
        // The cursor parks on a fold, with operands written above its
        // snapshot. Reverse serves a key's fold after the entries it covers
        // and before the operands above it, so the step back from the fold is
        // the newest of those, and it needs no second fold lookup: the key
        // the cursor already holds is all the step reads.
        let mt = folding(2);
        for seq in 1..=4u64 {
            mt.merge(b"k", &[seq as u8], seq);
        }
        read_key(&mt, b"k", 4);
        assert!(mt.fold_at_or_below(b"k", 4).is_some(), "the read folded");
        let snapshot = 4;
        let mut iter = MemtableLevelIter::new(Arc::clone(&mt), snapshot, None);
        iter.seek_to_last();
        let parked = iter
            .curr
            .as_ref()
            .map(|(key, _)| decode_internal_key(key.as_slice()).1);
        assert_eq!(parked, Some(4), "the reverse cursor starts on the fold");

        // The operands above the cursor's snapshot, written after it parked.
        for seq in 5..=8u64 {
            mt.merge(b"k", &[seq as u8], seq);
        }
        iter.advance_backward();
        let landed = iter
            .curr
            .as_ref()
            .map(|(key, _)| decode_internal_key(key.as_slice()));
        let (user_key, seq, kind) = landed.expect("the step back lands on an entry");
        assert_eq!(user_key, b"k");
        assert_eq!(
            (seq, kind),
            (5, VALUE_TYPE_MERGE),
            "reverse walks up from the fold, so the first operand above it is 5"
        );
    }

    #[test]
    fn a_forward_step_never_serves_a_fold_after_the_operands_above_it() {
        // A seek can land inside the run above a fold, and a fold recorded
        // while the cursor walks that run covers operands already handed out.
        // Serving it would apply them twice, so one key's walk must yield
        // strictly decreasing sequences and never one above where it started.
        let mt = folding(4);
        for seq in 1..=43u64 {
            mt.merge(b"k", &[seq as u8], seq);
        }
        read_key(&mt, b"k", 43);
        assert!(mt.fold_at_or_below(b"k", 43).is_some());
        let mut iter = MemtableLevelIter::new(Arc::clone(&mt), u64::MAX, None);
        // A reverse seek into the operands above the fold at 40.
        iter.seek_for_prev(&encode_internal_key(b"k", 43, VALUE_TYPE_MERGE));
        assert_eq!(
            iter.curr
                .as_ref()
                .map(|(key, _)| decode_internal_key(key.as_slice()).1),
            Some(43)
        );
        // The four operands 44..=47 fold while the cursor walks the run above
        // them.
        for seq in 44..=47u64 {
            mt.merge(b"k", &[seq as u8], seq);
        }
        let seqs = drain(&mut iter);
        assert!(
            seqs.windows(2).all(|pair| pair[0] > pair[1]),
            "a step went backwards over a key: {seqs:?}"
        );
        assert!(
            seqs.iter().all(|seq| *seq <= 43),
            "a fold recorded above the walk was served: {seqs:?}"
        );
    }
}
