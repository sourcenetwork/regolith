//! A hot key's merge operands folded where the memtable holds them (#323).
//!
//! Every operand a commit appends stays its own entry, so the write-ahead
//! log, the tables, the flush and every commit check see the writes as the
//! caller made them. Beside the entries this index keeps, per key, a fold
//! over a run of operands: the value the run builds, at the sequence of the
//! run's newest operand.
//!
//! A read at or above that sequence takes the fold and steps over the
//! operands under it; a read below sees them. That bounds a read of a key
//! merged U times to the operands above its newest fold rather than all U,
//! with no change to what any read returns: the operator's own associativity
//! law makes the folded run read as the unfolded one, which is the same law
//! compaction's stripe fold already relies on (`proofs/tla/MemTableFold.tla`,
//! `INV_Reads`).
//!
//! # Why not an entry
//!
//! A fold cannot be an entry of the skip list. At the run's newest sequence
//! the real entry is the operand, a `MERGE`; a fold at the same key and
//! sequence is either the same internal key, which the list drops as a
//! duplicate, or a `VALUE`, which sorts before the operand and ends every
//! merge chain there - losing the base an older source holds. There is no
//! value type that sorts before `MERGE` and does not terminate a chain.
//!
//! Keeping it here also means nothing that reads the entries has to learn to
//! skip a fold: the flush, the log rewrite, the rollback's rebuild and every
//! commit check walk the entries and see the operands.
//!
//! # Who makes a fold
//!
//! Only a reader, and only over a snapshot it may rely on. A read of a key
//! walks its operands anyway, so a read that walked [`DEFAULT_OPERANDS`] or
//! more of them folds the run it walked and records it here; every read after
//! it steps over those operands instead. Nothing on the commit or apply path
//! folds, walks a run or computes anything: an apply inserts its entry and
//! returns.
//!
//! A reader records a fold only at a snapshot at or below the published
//! sequence ([`MemTable::fold_long_run`]'s `published_seq`). That is what makes
//! every fold this index holds true for as long as it is held:
//!
//! * **No entry at or below the fold can arrive later.** A sequence is
//!   published only once every entry at or below it is applied, so a read
//!   that observes the published horizon at `P` also observes every entry at
//!   or below `P` (`ReadHorizon`, invariants H1 and H2), and no sequence at
//!   or below `P` is ever handed out again. A fold recorded at a snapshot
//!   `S <= P` therefore covers entries that are already there and stay as
//!   they are: there is no walk to repeat, no publish-then-verify, and no
//!   write that has to drop a fold. The store-buffering race a
//!   publish-then-walk design has - a writer's link and test and a folder's
//!   publish and walk each missing the other - cannot arise, because only one
//!   side exists. The hand-off that remains is the one between two readers
//!   folding the same run: both publish by compare-and-swap, one replaces the
//!   other, and both still answer as the operands do
//!   (`readers_folding_one_run_at_once_all_get_the_operands_answer`).
//! * **An entry above the published sequence cannot stale the fold.** An
//!   entry above `S` sorts above the fold, so a read at or above its sequence
//!   applies it on top of the fold, exactly as it applies any newer operand.
//!
//! # What a fold covers
//!
//! A fold's run is the entries above the key's previous fold in this
//! memtable, or above its base when there is one, and a reader folds the
//! whole run it walked once that run holds [`DEFAULT_OPERANDS`] or more
//! operands. Its bytes therefore hold the key's whole state at its sequence
//! for a `VALUE` fold - the base and every operand over it - and every
//! operand over the older source's base for a `MERGE` fold. Either way a
//! reader at or above the fold's sequence may stop at the fold: every entry
//! under it is already in its bytes.
//!
//! A fold's [`Fold::low`] is the lowest sequence its bytes hold an entry at.
//! A range tombstone hides entries at or below its sequence, so a fold is
//! only usable at a snapshot where no covering tombstone reaches at or above
//! its `low` ([`MemTable::fold_at_or_below`]). A tombstone recorded after a
//! fold was made is no exception: it hides entries under the fold, the read
//! refuses the fold, and it reads the operands - which hide exactly what the
//! tombstone hides. A read that skipped this check would resurrect the bytes
//! a tombstone removed; `MC_MemTableFold_Red_Tombstone` is that mutant.
//!
//! A fold in one memtable never covers an older memtable's entries: the read
//! paths walk sources newest first and take a fold from the source holding
//! it, so an older source is still read for the versions the fold does not
//! subsume.
//!
//! # Cost
//!
//! Writing: nothing. A write inserts its entry; a memtable that folds costs
//! its applies no lookup, no walk and no operator call.
//!
//! Reading: one count that makes a lookup free while no fold is held. A read
//! of a key that has a fold takes a wait-free load of it; a read of a key
//! that walked at least a fold's worth of operands computes one fold and
//! records it. A read below every fold, or one a range tombstone hides,
//! reads the operands it always read.
//!
//! Memory: the newest [`RETAINED`] folds of a key, never all of them. An
//! older fold is only what a snapshot below it would use, and dropping one
//! costs that snapshot the operands under it, never an answer: the next read
//! folds them again. The bytes held are counted as they are taken and given
//! back, so the memtable's own size is one load rather than a walk of every
//! folded key.
//!
//! Folds are made by reads, and a read never reaches the rotation check a
//! write runs, so the count alone would not stop reads of many hot keys
//! from piling folds onto a memtable no write rotates. A fold is therefore
//! charged against the memtable's write buffer size before it is held: a
//! read whose fold would take the folds past it records nothing and reads
//! the operands, as a memtable without folding does.

use std::mem::{size_of, size_of_val};
use std::num::NonZeroUsize;
use std::sync::Arc;

use super::super::internal_key::{VALUE_TYPE_MERGE, VALUE_TYPE_VALUE, encode_internal_key};
use crate::engine::merge_call;
use crate::options::MergeOperator;
use crate::sync::OnceCell;
use crate::sync::internal::{AtomicUsize, Ordering};

/// The operands one fold covers, when the caller does not choose.
///
/// A read of a folded key holds at most about this many operands. A larger
/// value delays folding and pays more per read until a key folds; a smaller
/// one folds sooner.
pub(crate) const DEFAULT_OPERANDS: NonZeroUsize = NonZeroUsize::new(16).unwrap();

/// The folds one key keeps. Older ones serve only snapshots below them, and a
/// snapshot that finds none reads the operands, which is always correct and
/// folds them again.
const RETAINED: usize = 2;

/// One fold: the value a run of operands builds, at the run's newest
/// sequence.
#[derive(Clone)]
pub(crate) struct Fold {
    /// The sequence the fold sits at: its run's newest operand's.
    pub(crate) seq: u64,
    /// The lowest sequence the fold's bytes hold an entry at: the run's base,
    /// its oldest operand when the run reaches the end of the key's entries
    /// here, or the fold it continues.
    pub(crate) low: u64,
    /// [`VALUE_TYPE_VALUE`] when the bytes hold the key's whole state at
    /// `seq`, and [`VALUE_TYPE_MERGE`] when they hold the operands alone,
    /// which a read applies onto the base an older source holds.
    pub(crate) kind: u8,
    /// The folded bytes.
    pub(crate) bytes: Arc<Vec<u8>>,
    /// The internal key the fold stands at, built once when it is recorded: a
    /// reader that serves the fold hands this out as its key instead of
    /// building one per step.
    pub(crate) internal: Arc<Vec<u8>>,
}

impl Fold {
    /// Whether a reader of this fold may stop at it: its bytes are the key's
    /// value, so the chain ends there.
    pub(crate) fn is_value(&self) -> bool {
        self.kind == VALUE_TYPE_VALUE
    }

    /// Whether no range tombstone reaching at or above `covered` exists: such
    /// a tombstone hides an entry the fold's bytes hold, so the read must
    /// walk the operands instead. Zero is no tombstone, and every fold holds
    /// an entry at a real sequence, so zero always survives.
    pub(crate) fn survives(&self, covered: u64) -> bool {
        covered < self.low
    }
}

/// One key's folds, ascending by sequence.
///
/// An [`Atom`](kovan::Atom) rather than a guarded list: a reader takes the
/// folds in one wait-free load and a recorder publishes a new list by
/// compare-and-swap, so a read of a folded key takes no blocking lock, as no
/// other memtable read does. A recorder copies the list, which holds at most
/// [`RETAINED`] folds.
struct KeyFolds {
    folds: kovan::Atom<Vec<Fold>>,
}

impl KeyFolds {
    fn new() -> Self {
        Self {
            folds: kovan::Atom::new(Vec::new()),
        }
    }

    /// The newest fold at or below `snapshot_seq`.
    fn at_or_below(&self, snapshot_seq: u64) -> Option<Fold> {
        self.folds.peek(|folds| {
            // Ascending, so the first fold above the snapshot ends the search.
            let below = folds.partition_point(|fold| fold.seq <= snapshot_seq);
            below.checked_sub(1).map(|at| folds[at].clone())
        })
    }
}

/// Heap bytes a key's folds hold: the list holding them, their bytes and
/// their internal keys.
fn heap_bytes(folds: &[Fold]) -> usize {
    size_of_val(folds)
        + folds
            .iter()
            .map(|fold| fold.bytes.len() + fold.internal.len())
            .sum::<usize>()
}

/// What a fold's run builds on: the entry a reader's walk stopped at.
pub(super) enum RunBase<'m> {
    /// A value at `seq`, which the run folds onto. The fold is a value: its
    /// bytes hold this base.
    Value { seq: u64, bytes: &'m [u8] },
    /// A deletion at `seq`, which the run folds onto as if the key held
    /// nothing. The fold is a value.
    Deleted { seq: u64 },
    /// The fold the run continues, whose bytes it builds on. Owned, so the
    /// walk can report it after the reader's look at the index is done with.
    Fold(Fold),
    /// The key's entries ran out in this memtable: the fold holds the
    /// operands alone.
    End,
}

impl RunBase<'_> {
    /// The lowest sequence a fold made over this base holds an entry at.
    fn low(&self) -> Option<u64> {
        match self {
            Self::Value { seq, .. } | Self::Deleted { seq } => Some(*seq),
            Self::Fold(previous) => Some(previous.low),
            Self::End => None,
        }
    }
}

/// What a reader's walk found: the operands of a run, newest first, and what
/// they build on.
pub(super) struct Run<'m> {
    /// The run's operands, newest first, with their sequences.
    pub(super) operands: Vec<(u64, &'m [u8])>,
    /// What they build on.
    pub(super) base: RunBase<'m>,
}

impl Run<'_> {
    /// The sequence of the run's newest operand, which is where its fold
    /// sits.
    pub(super) fn newest_seq(&self) -> Option<u64> {
        self.operands.first().map(|(seq, _)| *seq)
    }

    /// The fold this run makes, or `None` when the operator declines it.
    ///
    /// `prefixed` is the key as the engine stores it, which the operator is
    /// handed without the column family. A declined fold changes nothing: the
    /// operands stay, and the key folds again on a later read.
    pub(super) fn fold(&self, op: &dyn MergeOperator, prefixed: &[u8], seq: u64) -> Option<Fold> {
        let (newest, _) = *self.operands.first()?;
        debug_assert_eq!(newest, seq);
        // Oldest first, the order both operator methods take.
        let mut oldest_first = self.operands.iter().rev().map(|(_, bytes)| *bytes);
        // The oldest entry the fold's bytes hold: the base's sequence when
        // there is one, the oldest operand's otherwise.
        let low = self
            .base
            .low()
            .unwrap_or_else(|| self.operands.last().map_or(seq, |(seq, _)| *seq));
        let (kind, bytes) = match &self.base {
            RunBase::Value { bytes: base, .. } => {
                let operands: Vec<&[u8]> = oldest_first.collect();
                (
                    VALUE_TYPE_VALUE,
                    merge_call::full_merge(op, prefixed, Some(*base), &operands)?,
                )
            }
            RunBase::Deleted { .. } => {
                let operands: Vec<&[u8]> = oldest_first.collect();
                (
                    VALUE_TYPE_VALUE,
                    merge_call::full_merge(op, prefixed, None, &operands)?,
                )
            }
            RunBase::Fold(previous) if previous.is_value() => {
                let operands: Vec<&[u8]> = oldest_first.collect();
                (
                    VALUE_TYPE_VALUE,
                    merge_call::full_merge(op, prefixed, Some(&previous.bytes), &operands)?,
                )
            }
            RunBase::Fold(previous) => {
                // The run continues an operand fold: it holds operands alone,
                // and a read applies the result onto the older source's base.
                let folded = oldest_first.try_fold((*previous.bytes).clone(), |folded, next| {
                    merge_call::partial_merge(op, prefixed, &folded, next)
                })?;
                (VALUE_TYPE_MERGE, folded)
            }
            RunBase::End => {
                // No base in this memtable: the fold holds operands alone,
                // and a read applies the result onto the base an older source
                // holds.
                let oldest = oldest_first.next()?.to_vec();
                let folded = oldest_first.try_fold(oldest, |folded, next| {
                    merge_call::partial_merge(op, prefixed, &folded, next)
                })?;
                (VALUE_TYPE_MERGE, folded)
            }
        };
        Some(Fold {
            seq,
            low,
            kind,
            internal: Arc::new(encode_internal_key(prefixed, seq, kind)),
            bytes: Arc::new(bytes),
        })
    }
}

/// The per-memtable fold index. See the module docs.
///
/// Reads take no lock: the keys are a wait-free map, reached through one
/// acquire load, and each key's folds are one atomic load. A reader that
/// records a new fold retries its compare-and-swap against any other
/// recorder, and a reader sees the folds before it or after it, whole.
pub(crate) struct FoldIndex {
    /// The keys that hold folds, made at the first key that folds. Absent on
    /// a memtable that never folded, which is what keeps an untouched
    /// memtable's allocations to its head sentinel. Filled racily: two
    /// readers that fold their first keys at once each build a map, one is
    /// published, and neither waits for the other.
    keys: OnceCell<kovan_map::HashMap<Vec<u8>, Arc<KeyFolds>>>,
    /// The byte budget the folds are charged against, and the bytes they
    /// currently hold: the memtable's write buffer size at most. See the
    /// module docs' Cost section.
    budget: FoldBudget,
    /// Folds held, across every key. Zero is the fast path of a memtable that
    /// never folded: a read costs one load and no lookup.
    ///
    /// A hint, never a promise. A reader that consults it is asking whether a
    /// lookup is worth making, so a count that lags - one that misses a fold
    /// recorded a moment ago on another thread - costs that read the lookup
    /// it would otherwise skip, and a count that leads costs it nothing but
    /// the lookup it makes anyway. No read's answer depends on it, so it
    /// takes no ordering with the folds themselves and is
    /// [`Relaxed`](Ordering::Relaxed) in both directions.
    held: AtomicUsize,
}

impl FoldIndex {
    /// An index holding nothing, and holding nothing yet allocated, whose
    /// folds may hold at most `budget` heap bytes.
    ///
    /// Not `const` under loom: the mock allocates its own state.
    pub(crate) fn new(budget: usize) -> Self {
        Self {
            keys: OnceCell::new(),
            budget: FoldBudget::new(budget),
            held: AtomicUsize::new(0),
        }
    }

    /// Whether any fold is held, as one load.
    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.held.load(Ordering::Relaxed) == 0
    }

    /// The newest fold of `key` at or below `snapshot_seq`, its range
    /// tombstone check left to the caller.
    #[inline]
    pub(crate) fn at_or_below(&self, key: &[u8], snapshot_seq: u64) -> Option<Fold> {
        if self.is_empty() {
            return None;
        }
        self.keys.get()?.get(key)?.at_or_below(snapshot_seq)
    }

    /// Record `fold` as the key's newest. A fold already held at the same
    /// sequence stands: its bytes are decided by the entries under it, which
    /// no write at or below the published sequence may change, so two readers
    /// that fold one run compute the same fold.
    ///
    /// Returns whether the fold is held. A fold the budget has no room for
    /// is not: the read that made it still has its answer, and later reads
    /// walk the operands.
    pub(super) fn record(&self, key: &[u8], fold: Fold) -> bool {
        // Charged before it is held, with the key's own bytes in case the
        // key is new; what turns out not to be held is given back below.
        let charge = heap_bytes(std::slice::from_ref(&fold)) + key.len() + size_of::<KeyFolds>();
        if !self.budget.reserve(charge) {
            return false;
        }
        let keys = self
            .keys
            .get_or_init_racy(|| kovan_map::HashMap::with_capacity(8));
        let mut key_bytes = 0isize;
        let entry = match keys.get(key) {
            Some(entry) => entry,
            None => {
                let fresh = Arc::new(KeyFolds::new());
                if keys
                    .insert_if_absent(key.to_vec(), Arc::clone(&fresh))
                    .is_none()
                {
                    // The key's own bytes: taken once, given back with the
                    // memtable.
                    key_bytes = (key.len() + size_of::<KeyFolds>()) as isize;
                    fresh
                } else {
                    keys.get(key)
                        .expect("a key another thread inserted a moment ago is there")
                }
            }
        };
        let mut landed = 0isize;
        let mut folds = 0isize;
        let mut kept = false;
        entry.folds.rcu(|held| {
            if held.iter().any(|existing| existing.seq == fold.seq) {
                landed = 0;
                folds = 0;
                kept = true;
                return held.to_vec();
            }
            let mut next = held.to_vec();
            next.push(fold.clone());
            next.sort_unstable_by_key(|held| held.seq);
            // Only snapshots below the folds dropped here lose them, and a
            // snapshot that finds none reads the operands and folds them
            // again.
            let excess = next.len().saturating_sub(RETAINED);
            if excess > 0 {
                next.drain(..excess);
            }
            landed = heap_bytes(&next) as isize - heap_bytes(held) as isize;
            folds = 1 - excess as isize;
            kept = next.iter().any(|held| held.seq == fold.seq);
            next
        });
        self.budget.adjust(landed + key_bytes - charge as isize);
        adjust(&self.held, folds);
        kept
    }

    /// Bytes the folds hold on the heap, for the memtable's own size.
    pub(crate) fn bytes(&self) -> usize {
        self.budget.bytes()
    }

    /// Number of folds held across all keys, as one load.
    pub(crate) fn count(&self) -> usize {
        self.held.load(Ordering::Relaxed)
    }
}

/// The fold byte budget: the bytes the folds hold, charged before a fold is
/// built into the index and given back when entries are evicted. The memtable
/// checks it with one atomic count so reads of many hot keys cannot pile
/// folds onto a memtable no write rotates.
///
/// Under `--cfg loom` its atomics are loom's, so
/// `src/engine/loom_model/folds.rs` checks that racing reservations never
/// take the count past the budget and that every admitted fold's bytes are
/// returned.
pub(crate) struct FoldBudget {
    /// The most heap bytes the folds may hold.
    limit: usize,
    /// Heap bytes currently charged, kept as a count so the memtable's own
    /// size is a load rather than a walk of every folded key.
    bytes: AtomicUsize,
}

impl FoldBudget {
    /// A budget whose folds may hold at most `limit` heap bytes, none held
    /// yet.
    pub(crate) fn new(limit: usize) -> Self {
        Self {
            limit,
            bytes: AtomicUsize::new(0),
        }
    }

    /// Take `bytes` of the budget, or nothing when it has no room for them.
    pub(crate) fn reserve(&self, bytes: usize) -> bool {
        let mut held = self.bytes.load(Ordering::Relaxed);
        loop {
            let Some(next) = held.checked_add(bytes).filter(|next| *next <= self.limit) else {
                return false;
            };
            match self
                .bytes
                .compare_exchange(held, next, Ordering::Relaxed, Ordering::Relaxed)
            {
                Ok(_) => return true,
                Err(observed) => held = observed,
            }
        }
    }

    /// Move the charged count by `delta`, never below zero.
    pub(crate) fn adjust(&self, delta: isize) {
        adjust(&self.bytes, delta);
    }

    /// Bytes currently charged.
    pub(crate) fn bytes(&self) -> usize {
        self.bytes.load(Ordering::Relaxed)
    }
}

/// Move a count by `delta`, never below zero.
///
/// The saturating subtraction is a compare-and-swap loop rather than
/// `fetch_update`: it works the same on loom's mock, which has no
/// `fetch_update`, and on a target without a 64-bit compare-and-swap.
fn adjust(count: &AtomicUsize, delta: isize) {
    if delta > 0 {
        count.fetch_add(delta as usize, Ordering::Relaxed);
        return;
    }
    if delta == 0 {
        return;
    }
    let mut held = count.load(Ordering::Relaxed);
    while held > 0 {
        let next = held.saturating_sub((-delta) as usize);
        match count.compare_exchange(held, next, Ordering::Relaxed, Ordering::Relaxed) {
            Ok(_) => return,
            Err(observed) => held = observed,
        }
    }
}

#[cfg(test)]
mod tests;
