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
//! walks its operands anyway, so a read that walked the configured number of
//! operands or more folds the run it walked and records it here; every read
//! after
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
//! whole run it walked once that run holds the configured number of
//! operands or more. Its bytes therefore hold the key's whole state at its sequence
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
//! charged against the memtable's write buffer size before it is computed
//! ([`FoldIndex::admit`]): a read whose fold has no room records nothing and
//! reads the operands, as a memtable without folding does. The charge
//! belongs to the fold's buffer ([`FoldBuf`]) and is given back when that
//! buffer is freed, so an evicted fold a retired list or a reader still
//! holds stays counted until it is really gone.

use std::mem::size_of;
use std::sync::Arc;

use kovan_map::HopscotchMap;

use super::super::internal_key::{
    INTERNAL_KEY_SUFFIX_LEN, VALUE_TYPE_MERGE, VALUE_TYPE_VALUE, encode_internal_key,
};
use crate::DbSlice;
use crate::engine::merge_call;
use crate::options::MergeOperator;
use crate::statistics::{Statistics, Ticker};
use crate::sync::OnceCell;
use crate::sync::internal::{AtomicUsize, Ordering};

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
    /// The folded bytes and the internal key, one shared buffer, so taking a
    /// fold costs one reference count.
    buf: Arc<FoldBuf>,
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

    /// The folded bytes.
    pub(crate) fn bytes(&self) -> &[u8] {
        &self.buf.bytes
    }

    /// The internal key the fold stands at, built once when it was made.
    pub(crate) fn internal(&self) -> &[u8] {
        &self.buf.internal
    }

    /// The folded bytes as a slice sharing the fold's buffer.
    pub(crate) fn value_slice(&self) -> DbSlice {
        DbSlice::from_fold(Arc::clone(&self.buf), false)
    }

    /// The folded bytes as a slice, handing over this fold's reference.
    pub(crate) fn into_value_slice(self) -> DbSlice {
        DbSlice::from_fold(self.buf, false)
    }

    /// The internal key as a slice sharing the fold's buffer.
    pub(crate) fn internal_slice(&self) -> DbSlice {
        DbSlice::from_fold(Arc::clone(&self.buf), true)
    }
}

/// The heap a fold owns: its bytes, its internal key, and their charge
/// against the memtable's fold budget, given back when the buffer is freed.
pub(crate) struct FoldBuf {
    bytes: Vec<u8>,
    internal: Vec<u8>,
    /// Held for its `Drop`, which returns the bytes to the budget.
    _charge: Charge,
}

impl FoldBuf {
    /// The folded bytes.
    pub(crate) fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The internal key.
    pub(crate) fn internal(&self) -> &[u8] {
        &self.internal
    }

    /// Heap bytes a buffer of `bytes` and `internal` holds.
    fn size(bytes: usize, internal: usize) -> usize {
        size_of::<FoldBuf>() + bytes + internal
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
            folds: kovan::Atom::new(Vec::with_capacity(RETAINED + 1)),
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

/// Heap bytes one folded key holds besides its folds: its map key, its
/// [`KeyFolds`] and a full list. Charged once, when the key first folds, and
/// held until the memtable goes.
fn key_overhead(key: &[u8]) -> usize {
    key.len() + size_of::<KeyFolds>() + (RETAINED + 1) * size_of::<Fold>()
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

/// Why a run did not produce a fold to publish.
pub(super) enum FoldUnmade {
    /// The operator declined the fold.
    Declined,
    /// The computed fold outgrew the reservation and the budget has no room
    /// for the growth.
    OverBudget,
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
    pub(super) fn fold(
        &self,
        op: &dyn MergeOperator,
        prefixed: &[u8],
        seq: u64,
        charge: &mut Reservation,
    ) -> Result<Fold, FoldUnmade> {
        let (newest, _) = *self.operands.first().ok_or(FoldUnmade::Declined)?;
        debug_assert_eq!(newest, seq);
        // Oldest first, the order both operator methods take.
        let mut oldest_first = self.operands.iter().rev().map(|(_, bytes)| *bytes);
        // The oldest entry the fold's bytes hold: the base's sequence when
        // there is one, the oldest operand's otherwise.
        let low = self
            .base
            .low()
            .unwrap_or_else(|| self.operands.last().map_or(seq, |(seq, _)| *seq));
        let made = match &self.base {
            RunBase::Value { bytes: base, .. } => {
                let operands: Vec<&[u8]> = oldest_first.collect();
                merge_call::full_merge(op, prefixed, Some(*base), &operands)
                    .map(|bytes| (VALUE_TYPE_VALUE, bytes))
            }
            RunBase::Deleted { .. } => {
                let operands: Vec<&[u8]> = oldest_first.collect();
                merge_call::full_merge(op, prefixed, None, &operands)
                    .map(|bytes| (VALUE_TYPE_VALUE, bytes))
            }
            RunBase::Fold(previous) if previous.is_value() => {
                let operands: Vec<&[u8]> = oldest_first.collect();
                merge_call::full_merge(op, prefixed, Some(previous.bytes()), &operands)
                    .map(|bytes| (VALUE_TYPE_VALUE, bytes))
            }
            RunBase::Fold(previous) => {
                // The run continues an operand fold: it holds operands alone,
                // and a read applies the result onto the older source's base.
                oldest_first
                    .try_fold(previous.bytes().to_vec(), |folded, next| {
                        merge_call::partial_merge(op, prefixed, &folded, next)
                    })
                    .map(|folded| (VALUE_TYPE_MERGE, folded))
            }
            RunBase::End => {
                // No base in this memtable: the fold holds operands alone,
                // and a read applies the result onto the base an older source
                // holds.
                oldest_first.next().and_then(|oldest| {
                    oldest_first
                        .try_fold(oldest.to_vec(), |folded, next| {
                            merge_call::partial_merge(op, prefixed, &folded, next)
                        })
                        .map(|folded| (VALUE_TYPE_MERGE, folded))
                })
            }
        };
        let (kind, bytes) = made.ok_or(FoldUnmade::Declined)?;
        let internal = encode_internal_key(prefixed, seq, kind);
        // The estimate the read reserved settles to the buffer's real size,
        // taking more of the budget if the operator grew it past the
        // estimate; no room for that, and the fold is not kept.
        let charge = charge
            .split(FoldBuf::size(bytes.len(), internal.len()))
            .ok_or(FoldUnmade::OverBudget)?;
        Ok(Fold {
            seq,
            low,
            kind,
            buf: Arc::new(FoldBuf {
                bytes,
                internal,
                _charge: charge,
            }),
        })
    }

    /// The bytes this run's fold is expected to hold, before the operator
    /// runs: every operand and what the run builds on, plus its internal key.
    pub(super) fn estimate(&self, prefixed: &[u8]) -> usize {
        let under = match &self.base {
            RunBase::Value { bytes, .. } => bytes.len(),
            RunBase::Fold(previous) => previous.bytes().len(),
            RunBase::Deleted { .. } | RunBase::End => 0,
        };
        let operands: usize = self.operands.iter().map(|(_, bytes)| bytes.len()).sum();
        FoldBuf::size(
            under.saturating_add(operands),
            prefixed.len() + INTERNAL_KEY_SUFFIX_LEN,
        )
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
    keys: OnceCell<HopscotchMap<Vec<u8>, Arc<KeyFolds>>>,
    /// The byte budget the folds are charged against, and the bytes they
    /// currently hold: the memtable's write buffer size at most. Shared with
    /// every fold buffer, which gives its charge back when it is freed. See
    /// the module docs' Cost section.
    budget: Arc<FoldBudget>,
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
    /// Where fold counters go, absent when the caller kept no statistics.
    statistics: Option<Arc<Statistics>>,
}

impl FoldIndex {
    /// An index holding nothing, and holding nothing yet allocated, whose
    /// folds may hold at most `budget` heap bytes.
    ///
    /// Not `const` under loom: the mock allocates its own state.
    pub(crate) fn new(budget: usize, statistics: Option<Arc<Statistics>>) -> Self {
        Self {
            keys: OnceCell::new(),
            budget: Arc::new(FoldBudget::new(budget)),
            held: AtomicUsize::new(0),
            statistics,
        }
    }

    /// Add one to a fold ticker, when the engine has statistics.
    #[inline]
    fn tick(&self, ticker: Ticker) {
        if let Some(statistics) = &self.statistics {
            statistics.add(ticker, 1);
        }
    }

    /// Count a fold a read took in place of the entries it covers.
    #[inline]
    pub(super) fn note_served(&self) {
        self.tick(Ticker::FoldServed);
    }

    /// Count a computed fold the budget had no room for.
    #[inline]
    pub(super) fn note_over_budget(&self) {
        self.tick(Ticker::FoldOverBudget);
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

    /// Decide, before a fold of `key` at `seq` is computed, whether it is
    /// worth computing, and reserve its bytes when it is.
    ///
    /// A fold already held at `seq` comes back as [`Admit::Held`] with
    /// nothing computed or published. A fold that would land below every
    /// fold of a key already holding [`RETAINED`], and so be dropped as it
    /// landed, is [`Admit::Refused`], as is one the budget has no room for.
    /// Otherwise `estimate` (from [`Run::estimate`]), plus the key's own
    /// bytes when it holds no fold yet, is taken from the budget before any
    /// of those bytes exist.
    pub(super) fn admit(&self, key: &[u8], seq: u64, estimate: usize) -> Admit {
        let entry = self.keys.get().and_then(|keys| keys.get(key));
        if let Some(entry) = &entry {
            let early = entry.folds.peek(|held| {
                if let Some(existing) = held.iter().find(|fold| fold.seq == seq) {
                    return Some(Admit::Held(existing.clone()));
                }
                (held.len() >= RETAINED && held.first().is_some_and(|lowest| seq < lowest.seq))
                    .then_some(Admit::Refused)
            });
            if let Some(early) = early {
                if matches!(&early, Admit::Refused) {
                    self.tick(Ticker::FoldRefused);
                }
                return early;
            }
        }
        let wanted = if entry.is_some() {
            estimate
        } else {
            estimate.saturating_add(key_overhead(key))
        };
        match Reservation::take(&self.budget, wanted) {
            Some(reservation) => Admit::Room(reservation),
            None => {
                self.tick(Ticker::FoldOverBudget);
                Admit::Refused
            }
        }
    }

    /// Publish `fold` as one of the key's folds, with what is left of the
    /// reservation [`Self::admit`] took for it.
    ///
    /// A fold already held at the same sequence stands: its bytes are decided
    /// by the entries under it, which no write at or below the published
    /// sequence may change, so two readers that fold one run compute the
    /// same fold. That fold comes back and no list is published. Returns
    /// `None` when the fold is not held: another recorder's folds pushed it
    /// past [`RETAINED`], or the budget had no room for a new key.
    pub(super) fn publish(
        &self,
        key: &[u8],
        fold: Fold,
        mut reservation: Reservation,
    ) -> Option<Fold> {
        let keys = self
            .keys
            .get_or_init_racy(|| HopscotchMap::with_capacity(8));
        let entry = match keys.get(key) {
            Some(entry) => entry,
            None => {
                let overhead = key_overhead(key);
                // A key that was absent at admit already reserved its bytes;
                // one that appeared since takes them now.
                let Some(charge) = reservation.split(overhead) else {
                    self.tick(Ticker::FoldOverBudget);
                    return None;
                };
                let fresh = Arc::new(KeyFolds::new());
                match keys.insert_if_absent(key.to_vec(), Arc::clone(&fresh)) {
                    None => {
                        // The key's own bytes stay charged until the memtable
                        // goes, which frees them with the map.
                        charge.keep();
                        fresh
                    }
                    Some(existing) => existing,
                }
            }
        };
        loop {
            let held = entry.folds.load();
            if let Some(existing) = held.iter().find(|held| held.seq == fold.seq) {
                return Some(existing.clone());
            }
            let mut next = Vec::with_capacity(RETAINED + 1);
            next.extend(held.iter().cloned());
            let at = next.partition_point(|held| held.seq < fold.seq);
            next.insert(at, fold.clone());
            // Only snapshots below the folds dropped here lose them, and a
            // snapshot that finds none reads the operands and folds them
            // again. A dropped fold's bytes stay charged until the retired
            // list and every reader holding them let go; a published list
            // that dropped one is submitted to the reclaimer below.
            let excess = next.len().saturating_sub(RETAINED);
            next.drain(..excess);
            let kept = at >= excess;
            let published = entry.folds.compare_and_swap(&held, next).is_ok();
            // The retired list may hold an evicted fold's buffer: release
            // this thread's list guard before asking the reclaimer to place
            // the batch, so the buffer's budget charge comes back now rather
            // than whenever this thread next retires something. A fold is
            // published inside a read, which may hold a read-view guard; the
            // quiesce path records the flush owed when that guard drops.
            drop(held);
            if published {
                if excess > 0 {
                    crate::engine::read_view::quiesce();
                }
                adjust(&self.held, 1 - excess as isize);
                if kept {
                    self.tick(Ticker::FoldRecorded);
                    return Some(fold);
                }
                self.tick(Ticker::FoldRefused);
                return None;
            }
        }
    }

    /// Admit and publish a value fold of `bytes` at `seq` for `key`, the way
    /// [`MemTable::fold_long_run`](super::MemTable::fold_long_run) does
    /// around the operator call. Returns whether the fold is held.
    #[cfg(test)]
    pub(super) fn record(&self, key: &[u8], seq: u64, bytes: Vec<u8>) -> bool {
        let internal = encode_internal_key(key, seq, VALUE_TYPE_VALUE);
        let mut reservation = match self.admit(key, seq, FoldBuf::size(bytes.len(), internal.len()))
        {
            Admit::Held(_) => return true,
            Admit::Refused => return false,
            Admit::Room(reservation) => reservation,
        };
        let Some(charge) = reservation.split(FoldBuf::size(bytes.len(), internal.len())) else {
            return false;
        };
        let fold = Fold {
            seq,
            low: 1,
            kind: VALUE_TYPE_VALUE,
            buf: Arc::new(FoldBuf {
                bytes,
                internal,
                _charge: charge,
            }),
        };
        self.publish(key, fold, reservation).is_some()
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

/// What [`FoldIndex::admit`] decided about a fold not computed yet.
pub(super) enum Admit {
    /// The key already holds this fold: here it is, nothing to compute.
    Held(Fold),
    /// Not worth computing: no room in the budget, or it would be dropped as
    /// it landed. The read keeps its answer and later reads walk the
    /// operands.
    Refused,
    /// Room taken for the fold, to be settled to its real size.
    Room(Reservation),
}

/// Budget taken for a fold before its bytes exist. What is not split off
/// into a [`Charge`] goes back to the budget when this drops.
pub(super) struct Reservation {
    budget: Arc<FoldBudget>,
    bytes: usize,
}

impl Reservation {
    /// Take `bytes` of `budget`, or `None` when it has no room.
    fn take(budget: &Arc<FoldBudget>, bytes: usize) -> Option<Self> {
        budget.reserve(bytes).then(|| Self {
            budget: Arc::clone(budget),
            bytes,
        })
    }

    /// Hand `bytes` of this reservation to a [`Charge`], taking more of the
    /// budget when the reservation is short. `None`, with nothing taken, when
    /// the budget has no room for the shortfall.
    pub(super) fn split(&mut self, bytes: usize) -> Option<Charge> {
        match self.bytes.checked_sub(bytes) {
            Some(left) => self.bytes = left,
            None => {
                if !self.budget.reserve(bytes - self.bytes) {
                    return None;
                }
                self.bytes = 0;
            }
        }
        Some(Charge {
            budget: Arc::clone(&self.budget),
            bytes,
        })
    }
}

impl Drop for Reservation {
    fn drop(&mut self) {
        self.budget.adjust(-(self.bytes as isize));
    }
}

/// Bytes charged to the budget for one allocation, given back when it drops.
pub(crate) struct Charge {
    budget: Arc<FoldBudget>,
    bytes: usize,
}

impl Charge {
    /// Keep the bytes charged for as long as the budget lives: for an
    /// allocation freed only with the memtable.
    fn keep(mut self) {
        self.bytes = 0;
    }
}

impl Drop for Charge {
    fn drop(&mut self) {
        self.budget.adjust(-(self.bytes as isize));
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
