//! Tests for the memtable fold index: what it stores, what it costs, and -
//! above all - that it changes no read's answer.
//!
//! The differential tests here are the guard the model's `INV_Reads` names
//! (`proofs/tla/MemTableFold.tla`): a memtable that folds and one that does
//! not must answer every read the same, at every snapshot, forward and
//! reverse, and must judge every commit check the same.

use std::num::NonZeroUsize;
use std::sync::Arc;

use crate::MergeOperator;
use crate::engine::arena::ArenaProfile;
use crate::engine::internal_key::{VALUE_TYPE_DELETION, VALUE_TYPE_MERGE, VALUE_TYPE_VALUE};
use crate::engine::lookup_key::LookupKey;
use crate::engine::memtable::{MemTable, MemTableConfig};

/// An append-only list: an operand is one item behind a one-byte length, so
/// two operands fold by joining them and a fold in the wrong order shows.
#[derive(Debug)]
struct List;

impl List {
    /// The item `bytes` holds, or `None` when it is not one item.
    fn item(bytes: &[u8]) -> Option<u8> {
        match bytes {
            [1, byte] => Some(*byte),
            _ => None,
        }
    }

    /// One item, as an operand or a value.
    fn of(byte: u8) -> Vec<u8> {
        vec![1, byte]
    }

    /// The bytes of the list `items` hold.
    fn joined(items: impl IntoIterator<Item = u8>) -> Vec<u8> {
        let mut out = Vec::new();
        for item in items {
            out.extend(Self::of(item));
        }
        out
    }

    /// The items `bytes` holds, in order.
    fn items(bytes: &[u8]) -> Option<Vec<u8>> {
        let mut out = Vec::new();
        for item in bytes.chunks(2) {
            out.push(Self::item(item)?);
        }
        Some(out)
    }
}

impl MergeOperator for List {
    fn name(&self) -> &'static str {
        "list"
    }

    fn full_merge(&self, _key: &[u8], base: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
        let mut items = Self::items(base.unwrap_or_default())?;
        for operand in operands {
            items.extend(Self::items(operand)?);
        }
        Some(Self::joined(items))
    }

    fn partial_merge(&self, _key: &[u8], left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
        let mut items = Self::items(left)?;
        items.extend(Self::items(right)?);
        Some(Self::joined(items))
    }
}

/// An operator that never folds two operands ahead of a read, so its runs
/// stay operands and only a value completes them.
struct NoPartial;

impl MergeOperator for NoPartial {
    fn name(&self) -> &'static str {
        "no-partial"
    }

    fn full_merge(&self, _key: &[u8], base: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
        let mut items = List::items(base.unwrap_or_default())?;
        for operand in operands {
            items.extend(List::items(operand)?);
        }
        Some(List::joined(items))
    }
}

/// An operator that declines every fold outright.
struct Declines;

impl MergeOperator for Declines {
    fn name(&self) -> &'static str {
        "declines"
    }

    fn full_merge(&self, _: &[u8], _: Option<&[u8]>, _: &[&[u8]]) -> Option<Vec<u8>> {
        None
    }

    fn partial_merge(&self, _: &[u8], _: &[u8], _: &[u8]) -> Option<Vec<u8>> {
        None
    }
}

/// A memtable folding every `operands` operands with `operator`.
fn folding(operator: Arc<dyn MergeOperator>, operands: usize) -> MemTable {
    MemTable::new(
        &MemTableConfig::new(ArenaProfile::EMBEDDED, 1 << 20, 2)
            .fold_merges(NonZeroUsize::new(operands), Some(operator)),
    )
    .expect("memtable")
}

/// A memtable that folds nothing: the reference every folded answer is
/// compared against.
fn unfolded() -> MemTable {
    MemTable::new(&MemTableConfig::default()).expect("memtable")
}

/// One write of a generated history.
#[derive(Clone, Copy, Debug)]
enum Write {
    Put(u8),
    Delete,
    Merge(u8),
}

#[cfg(test)]
impl Write {
    /// A deletion, for the histories that need one.
    fn deleted() -> Self {
        Self::Delete
    }
}

impl Write {
    /// Apply this write to `mt` at `seq`.
    fn apply(self, mt: &MemTable, key: &[u8], seq: u64) {
        match self {
            Self::Put(byte) => mt.put(key, &List::of(byte), seq),
            Self::Delete => mt.delete(key, seq),
            Self::Merge(byte) => mt.merge(key, &List::of(byte), seq),
        }
    }
}

/// The chain a read of `key` at `snapshot_seq` collects, folding the run it
/// walks the way `get_with_merge` does, with the whole history published.
fn read_chain(mt: &MemTable, key: &[u8], snapshot_seq: u64) -> crate::engine::MergeChain {
    read_chain_published(mt, key, snapshot_seq, u64::MAX)
}

/// [`read_chain`] with `published_seq` as the published sequence: the fold a
/// run records is the run at or below it, and nothing above it folds.
fn read_chain_published(
    mt: &MemTable,
    key: &[u8],
    snapshot_seq: u64,
    published_seq: u64,
) -> crate::engine::MergeChain {
    let lk = LookupKey::from_prefixed(key, snapshot_seq);
    let hidden = mt.covering_range_tombstone_seq(key, snapshot_seq);
    let mut chain = crate::engine::MergeChain::default();
    let _ = mt.collect_merge_chain(&lk, hidden, &mut chain);
    // What `merge_chain_in_view` does for a memtable source that handed over
    // a long enough run.
    mt.fold_long_run(&lk, hidden, published_seq);
    chain
}

/// Read `key` at `snapshot_seq` the way `get_with_merge` does: the chain
/// through the first terminator, folded with `operator`.
fn read(
    mt: &MemTable,
    key: &[u8],
    snapshot_seq: u64,
    operator: &dyn MergeOperator,
) -> Option<Vec<u8>> {
    let chain = read_chain(mt, key, snapshot_seq);
    let (base, has_terminator) = match chain.last() {
        Some((_, VALUE_TYPE_VALUE, value)) => (Some(value.as_slice()), true),
        Some((_, VALUE_TYPE_DELETION, _)) => (None, true),
        _ => (None, false),
    };
    let merge_end = if has_terminator {
        chain.len() - 1
    } else {
        chain.len()
    };
    let mut oldest_first: Vec<&[u8]> = chain
        .iter()
        .take(merge_end)
        .map(|(_, _, value)| value.as_slice())
        .collect();
    oldest_first.reverse();
    if oldest_first.is_empty() {
        return base.map(<[u8]>::to_vec);
    }
    operator.full_merge(key, base, &oldest_first)
}

/// The number of operands a read of `key` at `snapshot_seq` has to fold:
/// what the fold exists to bound. A read records the fold it walked first,
/// as the engine's does, so this measures the read after it.
fn operands_folded(mt: &MemTable, key: &[u8], snapshot_seq: u64) -> usize {
    // The read that folds the run it walked, then the one after it.
    let _ = read_chain(mt, key, snapshot_seq);
    let lk = LookupKey::from_prefixed(key, snapshot_seq);
    let hidden = mt.covering_range_tombstone_seq(key, snapshot_seq);
    let mut chain = crate::engine::MergeChain::default();
    let _ = mt.collect_merge_chain(&lk, hidden, &mut chain);
    chain
        .iter()
        .take_while(|(_, value_type, _)| *value_type == VALUE_TYPE_MERGE)
        .count()
}

/// Apply `writes` to `mt` at sequences 1.., as a commit would.
fn apply_all(mt: &MemTable, key: &[u8], writes: &[Write]) {
    for (i, write) in writes.iter().enumerate() {
        write.apply(mt, key, i as u64 + 1);
    }
}

#[test]
fn a_hot_key_folds_and_its_read_cost_stops_growing() {
    let mut writes = vec![Write::Put(0)];
    writes.extend((1..=200).map(|byte| Write::Merge(byte as u8)));
    let folded = folding(Arc::new(List), 16);
    apply_all(&folded, b"k", &writes);
    let reference = unfolded();
    apply_all(&reference, b"k", &writes);

    // The read answers the same, and the read folds at most one run's worth.
    let head = writes.len() as u64;
    assert_eq!(
        read(&folded, b"k", head, &List),
        read(&reference, b"k", head, &List)
    );
    let folded_operands = operands_folded(&folded, b"k", head);
    let reference_operands = operands_folded(&reference, b"k", head);
    assert!(
        folded_operands <= 16,
        "a read must fold at most one run, folded {folded_operands}"
    );
    assert_eq!(reference_operands, 200, "the reference folds every operand");
}

#[test]
fn every_snapshot_reads_as_the_unfolded_memtable_does() {
    let mut writes = vec![Write::Put(0)];
    writes.extend((1..=60).map(|byte| Write::Merge(byte as u8)));
    writes.push(Write::deleted());
    writes.push(Write::Put(200));
    writes.extend((1..=60).map(|byte| Write::Merge(byte as u8)));
    let folded = folding(Arc::new(List), 4);
    apply_all(&folded, b"k", &writes);
    let reference = unfolded();
    apply_all(&reference, b"k", &writes);

    for snapshot in 0..=writes.len() as u64 {
        assert_eq!(
            read(&folded, b"k", snapshot, &List),
            read(&reference, b"k", snapshot, &List),
            "snapshot {snapshot} disagreed"
        );
    }
}

#[test]
fn an_operand_fold_reads_onto_a_base_outside_the_memtable() {
    // No base at all in this memtable: the fold holds operands alone, and a
    // reader applies it to whatever an older source holds. A value fold would
    // wrongly end the chain and hide that base.
    let fold = folding(Arc::new(List), 2);
    fold.merge(b"k", &List::of(7), 1);
    fold.merge(b"k", &List::of(8), 2);
    assert_eq!(read(&fold, b"k", 2, &List), Some(List::joined([7, 8])));
    assert!(
        fold.fold_at_or_below(b"k", 2).is_some(),
        "two operands over no base must fold"
    );
    let mut chain = crate::engine::MergeChain::default();
    let _ = fold.collect_merge_chain(&LookupKey::from_prefixed(b"k", 2), 0, &mut chain);
    // The fold is an operand, so the chain has no terminator: a reader walks
    // on into the older source and folds onto its value.
    assert_eq!(
        chain.last().map(|version| version.1),
        Some(VALUE_TYPE_MERGE)
    );

    // The same memtable with a newer put above the fold reads that put alone.
    fold.put(b"k", &List::of(9), 3);
    let mut chain = crate::engine::MergeChain::default();
    let _ = fold.collect_merge_chain(&LookupKey::from_prefixed(b"k", 3), 0, &mut chain);
    assert_eq!(chain.len(), 1);
    assert_eq!(
        chain.last().map(|version| version.1),
        Some(VALUE_TYPE_VALUE)
    );
}

#[test]
fn a_declining_operator_makes_no_fold() {
    let mt = folding(Arc::new(Declines), 2);
    mt.merge(b"k", &List::of(1), 1);
    mt.merge(b"k", &List::of(2), 2);
    assert!(
        mt.fold_at_or_below(b"k", 2).is_none(),
        "a declined fold must not be recorded"
    );
}

#[test]
fn an_operator_without_partial_merge_folds_only_onto_a_value() {
    let mt = folding(Arc::new(NoPartial), 2);
    mt.merge(b"k", &List::of(1), 1);
    mt.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&mt, b"k", 2, &NoPartial), Some(List::joined([1, 2])));
    assert!(
        mt.fold_at_or_below(b"k", 2).is_none(),
        "operands alone stay operands when the operator declines to fold them"
    );
    // A base under them lets `full_merge` fold, which the operator does
    // implement.
    mt.put(b"k", &List::of(0), 3);
    mt.merge(b"k", &List::of(4), 4);
    mt.merge(b"k", &List::of(5), 5);
    assert_eq!(
        read(&mt, b"k", 5, &NoPartial),
        Some(List::joined([0, 4, 5]))
    );
    assert!(
        mt.fold_at_or_below(b"k", 5).is_some(),
        "a run over a base folds through full_merge"
    );
}

#[test]
fn a_fold_takes_no_sequence_of_its_own() {
    let mt = folding(Arc::new(List), 2);
    mt.merge(b"k", &List::of(1), 1);
    mt.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&mt, b"k", 2, &List), Some(List::joined([1, 2])));
    let fold = mt.fold_at_or_below(b"k", 2).expect("a fold");
    assert_eq!(fold.seq, 2, "a fold sits at its run's newest operand");
    // The key's newest entry is still the operand, at the same sequence: no
    // sequence was consumed, and nothing moved.
    let (seq, value_type) = mt
        .latest_version(&LookupKey::from_prefixed(b"k", u64::MAX))
        .unwrap();
    assert_eq!((seq, value_type), (2, VALUE_TYPE_MERGE));
}

#[test]
fn validation_sees_the_operand_and_never_the_fold() {
    let mt = folding(Arc::new(List), 2);
    mt.merge(b"k", &List::of(1), 1);
    mt.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&mt, b"k", 2, &List), Some(List::joined([1, 2])));
    assert!(mt.fold_at_or_below(b"k", 2).is_some(), "there is a fold");
    // The newest version a commit check reads is still the operand: a merge,
    // not a put, so a concurrent blind merge to the key still commutes.
    assert_eq!(
        mt.latest_version(&LookupKey::from_prefixed(b"k", u64::MAX)),
        Some((2, VALUE_TYPE_MERGE))
    );
    // And the raw entries are the operands, so the flush and the checks see
    // exactly what the caller wrote.
    let raw: Vec<(u64, u8)> = mt
        .iter_internal()
        .into_iter()
        .map(|(key, _)| {
            let (_, seq, value_type) = crate::engine::internal_key::decode_internal_key(&key);
            (seq, value_type)
        })
        .collect();
    assert_eq!(raw, vec![(2, VALUE_TYPE_MERGE), (1, VALUE_TYPE_MERGE)]);
}

#[test]
fn a_fold_is_dropped_for_a_snapshot_below_it() {
    let mt = folding(Arc::new(List), 2);
    mt.merge(b"k", &List::of(1), 1);
    mt.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&mt, b"k", 2, &List), Some(List::joined([1, 2])));
    assert!(mt.fold_at_or_below(b"k", 2).is_some());
    assert!(
        mt.fold_at_or_below(b"k", 1).is_none(),
        "a snapshot below the fold sees the operands"
    );
}

#[test]
fn folding_is_off_without_an_operator_or_when_asked_off() {
    let off = MemTable::new(
        &MemTableConfig::default().fold_merges(Some(NonZeroUsize::new(2).unwrap()), None),
    )
    .expect("memtable");
    off.merge(b"k", &List::of(1), 1);
    off.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&off, b"k", 2, &List), Some(List::joined([1, 2])));
    assert!(off.fold_at_or_below(b"k", 2).is_none());
    assert!(off.fold_at_or_below(b"k", u64::MAX).is_none());

    let disabled =
        MemTable::new(&MemTableConfig::default().fold_merges(None, Some(Arc::new(List))))
            .expect("memtable");
    disabled.merge(b"k", &List::of(1), 1);
    disabled.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&disabled, b"k", 2, &List), Some(List::joined([1, 2])));
    assert!(disabled.fold_at_or_below(b"k", 2).is_none());
}

#[test]
fn a_fold_is_replaced_and_never_duplicated() {
    let mt = folding(Arc::new(List), 2);
    mt.merge(b"k", &List::of(1), 1);
    mt.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&mt, b"k", 2, &List), Some(List::joined([1, 2])));
    let first = mt.fold_at_or_below(b"k", 2).expect("a fold");
    // Applying one commit twice is idempotent, and so is the fold: a second
    // read decides the same run and leaves the same fold in place.
    mt.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&mt, b"k", 2, &List), Some(List::joined([1, 2])));
    let second = mt.fold_at_or_below(b"k", 2).expect("a fold");
    assert_eq!(first.seq, second.seq);
    assert_eq!(first.bytes(), second.bytes());
}

#[test]
fn a_new_run_after_a_put_folds_afresh() {
    let mt = folding(Arc::new(List), 2);
    mt.merge(b"k", &List::of(1), 1);
    mt.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&mt, b"k", 2, &List), Some(List::joined([1, 2])));
    mt.put(b"k", &List::of(0), 3);
    mt.merge(b"k", &List::of(4), 4);
    mt.merge(b"k", &List::of(5), 5);
    assert_eq!(read(&mt, b"k", 5, &List), Some(List::joined([0, 4, 5])));
    let fold = mt.fold_at_or_below(b"k", 5).expect("a second fold");
    assert_eq!(fold.seq, 5);
    assert_eq!(
        fold.bytes(),
        List::joined([0, 4, 5]).as_slice(),
        "the fold holds the put and the operands over it"
    );
    // The older fold still serves a snapshot between the two runs.
    let older = mt.fold_at_or_below(b"k", 2).expect("the first fold");
    assert_eq!(older.bytes(), List::joined([1, 2]).as_slice());
}

#[test]
fn a_merge_above_a_fold_does_not_move_it() {
    let mt = folding(Arc::new(List), 2);
    mt.merge(b"k", &List::of(1), 1);
    mt.merge(b"k", &List::of(2), 2);
    assert_eq!(read(&mt, b"k", 2, &List), Some(List::joined([1, 2])));
    mt.merge(b"k", &List::of(3), 3);
    assert_eq!(read(&mt, b"k", 3, &List), Some(List::joined([1, 2, 3])));
    let fold = mt.fold_at_or_below(b"k", 3).expect("a fold");
    assert_eq!(fold.seq, 2, "the fold stays at its run's newest operand");
    // The read folds the fold and then the operand above it.
    assert_eq!(read(&mt, b"k", 3, &List), Some(List::joined([1, 2, 3])));
    assert_eq!(operands_folded(&mt, b"k", 3), 2, "the fold and one operand");
}

#[test]
fn a_fold_holds_at_most_the_retained_count_per_key() {
    // 3 operands a fold, 12 operands: four folds, of which two are retained.
    let mt = folding(Arc::new(List), 3);
    for seq in 1..=12u64 {
        mt.merge(b"k", &List::of(seq as u8), seq);
    }
    assert_eq!(read(&mt, b"k", 12, &List), Some(List::joined(1..=12)));
    // The newest two folds answer; older snapshots read the operands.
    assert!(mt.fold_at_or_below(b"k", 12).is_some());
    assert_eq!(read(&mt, b"k", 12, &List), Some(List::joined(1..=12)));
    assert_eq!(
        read(&mt, b"k", 3, &List),
        Some(List::joined(1..=3)),
        "a dropped fold costs a read its operands, never its answer"
    );
}

#[test]
fn a_fold_counts_toward_the_memtable_size() {
    let mt = folding(Arc::new(List), 2);
    for seq in 1..=2u64 {
        mt.merge(b"k", &List::of(seq as u8), seq);
    }
    assert_eq!(read(&mt, b"k", 2, &List), Some(List::joined(1..=2)));
    let entries_only = {
        let reference = unfolded();
        for seq in 1..=2u64 {
            reference.merge(b"k", &List::of(seq as u8), seq);
        }
        reference.approximate_size()
    };
    assert!(
        mt.approximate_size() > entries_only,
        "the fold's bytes must count against the write buffer"
    );
}

/// Every visible `(key, value)` of `mt` at `snapshot_seq`, as a forward scan
/// yields them: newest version of a key wins, operands collapsed.
fn forward_scan(
    mt: &MemTable,
    snapshot_seq: u64,
    operator: &dyn MergeOperator,
) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut out = Vec::new();
    let mut last: Option<Vec<u8>> = None;
    for (internal_key, _) in mt.iter_internal() {
        let (user_key, seq, _) = crate::engine::internal_key::decode_internal_key(&internal_key);
        if seq > snapshot_seq {
            continue;
        }
        if last.as_deref() == Some(user_key) {
            continue;
        }
        last = Some(user_key.to_vec());
        if let Some(value) = read(mt, user_key, snapshot_seq, operator) {
            out.push((user_key.to_vec(), value));
        }
    }
    out
}

#[test]
fn a_scan_reads_as_the_unfolded_memtable_does() {
    let folded = folding(Arc::new(List), 3);
    let reference = unfolded();
    // Three keys interleaved, one hot and one cold, so the fold must not
    // reach across keys and the cursor must resume cleanly between them.
    for seq in 1..=90u64 {
        let key: &[u8] = match seq % 3 {
            0 => b"a",
            1 => b"hot",
            _ => b"z",
        };
        let write = if seq % 11 == 0 {
            Write::Put(seq as u8)
        } else {
            Write::Merge(seq as u8)
        };
        write.apply(&folded, key, seq);
        write.apply(&reference, key, seq);
    }
    for snapshot in [0, 1, 2, 3, 5, 17, 45, 90] {
        assert_eq!(
            forward_scan(&folded, snapshot, &List),
            forward_scan(&reference, snapshot, &List),
            "snapshot {snapshot} disagreed"
        );
    }
}

// Opens a database on the file system, which miri cannot sync.
#[cfg_attr(miri, ignore)]
#[test]
fn a_folded_memtable_flushes_as_its_operands() {
    // The fold must not reach a table: a flush writes the entries, which are
    // the operands, and the table reads back the same value as the memtable.
    let dir = tempfile::tempdir().unwrap();
    let db = crate::Db::open(
        dir.path(),
        crate::Options::default()
            .merge_operator(Some(Arc::new(List)))
            .memtable_merge_fold(NonZeroUsize::new(4))
            .max_background_compactions(0),
    )
    .unwrap();
    let key = crate::column_family::prefix_key(crate::column_family::DEFAULT_CF_ID, b"k");
    db.put(b"k", &List::of(0)).unwrap();
    for byte in 1..=40u8 {
        db.merge(b"k", &List::of(byte)).unwrap();
    }
    // The read folds the run it walks; the fold is the memtable's, never the
    // log's or a table's.
    let in_memtable = db.get(b"k").unwrap();
    let fold = db
        .engine()
        .view
        .load()
        .active
        .fold_at_or_below(&key, u64::MAX)
        .expect("the read must have folded the run in the memtable");

    db.flush().unwrap();
    // The table holds the put and every operand, exactly as written: the fold
    // is not among them, and neither is a value standing in for the operands.
    let mut persisted = db.engine().all_persisted_versions_of(&key).unwrap();
    persisted.sort_unstable();
    let mut expected: Vec<(u64, u8)> = std::iter::once((1, VALUE_TYPE_VALUE))
        .chain((2..=41).map(|seq| (seq, VALUE_TYPE_MERGE)))
        .collect();
    expected.sort_unstable();
    assert_eq!(
        persisted, expected,
        "a flush writes the entries, not a fold"
    );
    assert!(
        fold.bytes().len() > List::of(0).len(),
        "the fold held a run, so it was not the whole key"
    );
    // And the value reads the same through the table as in the memtable.
    assert_eq!(db.get(b"k").unwrap(), in_memtable);
}

// Opens a database on the file system, which miri cannot sync.
#[cfg_attr(miri, ignore)]
#[test]
fn a_replayed_log_folds_as_the_live_memtable_did() {
    // The fold is recorded by a read, over the entries replayed from the log,
    // so a reopened database reads a hot key as it did before the restart and
    // folds it again on its next read; the WAL holds the operands, never a
    // fold.
    let dir = tempfile::tempdir().unwrap();
    let options = || {
        crate::Options::default()
            .merge_operator(Some(Arc::new(List)))
            .memtable_merge_fold(NonZeroUsize::new(4))
            .max_background_compactions(0)
    };
    let key = crate::column_family::prefix_key(crate::column_family::DEFAULT_CF_ID, b"k");
    let expected = {
        let db = crate::Db::open(dir.path(), options()).unwrap();
        db.put(b"k", &List::of(0)).unwrap();
        for byte in 1..=20u8 {
            db.merge(b"k", &List::of(byte)).unwrap();
        }
        let value = db.get(b"k").unwrap();
        assert!(
            db.engine().memtable_has_fold(&key),
            "the read must have folded the run before the restart"
        );
        // Dropped before the reopen, so the memtable is rebuilt from the log.
        drop(db);
        value
    };

    let reopened = crate::Db::open(dir.path(), options()).unwrap();
    assert!(
        !reopened.engine().memtable_has_fold(&key),
        "replay folds nothing: no read has run yet"
    );
    assert_eq!(
        reopened.get(b"k").unwrap(),
        expected,
        "a reopened database reads the folded key as it read it before"
    );
    assert!(
        reopened.engine().memtable_has_fold(&key),
        "the reopened database's first read folds the run again"
    );
}

#[test]
fn a_panicking_operator_leaves_the_operands_and_does_not_fail_the_read() {
    /// Panics on every fold.
    struct Panics;

    impl MergeOperator for Panics {
        fn name(&self) -> &'static str {
            "panics"
        }

        fn full_merge(&self, _: &[u8], _: Option<&[u8]>, _: &[&[u8]]) -> Option<Vec<u8>> {
            panic!("the operator's fold panicked")
        }

        fn partial_merge(&self, _: &[u8], _: &[u8], _: &[u8]) -> Option<Vec<u8>> {
            panic!("the operator's fold panicked")
        }
    }

    let mt = folding(Arc::new(Panics), 2);
    // A fold runs on the read path, so a panic there is contained: the read
    // fails as it always did over these operands, the fold is not recorded,
    // and the database does not latch.
    mt.merge(b"k", &List::of(1), 1);
    mt.merge(b"k", &List::of(2), 2);
    let lk = LookupKey::from_prefixed(b"k", 2);
    assert!(
        mt.fold_long_run(&lk, 0, u64::MAX).is_none(),
        "a panicking fold records nothing"
    );
    assert!(
        mt.fold_at_or_below(b"k", 2).is_none(),
        "a panicking fold records nothing"
    );
    assert_eq!(
        mt.iter_internal().len(),
        2,
        "the operands are still there after the panic"
    );
}

/// The chain a memtable read collects for `key` at `snapshot_seq`, through the
/// first terminator: what `get_with_merge` walks, range tombstone aside.
fn chain_of(mt: &MemTable, key: &[u8], snapshot_seq: u64) -> Vec<(u64, u8)> {
    let hidden = mt.covering_range_tombstone_seq(key, snapshot_seq);
    let mut chain = crate::engine::MergeChain::default();
    let _ = mt.collect_merge_chain(
        &LookupKey::from_prefixed(key, snapshot_seq),
        hidden,
        &mut chain,
    );
    chain
        .iter()
        .map(|(seq, value_type, _)| (*seq, *value_type))
        .collect()
}

#[test]
fn a_range_tombstone_under_a_run_folds_only_the_operands_above_it() {
    // A range delete hides the entries at or below its sequence, including the
    // put a fold would otherwise carry as its base. The operands strictly
    // above the delete still fold, over the delete rather than the put, so
    // the deleted base stays out of the fold's bytes.
    let folded = folding(Arc::new(List), 2);
    let reference = unfolded();
    for mt in [&folded, &reference] {
        mt.put(b"k", &List::of(0), 1);
        mt.delete_range(b"a", b"z", 2);
        mt.merge(b"k", &List::of(1), 3);
        mt.merge(b"k", &List::of(2), 4);
    }
    let _ = read_chain(&folded, b"k", 4);
    let fold = folded.folds.at_or_below(b"k", 4).expect("the run folded");
    assert_eq!(
        (fold.seq, fold.low, fold.is_value()),
        (4, 3, false),
        "the fold sits on the operands above the delete and holds none of the put"
    );
    for snapshot in 0..=4 {
        assert_eq!(
            read_with_range_delete(&folded, b"k", snapshot),
            read_with_range_delete(&reference, b"k", snapshot),
            "snapshot {snapshot} disagreed"
        );
    }
    assert_eq!(
        read_with_range_delete(&folded, b"k", 4).as_deref(),
        Some(List::joined([1, 2]).as_slice()),
        "the put the delete removed must not come back through a fold"
    );
}

/// Read `key` at `snapshot_seq` as the engine's merge read does, with the
/// memtable's covering range tombstone standing in as a terminator.
fn read_with_range_delete(mt: &MemTable, key: &[u8], snapshot_seq: u64) -> Option<Vec<u8>> {
    let rt_seq = mt.covering_range_tombstone_seq(key, snapshot_seq);
    let mut chain = crate::engine::MergeChain::default();
    let _ = mt.collect_merge_chain(
        &LookupKey::from_prefixed(key, snapshot_seq),
        rt_seq,
        &mut chain,
    );
    let mut entries: Vec<(u64, u8, Vec<u8>)> = chain
        .iter()
        .map(|(seq, value_type, value)| (*seq, *value_type, value.as_slice().to_vec()))
        .take_while(|(seq, _, _)| rt_seq == 0 || *seq > rt_seq)
        .collect();
    if rt_seq != 0 {
        entries.push((rt_seq, VALUE_TYPE_DELETION, Vec::new()));
    }
    let (base, merge_end) = match entries.last() {
        Some((_, VALUE_TYPE_VALUE, value)) => (Some(value.as_slice()), entries.len() - 1),
        Some((_, VALUE_TYPE_DELETION, _)) => (None, entries.len() - 1),
        _ => (None, entries.len()),
    };
    let mut operands: Vec<&[u8]> = entries
        .iter()
        .take(merge_end)
        .map(|(_, _, value)| value.as_slice())
        .collect();
    operands.reverse();
    if operands.is_empty() {
        return base.map(<[u8]>::to_vec);
    }
    full_merge(&operands, base)
}

fn full_merge(operands: &[&[u8]], base: Option<&[u8]>) -> Option<Vec<u8>> {
    List.full_merge(b"k", base, operands)
}

#[test]
fn a_write_above_the_published_sequence_is_applied_over_the_fold() {
    // A fold is recorded at a snapshot at or below the published sequence, and
    // nothing at or below that sequence can arrive afterwards. A write above
    // it is a newer operand, which every read applies on top of the fold
    // exactly as it applies any operand, so the fold stays and every answer
    // agrees with the unfolded memtable.
    let folded = folding(Arc::new(List), 2);
    let reference = unfolded();
    for seq in 1..=4u64 {
        folded.merge(b"k", &List::of(seq as u8), seq);
        reference.merge(b"k", &List::of(seq as u8), seq);
    }
    // The read at 4 folds [1..=4] with the whole history published.
    assert_eq!(read(&folded, b"k", 4, &List), Some(List::joined(1..=4)));
    assert!(folded.fold_at_or_below(b"k", 4).is_some(), "the run folded");

    // A write decided at 5, above the fold and above the published sequence,
    // lands afterwards.
    folded.merge(b"k", &List::of(9), 5);
    reference.merge(b"k", &List::of(9), 5);
    // The older snapshot still reads the fold's bytes; the newer one applies
    // the operand over them.
    for snapshot in 0..=5 {
        assert_eq!(
            read(&folded, b"k", snapshot, &List),
            read(&reference, b"k", snapshot, &List),
            "snapshot {snapshot} disagreed after a write above the fold"
        );
    }
    assert_eq!(
        read(&folded, b"k", 5, &List),
        Some(List::joined([1, 2, 3, 4, 9])),
        "the operand over the fold must be applied once"
    );
}

#[test]
fn a_run_above_the_published_sequence_is_left_unfolded() {
    // The published sequence is what makes a fold permanent: above it, a
    // write may still land under the fold's bytes. A read that observes a
    // snapshot above it records nothing, and the run folds on a later read at
    // a sequence that has since been published.
    let mt = folding(Arc::new(List), 2);
    for seq in 1..=4u64 {
        mt.merge(b"k", &List::of(seq as u8), seq);
    }
    let _ = read_chain_published(&mt, b"k", 4, 2);
    assert!(
        mt.fold_at_or_below(b"k", 4).is_none(),
        "a snapshot above the published sequence must not fold"
    );
    // Published through 4, the same read folds, and every answer is unchanged.
    assert_eq!(read(&mt, b"k", 4, &List), Some(List::joined(1..=4)));
    assert!(mt.fold_at_or_below(b"k", 4).is_some());
}

#[test]
fn re_applying_one_commit_keeps_every_read_the_same() {
    // A second application of one commit inserts an entry the list already
    // holds (S2 drops the duplicate), drops the folds at or above it, and
    // folds nothing new. The answer is unchanged either way, which is what
    // idempotence owes.
    let folded = folding(Arc::new(List), 2);
    let reference = unfolded();
    for seq in 1..=4u64 {
        folded.merge(b"k", &List::of(seq as u8), seq);
        reference.merge(b"k", &List::of(seq as u8), seq);
    }
    let before: Vec<Option<Vec<u8>>> = (0..=4).map(|n| read(&folded, b"k", n, &List)).collect();
    folded.merge(b"k", &List::of(3), 3);
    reference.merge(b"k", &List::of(3), 3);
    let after: Vec<Option<Vec<u8>>> = (0..=4).map(|n| read(&folded, b"k", n, &List)).collect();
    assert_eq!(after, before, "a re-applied commit changed a read");
    for snapshot in 0..=4 {
        assert_eq!(
            read(&folded, b"k", snapshot, &List),
            read(&reference, b"k", snapshot, &List),
            "snapshot {snapshot} disagreed"
        );
    }
    // The entry is held once, so the writes are the four the caller made.
    assert_eq!(folded.iter_internal().len(), 4);
}

#[test]
fn review_a_late_range_delete_under_a_fold_resurrects_on_a_point_get() {
    let mt = folding(Arc::new(List), 4);
    let key = b"hot";
    mt.put(key, &List::of(0), 1);
    for seq in [2u64, 4, 5, 6] {
        mt.merge(key, &List::of(seq as u8), seq);
    }
    // A read records the fold over the run first, so the tombstone has a
    // fold to reach into: without one the chain is the raw operands and the
    // check below would pass with the read-side tombstone check removed.
    let _ = read_chain(&mt, key, 6);
    assert_eq!(
        mt.folds
            .at_or_below(key, 6)
            .map(|fold| (fold.seq, fold.low)),
        Some((6, 1)),
        "the read must record a fold holding the base"
    );
    // The range delete committed at seq 3 is applied after the fold at 6.
    // Under the publish gate the engine cannot apply it this late; the read
    // must refuse the fold all the same, and a read after it records no new
    // fold over the entries the tombstone hides.
    mt.delete_range(b"a", b"z", 3);
    let snapshot = 6;
    // What merge_chain_in_view does with one memtable source.
    let lk = LookupKey::from_prefixed(key, snapshot);
    let max_rt = mt.covering_range_tombstone_seq(key, snapshot);
    let mut chain = crate::engine::MergeChain::default();
    let _ = mt.collect_merge_chain(&lk, max_rt, &mut chain);
    let hidden = chain.iter().position(|e| e.0 <= max_rt);
    if let Some(at) = hidden {
        chain.truncate(at);
        chain.push((max_rt, VALUE_TYPE_DELETION, crate::DbSlice::empty()));
    }
    let got: Vec<(u64, u8)> = chain.iter().map(|e| (e.0, e.1)).collect();
    assert_eq!(
        got,
        vec![
            (6, VALUE_TYPE_MERGE),
            (5, VALUE_TYPE_MERGE),
            (4, VALUE_TYPE_MERGE),
            (3, VALUE_TYPE_DELETION)
        ]
    );
    assert!(
        mt.fold_long_run(&lk, max_rt, u64::MAX).is_none(),
        "a fold above a tombstone it reaches into must not be recorded"
    );
    assert_eq!(
        mt.folds
            .at_or_below(key, 6)
            .map(|fold| (fold.seq, fold.low)),
        Some((6, 1)),
        "the late delete must not replace the old fold with one over hidden entries"
    );
}

#[test]
fn review_an_out_of_order_apply_stops_the_key_folding_for_good() {
    let mt = folding(Arc::new(List), 4);
    let key = b"hot";
    mt.put(key, &List::of(0), 1);
    for seq in [2u64, 3, 5, 6] {
        mt.merge(key, &List::of(seq as u8), seq);
    }
    assert_eq!(operands_folded(&mt, key, u64::MAX), 0, "folded at 6");
    // The commit at seq 4 is applied late, as a concurrent writer's can be.
    mt.merge(key, &List::of(4), 4);
    for seq in 7u64..=200 {
        mt.merge(key, &List::of(seq as u8), seq);
    }
    // Fails: a read folds 199 operands.
    let n = operands_folded(&mt, key, u64::MAX);
    assert!(n <= 4, "a read of the key folds {n} operands");
}

#[test]
fn readers_folding_one_run_at_once_all_get_the_operands_answer() {
    let lists = Arc::new(List);
    let mt = Arc::new(folding(Arc::clone(&lists) as Arc<dyn MergeOperator>, 4));
    let key = b"hot";
    mt.put(key, &List::of(0), 1);
    for seq in 2u64..=64 {
        mt.merge(key, &List::of(seq as u8), seq);
    }
    let unfolded = unfolded();
    unfolded.put(key, &List::of(0), 1);
    for seq in 2u64..=64 {
        unfolded.merge(key, &List::of(seq as u8), seq);
    }
    let expected = read_with_range_delete(&unfolded, key, u64::MAX);
    // Every reader walks the whole run and folds it, the way two threads
    // reaching `fold_long_run` for one key do: they publish folds by
    // compare-and-swap, so one replaces the other, and no reader may lose an
    // operand to it. Each then reads again through whatever fold is held.
    let readers: Vec<_> = (0..8)
        .map(|_| {
            let mt = Arc::clone(&mt);
            std::thread::spawn(move || {
                let lk = LookupKey::from_prefixed(b"hot", u64::MAX);
                let hidden = mt.covering_range_tombstone_seq(b"hot", u64::MAX);
                let made = mt.fold_long_run(&lk, hidden, u64::MAX).map(|fold| fold.seq);
                (made, read_with_range_delete(&mt, b"hot", u64::MAX))
            })
        })
        .collect();
    let mut made = Vec::new();
    for reader in readers {
        let (fold, answer) = reader.join().expect("reader");
        made.extend(fold);
        assert_eq!(
            answer, expected,
            "a concurrent reader answered differently from the unfolded memtable"
        );
    }
    assert!(!made.is_empty(), "no reader recorded a fold");
    assert!(
        made.iter().all(|seq| *seq == 64),
        "every reader folds the run up to its newest operand, got {made:?}"
    );
    assert_eq!(
        mt.folds.at_or_below(key, u64::MAX).map(|fold| fold.seq),
        Some(64),
        "the readers must leave the fold over the whole run"
    );
    assert_eq!(
        read_with_range_delete(&mt, key, u64::MAX),
        expected,
        "the folds the readers left answer as the operands do"
    );
}

#[test]
fn the_fold_index_holds_no_fold_past_its_budget() {
    // Reads make folds and never reach a write's rotation check, so the
    // budget is what bounds them: folds of many keys recorded with no write
    // between must stay within it, and a fold past it is not held.
    const BUDGET: usize = 16 * 1024;
    let index = super::FoldIndex::new(BUDGET, None);
    let mut held = 0;
    for i in 0..64u64 {
        let key = format!("hot{i:04}").into_bytes();
        let kept = index.record(&key, i + 1, vec![7; 1000]);
        assert_eq!(
            kept,
            index.at_or_below(&key, u64::MAX).is_some(),
            "record must say whether it held the fold"
        );
        held += usize::from(kept);
        assert!(
            index.bytes() <= BUDGET,
            "the folds hold {} bytes, past the budget of {BUDGET}",
            index.bytes()
        );
    }
    assert!(held > 0, "no fold was held");
    assert!(
        held < 64,
        "every fold was held, so the budget was never reached"
    );
}

#[test]
fn an_evicted_fold_stays_charged_until_its_last_reader_drops_it() {
    // A fold pushed out of a key's list may still be held by a reader, and
    // by the list it was retired in until kovan frees that; its bytes are on
    // the heap until both let go, so the budget must count them until then
    // and give them back after.
    let index = super::FoldIndex::new(1 << 20, None);
    let key = b"hot".to_vec();
    assert!(index.record(&key, 1, vec![7; 1000]));
    let reader = index.at_or_below(&key, 1).expect("the first fold");
    for seq in 2..=(super::RETAINED as u64 + 1) {
        assert!(index.record(&key, seq, vec![7; 1000]));
    }
    assert!(
        index.at_or_below(&key, 1).is_none(),
        "the first fold was evicted"
    );
    let with_reader = index.bytes();
    assert!(
        with_reader >= (super::RETAINED + 1) * 1000,
        "the evicted fold a reader holds is still charged"
    );
    drop(reader);
    kovan::flush();
    assert!(
        index.bytes() < with_reader,
        "dropping the last reference to an evicted fold gives its bytes back"
    );
    assert!(
        index.bytes() >= super::RETAINED * 1000,
        "the folds still held stay charged"
    );
}

#[test]
fn a_fold_below_a_full_key_is_refused_before_it_is_computed() {
    let index = super::FoldIndex::new(1 << 20, None);
    let key = b"hot".to_vec();
    for seq in 10..(10 + super::RETAINED as u64) {
        assert!(index.record(&key, seq, vec![7; 100]));
    }
    let before = index.bytes();
    assert!(matches!(index.admit(&key, 5, 100), super::Admit::Refused));
    assert!(matches!(
        index.admit(&key, 10, 100),
        super::Admit::Held(fold) if fold.seq == 10
    ));
    assert_eq!(index.bytes(), before, "neither answer takes any budget");
}
