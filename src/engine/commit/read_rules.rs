//! The commit-time judgement of a read whose key was written after it: the
//! value rule of DefraLevel and the projected rule of `get_parts`.
//!
//! Both run only for a key whose newest version is newer than the read, so a
//! key nothing touched costs the lookup of its newest version it always cost.
//! On that contended path they read the value the transaction saw, at its
//! pinned snapshot, and compare bytes: no read is hashed when it is made.
//! They run caller code (the merge operator's `touches` and `full_merge`), so
//! a panic there is contained as it is anywhere else in a commit.

use std::io;
use std::ops::ControlFlow;

use super::super::callback::{self, InCommit};
use super::super::internal_key::{VALUE_TYPE_MERGE, VALUE_TYPE_VALUE, write_kind};
use super::super::source_walk::{Above, Source};
use super::super::{
    ConflictKey, LookupKey, Materialize, PointValue, ReadRule, ReadView, RegolithEngine,
    with_key_scratch,
};
use crate::{DbSlice, WriteKind};

/// The newest write above a floor that changes the parts a projected read
/// named.
enum Decisive {
    /// An operand the merge operator says touches one of the parts.
    Operand { seq: u64 },
    /// A put, a delete or a covering range delete, which replaces every part.
    /// `value` is a put's bytes.
    Replaced {
        seq: u64,
        kind: WriteKind,
        value: Option<DbSlice>,
    },
}

impl RegolithEngine {
    /// The write that makes `check` stale, as `(sequence, kind)`, or `None`
    /// when the key's newer versions leave what the read decided on
    /// unchanged. `latest` is the key's newest version, already known to be
    /// newer than the read; `ceil` is the newest sequence the check may see.
    pub(super) fn read_changed(
        &self,
        check: &ConflictKey,
        latest: (u64, WriteKind),
        ceil: u64,
        view: &ReadView,
    ) -> io::Result<Option<(u64, WriteKind)>> {
        if check.presence_only() {
            return Ok(latest.1.is_deletion().then_some(latest));
        }
        match &check.rule {
            ReadRule::Seq => Ok(Some(latest)),
            ReadRule::Value => self.contained(|| {
                // An operand on top is a change whatever it folds to, so the
                // value the read saw is only needed beneath a replacement.
                let old = match latest.1 {
                    WriteKind::Merge => None,
                    _ => self.read_value_at(&check.key, check.observed_seq, view)?,
                };
                self.value_changed(check, latest, old, ceil, view)
            }),
            ReadRule::Parts(parts) => self.contained(|| {
                let old = self.read_value_at(&check.key, check.observed_seq, view)?;
                if old.is_none() {
                    // Existence is part of every decision on parts.
                    return self.value_changed(check, latest, None, ceil, view);
                }
                Ok(
                    match self.parts_decisive(&check.key, check.observed_seq, ceil, parts, view)? {
                        None => None,
                        Some(Decisive::Operand { seq }) => Some((seq, WriteKind::Merge)),
                        Some(Decisive::Replaced { seq, kind, value }) => {
                            let identical =
                                kind == WriteKind::Put && value.as_deref() == old.as_deref();
                            (!identical).then_some((seq, kind))
                        }
                    },
                )
            }),
        }
    }

    /// The value rule: the read is current when the key's newest version is a
    /// put leaving the bytes the read returned (`old`), or a delete or range
    /// delete when it returned nothing. An operand on top is a change.
    fn value_changed(
        &self,
        check: &ConflictKey,
        latest: (u64, WriteKind),
        old: Option<DbSlice>,
        ceil: u64,
        view: &ReadView,
    ) -> io::Result<Option<(u64, WriteKind)>> {
        let identical = match latest.1 {
            WriteKind::Merge => false,
            WriteKind::Delete | WriteKind::RangeDelete => old.is_none(),
            WriteKind::Put => {
                let current = self.read_value_at(&check.key, ceil, view)?;
                old.as_deref() == current.as_deref()
            }
        };
        Ok((!identical).then_some(latest))
    }

    /// What a read of `key` returns at `seq` through `view`: the value, with
    /// a configured merge operator folding the operands first, exactly as a
    /// `get` does.
    fn read_value_at(&self, key: &[u8], seq: u64, view: &ReadView) -> io::Result<Option<DbSlice>> {
        let lk = LookupKey::from_prefixed(key, seq);
        Ok(match self.lookup_loaded(&lk, Materialize::Value, view)? {
            Some(PointValue::Value(value)) => Some(value),
            Some(PointValue::Length(_)) => {
                return Err(io::Error::other(
                    "point lookup produced a length where a value was requested",
                ));
            }
            None => None,
        })
    }

    /// Walk the versions of `key` above `floor` and at or below `ceil`,
    /// newest first, to the first that changes one of `parts`: a put, a
    /// delete or a covering range delete always does, an operand when the
    /// merge operator's `touches` says so. The walk stops there, or at the
    /// floor, so what it reads is bounded by the writes that landed since,
    /// not by the key's history.
    fn parts_decisive(
        &self,
        key: &[u8],
        floor: u64,
        ceil: u64,
        parts: &[u32],
        view: &ReadView,
    ) -> io::Result<Option<Decisive>> {
        let operator = self.merge_operator();
        let lk = LookupKey::from_prefixed(key, ceil);
        let range_delete = |seq: u64| Decisive::Replaced {
            seq,
            kind: WriteKind::RangeDelete,
            value: None,
        };
        let walked = view.walk_newest_first(key, ceil, |source, max_rt_seq| {
            // A covering tombstone hides the entries at or below it, so only
            // the ones above both it and the floor are visited.
            let above = floor.max(max_rt_seq);
            let visit = |seq: u64, value_type: u8, value: DbSlice| match value_type {
                VALUE_TYPE_MERGE
                    if operator.is_none_or(|op| {
                        super::super::merge_call::touches(op, key, &value, parts)
                    }) =>
                {
                    ControlFlow::Break(Decisive::Operand { seq })
                }
                VALUE_TYPE_MERGE => ControlFlow::Continue(()),
                VALUE_TYPE_VALUE => ControlFlow::Break(Decisive::Replaced {
                    seq,
                    kind: WriteKind::Put,
                    value: Some(value),
                }),
                other => ControlFlow::Break(Decisive::Replaced {
                    seq,
                    kind: write_kind(other),
                    value: None,
                }),
            };
            let visited = match source {
                Source::Memtable(mt) => mt.visit_above(&lk, above, visit),
                Source::Table(reader) => {
                    with_key_scratch(|buf| reader.visit_above(&lk, above, buf, &self.cache, visit))?
                }
            };
            Ok(match visited {
                Above::Broke(decisive) => ControlFlow::Break(Some(decisive)),
                // Everything older is hidden or at the floor; a tombstone
                // above the floor is the last replacement there was.
                Above::Floor => {
                    ControlFlow::Break((max_rt_seq > floor).then(|| range_delete(max_rt_seq)))
                }
                Above::Exhausted => ControlFlow::Continue(()),
            })
        })?;
        Ok(match walked {
            ControlFlow::Break(decisive) => decisive,
            ControlFlow::Continue(max_rt_seq) => {
                (max_rt_seq > floor).then(|| range_delete(max_rt_seq))
            }
        })
    }

    /// Run `f`, which calls the caller's merge operator, as part of a commit:
    /// a panic in it is caught, latches the database and fails the commit.
    fn contained<T>(&self, f: impl FnOnce() -> io::Result<T>) -> io::Result<T> {
        let _commit = InCommit::enter();
        match callback::contain("MergeOperator", f) {
            Ok(result) => result,
            Err(err) => {
                if let crate::Error::CallbackPanicked { callback, .. } = &err {
                    self.latch_callback_panic(callback);
                }
                Err(err.into_io_error())
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use proptest::prelude::*;
    use tempfile::TempDir;

    use super::*;
    use crate::column_family::{DEFAULT_CF_ID, prefix_key};
    use crate::{Db, Options};

    const KEYS: [&[u8]; 5] = [b"a", b"b", b"c", b"d", b"e"];
    /// Keys a point write can name; `e` only bounds a range delete.
    const WRITABLE: usize = 4;
    /// Part sets a reader may name.
    const PART_SETS: [&[u32]; 5] = [&[], &[0], &[1], &[0, 2], &[2]];

    /// An operand is one byte, the part it touches; folding keeps the last.
    struct ByPart;

    impl crate::MergeOperator for ByPart {
        fn name(&self) -> &'static str {
            "by-part"
        }

        fn full_merge(&self, _: &[u8], _: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
            operands.last().map(|operand| operand.to_vec())
        }

        fn touches(&self, _: &[u8], operand: &[u8], parts: &[u32]) -> bool {
            parts.contains(&u32::from(operand[0]))
        }
    }

    #[derive(Clone, Debug)]
    enum Op {
        Put(usize, u8),
        Delete(usize),
        Merge(usize, u8),
        DeleteRange(usize, usize),
        Flush,
        Compact,
    }

    fn op() -> impl Strategy<Value = Op> {
        prop_oneof![
            3 => (0..WRITABLE, 0u8..2).prop_map(|(k, v)| Op::Put(k, v)),
            2 => (0..WRITABLE).prop_map(Op::Delete),
            5 => (0..WRITABLE, 0u8..3).prop_map(|(k, part)| Op::Merge(k, part)),
            2 => (0..WRITABLE)
                .prop_flat_map(|lo| (Just(lo), lo + 1..KEYS.len()))
                .prop_map(|(lo, hi)| Op::DeleteRange(lo, hi)),
            2 => Just(Op::Flush),
            1 => Just(Op::Compact),
        ]
    }

    /// What the walk must find on `key` above `floor` for `parts`, from the
    /// write log alone: the newest write that replaces the key or touches a
    /// named part.
    fn expected(
        log: &[(u64, Op)],
        key: usize,
        floor: u64,
        parts: &[u32],
    ) -> Option<(u64, WriteKind, Option<Vec<u8>>)> {
        log.iter()
            .rev()
            .take_while(|(seq, _)| *seq > floor)
            .find_map(|(seq, op)| match *op {
                Op::Put(k, v) if k == key => Some((*seq, WriteKind::Put, Some(vec![v]))),
                Op::Delete(k) if k == key => Some((*seq, WriteKind::Delete, None)),
                Op::Merge(k, part) if k == key && parts.contains(&u32::from(part)) => {
                    Some((*seq, WriteKind::Merge, None))
                }
                Op::DeleteRange(lo, hi) if (lo..hi).contains(&key) => {
                    Some((*seq, WriteKind::RangeDelete, None))
                }
                _ => None,
            })
    }

    /// Open the database this test reads, folding `operands` merge operands
    /// in the memtable or - with `None` - folding nothing there.
    fn open(dir: &TempDir, operands: Option<usize>) -> Db {
        Db::open(
            dir.path(),
            Options::default()
                .merge_operator(Some(Arc::new(ByPart)))
                .memtable_merge_fold(operands.and_then(std::num::NonZeroUsize::new)),
        )
        .unwrap()
    }

    proptest! {
        // Each case opens a database, so far fewer than the default 256.
        #![proptest_config(ProptestConfig::with_cases(96))]

        /// The projected walk finds exactly the write a log of the key's
        /// history says decides, across memtables, tables and compaction, and
        /// gives the same answer folding the memtable's operands as not: the
        /// fold is invisible to a commit's checks, which read the operands.
        #[test]
        fn the_projected_walk_matches_the_write_log(ops in proptest::collection::vec(op(), 0..40)) {
            for operands in [None, Some(2)] {
                check_projected_walk(&ops, operands)?;
            }
        }
    }

    /// Run the projected walk over `ops`, folding every `operands` operands,
    /// against the log of what the writes did.
    fn check_projected_walk(ops: &[Op], operands: Option<usize>) -> Result<(), TestCaseError> {
        let dir = TempDir::new().unwrap();
        let db = open(&dir, operands);
        let mut log: Vec<(u64, Op)> = Vec::new();
        // A snapshot before the first write and after every write keeps
        // every entry and every range tombstone alive through compaction,
        // so no operand is folded and no tombstone retires (E27): every
        // floor below is one a snapshot protects, as a transaction's are.
        let mut snapshots = vec![db.snapshot()];
        for op in ops {
            match *op {
                Op::Put(k, v) => db.put(KEYS[k], &[v]).unwrap(),
                Op::Delete(k) => db.delete(KEYS[k]).unwrap(),
                Op::Merge(k, part) => db.merge(KEYS[k], &[part]).unwrap(),
                Op::DeleteRange(lo, hi) => db.delete_range(KEYS[lo], KEYS[hi]).unwrap(),
                Op::Flush => {
                    db.flush().unwrap();
                    continue;
                }
                Op::Compact => {
                    db.compact_range(None, None).wait().unwrap();
                    continue;
                }
            }
            log.push((db.latest_sequence(), op.clone()));
            snapshots.push(db.snapshot());
        }

        let engine = db.engine();
        let view = engine.view.load();
        for (key, name) in KEYS.iter().take(WRITABLE).enumerate() {
            let prefixed = prefix_key(DEFAULT_CF_ID, name);
            for floor in 0..=db.latest_sequence() + 1 {
                for parts in PART_SETS {
                    let got = engine
                        .parts_decisive(&prefixed, floor, u64::MAX, parts, &view)
                        .unwrap()
                        .map(|decisive| match decisive {
                            Decisive::Operand { seq } => (seq, WriteKind::Merge, None),
                            Decisive::Replaced { seq, kind, value } => {
                                (seq, kind, value.map(|v| v.to_vec()))
                            }
                        });
                    prop_assert_eq!(
                        got,
                        expected(&log, key, floor, parts),
                        "key {:?} floor {} parts {:?} operands {:?}",
                        name,
                        floor,
                        parts,
                        operands
                    );
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod fold_validation_tests {
    use std::sync::Arc;

    use tempfile::TempDir;

    use crate::{
        Access, IsolationLevel, MergeOperator, OptimisticTransactionDb, Options, TransactionError,
        TxnOptions, WriteKind,
    };

    const STOCK: u8 = 0;
    const PRICE: u8 = 1;

    /// Two one-byte parts; an operand names the part it adds to.
    struct Fields;

    impl MergeOperator for Fields {
        fn name(&self) -> &'static str {
            "fields"
        }

        fn full_merge(
            &self,
            _key: &[u8],
            base: Option<&[u8]>,
            operands: &[&[u8]],
        ) -> Option<Vec<u8>> {
            let mut fields: [u8; 2] = base.map_or(Some([0; 2]), |base| base.try_into().ok())?;
            for &operand in operands {
                let &[part, delta] = operand else {
                    return None;
                };
                let field = fields.get_mut(usize::from(part))?;
                *field = field.wrapping_add(delta);
            }
            Some(fields.to_vec())
        }

        fn partial_merge(&self, _key: &[u8], left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
            let (&[part, a], &[other, b]) = (left, right) else {
                return None;
            };
            (part == other).then(|| vec![part, a.wrapping_add(b)])
        }

        fn touches(&self, _key: &[u8], operand: &[u8], parts: &[u32]) -> bool {
            operand
                .first()
                .is_none_or(|part| parts.contains(&u32::from(*part)))
        }
    }

    /// A DefraLevel database folding every `operands` operands.
    fn open(dir: &TempDir, operands: usize) -> OptimisticTransactionDb {
        OptimisticTransactionDb::open(
            dir.path(),
            Options::default()
                .merge_operator(Some(Arc::new(Fields)))
                .memtable_merge_fold(std::num::NonZeroUsize::new(operands))
                .max_background_compactions(0),
        )
        .unwrap()
        .with_isolation(IsolationLevel::DefraLevel)
    }

    #[test]
    fn a_fold_does_not_make_two_disjoint_parts_conflict() {
        let dir = TempDir::new().unwrap();
        let db = open(&dir, 2);
        db.db().put(b"item", &[10, 50]).unwrap();
        // Enough operands on the stock part to fold them in the memtable, so
        // the treating of the fold as its operand is what the test exercises.
        for _ in 0..4 {
            db.db().merge(b"item", &[STOCK, 1]).unwrap();
        }
        // A read folds the run it walks, which is the run a commit check has
        // to keep treating as operands.
        let _ = db.db().get(b"item").unwrap();
        let prefixed =
            crate::column_family::prefix_key(crate::column_family::DEFAULT_CF_ID, b"item");
        assert!(
            db.db().engine().memtable_has_fold(&prefixed),
            "the operands must have folded"
        );
        // The guard: the check reads the operand, not the fold.
        let engine = db.db().engine();
        let lk = crate::engine::lookup_key::LookupKey::from_prefixed(&prefixed, u64::MAX);
        assert_eq!(
            engine.view.load().active.latest_version(&lk).map(|v| v.1),
            Some(2)
        );

        // A quote decides on the price alone; stock arriving above the fold
        // touches another part, so the quote commits. Were the fold judged a
        // put, it would replace every part and the quote would lose.
        let quote = db.begin(&TxnOptions::new());
        let seen = quote
            .get_parts(b"item", &[u32::from(PRICE)])
            .unwrap()
            .expect("the item exists");
        db.db().merge(b"item", &[STOCK, 5]).unwrap();
        quote.put(b"quote", &seen[1..]).unwrap();
        quote
            .commit()
            .expect("a stock change is not a price change");
    }

    #[test]
    fn a_fold_does_not_make_a_blind_merge_conflict() {
        let dir = TempDir::new().unwrap();
        let db = open(&dir, 2);
        db.db().put(b"item", &[10, 50]).unwrap();
        for _ in 0..4 {
            db.db().merge(b"item", &[STOCK, 1]).unwrap();
        }
        let _ = db.db().get(b"item").unwrap();
        assert!(
            db.db()
                .engine()
                .memtable_has_fold(&crate::column_family::prefix_key(
                    crate::column_family::DEFAULT_CF_ID,
                    b"item"
                )),
            "the stock operands must have folded"
        );
        // A blind merge commutes with the operands it did not read. Were the
        // fold a put, it would be a replacement and the blind merge would lose.
        let merge = db.begin(&TxnOptions::new());
        merge.merge(b"item", &[STOCK, 2]).unwrap();
        db.db().merge(b"item", &[STOCK, 3]).unwrap();
        merge.commit().expect("operands commute");
    }

    #[test]
    fn a_fold_still_loses_a_read_of_the_part_it_changed() {
        let dir = TempDir::new().unwrap();
        let db = open(&dir, 2);
        db.db().put(b"item", &[10, 50]).unwrap();
        for _ in 0..4 {
            db.db().merge(b"item", &[STOCK, 1]).unwrap();
        }
        // The read named the stock part, and the operand above the fold changed
        // it: the commit must lose, whatever the fold does.
        let quote = db.begin(&TxnOptions::new());
        let seen = quote
            .get_parts(b"item", &[u32::from(STOCK)])
            .unwrap()
            .expect("the item exists");
        db.db().merge(b"item", &[STOCK, 5]).unwrap();
        quote.put(b"quote", &seen[..1]).unwrap();
        let Err(TransactionError::Conflict(lost)) = quote.commit() else {
            panic!("a stock change must invalidate a read of the stock");
        };
        assert_eq!(
            (lost.mine(), lost.theirs()),
            (Access::ReadParts, WriteKind::Merge)
        );
    }

    #[test]
    fn a_value_read_sees_the_same_bytes_with_and_without_a_fold() {
        let reference_dir = TempDir::new().unwrap();
        let folded_dir = TempDir::new().unwrap();
        let reference = crate::Db::open(
            reference_dir.path(),
            Options::default().merge_operator(Some(Arc::new(Fields))),
        )
        .unwrap();
        let folded = crate::Db::open(
            folded_dir.path(),
            Options::default()
                .merge_operator(Some(Arc::new(Fields)))
                .memtable_merge_fold(std::num::NonZeroUsize::new(2)),
        )
        .unwrap();
        for db in [&reference, &folded] {
            db.put(b"item", &[10, 50]).unwrap();
            for part in [STOCK, PRICE, STOCK, PRICE, STOCK] {
                db.merge(b"item", &[part, 3]).unwrap();
            }
        }
        assert_eq!(
            folded.get(b"item").unwrap(),
            reference.get(b"item").unwrap()
        );
        assert_eq!(folded.get(b"item").unwrap().unwrap(), vec![10 + 9, 50 + 6]);
    }
}
