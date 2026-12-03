//! `Transaction::bounded_add`, `bounded_sub` and `bounded_count`: a count
//! many transactions change without conflicting, that no commit takes past
//! its bound, and that is written with the writes it counts.
//!
//! The named tests are the configurations of `BoundedCount.tla` run against
//! the code; the property test compares any interleaving of transactions
//! with a model that decides each commit against the committed count, which
//! is what `BoundedCount.lean` proves the ordered step amounts to.

// Native-only. wasm-pack builds every test target for wasm32, and these use
// the filesystem. The browser suite lives in tests/wasm_opfs*.rs.
#![cfg(not(target_arch = "wasm32"))]

use std::sync::Arc;
use std::sync::atomic::{AtomicUsize, Ordering};

use proptest::prelude::*;
use regolith::prelude::*;
use regolith::{DurabilityMode, Error, TransactionDb};
use tempfile::TempDir;

const COUNT: &[u8] = b"pending-count";

const LEVELS: [IsolationLevel; 5] = [
    IsolationLevel::ReadCommitted,
    IsolationLevel::SnapshotIsolation,
    IsolationLevel::RepeatableRead,
    IsolationLevel::Serializable,
    IsolationLevel::DefraLevel,
];

fn open(dir: &TempDir) -> OptimisticTransactionDb {
    let options = Options::default().durability(DurabilityMode::Immediate);
    OptimisticTransactionDb::open(dir.path(), options).unwrap()
}

fn begin(db: &OptimisticTransactionDb) -> Transaction {
    db.begin(&TxnOptions::new())
}

/// The count as the key holds it: eight big-endian bytes, 0 while absent.
fn stored(db: &Db, key: &[u8]) -> u64 {
    db.get(key)
        .unwrap()
        .map_or(0, |bytes| u64::from_be_bytes(bytes.try_into().unwrap()))
}

/// How many keys start with `prefix`.
fn entries(db: &Db, prefix: &[u8]) -> u64 {
    db.scan(None, None)
        .unwrap()
        .into_iter()
        .filter(|(key, _)| key.starts_with(prefix))
        .count() as u64
}

fn exceeded(err: TransactionError) -> (u64, u64, u64) {
    match err {
        TransactionError::Engine(Error::BoundExceeded {
            count,
            added,
            bound,
        }) => (count, added, bound),
        other => panic!("expected the bound refusal, got {other:?}"),
    }
}

fn below_zero(err: TransactionError) {
    match err {
        TransactionError::Engine(Error::InvalidArgument(message)) => {
            assert!(message.contains("cannot be lowered"), "{message}");
        }
        other => panic!("expected the refusal of a count below zero, got {other:?}"),
    }
}

/// One entry and its count, in one commit.
fn add_entry(db: &OptimisticTransactionDb, name: &str, bound: u64) -> TxResult<()> {
    let tx = begin(db);
    tx.bounded_add(COUNT, 1, bound)?;
    tx.put(format!("entry/{name}").as_bytes(), b"v")?;
    tx.commit().map(|_| ())
}

/// A count starts at 0, each call returns the count as the transaction now
/// reads it, nothing is written before the commit, and the commit writes
/// the count as eight big-endian bytes.
#[test]
fn a_count_is_written_at_commit_as_the_transaction_read_it() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let tx = begin(&db);
    assert_eq!(tx.bounded_count(COUNT).unwrap(), 0);
    assert_eq!(tx.bounded_add(COUNT, 2, 5).unwrap(), 2);
    assert_eq!(tx.bounded_add(COUNT, 1, 5).unwrap(), 3);
    assert_eq!(tx.bounded_sub(COUNT, 2).unwrap(), 1);
    assert_eq!(tx.bounded_add(COUNT, 0, 5).unwrap(), 1);
    assert_eq!(tx.bounded_count(COUNT).unwrap(), 1);
    assert_eq!(db.db().get(COUNT).unwrap(), None);
    tx.commit().unwrap();
    assert_eq!(
        db.db().get(COUNT).unwrap(),
        Some(1u64.to_be_bytes().to_vec())
    );
    assert_eq!(begin(&db).bounded_count(COUNT).unwrap(), 1);
}

/// A call that would pass the bound is refused with the typed error and
/// buffers nothing: the transaction goes on, and commits what it had.
#[test]
fn a_statement_past_the_bound_is_refused_and_the_transaction_goes_on() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    add_entry(&db, "a", 3).unwrap();

    let tx = begin(&db);
    assert_eq!(tx.bounded_add(COUNT, 1, 3).unwrap(), 2);
    assert_eq!(
        exceeded(tx.bounded_add(COUNT, 2, 3).unwrap_err()),
        (2, 2, 3)
    );
    assert_eq!(tx.bounded_count(COUNT).unwrap(), 2);
    tx.put(b"entry/b", b"v").unwrap();
    tx.commit().unwrap();
    assert_eq!(stored(db.db(), COUNT), 2);

    // At the bound exactly there is room; one more has none.
    add_entry(&db, "c", 3).unwrap();
    assert_eq!(exceeded(add_entry(&db, "d", 3).unwrap_err()), (3, 1, 3));
    assert_eq!(db.db().get(b"entry/d").unwrap(), None);
    assert_eq!(stored(db.db(), COUNT), entries(db.db(), b"entry/"));
}

/// Two transactions race for the last room. Both pass the check at their
/// call; the first to commit takes the room, and the second is refused at
/// commit, with the count the first left, and applies none of its writes.
#[test]
fn the_commit_that_loses_the_race_for_the_last_room_applies_nothing() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    add_entry(&db, "a", 2).unwrap();

    let (first, second) = (begin(&db), begin(&db));
    assert_eq!(first.bounded_add(COUNT, 1, 2).unwrap(), 2);
    assert_eq!(second.bounded_add(COUNT, 1, 2).unwrap(), 2);
    first.put(b"entry/first", b"v").unwrap();
    second.put(b"entry/second", b"v").unwrap();
    second.put(b"elsewhere", b"v").unwrap();
    first.commit().unwrap();
    assert_eq!(exceeded(second.commit().unwrap_err()), (2, 1, 2));

    assert_eq!(stored(db.db(), COUNT), 2);
    assert_eq!(db.db().get(b"entry/second").unwrap(), None);
    assert_eq!(db.db().get(b"elsewhere").unwrap(), None);
    assert_eq!(entries(db.db(), b"entry/"), 2);
}

/// Below the bound, transactions that change one count and nothing else in
/// common all commit, at every isolation level and in both flavours: a
/// change is never validated.
#[test]
fn changes_below_the_bound_never_conflict_at_any_level() {
    for level in LEVELS {
        let dir = TempDir::new().unwrap();
        let db = open(&dir);
        let options = TxnOptions::new().isolation(level);
        let open_txns: Vec<Transaction> = (0..4)
            .map(|n| {
                let tx = db.begin(&options);
                tx.bounded_add(COUNT, 2, 100).unwrap();
                tx.bounded_sub(COUNT, 1).unwrap();
                tx.put(format!("entry/{n}").as_bytes(), b"v").unwrap();
                tx
            })
            .collect();
        for tx in open_txns {
            tx.commit()
                .unwrap_or_else(|e| panic!("{level:?} conflicted: {e:?}"));
        }
        assert_eq!(stored(db.db(), COUNT), 4, "{level:?}");
    }

    let dir = TempDir::new().unwrap();
    let db = TransactionDb::open(dir.path(), Options::default()).unwrap();
    let (one, two) = (db.begin(&TxnOptions::new()), db.begin(&TxnOptions::new()));
    one.bounded_add(COUNT, 1, 2).unwrap();
    two.bounded_add(COUNT, 1, 2).unwrap();
    one.commit().unwrap();
    two.commit().unwrap();
    let three = db.begin(&TxnOptions::new());
    assert_eq!(
        exceeded(three.bounded_add(COUNT, 1, 2).unwrap_err()),
        (2, 1, 2)
    );
    assert_eq!(stored(db.db(), COUNT), 2);
}

/// A pessimistic transaction reads a count at its snapshot, as an optimistic
/// one does: a commit that moves the count after it began does not move what
/// its calls are checked against, so its own queued change still reads back
/// and a change that cancels it is taken. The commit decides for good.
#[test]
fn a_pessimistic_transaction_reads_the_count_at_its_snapshot() {
    let dir = TempDir::new().unwrap();
    let db = TransactionDb::open(dir.path(), Options::default()).unwrap();
    let begin = || db.begin(&TxnOptions::new());
    let change = |add: u64, sub: u64| {
        let tx = begin();
        tx.bounded_add(COUNT, add, u64::MAX).unwrap();
        tx.bounded_sub(COUNT, sub).unwrap();
        tx.commit().unwrap();
    };

    // At the bottom: the count is 1, and both transactions subtract it.
    change(1, 0);
    let first = begin();
    assert_eq!(first.bounded_sub(COUNT, 1).unwrap(), 0);
    change(0, 1);
    assert_eq!(first.bounded_count(COUNT).unwrap(), 0);
    assert_eq!(first.bounded_add(COUNT, 1, 10).unwrap(), 1);
    assert_eq!(first.bounded_sub(COUNT, 1).unwrap(), 0);
    // The commit reads what the other commit left, and refuses.
    below_zero(first.commit().unwrap_err());
    assert_eq!(stored(db.db(), COUNT), 0);

    // At the top: one below the largest number, and both add the last one.
    change(u64::MAX - 1, 0);
    let first = begin();
    assert_eq!(first.bounded_add(COUNT, 1, u64::MAX).unwrap(), u64::MAX);
    change(1, 0);
    assert_eq!(first.bounded_count(COUNT).unwrap(), u64::MAX);
    assert_eq!(first.bounded_sub(COUNT, 1).unwrap(), u64::MAX - 1);
    // Its changes cancel, so it commits and writes no count.
    first.commit().unwrap();
    assert_eq!(stored(db.db(), COUNT), u64::MAX);
}

/// A write that stores what its key already holds commits without a
/// conflict when nothing else rides on it. Beside a count change it
/// conflicts: the write changed nothing, so the change that counts it would
/// count twice. Two drains that delete the same entries, and two writers
/// that put the same entry, are each decided for the first to commit, at
/// every level.
#[test]
fn a_write_another_commit_already_made_conflicts_beside_a_count_change() {
    for level in LEVELS {
        let dir = TempDir::new().unwrap();
        let db = open(&dir);
        let options = TxnOptions::new().isolation(level);
        for name in ["a", "b", "c", "d"] {
            add_entry(&db, name, 5).unwrap();
        }

        let drain = || {
            let tx = db.begin(&options);
            tx.delete(b"entry/a").unwrap();
            tx.delete(b"entry/b").unwrap();
            assert_eq!(tx.bounded_sub(COUNT, 2).unwrap(), 2);
            tx
        };
        let (one, two) = (drain(), drain());
        one.commit().unwrap();
        let lost = two.commit();
        assert!(
            matches!(lost, Err(TransactionError::Conflict(_))),
            "{level:?}: the second drain subtracted for entries already gone: {lost:?}"
        );
        assert_eq!(stored(db.db(), COUNT), 2, "{level:?}");

        let insert = || {
            let tx = db.begin(&options);
            tx.put(b"entry/x", b"same").unwrap();
            assert_eq!(tx.bounded_add(COUNT, 1, 5).unwrap(), 3);
            tx
        };
        let (one, two) = (insert(), insert());
        one.commit().unwrap();
        let lost = two.commit();
        assert!(
            matches!(lost, Err(TransactionError::Conflict(_))),
            "{level:?}: the second writer counted an entry already there: {lost:?}"
        );
        assert_eq!(stored(db.db(), COUNT), 3, "{level:?}");
        assert_eq!(entries(db.db(), b"entry/"), 3, "{level:?}");

        // With no count change the same rewrite commits, as it always did.
        let rewrite = || {
            let tx = db.begin(&options);
            tx.put(b"plain", b"same").unwrap();
            tx
        };
        let (one, two) = (rewrite(), rewrite());
        one.commit().unwrap();
        two.commit()
            .unwrap_or_else(|e| panic!("{level:?}: an identical rewrite conflicted: {e:?}"));
        // And so does a transaction whose count changes cancel.
        let (one, two) = (rewrite(), rewrite());
        two.bounded_add(COUNT, 1, 5).unwrap();
        two.bounded_sub(COUNT, 1).unwrap();
        one.put(b"plain", b"again").unwrap();
        two.put(b"plain", b"again").unwrap();
        one.commit().unwrap();
        two.commit()
            .unwrap_or_else(|e| panic!("{level:?}: cancelled changes count nothing: {e:?}"));
    }
}

/// Reading the count through `bounded_count` records no read: a transaction
/// that read it commits after another commit changed it, at the levels where
/// a plain `get` of the key conflicts.
#[test]
fn reading_the_count_never_makes_the_reader_conflict() {
    for level in [IsolationLevel::RepeatableRead, IsolationLevel::Serializable] {
        let dir = TempDir::new().unwrap();
        let db = open(&dir);
        add_entry(&db, "a", 10).unwrap();
        let options = TxnOptions::new().isolation(level);

        let reader = db.begin(&options);
        assert_eq!(reader.bounded_count(COUNT).unwrap(), 1);
        reader.put(b"report", b"1").unwrap();
        let plain = db.begin(&options);
        plain.get(COUNT).unwrap();
        plain.put(b"other-report", b"1").unwrap();

        add_entry(&db, "b", 10).unwrap();
        reader
            .commit()
            .unwrap_or_else(|e| panic!("{level:?}: {e:?}"));
        assert!(
            matches!(plain.commit(), Err(TransactionError::Conflict(_))),
            "{level:?}: a plain read of the key is validated"
        );
    }
}

/// A rollback to a savepoint drops the changes made after it and keeps the
/// ones before; a released savepoint keeps both; the room a rolled-back
/// change held is free again for the next call.
#[test]
fn a_savepoint_rollback_drops_the_changes_made_after_it() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let mut tx = begin(&db);
    assert_eq!(tx.bounded_add(COUNT, 1, 2).unwrap(), 1);
    tx.set_savepoint();
    assert_eq!(tx.bounded_add(COUNT, 1, 2).unwrap(), 2);
    assert_eq!(
        exceeded(tx.bounded_add(COUNT, 1, 2).unwrap_err()),
        (2, 1, 2)
    );
    tx.rollback_to_savepoint().unwrap();
    assert_eq!(tx.bounded_count(COUNT).unwrap(), 1);
    assert_eq!(tx.bounded_add(COUNT, 1, 2).unwrap(), 2);

    tx.set_savepoint();
    assert_eq!(tx.bounded_sub(COUNT, 1).unwrap(), 1);
    tx.release_savepoint().unwrap();
    assert_eq!(tx.bounded_count(COUNT).unwrap(), 1);
    tx.commit().unwrap();
    assert_eq!(stored(db.db(), COUNT), 1);
}

/// A `before_commit` callback that fails takes back the changes it made,
/// and a rollback it made over an earlier change.
#[test]
fn a_failed_before_commit_callback_takes_back_its_changes() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let fail = || TransactionError::Engine(Error::InvalidArgument("the callback fails".into()));

    let mut tx = begin(&db);
    tx.bounded_add(COUNT, 1, 5).unwrap();
    tx.set_savepoint();
    tx.bounded_add(COUNT, 1, 5).unwrap();
    tx.before_commit(move |tx| {
        tx.bounded_add(COUNT, 2, 5)?;
        tx.rollback_to_savepoint()?;
        assert_eq!(tx.bounded_count(COUNT)?, 1);
        Err(fail())
    });
    assert!(tx.prepare().is_err());
    assert_eq!(tx.bounded_count(COUNT).unwrap(), 2);
}

/// Entries at `<name>/<20 decimal digits>`, head at `<name>-head`.
struct Journal;

impl LogLayout for Journal {
    fn head_key(&self) -> &[u8] {
        b"journal-head"
    }

    fn entry_key(&self, position: u64, out: &mut Vec<u8>) {
        out.extend_from_slice(format!("journal/{position:020}").as_bytes());
    }

    fn max_entry_key_len(&self) -> usize {
        b"journal/".len() + 20
    }
}

/// A withdrawal takes appends back and no count change: the count is the
/// caller's arithmetic, so a caller that counted an append subtracts for it
/// when it withdraws it. With both taken back the transaction commits as one
/// that wrote nothing; with only the append withdrawn the count is written
/// alone.
#[test]
fn withdrawing_an_append_takes_back_no_count_change() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log: Arc<dyn LogLayout> = Arc::new(Journal);

    let tx = begin(&db);
    tx.append(&log, b"e1", Some(b"once/1")).unwrap();
    assert_eq!(tx.bounded_add(COUNT, 1, 5).unwrap(), 1);
    assert_eq!(tx.withdraw_appended(&log, |_, _| true), 1);
    assert_eq!(tx.bounded_count(COUNT).unwrap(), 1);
    assert_eq!(tx.bounded_sub(COUNT, 1).unwrap(), 0);
    let before = db.db().latest_sequence();
    tx.commit().unwrap();
    assert_eq!(db.db().latest_sequence(), before, "nothing written");
    assert_eq!(db.db().get(COUNT).unwrap(), None);
    assert_eq!(db.db().get(b"journal-head").unwrap(), None);

    let tx = begin(&db);
    tx.append(&log, b"e1", Some(b"once/1")).unwrap();
    tx.bounded_add(COUNT, 1, 5).unwrap();
    tx.withdraw_appended(&log, |_, _| true);
    tx.commit().unwrap();
    assert_eq!(stored(db.db(), COUNT), 1, "the count change stayed");
    assert_eq!(db.db().get(b"journal-head").unwrap(), None);
    assert_eq!(db.db().get(b"once/1").unwrap(), None);
}

/// One savepoint marks the appends, the withdrawals and the count changes,
/// so a rollback takes all three back together: the withdrawn append is
/// pending again and the subtraction made for it is gone. A failed
/// `before_commit` callback is undone the same way.
#[test]
fn a_rollback_undoes_a_withdrawal_and_the_count_change_made_with_it() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log: Arc<dyn LogLayout> = Arc::new(Journal);
    let fail = || TransactionError::Engine(Error::InvalidArgument("the callback fails".into()));

    let mut tx = begin(&db);
    for entry in [&b"e1"[..], b"e2"] {
        tx.append(&log, entry, None).unwrap();
        tx.bounded_add(COUNT, 1, 5).unwrap();
    }
    tx.set_savepoint();
    assert_eq!(tx.withdraw_appended(&log, |entry, _| entry == b"e1"), 1);
    assert_eq!(tx.bounded_sub(COUNT, 1).unwrap(), 1);
    tx.rollback_to_savepoint().unwrap();
    assert_eq!(tx.appended(&log), [b"e1".to_vec(), b"e2".to_vec()]);
    assert_eq!(tx.bounded_count(COUNT).unwrap(), 2);

    let callback_log = Arc::clone(&log);
    tx.before_commit(move |tx| {
        tx.withdraw_appended(&callback_log, |_, _| true);
        tx.bounded_sub(COUNT, 2)?;
        Err(fail())
    });
    assert!(tx.prepare().is_err());
    assert_eq!(tx.appended(&log), [b"e1".to_vec(), b"e2".to_vec()]);
    assert_eq!(tx.bounded_count(COUNT).unwrap(), 2);
}

/// A commit's counts are decided before its appends are numbered, so a
/// commit refused for the bound takes no position and writes no once key:
/// the log is as if it had not appended, and the entry it appends again
/// later takes the next position.
#[test]
fn a_commit_refused_for_the_bound_numbers_no_append() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log: Arc<dyn LogLayout> = Arc::new(Journal);
    let counted_append = |entry: &[u8]| {
        let tx = begin(&db);
        tx.bounded_add(COUNT, 1, 1)?;
        tx.append(&log, entry, Some(b"once/late"))?;
        Ok::<_, TransactionError>(tx)
    };

    let late = counted_append(b"late").unwrap();
    add_entry(&db, "first", 1).unwrap();
    assert_eq!(exceeded(late.commit().unwrap_err()), (1, 1, 1));
    assert_eq!(db.db().get(b"journal-head").unwrap(), None);
    assert_eq!(db.db().get(b"once/late").unwrap(), None);

    let drain = begin(&db);
    drain.delete(b"entry/first").unwrap();
    drain.bounded_sub(COUNT, 1).unwrap();
    drain.commit().unwrap();
    counted_append(b"late").unwrap().commit().unwrap();
    assert_eq!(
        db.db().get(b"journal/00000000000000000001").unwrap(),
        Some(b"late".to_vec())
    );
    assert_eq!(stored(db.db(), b"journal-head"), 1);
    assert_eq!(stored(db.db(), COUNT), 1);
}

/// A transaction that does not commit changes no count: one rolled back,
/// one dropped, and one that loses a conflict on another key.
#[test]
fn a_transaction_that_does_not_commit_changes_no_count() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    add_entry(&db, "a", 10).unwrap();

    let rolled_back = begin(&db);
    rolled_back.bounded_add(COUNT, 3, 10).unwrap();
    rolled_back.rollback();
    let dropped = begin(&db);
    dropped.bounded_sub(COUNT, 1).unwrap();
    drop(dropped);

    db.db().put(b"contested", b"0").unwrap();
    let loser = begin(&db);
    loser.get_for_update(b"contested").unwrap();
    loser.bounded_add(COUNT, 5, 10).unwrap();
    loser.put(b"contested", b"mine").unwrap();
    db.db().put(b"contested", b"theirs").unwrap();
    assert!(matches!(loser.commit(), Err(TransactionError::Conflict(_))));

    assert_eq!(stored(db.db(), COUNT), 1);
}

/// The decrement path: removing what was counted makes room again, a
/// decrease is held to no bound, and a count never goes below zero, at the
/// call or at the commit that loses a race to subtract.
#[test]
fn a_decrease_makes_room_and_never_passes_zero() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    for name in ["a", "b"] {
        add_entry(&db, name, 2).unwrap();
    }
    assert_eq!(exceeded(add_entry(&db, "c", 2).unwrap_err()), (2, 1, 2));

    let drain = begin(&db);
    drain.delete(b"entry/a").unwrap();
    assert_eq!(drain.bounded_sub(COUNT, 1).unwrap(), 1);
    below_zero(drain.bounded_sub(COUNT, 2).unwrap_err());
    assert_eq!(drain.bounded_count(COUNT).unwrap(), 1);
    drain.commit().unwrap();
    add_entry(&db, "c", 2).unwrap();
    assert_eq!(stored(db.db(), COUNT), entries(db.db(), b"entry/"));

    // Two transactions subtract for the same two entries: the second would
    // take the count below zero, and applies nothing.
    let (one, two) = (begin(&db), begin(&db));
    assert_eq!(one.bounded_sub(COUNT, 2).unwrap(), 0);
    assert_eq!(two.bounded_sub(COUNT, 2).unwrap(), 0);
    two.put(b"elsewhere", b"v").unwrap();
    one.commit().unwrap();
    below_zero(two.commit().unwrap_err());
    assert_eq!(stored(db.db(), COUNT), 0);
    assert_eq!(db.db().get(b"elsewhere").unwrap(), None);

    // A bound lowered below the count refuses increases and no decrease.
    for name in ["x", "y", "z"] {
        add_entry(&db, name, 3).unwrap();
    }
    let lowered = begin(&db);
    assert_eq!(
        exceeded(lowered.bounded_add(COUNT, 1, 1).unwrap_err()),
        (3, 1, 1)
    );
    assert_eq!(lowered.bounded_sub(COUNT, 1).unwrap(), 2);
    lowered.commit().unwrap();
    assert_eq!(stored(db.db(), COUNT), 2);
}

/// A transaction is decided on its net change: one that replaces an entry
/// at a full count (subtract, then add) commits, one whose changes cancel
/// writes no count, and the smallest bound it named holds its net increase.
#[test]
fn a_transaction_is_decided_on_its_net_change() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    add_entry(&db, "a", 1).unwrap();

    let replace = begin(&db);
    assert_eq!(
        exceeded(replace.bounded_add(COUNT, 1, 1).unwrap_err()),
        (1, 1, 1)
    );
    assert_eq!(replace.bounded_sub(COUNT, 1).unwrap(), 0);
    assert_eq!(replace.bounded_add(COUNT, 1, 1).unwrap(), 1);
    replace.put(b"entry/a", b"replaced").unwrap();
    replace.commit().unwrap();
    assert_eq!(stored(db.db(), COUNT), 1);

    let before = db.db().latest_sequence();
    let cancels = begin(&db);
    cancels.bounded_sub(COUNT, 1).unwrap();
    cancels.bounded_add(COUNT, 1, 1).unwrap();
    cancels.commit().unwrap();
    assert_eq!(db.db().latest_sequence(), before);

    let tight = begin(&db);
    assert_eq!(tight.bounded_add(b"other", 1, 2).unwrap(), 1);
    assert_eq!(
        exceeded(tight.bounded_add(b"other", 2, 9).unwrap_err()),
        (1, 2, 2)
    );
    assert_eq!(tight.bounded_add(b"other", 1, 9).unwrap(), 2);
    tight.commit().unwrap();
    assert_eq!(stored(db.db(), b"other"), 2);
    assert_eq!(stored(db.db(), COUNT), 1);
}

/// The count and the writes it counts are one commit: after a reopen the
/// count is the number of entries, and a refused commit left neither.
#[test]
fn a_reopen_finds_the_count_equal_to_the_entries_it_counts() {
    let dir = TempDir::new().unwrap();
    {
        let db = open(&dir);
        for n in 0..5 {
            let _ = add_entry(&db, &n.to_string(), 4);
        }
        let drain = begin(&db);
        drain.delete(b"entry/0").unwrap();
        drain.bounded_sub(COUNT, 1).unwrap();
        drain.commit().unwrap();
    }
    let db = open(&dir);
    assert_eq!(stored(db.db(), COUNT), 3);
    assert_eq!(entries(db.db(), b"entry/"), 3);
    assert_eq!(db.db().get(b"entry/4").unwrap(), None);
    add_entry(&db, "5", 4).unwrap();
    assert_eq!(exceeded(add_entry(&db, "6", 4).unwrap_err()), (4, 1, 4));
}

/// A key that holds something else is refused at the call, and a key past
/// the size limit too.
#[test]
fn a_key_that_is_no_count_is_refused() {
    let dir = TempDir::new().unwrap();
    let options = Options::default().max_key_size(64);
    let db = OptimisticTransactionDb::open(dir.path(), options).unwrap();
    db.db().put(b"name", b"not a count").unwrap();
    let tx = begin(&db);
    for refused in [
        tx.bounded_add(b"name", 1, 9),
        tx.bounded_sub(b"name", 1),
        tx.bounded_count(b"name"),
        tx.bounded_add(&[b'k'; 65], 1, 9),
    ] {
        assert!(
            matches!(
                refused,
                Err(TransactionError::Engine(Error::InvalidArgument(_)))
            ),
            "{refused:?}"
        );
    }
    tx.commit().unwrap();
    assert_eq!(
        db.db().get(b"name").unwrap().as_deref(),
        Some(&b"not a count"[..])
    );
}

/// Many threads add entries against a small bound, then drain them: exactly
/// the bound's worth of adds commit, every refusal is the typed one, the
/// count equals the entries at the end of each phase, and nobody conflicts.
#[test]
fn concurrent_writers_fill_the_bound_exactly_and_drain_it() {
    const THREADS: usize = 8;
    const PER_THREAD: usize = 12;
    const BOUND: u64 = 20;
    let dir = TempDir::new().unwrap();
    let db = OptimisticTransactionDb::open(dir.path(), Options::default()).unwrap();
    let added = AtomicUsize::new(0);
    std::thread::scope(|scope| {
        for t in 0..THREADS {
            let (db, added) = (&db, &added);
            scope.spawn(move || {
                for i in 0..PER_THREAD {
                    match add_entry(db, &format!("{t}-{i}"), BOUND) {
                        Ok(()) => {
                            added.fetch_add(1, Ordering::Relaxed);
                        }
                        Err(refused) => {
                            let (count, _, bound) = exceeded(refused);
                            assert!(count <= bound);
                        }
                    }
                }
            });
        }
    });
    assert_eq!(added.load(Ordering::Relaxed) as u64, BOUND);
    assert_eq!(stored(db.db(), COUNT), BOUND);
    assert_eq!(entries(db.db(), b"entry/"), BOUND);

    let names: Vec<Vec<u8>> = db
        .db()
        .scan(None, None)
        .unwrap()
        .into_iter()
        .map(|(key, _)| key)
        .filter(|key| key.starts_with(b"entry/"))
        .collect();
    std::thread::scope(|scope| {
        for chunk in names.chunks(names.len().div_ceil(THREADS)) {
            let db = &db;
            scope.spawn(move || {
                for name in chunk {
                    let tx = db.begin(&TxnOptions::new());
                    tx.delete(name).unwrap();
                    tx.bounded_sub(COUNT, 1).unwrap();
                    tx.commit().unwrap();
                }
            });
        }
    });
    assert_eq!(stored(db.db(), COUNT), 0);
    assert_eq!(entries(db.db(), b"entry/"), 0);
}

const TXNS: usize = 3;
const BOUND: u64 = 4;

#[derive(Clone, Debug)]
enum Step {
    Add(usize, u64),
    Sub(usize, u64),
    Savepoint(usize),
    Rollback(usize),
    /// Commit the transaction and begin a new one in its place.
    Commit(usize),
    /// Roll the transaction back and begin a new one in its place.
    Abort(usize),
}

fn steps() -> impl Strategy<Value = Vec<Step>> {
    let txn = 0..TXNS;
    let step = prop_oneof![
        4 => (txn.clone(), 0..4u64).prop_map(|(t, n)| Step::Add(t, n)),
        2 => (txn.clone(), 0..4u64).prop_map(|(t, n)| Step::Sub(t, n)),
        1 => txn.clone().prop_map(Step::Savepoint),
        1 => txn.clone().prop_map(Step::Rollback),
        3 => txn.clone().prop_map(Step::Commit),
        1 => txn.prop_map(Step::Abort),
    ];
    prop::collection::vec(step, 0..40)
}

/// What the model keeps of one open transaction.
#[derive(Clone, Default)]
struct Open {
    /// The committed count when it began.
    snapshot: u64,
    /// Its queued changes, in order.
    queued: Vec<i128>,
    /// The lengths of `queued` its savepoints marked.
    marks: Vec<usize>,
}

impl Open {
    fn net(&self) -> i128 {
        self.queued.iter().sum()
    }
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 96, ..ProptestConfig::default() })]

    /// Any interleaving of transactions that add, subtract, set savepoints,
    /// roll back, commit and abort gives each call and each commit the
    /// answer of the model: a call is judged on the transaction's snapshot
    /// plus its own changes, a commit on the committed count plus its net
    /// change, and the committed count never passes the bound nor zero.
    #[test]
    fn any_interleaving_keeps_the_count_within_its_bound(steps in steps()) {
        let dir = TempDir::new().unwrap();
        let db = OptimisticTransactionDb::open(dir.path(), Options::default()).unwrap();
        let mut committed = 0u64;
        let mut txns: Vec<Transaction> = (0..TXNS).map(|_| begin(&db)).collect();
        let mut model = vec![Open::default(); TXNS];

        for step in steps {
            match step {
                Step::Add(t, n) => {
                    let seen = i128::from(model[t].snapshot) + model[t].net();
                    let fits = seen + i128::from(n) <= i128::from(BOUND);
                    match txns[t].bounded_add(COUNT, n, BOUND) {
                        Ok(now) => {
                            prop_assert!(fits);
                            prop_assert_eq!(i128::from(now), seen + i128::from(n));
                            if n > 0 {
                                model[t].queued.push(i128::from(n));
                            }
                        }
                        Err(refused) => {
                            prop_assert!(!fits);
                            prop_assert_eq!(exceeded(refused), (seen as u64, n, BOUND));
                        }
                    }
                }
                Step::Sub(t, n) => {
                    let seen = i128::from(model[t].snapshot) + model[t].net();
                    match txns[t].bounded_sub(COUNT, n) {
                        Ok(now) => {
                            prop_assert_eq!(i128::from(now), seen - i128::from(n));
                            if n > 0 {
                                model[t].queued.push(-i128::from(n));
                            }
                        }
                        Err(refused) => {
                            prop_assert!(seen < i128::from(n));
                            below_zero(refused);
                        }
                    }
                }
                Step::Savepoint(t) => {
                    txns[t].set_savepoint();
                    let len = model[t].queued.len();
                    model[t].marks.push(len);
                }
                Step::Rollback(t) => match model[t].marks.pop() {
                    Some(len) => {
                        txns[t].rollback_to_savepoint().unwrap();
                        model[t].queued.truncate(len);
                    }
                    None => prop_assert!(txns[t].rollback_to_savepoint().is_err()),
                },
                Step::Commit(t) => {
                    let net = model[t].net();
                    let next = i128::from(committed) + net;
                    let tx = std::mem::replace(&mut txns[t], begin(&db));
                    let outcome = tx.commit();
                    if net > 0 && next > i128::from(BOUND) {
                        prop_assert_eq!(
                            exceeded(outcome.unwrap_err()),
                            (committed, net as u64, BOUND)
                        );
                    } else if next < 0 {
                        below_zero(outcome.unwrap_err());
                    } else {
                        prop_assert!(outcome.is_ok());
                        committed = next as u64;
                    }
                    // The replacement began before this commit: begin again.
                    txns[t] = begin(&db);
                    model[t] = Open { snapshot: committed, ..Open::default() };
                }
                Step::Abort(t) => {
                    let tx = std::mem::replace(&mut txns[t], begin(&db));
                    tx.rollback();
                    model[t] = Open { snapshot: committed, ..Open::default() };
                }
            }
            prop_assert_eq!(stored(db.db(), COUNT), committed);
            prop_assert!(committed <= BOUND);
        }
    }
}
