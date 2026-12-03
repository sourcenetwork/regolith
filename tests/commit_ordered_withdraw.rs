//! `Transaction::withdraw_appended`: an append taken back before the commit
//! takes no position and writes nothing, and the withdrawal is undone by a
//! rollback like any other buffered effect.
//!
//! The named tests are the configurations of `AppendedEntries.tla` that
//! withdraw, run against the code; the property test compares any mix of
//! appends, withdrawals, savepoints and rollbacks with a model that keeps a
//! plain list, which is what `Appended.lean` proves the queue amounts to.

// Native-only. wasm-pack builds every test target for wasm32, and these use
// the filesystem. The browser suite lives in tests/wasm_opfs*.rs.
#![cfg(not(target_arch = "wasm32"))]

use std::sync::Arc;

use proptest::prelude::*;
use regolith::prelude::*;
use regolith::{DurabilityMode, Error};
use tempfile::TempDir;

/// Entries at `<name>/<20 decimal digits>`, head at `<name>-head`.
struct Journal {
    name: &'static str,
    head: String,
}

impl Journal {
    fn named(name: &'static str) -> Arc<dyn LogLayout> {
        Arc::new(Self {
            name,
            head: format!("{name}-head"),
        })
    }
}

impl LogLayout for Journal {
    fn head_key(&self) -> &[u8] {
        self.head.as_bytes()
    }

    fn entry_key(&self, position: u64, out: &mut Vec<u8>) {
        out.extend_from_slice(format!("{}/{position:020}", self.name).as_bytes());
    }

    fn max_entry_key_len(&self) -> usize {
        self.name.len() + 1 + 20
    }
}

fn open(dir: &TempDir) -> OptimisticTransactionDb {
    let options = Options::default().durability(DurabilityMode::Immediate);
    OptimisticTransactionDb::open(dir.path(), options).unwrap()
}

fn texts(entries: Vec<Vec<u8>>) -> Vec<String> {
    entries
        .into_iter()
        .map(|e| String::from_utf8(e).unwrap())
        .collect()
}

fn head_of(db: &Db, name: &str) -> u64 {
    db.get(format!("{name}-head").as_bytes())
        .unwrap()
        .map_or(0, |b| u64::from_be_bytes(b.try_into().unwrap()))
}

/// Every entry of `name`'s log, positions 1 to head.
fn log_of(db: &Db, name: &str) -> Vec<String> {
    (1..=head_of(db, name))
        .map(|p| {
            let bytes = db
                .get(format!("{name}/{p:020}").as_bytes())
                .unwrap()
                .expect("an entry below the head");
            String::from_utf8(bytes).unwrap()
        })
        .collect()
}

fn position_at(db: &Db, once_key: &[u8]) -> Option<u64> {
    db.get(once_key)
        .unwrap()
        .map(|b| u64::from_be_bytes(b.try_into().unwrap()))
}

fn is(text: &'static str) -> impl FnMut(&[u8], Option<&[u8]>) -> bool {
    move |entry, _| entry == text.as_bytes()
}

/// A withdrawn append takes no position and writes nothing: no entry, no
/// once key, and a head that counts only the appends left, which sit at
/// consecutive positions. A reopen reads the same log.
#[test]
fn a_withdrawn_append_takes_no_position_and_writes_nothing() {
    let dir = TempDir::new().unwrap();
    {
        let db = open(&dir);
        let log = Journal::named("journal");
        let tx = db.begin(&TxnOptions::new());
        tx.append(&log, b"a", Some(b"once/a")).unwrap();
        tx.append(&log, b"b", Some(b"once/b")).unwrap();
        tx.append(&log, b"c", Some(b"once/c")).unwrap();
        assert_eq!(tx.withdraw_appended(&log, is("b")), 1);
        assert_eq!(texts(tx.appended(&log)), ["a", "c"]);
        tx.commit().unwrap();

        assert_eq!(log_of(db.db(), "journal"), ["a", "c"]);
        assert_eq!(position_at(db.db(), b"once/a"), Some(1));
        assert_eq!(position_at(db.db(), b"once/b"), None);
        assert_eq!(position_at(db.db(), b"once/c"), Some(2));
    }
    let db = open(&dir);
    assert_eq!(log_of(db.db(), "journal"), ["a", "c"]);
    assert_eq!(head_of(db.db(), "journal"), 2);
    assert_eq!(position_at(db.db(), b"once/b"), None);
    assert_eq!(
        db.db()
            .get(format!("journal/{:020}", 3).as_bytes())
            .unwrap(),
        None
    );
}

/// The predicate is offered each pending append of the one log with its once
/// key, newest first, and the count is what it accepted. Appends to another
/// log are neither offered nor taken, whatever the predicate says.
#[test]
fn the_predicate_sees_the_pending_appends_of_one_log_with_their_once_keys() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let (log, other) = (Journal::named("journal"), Journal::named("other"));
    let tx = db.begin(&TxnOptions::new());
    tx.append(&log, b"a", Some(b"once/a")).unwrap();
    tx.append(&other, b"x", Some(b"once/x")).unwrap();
    tx.append(&log, b"b", None).unwrap();

    let mut offered = Vec::new();
    let taken = tx.withdraw_appended(&log, |entry, once_key| {
        offered.push((entry.to_vec(), once_key.map(<[u8]>::to_vec)));
        true
    });
    assert_eq!(taken, 2);
    assert_eq!(
        offered,
        [
            (b"b".to_vec(), None),
            (b"a".to_vec(), Some(b"once/a".to_vec()))
        ]
    );
    assert!(tx.appended(&log).is_empty());
    assert_eq!(texts(tx.appended(&other)), ["x"]);

    // What is withdrawn is not offered again.
    assert_eq!(tx.withdraw_appended(&log, |_, _| true), 0);
    tx.commit().unwrap();
    assert_eq!(head_of(db.db(), "journal"), 0);
    assert_eq!(log_of(db.db(), "other"), ["x"]);
    assert_eq!(position_at(db.db(), b"once/x"), Some(1));
}

/// A withdrawal reaches back only: an append made after it, with the same
/// entry and the same once key, is a new append and takes a position.
#[test]
fn an_append_made_after_a_withdrawal_is_kept() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log = Journal::named("journal");
    let tx = db.begin(&TxnOptions::new());
    tx.append(&log, b"a", Some(b"once/a")).unwrap();
    assert_eq!(tx.withdraw_appended(&log, is("a")), 1);
    tx.append(&log, b"a", Some(b"once/a")).unwrap();
    assert_eq!(texts(tx.appended(&log)), ["a"]);
    tx.commit().unwrap();
    assert_eq!(log_of(db.db(), "journal"), ["a"]);
    assert_eq!(position_at(db.db(), b"once/a"), Some(1));
}

/// A withdrawn append never writes its once key, so the key is free: the
/// next transaction's append under it is written, not skipped.
#[test]
fn a_withdrawn_append_leaves_its_once_key_free_for_a_later_commit() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log = Journal::named("journal");
    let first = db.begin(&TxnOptions::new());
    first.append(&log, b"first try", Some(b"once")).unwrap();
    first.append(&log, b"kept", None).unwrap();
    first.withdraw_appended(&log, is("first try"));
    first.commit().unwrap();
    assert_eq!(position_at(db.db(), b"once"), None);

    let second = db.begin(&TxnOptions::new());
    second.append(&log, b"second try", Some(b"once")).unwrap();
    second.commit().unwrap();
    assert_eq!(log_of(db.db(), "journal"), ["kept", "second try"]);
    assert_eq!(position_at(db.db(), b"once"), Some(2));
}

/// A rollback to a savepoint set before a withdrawal undoes it: the appends
/// made before the savepoint are pending again and take positions, in their
/// place among the others.
#[test]
fn a_rollback_to_a_savepoint_before_a_withdrawal_undoes_it() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log = Journal::named("journal");
    let mut tx = db.begin(&TxnOptions::new());
    tx.append(&log, b"a", Some(b"once/a")).unwrap();
    tx.append(&log, b"b", None).unwrap();
    tx.set_savepoint();
    let at_savepoint = tx.appended(&log);
    tx.append(&log, b"c", None).unwrap();
    assert_eq!(tx.withdraw_appended(&log, |e, _| e != b"b"), 2);
    assert_eq!(texts(tx.appended(&log)), ["b"]);

    tx.rollback_to_savepoint().unwrap();
    assert_eq!(tx.appended(&log), at_savepoint);
    tx.append(&log, b"d", None).unwrap();
    tx.commit().unwrap();
    assert_eq!(log_of(db.db(), "journal"), ["a", "b", "d"]);
    assert_eq!(position_at(db.db(), b"once/a"), Some(1));
}

/// A withdrawal made before a savepoint is not the rollback's to undo, and a
/// released savepoint keeps the withdrawals made since it.
#[test]
fn a_withdrawal_before_the_savepoint_and_one_released_both_stay() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log = Journal::named("journal");
    let mut tx = db.begin(&TxnOptions::new());
    for entry in ["a", "b", "c"] {
        tx.append(&log, entry.as_bytes(), None).unwrap();
    }
    assert_eq!(tx.withdraw_appended(&log, is("a")), 1);
    tx.set_savepoint();
    tx.append(&log, b"d", None).unwrap();
    tx.rollback_to_savepoint().unwrap();
    assert_eq!(texts(tx.appended(&log)), ["b", "c"]);

    tx.set_savepoint();
    assert_eq!(tx.withdraw_appended(&log, is("c")), 1);
    tx.release_savepoint().unwrap();
    assert_eq!(texts(tx.appended(&log)), ["b"]);
    tx.commit().unwrap();
    assert_eq!(log_of(db.db(), "journal"), ["b"]);
}

/// A transaction whose every append was withdrawn, and that wrote nothing
/// else, commits as one that wrote nothing: no sequence is taken and no key
/// of the log exists.
#[test]
fn a_transaction_left_with_no_append_writes_nothing() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log = Journal::named("journal");
    db.db().put(b"seed", b"1").unwrap();
    let before = db.db().latest_sequence();

    let tx = db.begin(&TxnOptions::new());
    tx.append(&log, b"a", Some(b"once/a")).unwrap();
    tx.append(&log, b"b", None).unwrap();
    assert_eq!(tx.withdraw_appended(&log, |_, _| true), 2);
    tx.commit().unwrap();

    assert_eq!(db.db().latest_sequence(), before);
    assert_eq!(db.db().get(b"journal-head").unwrap(), None);
    assert_eq!(position_at(db.db(), b"once/a"), None);
}

/// A call that takes nothing changes nothing, on a transaction that never
/// appended and on one whose appends the predicate refuses.
#[test]
fn a_call_that_matches_nothing_takes_nothing() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log = Journal::named("journal");
    let tx = db.begin(&TxnOptions::new());
    assert_eq!(tx.withdraw_appended(&log, |_, _| true), 0);
    tx.append(&log, b"a", None).unwrap();
    assert_eq!(tx.withdraw_appended(&log, |_, _| false), 0);
    assert_eq!(
        tx.withdraw_appended(&Journal::named("other"), |_, _| true),
        0
    );
    assert_eq!(texts(tx.appended(&log)), ["a"]);
    tx.commit().unwrap();
    assert_eq!(log_of(db.db(), "journal"), ["a"]);
}

/// A `before_commit` callback that fails takes back its own effects, a
/// withdrawal among them: the append it withdrew is pending again. One that
/// rolled back over an earlier withdrawal and then failed leaves that
/// withdrawal in force, as it found it.
#[test]
fn a_failed_before_commit_callback_takes_back_its_withdrawal_and_its_rollback() {
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log = Journal::named("journal");
    let fail = || TransactionError::Engine(Error::InvalidArgument("the callback fails".into()));

    let mut tx = db.begin(&TxnOptions::new());
    tx.append(&log, b"a", None).unwrap();
    let in_callback = Arc::clone(&log);
    tx.before_commit(move |tx| {
        assert_eq!(tx.withdraw_appended(&in_callback, |_, _| true), 1);
        Err(fail())
    });
    assert!(tx.prepare().is_err());
    assert_eq!(texts(tx.appended(&log)), ["a"]);
    drop(tx);

    let mut tx = db.begin(&TxnOptions::new());
    tx.append(&log, b"a", None).unwrap();
    tx.append(&log, b"b", None).unwrap();
    tx.set_savepoint();
    assert_eq!(tx.withdraw_appended(&log, is("a")), 1);
    let in_callback = Arc::clone(&log);
    tx.before_commit(move |tx| {
        tx.rollback_to_savepoint()?;
        assert_eq!(tx.appended(&in_callback).len(), 2);
        Err(fail())
    });
    assert!(tx.prepare().is_err());
    assert_eq!(texts(tx.appended(&log)), ["b"]);
}

/// Threads sharing one transaction append and withdraw at once: each thread
/// takes back every second append of its own, and the commit numbers
/// exactly the rest, each thread's in the order it made them, with no hole.
#[test]
fn threads_sharing_a_transaction_withdraw_only_what_they_name() {
    const THREADS: usize = 6;
    const PER_THREAD: usize = 40;
    let dir = TempDir::new().unwrap();
    let db = open(&dir);
    let log = Journal::named("journal");
    let tx = db.begin(&TxnOptions::new());
    std::thread::scope(|scope| {
        for t in 0..THREADS {
            let (tx, log) = (&tx, &log);
            scope.spawn(move || {
                for i in 0..PER_THREAD {
                    let entry = format!("{t}-{i:03}");
                    tx.append(log, entry.as_bytes(), None).unwrap();
                    if i % 2 == 1 {
                        let taken = tx.withdraw_appended(log, |e, _| e == entry.as_bytes());
                        assert_eq!(taken, 1);
                    }
                }
            });
        }
    });
    tx.commit().unwrap();

    let rows = log_of(db.db(), "journal");
    assert_eq!(rows.len(), THREADS * PER_THREAD / 2);
    for t in 0..THREADS {
        let own: Vec<&String> = rows
            .iter()
            .filter(|row| row.starts_with(&format!("{t}-")))
            .collect();
        let expected: Vec<String> = (0..PER_THREAD)
            .step_by(2)
            .map(|i| format!("{t}-{i:03}"))
            .collect();
        assert_eq!(own, expected.iter().collect::<Vec<_>>());
    }
}

const LOGS: [&str; 2] = ["alpha", "beta"];

#[derive(Clone, Debug)]
enum Step {
    /// Append to this log, under this once key if any.
    Append(usize, Option<u8>),
    /// Withdraw from this log the pending appends whose number, counted in
    /// the order `withdraw_appended` offers them, has its bit set.
    Withdraw(usize, u8),
    Savepoint,
    Rollback,
}

fn steps() -> impl Strategy<Value = Vec<Step>> {
    let step = prop_oneof![
        4 => (0..LOGS.len(), prop::option::of(0..3u8)).prop_map(|(l, o)| Step::Append(l, o)),
        2 => (0..LOGS.len(), any::<u8>()).prop_map(|(l, mask)| Step::Withdraw(l, mask)),
        1 => Just(Step::Savepoint),
        1 => Just(Step::Rollback),
    ];
    prop::collection::vec(step, 0..24)
}

/// One pending append of the model: its log, its text and its once key.
type Pending = (usize, String, Option<u8>);

fn once_key(once: u8) -> Vec<u8> {
    format!("once/{once}").into_bytes()
}

proptest! {
    #![proptest_config(ProptestConfig { cases: 128, ..ProptestConfig::default() })]

    /// Whatever one transaction does, its pending appends are a plain list
    /// that an append extends, a withdrawal filters and a rollback restores,
    /// and the commit writes that list and nothing else.
    #[test]
    fn any_mix_of_appends_withdrawals_and_rollbacks_commits_the_list_left(steps in steps()) {
        let dir = TempDir::new().unwrap();
        let db = open(&dir);
        let layouts: Vec<Arc<dyn LogLayout>> = LOGS.iter().map(|&n| Journal::named(n)).collect();
        let mut tx = db.begin(&TxnOptions::new());
        let mut model: Vec<Pending> = Vec::new();
        let mut saved: Vec<Vec<Pending>> = Vec::new();

        for (n, step) in steps.iter().enumerate() {
            match *step {
                Step::Append(log, once) => {
                    let text = format!("e{n}");
                    let key = once.map(once_key);
                    tx.append(&layouts[log], text.as_bytes(), key.as_deref()).unwrap();
                    model.push((log, text, once));
                }
                Step::Withdraw(log, mask) => {
                    let mut offered = 0u32;
                    let mut named = Vec::new();
                    let taken = tx.withdraw_appended(&layouts[log], |entry, _| {
                        let take = offered < 8 && mask & (1 << offered) != 0;
                        offered += 1;
                        if take {
                            named.push(String::from_utf8(entry.to_vec()).unwrap());
                        }
                        take
                    });
                    prop_assert_eq!(taken, named.len());
                    let pending = model.iter().filter(|p| p.0 == log).count();
                    prop_assert_eq!(offered as usize, pending);
                    model.retain(|p| !named.contains(&p.1));
                }
                Step::Savepoint => {
                    tx.set_savepoint();
                    saved.push(model.clone());
                }
                Step::Rollback => match saved.pop() {
                    Some(then) => {
                        tx.rollback_to_savepoint().unwrap();
                        model = then;
                    }
                    None => prop_assert!(tx.rollback_to_savepoint().is_err()),
                },
            }
            for (log, layout) in layouts.iter().enumerate() {
                let expected: Vec<&String> =
                    model.iter().filter(|p| p.0 == log).map(|p| &p.1).collect();
                let listed = texts(tx.appended(layout));
                prop_assert_eq!(listed.iter().collect::<Vec<_>>(), expected);
            }
        }
        tx.commit().unwrap();

        // The commit numbers the list left, skipping an append whose once
        // key an earlier one of the list already took.
        let mut rows: [Vec<String>; LOGS.len()] = Default::default();
        let mut onces: [Option<u64>; 3] = [None; 3];
        for (log, text, once) in model {
            if once.is_some_and(|o| onces[o as usize].is_some()) {
                continue;
            }
            rows[log].push(text);
            if let Some(o) = once {
                onces[o as usize] = Some(rows[log].len() as u64);
            }
        }
        for (log, name) in LOGS.iter().enumerate() {
            prop_assert_eq!(&log_of(db.db(), name), &rows[log]);
        }
        for (once, position) in onces.iter().enumerate() {
            prop_assert_eq!(position_at(db.db(), &once_key(once as u8)), *position);
        }
    }
}
