//! The ordered step's decision of a bounded count (`bounded.rs`), below the
//! public API: the arithmetic of one decision, and what a commit the log
//! fails leaves of its count.

use tempfile::TempDir;

use super::bounded::{PendingCount, settle_count};
use crate::engine::wal_rotation_tests::SyncFault;
use crate::{
    DurabilityMode, Error, OptimisticTransactionDb, Options, TransactionError, TxnOptions,
};

fn stored(db: &OptimisticTransactionDb, key: &[u8]) -> u64 {
    db.db()
        .get(key)
        .unwrap()
        .map_or(0, |bytes| u64::from_be_bytes(bytes.try_into().unwrap()))
}

/// An increase ends at or below the bound, the bound itself included; a
/// decrease is held to no bound and stops at zero; the largest numbers
/// neither wrap nor panic.
#[test]
fn one_decision_stays_between_zero_and_the_bound() {
    assert_eq!(settle_count(0, 1, 1).unwrap(), 1);
    assert_eq!(settle_count(3, 2, 5).unwrap(), 5);
    assert!(matches!(
        settle_count(3, 3, 5),
        Err(Error::BoundExceeded {
            count: 3,
            added: 3,
            bound: 5
        })
    ));
    // Above its bound already: no increase, any decrease.
    assert!(matches!(
        settle_count(9, 1, 5),
        Err(Error::BoundExceeded { count: 9, .. })
    ));
    assert_eq!(settle_count(9, -2, 5).unwrap(), 7);
    assert_eq!(settle_count(2, -2, 0).unwrap(), 0);
    assert!(matches!(
        settle_count(2, -3, u64::MAX),
        Err(Error::InvalidArgument(_))
    ));
    assert!(matches!(
        settle_count(u64::MAX, 1, u64::MAX),
        Err(Error::BoundExceeded {
            count: u64::MAX,
            added: 1,
            bound: u64::MAX
        })
    ));
    assert_eq!(
        settle_count(0, i128::from(u64::MAX), u64::MAX).unwrap(),
        u64::MAX
    );
    assert!(matches!(
        settle_count(1, i128::from(u64::MAX) * 4, u64::MAX),
        Err(Error::BoundExceeded {
            added: u64::MAX,
            ..
        })
    ));
}

/// A commit whose record the log fails is discarded with its count: the key
/// holds what it held, and the next commit is decided from that, not from
/// what the failed commit would have left.
#[test]
fn a_commit_the_log_fails_leaves_the_count_as_it_was() {
    let dir = TempDir::new().unwrap();
    let options = Options::default().durability(DurabilityMode::Immediate);
    let db = OptimisticTransactionDb::open(dir.path(), options).unwrap();
    let add = |name: &[u8]| {
        let tx = db.begin(&TxnOptions::new());
        tx.bounded_add(b"count", 1, 2)?;
        tx.put(name, b"v")?;
        tx.commit().map(|_| ())
    };
    add(b"entry/a").unwrap();
    {
        let _fault = SyncFault::arm(&dir);
        let failed = add(b"entry/b").unwrap_err();
        assert!(
            matches!(&failed, TransactionError::Engine(Error::Io(_))),
            "{failed:?}"
        );
    }
    assert!(!db.db().engine().is_latched(), "the rollback cut the log");
    assert_eq!(stored(&db, b"count"), 1);
    assert_eq!(db.db().get(b"entry/b").unwrap(), None);

    // One more fits: the failed commit took no room.
    add(b"entry/c").unwrap();
    assert_eq!(stored(&db, b"count"), 2);
    assert!(matches!(
        add(b"entry/d"),
        Err(TransactionError::Engine(Error::BoundExceeded {
            count: 2,
            added: 1,
            bound: 2
        }))
    ));
    drop(db);
    let db = OptimisticTransactionDb::open(dir.path(), Options::default()).unwrap();
    assert_eq!(stored(&db, b"count"), 2);
    assert_eq!(db.db().get(b"entry/b").unwrap(), None);
}

/// A count key past the size limit is refused before the commit takes a
/// slot, like any key the commit would write.
#[test]
fn a_count_key_past_the_size_limit_is_refused_before_the_slot() {
    let dir = TempDir::new().unwrap();
    let db = crate::Db::open(dir.path(), Options::default().max_key_size(16)).unwrap();
    let count = |len: usize| PendingCount {
        key: vec![b'k'; len],
        delta: 1,
        bound: 9,
    };
    let engine = db.engine();
    engine.validate_added_sizes(&[], &[], &[count(16)]).unwrap();
    let err = engine
        .validate_added_sizes(&[], &[], &[count(17)])
        .unwrap_err();
    assert_eq!(err.kind(), std::io::ErrorKind::InvalidInput);
}
