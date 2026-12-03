//! What a caller is told about a latched write-ahead log.
//!
//! A commit whose record cannot be cut back out of the log latches the
//! database (`commit/ordered.rs`, G2). That commit is told its own failure:
//! its record may still be in the log, so whether a reopen shows it is not
//! known. Every later write is refused before it changes anything and is
//! told [`Error::WalLatched`], so a caller tells "refused, not committed"
//! from "failed, outcome unknown" by the variant and never by the message.

use std::path::PathBuf;

use tempfile::TempDir;

use crate::engine::wal::fault;
use crate::engine::wal_rotation_tests::SyncFault;
use crate::{
    Db, Error, OptimisticTransactionDb, Options, TransactionError, TxnOptions, WriteBatch,
    WriteOptions,
};

/// Fails every cut of a log under one directory until dropped.
struct CutFault(PathBuf);

impl CutFault {
    fn arm(dir: &TempDir) -> Self {
        fault::arm_cut_failure(dir.path());
        Self(dir.path().to_path_buf())
    }
}

impl Drop for CutFault {
    fn drop(&mut self) {
        fault::disarm_cut_failure(&self.0);
    }
}

fn assert_refused_by_the_latch(err: Error) {
    match err {
        Error::WalLatched { source } => assert!(
            source.to_string().contains("injected WAL cut failure"),
            "the latch names another failure: {source}"
        ),
        other => panic!("expected the latch refusal, got {other:?}"),
    }
}

/// The commit whose failed record could not be cut out is told its own
/// failure, and never the latch: its outcome is unknown. Every write after
/// it, of every kind, is told the latch with the failure that caused it,
/// and a reopen shows none of them.
#[test]
fn the_latching_commit_is_told_its_failure_and_later_writes_the_latch() {
    let dir = TempDir::new().unwrap();
    {
        let txns = OptimisticTransactionDb::open(dir.path(), Options::default()).unwrap();
        let db = txns.db();
        db.put(b"before", b"1").unwrap();
        assert!(db.write_latch().is_none());

        let _sync = SyncFault::arm(&dir);
        let _cut = CutFault::arm(&dir);
        let first = db
            .put_opt(&WriteOptions::sync(), b"unknown", b"1")
            .expect_err("the commit's sync fails");
        assert!(
            matches!(&first, Error::Io(source) if source.to_string().contains("injected WAL sync failure")),
            "the latching commit must keep its own failure: {first:?}"
        );

        assert_refused_by_the_latch(db.write_latch().expect("the failed cut latched"));
        assert_refused_by_the_latch(db.put(b"later-put", b"1").unwrap_err());
        assert_refused_by_the_latch(db.delete(b"before").unwrap_err());
        let mut batch = WriteBatch::new();
        batch.put(b"later-batch", b"1");
        assert_refused_by_the_latch(db.write(batch).unwrap_err());
        assert_refused_by_the_latch(db.flush().unwrap_err());

        let txn = txns.begin(&TxnOptions::new());
        txn.put(b"later-txn", b"1").unwrap();
        match txn.commit() {
            Err(TransactionError::Engine(refused)) => assert_refused_by_the_latch(refused),
            other => panic!("expected the latch refusal, got {other:?}"),
        }
        assert_eq!(db.get(b"before").unwrap(), Some(b"1".to_vec()));
    }

    let db = Db::open(dir.path(), Options::default()).unwrap();
    assert!(db.write_latch().is_none(), "a reopen takes writes again");
    assert_eq!(db.get(b"before").unwrap(), Some(b"1".to_vec()));
    for refused in [&b"later-put"[..], b"later-batch", b"later-txn"] {
        assert_eq!(
            db.get(refused).unwrap(),
            None,
            "a write the latch refused must not be committed"
        );
    }
    db.put(b"after", b"1").unwrap();
}

/// A failed sync whose record is cut back out latches nothing: the failed
/// commit is told its failure, no query reports a latch, and the next
/// write is taken.
#[test]
fn a_failure_the_rollback_undoes_is_never_reported_as_a_latch() {
    let dir = TempDir::new().unwrap();
    let db = Db::open(dir.path(), Options::default()).unwrap();
    {
        let _sync = SyncFault::arm(&dir);
        let failed = db
            .put_opt(&WriteOptions::sync(), b"failed", b"1")
            .expect_err("the commit's sync fails");
        assert!(matches!(failed, Error::Io(_)), "{failed:?}");
    }
    assert!(db.write_latch().is_none());
    db.put_opt(&WriteOptions::sync(), b"after", b"1").unwrap();
    assert_eq!(db.get(b"failed").unwrap(), None);
}

/// The refusal carries the latching failure itself: its kind and its OS
/// error code reach the caller of a plain write and of a commit, which
/// crosses the pipeline's I/O boundary.
#[test]
fn the_refusal_keeps_the_kind_and_os_code_of_the_latching_failure() {
    let dir = TempDir::new().unwrap();
    let txns = OptimisticTransactionDb::open(dir.path(), Options::default()).unwrap();
    let cause = std::io::Error::from_raw_os_error(5);
    txns.db().engine().latch_wal_failure(&cause);

    let is_the_cause = |err: &Error| {
        matches!(
            err,
            Error::WalLatched { source }
                if source.raw_os_error() == Some(5) && source.kind() == cause.kind()
        )
    };
    let put = txns.db().put(b"k", b"v").unwrap_err();
    assert!(is_the_cause(&put), "{put:?}");
    let txn = txns.begin(&TxnOptions::new());
    txn.put(b"k", b"v").unwrap();
    match txn.commit() {
        Err(TransactionError::Engine(refused)) => assert!(is_the_cause(&refused), "{refused:?}"),
        other => panic!("expected the latch refusal, got {other:?}"),
    }
}

/// The query names whichever reason latched: a panic in the ordered step is
/// reported as itself, with `latched` set, as the writes it refuses are.
#[test]
fn the_query_reports_a_callback_panic_latch_as_itself() {
    let dir = TempDir::new().unwrap();
    let db = Db::open(dir.path(), Options::default()).unwrap();
    db.engine().latch_callback_panic("KeyClassifier");
    assert!(matches!(
        db.write_latch(),
        Some(Error::CallbackPanicked {
            callback: "KeyClassifier",
            latched: true
        })
    ));
    assert!(matches!(
        db.put(b"k", b"v"),
        Err(Error::CallbackPanicked { latched: true, .. })
    ));
}
