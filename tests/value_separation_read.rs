//! Every read path that resolves a separated value through a `CacheOnly`
//! handle (#324, read half).
//!
//! A separated value's record sits on the device just as a table block does,
//! so a `CacheOnly` read that meets a cold one must not read it: the record is
//! queued as a unit on the caller's queue, the call gets `WouldBlock::Io`, and
//! the run after the owner's poll finds the bytes that landed, with no second
//! device read. Blob traffic is counted at the `Env` beside the table's, so
//! every attempt below asserts it touched nothing. `Blocking` is unchanged.
#![cfg(not(target_arch = "wasm32"))]

mod common;

use std::sync::Arc;

use common::device_env::{Device, DeviceEnv};
use regolith::{
    Db, Error, IoBudget, IoQueue, IsolationLevel, OptimisticTransactionDb, Options, ReadMode,
    TransactionError, TxnOptions, WouldBlock,
};
use tempfile::TempDir;

/// Values at least this wide are separated, so every value below is a record
/// in a blob file.
const THRESHOLD: usize = 64;
/// Keys written, `k000`..`k007`.
const KEYS: usize = 8;
/// The key the reads below resolve: in the middle of the range, past the block
/// an open reads.
const READ: usize = 3;
/// More `WouldBlock`s than any one read here can meet: a read past it never
/// finished, which fails the test rather than spinning.
const MOST_WAITS: usize = 1_000;

fn key(i: usize) -> Vec<u8> {
    format!("k{i:03}").into_bytes()
}

/// A value wide enough to be separated, distinct per `i` so a mixed-up key or
/// record shows.
fn value(i: usize) -> Vec<u8> {
    let mut value = vec![0xC0u8; 300];
    value[..4].copy_from_slice(&(i as u32).to_be_bytes());
    value
}

fn options(env: Arc<DeviceEnv>) -> Options {
    Options::default()
        .env(Arc::<DeviceEnv>::clone(&env))
        .value_separation(true)
        .value_separation_threshold(THRESHOLD)
}

/// Write every key into blob files and tables, then close.
fn separated(dir: &TempDir, env: Arc<DeviceEnv>) {
    let db = Db::open(dir.path(), options(env)).unwrap();
    for i in 0..KEYS {
        db.put(&key(i), &value(i)).unwrap();
    }
    db.flush().unwrap();
    assert!(
        std::fs::read_dir(dir.path().join("blobs"))
            .unwrap()
            .next()
            .is_some(),
        "the fill separated nothing: these tests would assert on inline values"
    );
    db.close().unwrap();
}

/// A separated database reopened so the block cache holds none of it, with the
/// device that counts what reaches it.
fn cold() -> (TempDir, Db, Arc<Device>) {
    let dir = TempDir::new().unwrap();
    let (env, device) = DeviceEnv::new();
    separated(&dir, Arc::clone(&env));
    let db = Db::open(dir.path(), options(env)).unwrap();
    (dir, db, device)
}

/// Run `read` until it stops returning `WouldBlock`, polling `queue` after each
/// wait. Asserts no attempt touched the device, blob read or table read, and
/// returns the answer with how many times the read waited.
fn drive<T>(
    device: &Device,
    queue: &mut IoQueue,
    mut read: impl FnMut() -> Result<T, Error>,
) -> (T, usize) {
    let mut waits = 0;
    loop {
        let (touches, blob) = (device.touches(), device.blob_touches());
        let outcome = read();
        assert_eq!(
            device.touches(),
            touches,
            "a CacheOnly read touched the device itself"
        );
        assert_eq!(
            device.blob_touches(),
            blob,
            "a CacheOnly read read a blob record itself"
        );
        match outcome {
            Ok(answer) => return (answer, waits),
            Err(Error::WouldBlock(WouldBlock::Io(wait))) => {
                waits += 1;
                assert!(waits < MOST_WAITS, "the read never finished");
                assert_eq!(wait.queue(), queue.id(), "a miss went to another queue");
                assert!(!wait.is_ready());
                queue.poll(IoBudget::ALL);
                assert!(wait.is_ready(), "the owner's poll completes its wait");
            }
            Err(other) => panic!("the read failed: {other}"),
        }
    }
}

/// Every entry a `CacheOnly` cursor walks, resuming it after each wait. Warm
/// table blocks are the caller's business: with them the only wait left to meet
/// is a blob record's.
fn walk(
    device: &Device,
    queue: &mut IoQueue,
    iter: &mut regolith::OwnedSnapshotIter,
) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut waits = 0;
    let mut out = Vec::new();
    loop {
        let touches = (device.touches(), device.blob_touches());
        let entry = iter
            .key()
            .zip(iter.value())
            .map(|(key, value)| (key.to_vec(), value.to_vec()));
        assert_eq!(
            (device.touches(), device.blob_touches()),
            touches,
            "reading an entry touched the device"
        );
        if let Some(entry) = entry {
            out.push(entry);
            let touches = device.touches();
            iter.next();
            assert_eq!(device.touches(), touches, "a step touched the device");
            continue;
        }
        match iter.status() {
            Ok(()) => {
                assert!(waits > 0, "a cold walk of separated values must wait");
                return out;
            }
            Err(Error::WouldBlock(WouldBlock::Io(wait))) => {
                waits += 1;
                assert!(waits < MOST_WAITS, "the walk never finished");
                assert_eq!(wait.queue(), queue.id(), "a miss went to another queue");
                queue.poll(IoBudget::ALL);
                assert!(wait.is_ready(), "the owner's poll completes its wait");
                let touches = device.touches();
                iter.resume();
                assert_eq!(device.touches(), touches, "a resume touched the device");
            }
            Err(other) => panic!("the walk failed: {other}"),
        }
    }
}

#[test]
fn a_cache_only_get_of_a_separated_value_waits_then_answers() {
    let (_dir, db, device) = cold();
    let mut queue = db.io_queue();
    let snapshot = db
        .snapshot()
        .with_read_mode(ReadMode::CacheOnly(queue.id()));
    // The blocking read first, so the table block is cached: what the
    // `CacheOnly` attempts below meet is then only the record itself.
    let expected = db.get(&key(READ)).unwrap();
    assert_eq!(
        expected,
        Some(value(READ)),
        "the blocking read is the truth"
    );

    let before = device.blob_touches();
    let (answer, waits) = drive(&device, &mut queue, || snapshot.get(&key(READ)));
    assert!(waits > 0, "a cold separated value must wait");
    assert_eq!(answer, expected);
    assert!(
        device.blob_touches() > before,
        "the queue read the record: the wait was a blob miss"
    );
}

#[test]
fn a_cache_only_get_size_of_a_separated_value_waits_then_answers() {
    // Its own database: the read of a whole record lands the header too, so a
    // header read after one would find it landed rather than on the device.
    let (_dir, db, device) = cold();
    let mut queue = db.io_queue();
    let snapshot = db
        .snapshot()
        .with_read_mode(ReadMode::CacheOnly(queue.id()));
    assert_eq!(
        db.get_size(&key(READ)).unwrap(),
        Some(value(READ).len()),
        "the blocking length is the truth"
    );

    let before = device.blob_touches();
    let (size, waits) = drive(&device, &mut queue, || snapshot.get_size(&key(READ)));
    assert!(waits > 0, "a cold header read must wait");
    assert_eq!(size, Some(value(READ).len()), "not the pointer's 29 bytes");
    assert!(device.blob_touches() > before);
}

#[test]
fn a_cache_only_cursor_waits_for_each_record_then_yields_every_value() {
    let (_dir, db, device) = cold();
    let mut queue = db.io_queue();
    // A blocking walk caches every table block, so each wait the cache-only
    // walk meets is a separated value's record.
    let expected = db.scan(None, None).unwrap();
    assert_eq!(expected.len(), KEYS);

    let mut iter = db
        .snapshot()
        .with_read_mode(ReadMode::CacheOnly(queue.id()))
        .into_owned_iter();
    let before = device.blob_touches();
    let touches = device.touches();
    iter.seek_to_first();
    assert_eq!(device.touches(), touches, "a seek touched the device");
    let walked = walk(&device, &mut queue, &mut iter);
    assert_eq!(walked, expected);
    assert!(
        device.blob_touches() > before,
        "the queue read the records: the waits were blob misses"
    );
}

#[test]
fn a_cache_only_multi_get_waits_for_each_record_then_answers() {
    let (_dir, db, device) = cold();
    let mut queue = db.io_queue();
    let snapshot = db
        .snapshot()
        .with_read_mode(ReadMode::CacheOnly(queue.id()));
    let indexes = [0, READ, KEYS - 1];
    let keys: Vec<Vec<u8>> = indexes.iter().map(|i| key(*i)).collect();
    let borrowed: Vec<&[u8]> = keys.iter().map(Vec::as_slice).collect();
    let expected: Vec<Option<Vec<u8>>> = indexes.iter().map(|i| Some(value(*i))).collect();
    assert_eq!(db.multi_get(&borrowed).unwrap(), expected);

    let before = device.blob_touches();
    let (answer, waits) = drive(&device, &mut queue, || snapshot.multi_get(&borrowed));
    assert!(waits > 0, "a cold multi_get must wait");
    assert_eq!(answer, expected);
    assert!(device.blob_touches() > before);
}

#[test]
fn a_commit_nowait_whose_read_set_holds_a_separated_key_waits_then_lands() {
    let dir = TempDir::new().unwrap();
    let (env, device) = DeviceEnv::new();
    separated(&dir, Arc::clone(&env));
    let db = OptimisticTransactionDb::open(dir.path(), options(env)).unwrap();
    let mut queue = db.db().io_queue();
    let txn = db.begin(
        &TxnOptions::new()
            // Only the value rule resolves the bytes: a sequence rule sees the
            // rewrite as a change without reading the record.
            .isolation(IsolationLevel::DefraLevel)
            .read_mode(ReadMode::CacheOnly(queue.id())),
    );

    // The read the commit will validate: it misses the table block and then the
    // record, and records the key either way.
    let mut waits = 0;
    loop {
        let blob = device.blob_touches();
        match txn.get(&key(READ)) {
            Ok(got) => {
                assert_eq!(got, Some(value(READ)));
                break;
            }
            Err(TransactionError::WouldBlock(WouldBlock::Io(wait))) => {
                waits += 1;
                assert!(waits < MOST_WAITS, "the read never finished");
                assert_eq!(wait.queue(), queue.id());
                assert_eq!(
                    device.blob_touches(),
                    blob,
                    "the read read the record itself"
                );
                assert!(!wait.is_ready());
                queue.poll(IoBudget::ALL);
                assert!(wait.is_ready(), "the owner's poll completes its wait");
            }
            Err(other) => panic!("the read failed: {other}"),
        }
    }
    assert!(waits > 0, "a cold separated value must wait");

    // A rewrite of the same bytes: the value rule has to read the record to
    // know the value did not change, so the check waits on the blob file.
    db.db().put(&key(READ), &value(READ)).unwrap();
    db.db().flush().unwrap();
    txn.put(b"mine", b"x").unwrap();

    let blob = device.blob_touches();
    let ticket = txn.commit_nowait();
    assert_eq!(
        device.blob_touches(),
        blob,
        "the committing call read the record itself"
    );
    assert!(!ticket.is_ready(), "the miss ended the commit");
    let receipt = queue
        .block_on(ticket)
        .expect("the commit lands once its queue read the record");
    assert!(receipt.seq() > 0);
    assert!(
        device.blob_touches() > blob,
        "the queue read the record: the wait was a blob miss"
    );
    assert_eq!(db.db().get(&key(READ)).unwrap(), Some(value(READ)));
    db.db().close().unwrap();
}

#[test]
fn a_blocking_get_reads_the_record_itself() {
    let (_dir, db, device) = cold();
    let before = device.blob_touches();
    let got = db.get(&key(READ)).unwrap();
    assert_eq!(got, Some(value(READ)));
    assert!(
        device.blob_touches() > before,
        "a Blocking read reads the record on this thread"
    );
}

/// Every entry a `CacheOnly` cursor walks backwards, resuming it after each
/// wait, the same contract [`walk`] states for a forward one.
fn walk_back(
    device: &Device,
    queue: &mut IoQueue,
    iter: &mut regolith::OwnedSnapshotIter,
) -> Vec<(Vec<u8>, Vec<u8>)> {
    let mut waits = 0;
    let mut out = Vec::new();
    loop {
        let touches = (device.touches(), device.blob_touches());
        let entry = iter
            .key()
            .zip(iter.value())
            .map(|(key, value)| (key.to_vec(), value.to_vec()));
        assert_eq!(
            (device.touches(), device.blob_touches()),
            touches,
            "reading an entry touched the device"
        );
        if let Some(entry) = entry {
            out.push(entry);
            let touches = device.touches();
            iter.prev();
            assert_eq!(device.touches(), touches, "a step touched the device");
            continue;
        }
        match iter.status() {
            Ok(()) => {
                assert!(waits > 0, "a cold walk of separated values must wait");
                return out;
            }
            Err(Error::WouldBlock(WouldBlock::Io(wait))) => {
                waits += 1;
                assert!(waits < MOST_WAITS, "the walk never finished");
                assert_eq!(wait.queue(), queue.id(), "a miss went to another queue");
                queue.poll(IoBudget::ALL);
                assert!(wait.is_ready(), "the owner's poll completes its wait");
                let touches = device.touches();
                iter.resume();
                assert_eq!(device.touches(), touches, "a resume touched the device");
            }
            Err(other) => panic!("the walk failed: {other}"),
        }
    }
}

#[test]
fn a_cache_only_reverse_cursor_waits_for_each_record_then_yields_every_value() {
    let (_dir, db, device) = cold();
    let mut queue = db.io_queue();
    // A blocking walk caches every table block, so each wait the cache-only
    // walk meets is a separated value's record.
    let mut expected = db.scan(None, None).unwrap();
    assert_eq!(expected.len(), KEYS);
    expected.reverse();

    let mut iter = db
        .snapshot()
        .with_read_mode(ReadMode::CacheOnly(queue.id()))
        .into_owned_iter();
    let before = device.blob_touches();
    let touches = device.touches();
    iter.seek_to_last();
    assert_eq!(device.touches(), touches, "a seek touched the device");
    let walked = walk_back(&device, &mut queue, &mut iter);
    assert_eq!(walked, expected, "the reverse walk is not the forward one");
    assert!(
        device.blob_touches() > before,
        "the queue read the records: the waits were blob misses"
    );
}
