//! `Transaction::bounded_add`, `bounded_sub` and `bounded_count`: a count
//! that many transactions change without conflicting and that never passes
//! a bound.
//!
//! The transaction only queues its changes. What the count becomes is
//! decided when the commit is ordered, against the count every earlier
//! commit left (`engine::commit::bounded`), so the calls here read the count
//! without recording the read and check early what the commit checks for
//! good.

use std::collections::BTreeMap;
use std::ops::ControlFlow;

use super::{Transaction, TxResult, read_error};
use crate::column_family::{DEFAULT_CF_ID, prefix_key};
use crate::engine::{PendingCount, settle_count};
use crate::txn_buffer::TxnBuffer;
use crate::{Error, TransactionError};

/// One `bounded_add` or `bounded_sub` call a transaction queued.
#[derive(Clone, Copy)]
pub(super) struct Step {
    /// What the call adds to the count: negative for a `bounded_sub`.
    delta: i128,
    /// The bound of a `bounded_add`; `u64::MAX` for a `bounded_sub`, which
    /// is held to none.
    bound: u64,
}

/// Empties `buffer` into the net change of each count it names, in key
/// order: what the commit decides. A count whose changes cancel is left out.
pub(super) fn net_changes(buffer: &mut TxnBuffer<Vec<u8>, Step>) -> Vec<PendingCount> {
    let mut by_key: BTreeMap<Vec<u8>, (i128, u64)> = BTreeMap::new();
    buffer.drain_with(|key, step| {
        let (delta, bound) = by_key.entry(key).or_insert((0, u64::MAX));
        *delta += step.delta;
        *bound = (*bound).min(step.bound);
    });
    by_key
        .into_iter()
        .filter(|(_, (delta, _))| *delta != 0)
        .map(|(key, (delta, bound))| PendingCount { key, delta, bound })
        .collect()
}

impl Transaction {
    /// Adds `n` to the count stored at `key`, in the same atomic commit as
    /// the transaction's other writes, unless that would take the count
    /// past `bound`. Returns the count as this transaction now reads it.
    ///
    /// The key holds the count as an 8-byte big-endian `u64` in the default
    /// column family, and absent means 0. Nothing is written until commit.
    /// In the ordered step of the commit, after the transaction's reads are
    /// validated and before the write-ahead log is written, regolith reads
    /// the count every earlier commit left, applies the transaction's net
    /// change (its `bounded_add` calls less its
    /// [`bounded_sub`](Transaction::bounded_sub) calls on the key), and:
    ///
    /// - when the net change is an increase and the sum would pass the
    ///   smallest `bound` among the transaction's `bounded_add` calls on the
    ///   key, fails the commit with [`Error::BoundExceeded`] and applies none
    ///   of the transaction's writes;
    /// - otherwise writes the new count in the same atomic commit.
    ///
    /// # Guarantees
    ///
    /// - **Never past the bound.** No commit takes a count above the bound
    ///   it was given, however many transactions add at once: each commit is
    ///   decided against the count the commits before it left. Of two
    ///   transactions racing for the last room, the first to commit takes
    ///   it and the second fails with [`Error::BoundExceeded`].
    /// - **Never a conflict.** A change is never validated: the key is not
    ///   part of the transaction's read or write set, so any number of
    ///   transactions that change one count, and touch nothing else in
    ///   common, all commit while there is room. This holds at every
    ///   isolation level, for an optimistic and a pessimistic transaction
    ///   alike; the call takes no lock.
    /// - **A write is counted once.** An optimistic commit that changes no
    ///   count is let through when a key it wrote without reading it was
    ///   written by a commit after its snapshot and already holds the bytes
    ///   it writes. A commit that changes a count is not: it conflicts on
    ///   that key, as it would had the bytes differed.
    ///   Such a write changed nothing, so its count change would count a
    ///   second time what the other commit counted: of two transactions that
    ///   delete the same entries and subtract for them, or put the same
    ///   entry and add for it, the second to commit conflicts and can run
    ///   again. For the same reason a commit that changes a count gets no
    ///   exemption for a key the classifier declares
    ///   [`KeyClass::ContentAddressed`](crate::KeyClass::ContentAddressed):
    ///   its put or merge of such a key is validated as for an ordinary key,
    ///   so two transactions that create the same key and add for it do not
    ///   both commit. A transaction whose changes to a count cancel changes
    ///   no count and is validated as it always was. The limit of this is
    ///   under Preconditions.
    /// - **Refused early.** The call itself checks the count as this
    ///   transaction reads it (at its begin snapshot in both flavours,
    ///   without recording the read) with the transaction's own earlier
    ///   changes applied. When `n` more
    ///   would pass `bound`, or a smaller bound an earlier `bounded_add` of
    ///   this transaction gave for the key, it returns [`Error::BoundExceeded`] and buffers
    ///   nothing: the transaction is as it was and can go on. A call that
    ///   passes here can still be refused at commit, when other commits took
    ///   the room meanwhile; one refused here might have passed at commit,
    ///   when other commits made room after the snapshot.
    /// - **With the writes it counts.** The count is written in the commit
    ///   that carries the transaction's other writes, in one write-ahead-log
    ///   record: a transaction that aborts, fails validation or fails to
    ///   reach the log changes no count, and after a crash the count and
    ///   those writes are both there or both absent.
    /// - **Rollback.** A savepoint saves the changes made before it, and
    ///   `rollback_to_savepoint` drops those made after.
    /// - **Beside an append.** A commit's counts are decided before its
    ///   [`append`](Transaction::append)s are numbered, so a commit refused
    ///   for a count takes no log position and writes no once key. One
    ///   savepoint marks the appends, the withdrawals and the count changes,
    ///   and a rollback takes all three back together.
    ///   [`withdraw_appended`](Transaction::withdraw_appended) takes back
    ///   appends and no count change: a caller that added for an append
    ///   subtracts for it when it withdraws it.
    ///
    /// `bounded_add(key, 0, bound)` changes nothing and returns the count.
    ///
    /// # Errors
    ///
    /// [`Error::BoundExceeded`], retryable, as above. From the call, `count`
    /// is the count as the transaction reads it, `added` is `n` and `bound`
    /// is the smaller of this call's bound and the smallest an earlier call
    /// gave; from the commit, `count` is the count every earlier commit
    /// left, `added` is the transaction's net increase (`u64::MAX` when it
    /// is larger) and `bound` the smallest bound it named.
    /// [`Error::InvalidArgument`] when `key` is longer than
    /// [`Options::max_key_size`](crate::Options::max_key_size) or holds
    /// anything but eight bytes, at the call for what the snapshot holds and
    /// at the commit for what an earlier commit left.
    /// [`Error::LogKeyWrite`], with nothing queued, where a `put` of the key
    /// is refused with it: the key is declared
    /// [`KeyClass::Log`](crate::KeyClass::Log) to an optimistic transaction
    /// at [`IsolationLevel::DefraLevel`](crate::IsolationLevel::DefraLevel).
    /// [`Error::WouldBlock`](crate::Error::WouldBlock)
    /// as for any read through a
    /// [`ReadMode::CacheOnly`](crate::ReadMode::CacheOnly) transaction: run
    /// the call again once the wait is ready. On a database whose
    /// write-ahead log is latched the call still answers, being a read, and
    /// the commit is refused with [`Error::WalLatched`] before any count is
    /// decided, so it changes none.
    ///
    /// # Cost
    ///
    /// The call makes one point read of the key at the snapshot and walks
    /// the transaction's own changes to it. The commit makes one point read
    /// of the key in its turn of the ordered step and adds one 8-byte put to
    /// its record. That read is served from the memtable while commits
    /// change the count often; a count no commit has changed since the last
    /// flush is read from a table, a block read every commit behind this one
    /// waits for, as for the head of a log.
    ///
    /// # Preconditions
    ///
    /// Only `bounded_add` and `bounded_sub` write the key. A write by
    /// anything else, a [`Db::put`](crate::Db::put) or a transaction's `put`
    /// included, can set the count to a number its users never agreed on,
    /// and regolith cannot tell. The count is the caller's arithmetic:
    /// regolith does not know what is counted, so the caller adds for what
    /// it creates and subtracts for what it removes. Threads that share one
    /// transaction may call at once; each early check then misses the
    /// others' changes, and the commit decides.
    ///
    /// Whether a write creates or removes something is the caller's to
    /// know, and the commit checks it only as far as it checks the write.
    /// One case is not checked at all: a pessimistic transaction, whose
    /// writes are checked against no newer commit. A `delete` of a key
    /// another transaction already deleted commits there, and so does the
    /// `bounded_sub` beside it, so a pessimistic caller reads the key it
    /// counts with [`get_for_update`](Transaction::get_for_update) before it
    /// changes the count.
    ///
    /// # Example
    ///
    /// A queue that holds at most two jobs: producers add, a consumer takes.
    ///
    /// ```
    /// use regolith::{Error, OptimisticTransactionDb, Options, TransactionError, TxnOptions};
    ///
    /// let db = OptimisticTransactionDb::open("jobs", Options::memory())?;
    /// let enqueue = |job: &[u8]| {
    ///     let tx = db.begin(&TxnOptions::new());
    ///     tx.bounded_add(b"jobs-pending", 1, 2)?;
    ///     tx.put(job, b"queued")?;
    ///     tx.commit().map(|_| ())
    /// };
    ///
    /// enqueue(b"job/1")?;
    /// enqueue(b"job/2")?;
    /// // The queue is full: the third job is refused, and nothing of it is written.
    /// assert!(matches!(
    ///     enqueue(b"job/3"),
    ///     Err(TransactionError::Engine(Error::BoundExceeded { count: 2, added: 1, bound: 2 }))
    /// ));
    /// assert_eq!(db.db().get(b"job/3")?, None);
    ///
    /// // A consumer takes one job, which makes room for the third.
    /// let take = db.begin(&TxnOptions::new());
    /// take.delete(b"job/1")?;
    /// assert_eq!(take.bounded_sub(b"jobs-pending", 1)?, 1);
    /// take.commit()?;
    /// enqueue(b"job/3")?;
    /// assert_eq!(db.begin(&TxnOptions::new()).bounded_count(b"jobs-pending")?, 2);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn bounded_add(&self, key: &[u8], n: u64, bound: u64) -> TxResult<u64> {
        self.change_count(
            key,
            Step {
                delta: i128::from(n),
                bound,
            },
        )
    }

    /// Subtracts `n` from the count stored at `key`, in the same atomic
    /// commit as the transaction's other writes: what a caller does for what
    /// it removes. Returns the count as this transaction now reads it.
    ///
    /// The other half of [`Transaction::bounded_add`], with the same
    /// guarantees: it is never validated and never conflicts, a savepoint
    /// rollback drops it, and the count is written in the commit that
    /// carries the transaction's other writes. A decrease is held to no
    /// bound, so it is never refused for one, and a transaction that both
    /// adds and subtracts is decided on its net change.
    ///
    /// # Errors
    ///
    /// [`Error::InvalidArgument`] when the count as this transaction reads
    /// it, its own earlier changes applied, is below `n`: nothing is
    /// buffered, the transaction goes on, and the message gives that count
    /// and `n`. The commit fails with the same variant, and applies nothing,
    /// when the count every earlier commit left is below the transaction's
    /// net decrease, and the message gives those two numbers: the caller
    /// subtracted for something that was not counted, or two transactions
    /// subtracted for the same thing, so running the transaction again
    /// with the same subtraction fails again. The key, log-key, latch and
    /// read errors are those of `bounded_add`.
    pub fn bounded_sub(&self, key: &[u8], n: u64) -> TxResult<u64> {
        self.change_count(
            key,
            Step {
                delta: -i128::from(n),
                bound: u64::MAX,
            },
        )
    }

    /// The count stored at `key` as this transaction reads it: the count at
    /// its snapshot with the transaction's own
    /// [`bounded_add`](Transaction::bounded_add) and
    /// [`bounded_sub`](Transaction::bounded_sub) calls applied. Absent is 0.
    ///
    /// The read is not recorded, so it is never validated and cannot make
    /// the commit conflict, at any isolation level: a plain `get` of the key
    /// at a level that validates reads would conflict with every commit that
    /// changes the count. A plain `get` does not show the transaction's own
    /// queued changes either, which are no writes of it: it returns what the
    /// key held at the snapshot. The value is what the early check of the
    /// next `bounded_add` compares; other commits may have changed the count
    /// since the snapshot.
    ///
    /// # Errors
    ///
    /// The key and read errors of `bounded_add`. Reading is not refused for
    /// a [`KeyClass::Log`](crate::KeyClass::Log) key.
    pub fn bounded_count(&self, key: &[u8]) -> TxResult<u64> {
        let (delta, _) = self.queued_change(key);
        let held = self.read_count(key)?;
        settle_count(held, delta, u64::MAX).map_err(TransactionError::from)
    }

    /// Checks `step` against the count as this transaction reads it and
    /// queues it, or refuses it with nothing queued. A key `put` refuses as
    /// a log's is refused here too: the commit would write it.
    fn change_count(&self, key: &[u8], step: Step) -> TxResult<u64> {
        self.refuse_log_key(key)?;
        let held = self.read_count(key)?;
        let (queued, bound) = self.queued_change(key);
        // What the transaction has made of the count so far: held to no
        // bound here, since each earlier call passed its check. The step is
        // held to the tightest bound of the calls so far and its own, which
        // is the bound the commit holds the net change to.
        let so_far = settle_count(held, queued, u64::MAX)?;
        let now = settle_count(so_far, step.delta, bound.min(step.bound))?;
        if step.delta != 0 {
            self.counts_buffer().insert(key.to_vec(), step);
        }
        Ok(now)
    }

    /// The count `key` holds at this transaction's begin snapshot: 0 while
    /// the key is absent. The read is not recorded, so it is never
    /// validated, whatever the isolation level.
    fn read_count(&self, key: &[u8]) -> TxResult<u64> {
        self.engine.validate_user_key_len(key.len())?;
        let prefixed = prefix_key(DEFAULT_CF_ID, key);
        let _scope = self.read_scope();
        // The begin snapshot in both flavours, never `read_horizon`: that is
        // the published tip for a pessimistic transaction, which holds no
        // lock on a count, so the count would move under its queued changes.
        let held = self
            .engine
            .get_slice_at(&prefixed, self.snapshot_seq)
            .map_err(|e| read_error(e, &prefixed))?;
        match held {
            None => Ok(0),
            Some(bytes) => <[u8; 8]>::try_from(&*bytes)
                .map(u64::from_be_bytes)
                .map_err(|_| {
                    TransactionError::Engine(Error::InvalidArgument(format!(
                        "a bounded count holds {} bytes where an 8-byte big-endian number is \
                         required; something else wrote it",
                        bytes.len()
                    )))
                }),
        }
    }

    /// The net of the changes this transaction has queued for `key`, and the
    /// tightest bound among them.
    fn queued_change(&self, key: &[u8]) -> (i128, u64) {
        let Some(counts) = self.counts.get() else {
            return (0, u64::MAX);
        };
        let mut net = (0, u64::MAX);
        counts.walk_chain(key, |step| {
            net = (net.0 + step.delta, net.1.min(step.bound));
            ControlFlow::Continue(())
        });
        net
    }

    /// The buffer the count changes are queued in, made by the first one.
    pub(super) fn counts_buffer(&self) -> &TxnBuffer<Vec<u8>, Step> {
        self.counts.get_or_init(|| Box::new(TxnBuffer::new(0)))
    }

    /// How many count changes the transaction has queued: the mark a
    /// savepoint keeps.
    pub(super) fn counts_len(&self) -> usize {
        self.counts.get().map_or(0, |counts| counts.len())
    }

    /// Takes back the count changes made after a savepoint that marked `len`
    /// of them.
    pub(super) fn truncate_counts(&mut self, len: usize) {
        if let Some(counts) = self.counts.get_mut() {
            counts.truncate(len);
        }
    }
}
