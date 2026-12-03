//! `Transaction::withdraw_appended`: taking queued appends back before the
//! commit numbers them.
//!
//! The append queue only grows while the transaction is shared, and a
//! savepoint marks it by its length, so no append is ever unlinked from it.
//! A withdrawal is one more entry of the queue instead: it names the places
//! of the appends it takes back. Every reader of the queue (the commit,
//! `with_appended`, the next withdrawal) walks it newest first, so it meets a
//! withdrawal before the appends it names and leaves those out. A rollback
//! that drops the withdrawal therefore puts its appends back with no work of
//! its own, and one that drops a named append has dropped the withdrawal
//! first, since the withdrawal is the newer of the two.

use std::collections::BinaryHeap;
use std::ops::ControlFlow;
use std::sync::Arc;

use super::Transaction;
use crate::LogLayout;
use crate::engine::PendingAppend;
use crate::txn_buffer::TxnBuffer;

/// One entry of a transaction's append queue.
#[derive(Clone)]
pub(super) enum Queued {
    /// An `append` call.
    Append(PendingAppend),
    /// A `withdraw_appended` call that took appends back: their places in
    /// the queue ([`TxnBuffer::walk_chain_placed`]), each below its own.
    Withdrawal(Box<[usize]>),
}

/// The places withdrawals met so far on a newest-first walk have named and
/// the walk has not reached yet.
///
/// A withdrawal names only places below its own, and the walk goes down the
/// places, so the largest place still owed is the next one it can reach.
#[derive(Default)]
struct Owed(BinaryHeap<usize>);

impl Owed {
    fn name(&mut self, places: &[usize]) {
        self.0.extend(places);
    }

    /// Whether a withdrawal named `place`, which the walk has now reached.
    fn takes(&mut self, place: usize) -> bool {
        let mut named = false;
        while let Some(&owed) = self.0.peek()
            && owed >= place
        {
            self.0.pop();
            named |= owed == place;
        }
        named
    }
}

/// Hands `visit` the appends of `queue` no withdrawal took back, newest
/// first, each with its place, until `visit` breaks. Allocates nothing
/// while the queue holds no withdrawal.
pub(super) fn walk_pending<'queue>(
    queue: &'queue TxnBuffer<(), Queued>,
    mut visit: impl FnMut(usize, &'queue PendingAppend) -> ControlFlow<()>,
) {
    let mut owed = Owed::default();
    queue.walk_chain_placed(&(), |place, queued| match queued {
        Queued::Withdrawal(places) => {
            owed.name(places);
            ControlFlow::Continue(())
        }
        Queued::Append(_) if owed.takes(place) => ControlFlow::Continue(()),
        Queued::Append(pending) => visit(place, pending),
    });
}

/// Empties `queue` into the appends the commit numbers: those no withdrawal
/// took back, in the order they were made.
pub(super) fn pending_in_order(queue: &mut TxnBuffer<(), Queued>) -> Vec<PendingAppend> {
    // Newest first out of the buffer, so an entry's place is its distance
    // from the end.
    let drained = queue.drain();
    let len = drained.len();
    let mut owed = Owed::default();
    let mut kept = Vec::with_capacity(len);
    for (index, (_, queued)) in drained.into_iter().enumerate() {
        match queued {
            Queued::Withdrawal(places) => owed.name(&places),
            Queued::Append(_) if owed.takes(len - 1 - index) => {}
            Queued::Append(pending) => kept.push(pending),
        }
    }
    kept.reverse();
    kept
}

impl Transaction {
    /// Takes back the appends this transaction made to the log `log`
    /// describes for which `withdraw` returns `true`, and returns how many
    /// it took. `withdraw` is handed each such append's entry and once key,
    /// newest first.
    ///
    /// A withdrawn append is as if [`Transaction::append`] had never been
    /// called for it: the commit gives it no position and writes nothing
    /// for it, neither an entry key, nor its once key, nor the head.
    ///
    /// # Guarantees
    ///
    /// - **Only what is pending, of this log.** `withdraw` sees the appends
    ///   made to the log with the same [`LogLayout::head_key`] as `log`
    ///   before this call that no earlier call withdrew, and nothing else:
    ///   no append to another log, no entry an earlier commit wrote, and no
    ///   append made after this call returns, even one with the same entry
    ///   and once key, which is a new append and takes a position.
    /// - **No hole.** The appends left take consecutive positions at commit
    ///   in the order they were made, as if the withdrawn ones had not been
    ///   queued. A transaction left with no append and no other write
    ///   commits as one that wrote nothing.
    /// - **The once key stays free.** A withdrawn append never writes its
    ///   once key, so a later append under that key, in this transaction or
    ///   in another, is not skipped on its account.
    /// - **Read back.** [`Transaction::appended`] and
    ///   [`Transaction::with_appended`] no longer return a withdrawn append.
    /// - **Rollback.** A withdrawal is undone like any other buffered
    ///   effect. [`Transaction::rollback_to_savepoint`] to a savepoint set
    ///   before the withdrawal makes pending again every append it took
    ///   that was made before that savepoint; an append made after the
    ///   savepoint is dropped by the rollback itself. A withdrawal made
    ///   before the savepoint stays. The same holds for a withdrawal inside
    ///   a [`Transaction::before_commit`] callback that fails.
    /// - **Free of the engine.** It does no I/O, takes no lock, records no
    ///   read and is never validated, so it cannot make a commit conflict,
    ///   and it never returns [`Error::WouldBlock`](crate::Error::WouldBlock).
    ///   It walks every entry of this transaction's append queue once and
    ///   allocates only when it withdraws something.
    ///
    /// Nothing is durable before the commit, so a crash before it leaves no
    /// trace of the append or of its withdrawal; after it, the log is as the
    /// commit wrote it, with the withdrawn appends absent.
    ///
    /// # What it does not do
    ///
    /// It takes nothing back that a commit already wrote: an entry at a
    /// position is dropped with [`Transaction::truncate_log`], and a once
    /// key a commit wrote stays. It gives no position and reads nothing of
    /// the log. It takes back no other effect of the transaction either: a
    /// [`Transaction::bounded_add`] made for a withdrawn append stays queued
    /// until the caller subtracts it or rolls back to a savepoint set before
    /// both.
    ///
    /// # Misuse
    ///
    /// `withdraw` runs on the calling thread, outside any commit; a panic
    /// in it unwinds into this call and withdraws nothing. An append made
    /// from inside `withdraw`, or by another thread while this call runs,
    /// may or may not be offered to it. Two calls that race from two threads
    /// may both be offered one append and both count it; it is withdrawn
    /// once. Two layouts that share a head key are one log here, as for
    /// [`Transaction::appended`].
    ///
    /// # Example
    ///
    /// `Journal` is the layout of the [`LogLayout`] example: the head at
    /// `journal-head`, and entries at `journal/` followed by the position.
    ///
    /// ```
    /// use std::sync::Arc;
    ///
    /// use regolith::{LogLayout, OptimisticTransactionDb, Options, TxnOptions};
    /// # struct Journal;
    /// # impl LogLayout for Journal {
    /// #     fn head_key(&self) -> &[u8] {
    /// #         b"journal-head"
    /// #     }
    /// #     fn entry_key(&self, position: u64, out: &mut Vec<u8>) {
    /// #         out.extend_from_slice(b"journal/");
    /// #         out.extend_from_slice(&position.to_be_bytes());
    /// #     }
    /// #     fn max_entry_key_len(&self) -> usize {
    /// #         b"journal/".len() + 8
    /// #     }
    /// # }
    ///
    /// let db = OptimisticTransactionDb::open("journal", Options::memory())?;
    /// let journal: Arc<dyn LogLayout> = Arc::new(Journal);
    ///
    /// let mut tx = db.begin(&TxnOptions::new());
    /// tx.append(&journal, b"order 7 placed", Some(b"placed/7"))?;
    /// tx.append(&journal, b"order 8 placed", Some(b"placed/8"))?;
    ///
    /// // Order 7 is cancelled before the transaction commits.
    /// let taken = tx.withdraw_appended(&journal, |_entry, once_key| {
    ///     once_key == Some(&b"placed/7"[..])
    /// });
    /// assert_eq!(taken, 1);
    /// assert_eq!(tx.appended(&journal), vec![b"order 8 placed".to_vec()]);
    ///
    /// // A rollback to a savepoint set before a withdrawal undoes it.
    /// tx.set_savepoint();
    /// tx.withdraw_appended(&journal, |_, _| true);
    /// assert!(tx.appended(&journal).is_empty());
    /// tx.rollback_to_savepoint()?;
    /// assert_eq!(tx.appended(&journal), vec![b"order 8 placed".to_vec()]);
    /// tx.commit()?;
    ///
    /// // Order 8 took the first position, and order 7 left nothing behind.
    /// let mut first = Vec::new();
    /// Journal.entry_key(1, &mut first);
    /// assert_eq!(db.db().get(&first)?.as_deref(), Some(&b"order 8 placed"[..]));
    /// assert_eq!(db.db().get(Journal.head_key())?, Some(1u64.to_be_bytes().to_vec()));
    /// assert_eq!(db.db().get(b"placed/7")?, None);
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn withdraw_appended<F>(&self, log: &Arc<dyn LogLayout>, mut withdraw: F) -> usize
    where
        F: FnMut(&[u8], Option<&[u8]>) -> bool,
    {
        let Some(appends) = self.appends.get() else {
            return 0;
        };
        let head = log.head_key();
        let mut places = Vec::new();
        walk_pending(appends, |place, pending| {
            if pending.log.head_key() == head
                && withdraw(&pending.entry, pending.once_key.as_deref())
            {
                places.push(place);
            }
            ControlFlow::Continue(())
        });
        let taken = places.len();
        if taken > 0 {
            appends.insert((), Queued::Withdrawal(places.into_boxed_slice()));
        }
        taken
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Layout(&'static [u8]);

    impl LogLayout for Layout {
        fn head_key(&self) -> &[u8] {
            self.0
        }

        fn entry_key(&self, position: u64, out: &mut Vec<u8>) {
            out.extend_from_slice(self.0);
            out.extend_from_slice(&position.to_be_bytes());
        }

        fn max_entry_key_len(&self) -> usize {
            self.0.len() + 8
        }
    }

    fn append(queue: &TxnBuffer<(), Queued>, log: &Arc<dyn LogLayout>, entry: u8) {
        queue.insert(
            (),
            Queued::Append(PendingAppend {
                log: Arc::clone(log),
                entry: vec![entry],
                once_key: None,
            }),
        );
    }

    fn pending(queue: &TxnBuffer<(), Queued>) -> Vec<(usize, u8)> {
        let mut seen = Vec::new();
        walk_pending(queue, |place, pending| {
            seen.push((place, pending.entry[0]));
            ControlFlow::Continue(())
        });
        seen
    }

    /// A withdrawal hides exactly the places it names, a truncate that drops
    /// it shows them again, and the places a truncate freed are not hidden
    /// for the appends that take them next.
    #[test]
    fn a_withdrawal_hides_its_places_until_a_truncate_drops_it() {
        let log: Arc<dyn LogLayout> = Arc::new(Layout(b"log"));
        let mut queue = TxnBuffer::new(0);
        for entry in [10, 11, 12] {
            append(&queue, &log, entry);
        }
        queue.insert((), Queued::Withdrawal(Box::new([2, 0])));
        append(&queue, &log, 13);
        assert_eq!(pending(&queue), [(4, 13), (1, 11)]);

        queue.truncate(3);
        assert_eq!(pending(&queue), [(2, 12), (1, 11), (0, 10)]);

        queue.truncate(2);
        queue.insert((), Queued::Withdrawal(Box::new([1])));
        queue.truncate(2);
        append(&queue, &log, 14);
        assert_eq!(pending(&queue), [(2, 14), (1, 11), (0, 10)]);
    }

    /// The commit's list is the walk's, oldest first: the same appends left
    /// out, and two withdrawals naming one place take it once.
    #[test]
    fn the_commit_numbers_what_the_walk_shows_oldest_first() {
        let log: Arc<dyn LogLayout> = Arc::new(Layout(b"log"));
        let mut queue = TxnBuffer::new(0);
        for entry in [10, 11, 12, 13] {
            append(&queue, &log, entry);
        }
        queue.insert((), Queued::Withdrawal(Box::new([1])));
        queue.insert((), Queued::Withdrawal(Box::new([3, 1])));
        append(&queue, &log, 14);
        let mut shown: Vec<u8> = pending(&queue).into_iter().map(|(_, e)| e).collect();
        shown.reverse();
        let numbered: Vec<u8> = pending_in_order(&mut queue)
            .into_iter()
            .map(|pending| pending.entry[0])
            .collect();
        assert_eq!(numbered, [10, 12, 14]);
        assert_eq!(numbered, shown);
        assert_eq!(queue.len(), 0);
    }
}
