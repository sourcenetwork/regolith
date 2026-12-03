//! Deciding a commit's bounded counts in the ordered step.
//!
//! A transaction's `bounded_add` and `bounded_sub` calls queue changes to a
//! count and are not read or validated for. Deciding the commit's slot, in
//! ring order and once the commit's reads are validated, reads each count
//! from the view, applies the commit's net change, refuses the commit when
//! that would pass the bound or fall below zero, and otherwise turns the
//! change into a plain put of the same atomic commit. These rules follow
//! `BoundedCount.tla` and `BoundedCount.lean`:
//!
//! - The count comes from the view, never from the transaction's snapshot.
//!   The view holds every commit decided before this one: a slot is applied
//!   to the memtable before the next is decided (`pipeline.rs`, P2), so of
//!   two commits racing for the last room the later one counts what the
//!   earlier one took and is refused.
//! - The count is decided after validation, never before: a commit that
//!   fails validation changes no count.
//! - The put rides in the commit's own record, with the writes it counts, so
//!   a crash keeps both or neither.
//! - Nothing outlives the commit: no cached count. A commit a failure
//!   discards is taken out of the memtable with its put, and the next reads
//!   the view again.
//!
//! A commit that carries no count never reaches this module.

use std::io;

use super::super::memtable::MemTable;
use super::super::wal::RecordLen;
use super::super::{ReadView, RegolithEngine};
use crate::column_family::{CF_PREFIX_LEN, DEFAULT_CF_ID, prefix_key};
use crate::{Error, WriteBatchOp};

/// One count a transaction's commit changes: the key, as the caller wrote
/// it, the commit's net change, never zero, and the bound a net increase
/// must stay within.
#[derive(Clone, Debug)]
pub(crate) struct PendingCount {
    pub(crate) key: Vec<u8>,
    pub(crate) delta: i128,
    pub(crate) bound: u64,
}

/// What `held` becomes under `delta` and `bound`: the new count, or why the
/// change is refused. An increase must end at or below `bound`; a decrease
/// is held to no bound and must not pass zero.
///
/// The call's early check and the commit both decide here, so both refusals
/// read alike and differ in what they were handed: the call passes the count
/// as the transaction reads it and one call's change, the commit the count
/// every earlier commit left and the transaction's net change. `added` is
/// `delta`, `u64::MAX` when it is larger.
pub(crate) fn settle_count(held: u64, delta: i128, bound: u64) -> Result<u64, Error> {
    let next = i128::from(held) + delta;
    if delta > 0 && next > i128::from(bound) {
        return Err(Error::BoundExceeded {
            count: held,
            added: u64::try_from(delta).unwrap_or(u64::MAX),
            bound,
        });
    }
    u64::try_from(next).map_err(|_| {
        Error::InvalidArgument(format!(
            "a bounded count holds {held} and cannot be lowered by {}",
            delta.unsigned_abs()
        ))
    })
}

impl RegolithEngine {
    /// Decides one commit's `counts` against `view` and pushes the put that
    /// writes each new count onto `ops`. On error the commit changes no
    /// count, and the caller drops it with whatever `ops` holds.
    ///
    /// `counts` names each key once (`net_changes` hands them over in key
    /// order): every count is read from `view`, which holds none of the puts
    /// pushed here, so a key named twice would be decided twice from the
    /// same number.
    pub(super) fn decide_counts(
        &self,
        view: &ReadView,
        counts: &[PendingCount],
        ops: &mut Vec<WriteBatchOp>,
    ) -> io::Result<()> {
        debug_assert!(
            counts.windows(2).all(|pair| pair[0].key < pair[1].key),
            "a commit's counts are one per key, in key order"
        );
        for count in counts {
            let key = prefix_key(DEFAULT_CF_ID, &count.key);
            let held = self.read_u64_in_view(&key, view)?.unwrap_or(0);
            let next =
                settle_count(held, count.delta, count.bound).map_err(Error::into_io_error)?;
            ops.push(WriteBatchOp::Put {
                key,
                value: next.to_be_bytes().to_vec(),
            });
        }
        Ok(())
    }

    /// Refuses a commit whose count keys are past the configured limit, and
    /// adds the puts its counts become to `record` and to the memtable bytes
    /// it returns.
    pub(super) fn validate_count_sizes(
        &self,
        record: &mut RecordLen,
        counts: &[PendingCount],
    ) -> io::Result<usize> {
        let mut cost = 0usize;
        for count in counts {
            self.validate_user_key_len(count.key.len())?;
            let key_len = CF_PREFIX_LEN + count.key.len();
            record.put_sized(key_len, size_of::<u64>());
            cost = cost.saturating_add(MemTable::max_entry_size(key_len, size_of::<u64>()));
        }
        Ok(cost)
    }
}
