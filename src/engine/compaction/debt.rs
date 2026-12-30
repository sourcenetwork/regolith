//! What each level still has to hand on before a pass may bring it more: the
//! rule that keeps a level's size bounded while the level above it is always
//! due.
//!
//! # The rule
//!
//! A level that holds more than twice its target takes nothing more until it
//! has handed on as many bytes as the passes into it brought. So a pass into
//! it starts from no more than twice its target, or from no more than the
//! pass before it did, and L0, whose pass rewrites all of level 1, never
//! merges into a level 1 that only ever grows. Writes stopped at the stop
//! trigger wait for that pass, so this is what bounds their wait.
//!
//! The debt, and not the excess over twice the target, is what is waited for:
//! a database can open with a level far over its target, left by an older
//! release or by other options, and draining all of it first would stop
//! writes for as long as that takes. A level still over twice its target when
//! it owes nothing is one of those, and a pass into it is owed twice, so that
//! the old excess shrinks by a pass each time round even under writes that
//! never pause.
//!
//! The rule never blocks every level. The deepest one that is over twice its
//! target is due, and the level it fills is not over twice its own; the last
//! level has no target, so nothing ever waits for it.
//!
//! # The account
//!
//! A pass picked by size takes its bytes on ([`Debts::try_charge`]) once it
//! holds the claims on its tables and before it runs, so no pass that starts
//! after it can miss them. It settles ([`Charge::settle`]) once its output is
//! in the manifest and before the new version is published: were a level's
//! smaller size seen before the payment, a pass that starts between the two
//! would take a debt on afresh, and the payment would then come off that one.
//! A pass that fails leaves its bytes owed, and the level hands on that much
//! more before the next.
//!
//! A pass picked for its deletions is not held back, since it discards more
//! than it copies and is passed over by the others up to a bound
//! (`deletion.rs`); it is counted all the same. `compact_range` and ingests
//! run because a caller asked, and are not. Nor does any of this apply where
//! writers relieve their own stops (`pick_and_run_level_compaction`).
//!
//! In memory only: a database opens owing nothing. The protocol is
//! `proofs/tla/LevelOrder.tla` and `proofs/lean/Regolith/LevelOrder.lean`.

use super::super::manifest::{MAX_LEVELS, Version};
use super::{CompactionOptions, level_target_size};
use crate::sync::internal::{AtomicU64, Ordering};

/// The bytes each level owes. One per engine, shared by every pass.
#[derive(Default)]
pub(crate) struct Debts([AtomicU64; MAX_LEVELS]);

/// What a pass that is about to run brings the level below its own.
pub(crate) struct Charge<'d> {
    debts: &'d Debts,
    /// The level the pass takes tables from.
    level: usize,
    moved: u64,
    /// How many times over the next level owes it.
    times: u64,
}

impl Debts {
    /// Whether a pass into `level` has to wait until that level has handed on
    /// what it owes.
    pub(crate) fn holds_back(
        &self,
        version: &Version,
        opts: &CompactionOptions,
        level: usize,
    ) -> bool {
        self.0[level].load(Ordering::Acquire) > 0 && is_overfull(version, opts, level)
    }

    /// Take on the `moved` bytes a pass is about to bring the level below
    /// `level`, unless that one is held back: `None`, with nothing taken on.
    /// `overfull` reads whether it holds more than twice its target now.
    pub(crate) fn try_charge<F>(&self, level: usize, moved: u64, overfull: F) -> Option<Charge<'_>>
    where
        F: Fn() -> bool,
    {
        self.take_on(level, moved, true, overfull)
    }

    /// [`Self::try_charge`] for a pass that is not held back.
    pub(crate) fn charge<F>(&self, level: usize, moved: u64, overfull: F) -> Charge<'_>
    where
        F: Fn() -> bool,
    {
        self.take_on(level, moved, false, overfull)
            .expect("a pass that does not wait is never refused")
    }

    fn take_on<F>(&self, level: usize, moved: u64, waits: bool, overfull: F) -> Option<Charge<'_>>
    where
        F: Fn() -> bool,
    {
        let debt = &self.0[level + 1];
        loop {
            // Read before the size: a pass that changed the size since has
            // changed the debt before that, and the exchange fails.
            let owed = debt.load(Ordering::Acquire);
            let (kept, times) = match overfull() {
                false => (0, 1),
                true if waits && owed > 0 => return None,
                true => (owed, 2),
            };
            let owes = kept.saturating_add(moved.saturating_mul(times));
            if debt
                .compare_exchange_weak(owed, owes, Ordering::AcqRel, Ordering::Acquire)
                .is_ok()
            {
                return Some(Charge {
                    debts: self,
                    level,
                    moved,
                    times,
                });
            }
        }
    }

    fn change<F>(&self, level: usize, to: F)
    where
        F: Fn(u64) -> u64,
    {
        let debt = &self.0[level];
        let mut owed = debt.load(Ordering::Acquire);
        while let Err(actual) =
            debt.compare_exchange_weak(owed, to(owed), Ordering::AcqRel, Ordering::Acquire)
        {
            owed = actual;
        }
    }

    /// The bytes `level` owes, for the models of this account.
    #[cfg(loom)]
    pub(crate) fn owed(&self, level: usize) -> u64 {
        self.0[level].load(Ordering::Acquire)
    }
}

impl Charge<'_> {
    /// The pass's output is about to be seen: its own level has handed on
    /// what it moved, and the next one owes what it grew by, `grown` bytes,
    /// where that is more than what was moved. A codec per level or a merge can make it so.
    pub(crate) fn settle(self, grown: u64) {
        let more = grown.saturating_sub(self.moved).saturating_mul(self.times);
        if more > 0 {
            self.debts
                .change(self.level + 1, |owed| owed.saturating_add(more));
        }
        self.debts
            .change(self.level, |owed| owed.saturating_sub(self.moved));
    }
}

/// Whether `level` holds more than twice its target. Never the last level,
/// which has none.
pub(super) fn is_overfull(version: &Version, opts: &CompactionOptions, level: usize) -> bool {
    level < MAX_LEVELS - 1
        && version.level_size(level) > level_target_size(level, opts).saturating_mul(2)
}
