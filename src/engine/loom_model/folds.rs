//! Model of the fold byte budget in `engine::memtable::fold::FoldBudget`
//! (the protocol `FoldIndex::reserve` and `adjust` rest on).
//!
//! Reads record folds without ever reaching a write's rotation check, so the
//! budget is what bounds the heap they hold: a fold is charged before it is
//! built into the index and returned when it is evicted. `FoldBudget` uses
//! atomics from `crate::sync::internal`, so under `--cfg loom` its count is
//! loom's and two threads racing `reserve` are checked directly.
//!
//! The model checks that two concurrent reservations never leave more than
//! the budget held at once, and that every admitted reservation's bytes are
//! returned. The calibration replaces the compare-and-swap with a load and a
//! store and must fail: both threads read the same count and both are
//! admitted past the limit.

use loom::sync::Arc;
use loom::sync::atomic::{AtomicUsize, Ordering};

use super::explore_bounded;
use crate::engine::memtable::fold::FoldBudget;

/// Bytes each modelled fold charges.
const CHARGE: usize = 60;

/// The budget: enough for one fold, not two.
const LIMIT: usize = 100;

/// Two threads each record a fold at once. Both may be admitted only one at
/// a time: the second must be refused while the first's charge is held, and
/// when the first returns its bytes the budget is zero again.
///
/// Bound: 3 preemptions. Two reservations of 60 against a limit of 100.
pub fn racing_folds_never_exceed_the_budget() {
    explore_bounded(
        "racing_folds_never_exceed_the_budget",
        Some(3),
        8,
        1,
        |witness| {
            let budget = Arc::new(FoldBudget::new(LIMIT));
            // How many threads currently hold an admitted charge.
            let active = Arc::new(AtomicUsize::new(0));
            let threads: Vec<_> = (0..2)
                .map(|_| {
                    let budget = Arc::clone(&budget);
                    let active = Arc::clone(&active);
                    let witness = witness.clone();
                    loom::thread::spawn(move || {
                        if budget.reserve(CHARGE) {
                            // Record the charge as held while it is in use.
                            let held = active.fetch_add(1, Ordering::SeqCst) + 1;
                            // Two charges of 60 exceed a budget of 100.
                            assert!(
                                held * CHARGE <= LIMIT,
                                "two folds were held at once past the budget"
                            );
                            // The budget count includes the held charge.
                            assert!(
                                budget.bytes() <= LIMIT,
                                "a fold was admitted past the budget"
                            );
                            // Witness that an admission happened.
                            witness.record();
                            // Release the held-charge marker.
                            active.fetch_sub(1, Ordering::SeqCst);
                            // Give the bytes back, as eviction does.
                            budget.adjust(-(CHARGE as isize));
                        }
                    })
                })
                .collect();
            for thread in threads {
                thread.join().expect("thread");
            }
            // Every admitted charge was returned.
            assert_eq!(
                budget.bytes(),
                0,
                "fold bytes were not given back after eviction"
            );
        },
    );
}

/// A budget whose reservation reads the count, checks the limit and stores
/// the new count with no compare-and-swap, so two racing admissions both
/// pass the check.
struct UnserializedBudget {
    limit: usize,
    bytes: AtomicUsize,
}

impl UnserializedBudget {
    /// The defect: load, check, store, with nothing serializing two
    /// reservers.
    fn reserve(&self, bytes: usize) -> bool {
        let held = self.bytes.load(Ordering::Relaxed);
        let Some(next) = held.checked_add(bytes).filter(|next| *next <= self.limit) else {
            return false;
        };
        self.bytes.store(next, Ordering::Relaxed);
        true
    }
}

/// Calibration for [`racing_folds_never_exceed_the_budget`]: a reservation
/// built from a load and a store instead of a compare-and-swap. Both threads
/// read the same count and both hold a charge past the limit.
///
/// Bound: 3 preemptions. Two reservations of 60 against a limit of 100.
pub fn a_budget_checked_without_a_compare_and_swap_admits_past_the_limit() {
    explore_bounded(
        "a_budget_checked_without_a_compare_and_swap_admits_past_the_limit",
        Some(3),
        2,
        1,
        |witness| {
            let budget = Arc::new(UnserializedBudget {
                limit: LIMIT,
                bytes: AtomicUsize::new(0),
            });
            // How many threads currently hold an admitted charge.
            let active = Arc::new(AtomicUsize::new(0));
            let threads: Vec<_> = (0..2)
                .map(|_| {
                    let budget = Arc::clone(&budget);
                    let active = Arc::clone(&active);
                    let witness = witness.clone();
                    loom::thread::spawn(move || {
                        if budget.reserve(CHARGE) {
                            // Record the charge as held while it is in use.
                            let held = active.fetch_add(1, Ordering::SeqCst) + 1;
                            // Witness that an admission happened.
                            witness.record();
                            assert!(
                                held * CHARGE <= LIMIT,
                                "two folds were held at once past the budget"
                            );
                            // Release the held-charge marker.
                            active.fetch_sub(1, Ordering::SeqCst);
                        }
                    })
                })
                .collect();
            for thread in threads {
                thread.join().expect("thread");
            }
        },
    );
}
