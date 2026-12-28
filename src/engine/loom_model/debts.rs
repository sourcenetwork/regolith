//! Models of what a level owes (`engine::compaction::debt`), the production
//! `Debts` under two passes at once.
//!
//! What each proves:
//!
//! - **One pass gets in**: two workers find a level over twice its target
//!   that owes nothing, and one of them starts a pass into it. Were it both,
//!   the level would grow by a pass for every worker, each time round.
//! - **Nobody pays off what another pass brought**: a pass out of a level
//!   settles and installs while a pass into it takes its bytes on. If that
//!   one got in, all it brings is owed after.
//!
//! Each is paired with a calibration that must fail: the debt read, then
//! written, and the install before the payment.

use loom::sync::Arc;
use loom::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use loom::thread;

use super::explore;
use crate::engine::compaction::debt::Debts;

/// Run `one` and `other` at once and return what each gave.
fn both<T, A, B>(one: A, other: B) -> (T, T)
where
    T: Send + 'static,
    A: FnOnce() -> T + Send + 'static,
    B: FnOnce() -> T,
{
    let beside = thread::spawn(one);
    let here = other();
    (beside.join().expect("the other pass"), here)
}

/// Two passes into a level over twice its target that owes nothing: one
/// starts.
pub fn one_pass_gets_into_an_overfull_level() {
    explore("one_pass_gets_into_an_overfull_level", 2, 1, |witness| {
        let debts = Arc::new(Debts::default());
        let beside = Arc::clone(&debts);
        let (a, b) = both(
            move || beside.try_charge(0, 5, || true).is_some(),
            || debts.try_charge(0, 7, || true).is_some(),
        );
        assert!(a != b, "both passes got in, or neither did");
        assert_eq!(debts.owed(1), if a { 10 } else { 14 });
        witness.record();
    });
}

/// Calibration: the debt is read, then written. Both passes find none.
pub fn calibration_a_check_and_a_store_let_both_passes_in() {
    explore(
        "calibration_a_check_and_a_store_let_both_passes_in",
        1,
        0,
        |_| {
            let owed = Arc::new(AtomicU64::new(0));
            let get_in = |owed: &AtomicU64| {
                let free = owed.load(Ordering::Acquire) == 0;
                if free {
                    owed.store(5, Ordering::Release);
                }
                free
            };
            let beside = Arc::clone(&owed);
            let (a, b) = both(move || get_in(&beside), || get_in(&owed));
            assert!(a != b, "both passes got in, or neither did");
        },
    );
}

/// Level 1 is over twice its target and owes 4. A pass takes 4 out of it,
/// which brings it back under, while a pass that brings 6 wants in.
fn a_pass_out_beside_a_pass_in(installs_first: bool) -> Option<u64> {
    let debts = Arc::new(Debts::default());
    let over = Arc::new(AtomicBool::new(true));
    debts.charge(0, 4, || false);
    let (out, version) = (Arc::clone(&debts), Arc::clone(&over));
    let (_, got_in) = both(
        move || {
            let pass = out.charge(1, 4, || false);
            if installs_first {
                version.store(false, Ordering::Release);
            }
            pass.settle(4);
            version.store(false, Ordering::Release);
            true
        },
        || {
            debts
                .try_charge(0, 6, || over.load(Ordering::Acquire))
                .is_some()
        },
    );
    got_in.then(|| debts.owed(1))
}

/// A pass out of a level settles, then installs, while a pass into it takes
/// its bytes on.
pub fn a_payment_never_comes_off_another_passs_debt() {
    explore(
        "a_payment_never_comes_off_another_passs_debt",
        2,
        1,
        |witness| {
            if let Some(owed) = a_pass_out_beside_a_pass_in(false) {
                assert!(owed >= 6, "a payment came off another pass's debt");
                witness.record();
            }
        },
    );
}

/// Calibration: the install comes first. The pass in finds the level back
/// under and owes afresh, and the payment comes off that.
pub fn calibration_an_install_before_the_payment_forgives_a_debt() {
    explore(
        "calibration_an_install_before_the_payment_forgives_a_debt",
        1,
        0,
        |_| {
            if let Some(owed) = a_pass_out_beside_a_pass_in(true) {
                assert!(owed >= 6, "a payment came off another pass's debt");
            }
        },
    );
}
