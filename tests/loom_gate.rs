//! Loom models of the compaction gate, of a job parked on its queue (plan
//! 4.6, E28), and of what the levels owe (#336).
//!
//! ```text
//! RUSTFLAGS="--cfg loom" cargo test --release --test loom_gate
//! ```
//!
//! The models live in `src/engine/loom_model/gate.rs` and `debts.rs`, next to
//! the crate-private types they drive. What each proves:
//!
//! - **A job never overlaps a pass**: a pass takes the gate shared while a
//!   job takes it alone; the tables they touch are a tracked cell, so a job
//!   beside a pass is a data race the model fails on.
//! - **E28, bounded bypass**: a job thread takes the gate back four times in
//!   a row while a pass waits; the pass is found short at most once when it
//!   arrives and `MAX_BYPASS` (2 under loom) times after, then let in.
//! - **No lost retry**: a job parked on its queue, waiting for a gate a pass
//!   holds, is pushed back to the queue when the gate frees, and its idle
//!   owner wakes and runs it, once.
//! - **One pass gets into a level over twice its target**, and what it
//!   brings is owed in full, whatever a pass out of the level pays meanwhile.
//!
//! Each is paired with a calibration that gets the one step wrong and must
//! fail: a job that skips the gate, the gate this one replaced, whose
//! waiting exclusive user holds a pass back without bound, a parked job
//! stepped with a waker that reaches no queue, the debt read and written in
//! two steps, and a pass installed before it paid.

#![cfg(loom)]

use regolith::loom_exports::{debts, gate};

#[test]
fn a_job_never_overlaps_a_pass() {
    gate::a_job_never_overlaps_a_pass();
}

#[test]
#[should_panic]
fn calibration_a_job_that_skips_the_gate_races_a_pass() {
    gate::calibration_a_job_that_skips_the_gate_races_a_pass();
}

#[test]
fn a_waiting_pass_is_passed_over_at_most_max_bypass_times() {
    gate::a_waiting_pass_is_passed_over_at_most_max_bypass_times();
}

#[test]
#[should_panic(expected = "held back")]
fn calibration_the_old_gate_holds_a_pass_back_without_bound() {
    gate::calibration_the_old_gate_holds_a_pass_back_without_bound();
}

#[test]
fn a_parked_job_is_pushed_back_when_the_gate_frees() {
    gate::a_parked_job_is_pushed_back_when_the_gate_frees();
}

#[test]
#[should_panic]
fn calibration_a_parked_job_with_no_way_back_is_never_run() {
    gate::calibration_a_parked_job_with_no_way_back_is_never_run();
}

#[test]
fn one_pass_gets_into_an_overfull_level() {
    debts::one_pass_gets_into_an_overfull_level();
}

#[test]
#[should_panic(expected = "both passes got in")]
fn calibration_a_check_and_a_store_let_both_passes_in() {
    debts::calibration_a_check_and_a_store_let_both_passes_in();
}

#[test]
fn a_payment_never_comes_off_another_passs_debt() {
    debts::a_payment_never_comes_off_another_passs_debt();
}

#[test]
#[should_panic(expected = "a payment came off another pass's debt")]
fn calibration_an_install_before_the_payment_forgives_a_debt() {
    debts::calibration_an_install_before_the_payment_forgives_a_debt();
}
