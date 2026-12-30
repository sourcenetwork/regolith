//! The order level-style compaction works its levels in (#336): level 1 stays
//! bounded however fast writes come, a pass goes past what another pass is
//! on, and neither a level that opened too big nor a debt keeps writes
//! waiting.
//!
//! Sizes and passes are counted, never timed. No test starts a worker: a
//! pass runs in `compact_step`, or in the step a write owes, and a pass
//! "another worker" runs is a claim the test holds.

use std::sync::Arc;

use super::*;
use crate::{CompressionType, Db, MemEnv, Options, Statistics, Ticker, WriteBatch};

/// Level 1's target. Level 2's is four times that, and so on.
const TARGET: u64 = 64 * 1024;
/// The tables below level 0.
const TABLE: u64 = 16 * 1024;
/// L0 tables that make a pass due.
const TRIGGER: usize = 4;

/// In memory, with no worker, no write stall, and no pass but the ones a test
/// asks for.
fn options() -> Options {
    Options::default()
        .env(Arc::new(MemEnv::new()))
        .max_background_compactions(0)
        .inline_compaction(false)
        .write_buffer_size(8 * 1024 * 1024)
        .compression(CompressionType::None)
        .block_size(1024)
        .target_file_size(TABLE)
        .level_base_bytes(TARGET)
        .level_size_multiplier(4)
        .l0_compaction_trigger(TRIGGER)
        .level0_slowdown_writes_trigger(0)
        .level0_stop_writes_trigger(0)
}

/// A database, and how many batches were written to it.
struct Load {
    db: Db,
    batches: u64,
}

impl Load {
    fn open(options: Options) -> Self {
        Self {
            db: Db::open("levels", options).unwrap(),
            batches: 0,
        }
    }

    fn version(&self) -> Arc<crate::engine::manifest::Version> {
        self.db.engine().published_version()
    }

    fn size(&self, level: usize) -> u64 {
        self.version().level_size(level)
    }

    /// One table's worth of new keys, spread over the whole key space, as one
    /// write.
    fn write(&mut self) -> crate::Result<()> {
        let mut batch = WriteBatch::new();
        for i in 0..128u64 {
            // An odd multiplier permutes the integers: the keys are distinct,
            // and those of one batch lie everywhere.
            let key = (self.batches * 128 + i).wrapping_mul(0x9E37_79B9_7F4A_7C15);
            batch.put(&key.to_be_bytes(), &[7u8; 100]);
        }
        self.batches += 1;
        self.db.write(batch)
    }

    /// Bring L0 to its trigger, with no pass run on the way: the step a flush
    /// leaves to the next write is taken back.
    fn fill_top(&mut self) {
        while self.version().l0_count() < TRIGGER {
            self.db.engine().owed.store(0, Ordering::Release);
            self.write().unwrap();
            self.db.flush().unwrap();
        }
    }

    fn step(&self) -> CompactionOutcome {
        self.db.compact_step().unwrap()
    }

    /// Level 1 over its target with L0 below its trigger, and level 2 holding
    /// something.
    fn level_one_due(&mut self) {
        while self.size(1) <= TARGET || self.size(2) < 2 * TARGET || self.version().l0_count() > 0 {
            self.fill_top();
            assert_eq!(self.step(), CompactionOutcome::DidWork);
            while self.size(1) > 2 * TARGET {
                assert_eq!(self.step(), CompactionOutcome::DidWork);
            }
        }
    }
}

/// Writes come as fast as passes end, so L0 is due before every one of them.
/// Every level keeps within twice its target and what one pass brings it.
#[test]
fn every_level_stays_bounded_when_level_zero_is_always_due() {
    let mut load = Load::open(options());
    for round in 0..400 {
        load.fill_top();
        let top = load.size(0);
        assert_eq!(load.step(), CompactionOutcome::DidWork, "round {round}");
        // A merge writes its tables' indexes and filters anew, so a level is
        // not the exact sum of what went into it: a quarter is room enough.
        for (level, brings) in [(1, top), (2, TABLE)] {
            let target = TARGET * 4u64.pow(level as u32 - 1);
            let (size, bound) = (load.size(level), (2 * target + brings) * 5 / 4);
            assert!(
                size <= bound,
                "round {round}: level {level} holds {size} bytes, over {bound}"
            );
        }
    }
    assert!(load.size(3) > 0, "the load never got past level 2");
}

/// Another worker merges L0 while level 1 is over its target: this one works
/// on level 1 instead of going back to sleep.
#[test]
fn a_pass_goes_past_a_level_another_pass_is_on() {
    let mut load = Load::open(options());
    load.level_one_due();
    load.fill_top();
    let before = load.version();
    let claims = &load.db.engine().compaction_claims;
    let other = claims.tables(before.levels[0].clone()).expect("free");

    assert_eq!(load.step(), CompactionOutcome::DidWork);
    assert!(load.size(1) < before.level_size(1));
    assert_eq!(load.version().l0_count(), TRIGGER, "the held tables stay");
    drop(other);
    assert!(claims.is_idle());
}

/// Another pass holds the tables below the first table of level 1: this one
/// takes a table that is free, with everything below it free.
#[test]
fn a_table_whose_overlap_is_taken_is_passed_over() {
    let mut load = Load::open(options());
    load.level_one_due();
    let before = load.version();
    let first = &before.levels[1][0];
    let below = find_overlapping(
        &before.levels[2],
        &first.meta.smallest_key,
        &first.meta.largest_key,
    );
    assert!(!below.is_empty(), "nothing to hold");
    let claims = &load.db.engine().compaction_claims;
    let other = claims.tables(below.clone()).expect("free");

    assert_eq!(load.step(), CompactionOutcome::DidWork);
    let after = load.version();
    assert!(after.level_size(1) < before.level_size(1));
    assert!(claims::all_live(
        &after.levels[1],
        std::slice::from_ref(first)
    ));
    assert!(claims::all_live(&after.levels[2], &below));
    drop(other);
    assert!(claims.is_idle());
}

/// Another pass takes the table this one picked before it has claimed it. The
/// level has others, so this one takes another and does not go back to sleep.
#[test]
fn a_pass_beaten_to_a_table_takes_another() {
    let mut load = Load::open(options());
    load.level_one_due();
    let before = load.version();
    let picked = pick::cheapest(&before.levels[1], &before.levels[2]).expect("nothing is held");
    let picked = Arc::clone(picked.table);
    let taken = Arc::clone(&picked);
    AFTER_PICK.with(|hook| {
        *hook.borrow_mut() = Some(Box::new(move || {
            taken.claimed.store(true, Ordering::Release);
        }));
    });

    assert_eq!(load.step(), CompactionOutcome::DidWork);
    let after = load.version();
    assert!(after.level_size(1) < before.level_size(1));
    assert!(claims::all_live(
        &after.levels[1],
        std::slice::from_ref(&picked)
    ));
    picked.claimed.store(false, Ordering::Release);
}

/// A pass picked for its deletions is never held back, and what it brings a
/// level that is over twice its target is owed like any other's.
#[test]
fn a_pass_picked_for_its_deletions_is_owed_for() {
    let options = options();
    {
        let mut load = Load::open(options.clone().level_base_bytes(1 << 30));
        while load.size(1) < 5 * TARGET {
            load.fill_top();
            assert_eq!(load.step(), CompactionOutcome::DidWork);
        }
        load.db.close().unwrap();
    }
    let mut load = Load::open(options);
    load.batches = 1 << 32;
    // Deletions that lie inside one table of level 1, so that most of what
    // the pass reads is dead.
    let inside = &load.version().levels[1][3].meta.smallest_key;
    let first = u64::from_be_bytes(inside[..8].try_into().unwrap()) + 1;
    let mut batch = WriteBatch::new();
    for key in first..first + 512 {
        batch.delete(&key.to_be_bytes());
    }
    load.db.write(batch).unwrap();
    load.db.flush().unwrap();
    let engine = load.db.engine();
    let ran = run_level_deletion_pass(
        &engine.versions,
        &engine.sst_dir,
        &engine.cache,
        &engine.options.to_compaction_options(),
        &engine.snapshot_registry,
        &engine.compaction_claims,
    );
    assert_eq!(ran.unwrap(), CompactionOutcome::DidWork);
    assert_eq!(load.version().l0_count(), 0, "the pass was not L0's");

    load.fill_top();
    let held = load.size(1);
    assert!(held > 2 * TARGET);
    assert_eq!(load.step(), CompactionOutcome::DidWork);
    assert_eq!(load.version().l0_count(), TRIGGER, "nothing was owed");
    assert!(load.size(1) < held);
}

/// A database opens with a level 1 twenty times its target, as an older
/// release or other options left it. L0 waits for twice what it brought in,
/// never for the whole excess, and the excess is worked off under writes that
/// never pause.
#[test]
fn a_level_that_opened_too_big_does_not_keep_level_zero_waiting() {
    let options = options();
    {
        let mut load = Load::open(options.clone().level_base_bytes(1 << 30));
        while load.size(1) < 20 * TARGET {
            load.fill_top();
            assert_eq!(load.step(), CompactionOutcome::DidWork);
        }
        load.db.close().unwrap();
    }
    let mut load = Load::open(options);
    load.batches = 1 << 32;
    let (mut held, mut brought, mut rounds) = (u64::MAX, 0, 0);
    // Back within the rule once a pass into level 1 finds it there.
    while held > 2 * TARGET {
        load.fill_top();
        let brings = load.size(0);
        let mut waited = 0;
        loop {
            let holds = load.size(1);
            assert_eq!(load.step(), CompactionOutcome::DidWork);
            if load.version().l0_count() == 0 {
                // Handing on what came in and no more leaves the level as it
                // was, to a table; a quarter is for the rounding of a merge.
                assert!(
                    holds <= 2 * TARGET || holds + brought * 3 / 4 <= held,
                    "round {rounds}: level 1 held {held} bytes, was brought {brought}, and \
                     holds {holds}"
                );
                (held, brought) = (holds, brings);
                break;
            }
            waited += 1;
            assert!(waited <= 30, "round {rounds}: L0 waits for the old excess");
        }
        assert!(rounds > 0 || waited == 0, "nothing was owed at the open");
        rounds += 1;
    }
    assert!(rounds > 5, "the excess was gone at once");
}

/// The tables below L0 are not compressed and L0's are, so a merge into level
/// 1 writes many times what it takes from L0. Level 1 owes what it grew by.
#[test]
fn a_merge_that_grows_what_it_moves_is_owed_in_full() {
    let mut load = Load::open(
        options().compression_per_level(Some(vec![CompressionType::Lz4, CompressionType::None])),
    );
    let mut most = 0;
    for round in 0..200 {
        load.fill_top();
        let (top, held) = (load.size(0), load.size(1));
        assert_eq!(load.step(), CompactionOutcome::DidWork, "round {round}");
        if load.version().l0_count() == 0 {
            most = most.max(load.size(1) - held);
            assert!(most > 3 * top, "the merge did not grow what it moved");
        }
        let (size, bound) = (load.size(1), (2 * TARGET + most) * 5 / 4);
        assert!(
            size <= bound,
            "round {round}: level 1 holds {size} bytes, over {bound}"
        );
    }
}

/// Options for a database whose stopped writes run the passes themselves, a
/// bounded number of them.
fn writers_relieve(stats: &Arc<Statistics>) -> Options {
    options()
        .inline_compaction(true)
        .target_file_size(1024)
        .level0_stop_writes_trigger(TRIGGER)
        .statistics(Some(Arc::clone(stats)))
}

/// What level 1 owes is more passes than a stopped write runs, so its first
/// one takes L0 whatever level 1 owes.
#[test]
fn a_write_that_relieves_its_own_stop_does_not_pay_a_debt_first() {
    let stats = Arc::new(Statistics::new());
    let mut load = Load::open(writers_relieve(&stats));
    let passes = || stats.get_ticker(Ticker::CompactionCount);
    let (mut stops, mut overfull_at_a_stop) = (0, false);
    for round in 0..60 {
        let stopped = load.version().l0_count() >= TRIGGER;
        overfull_at_a_stop |= stopped && load.size(1) > 2 * TARGET;
        stops += usize::from(stopped);
        let before = passes();
        load.write()
            .unwrap_or_else(|err| panic!("round {round}: {err}"));
        // The pass that relieves the stop, and the step the write owes.
        assert!(passes() - before <= 2, "round {round}");
        load.db.flush().unwrap();
    }
    assert!(stops > 1 && overfull_at_a_stop, "no write met the case");
}

/// Another thread merges L0: a second stopped write waits for it. It does not
/// spend its passes on the levels below, and fail once they are gone.
#[test]
fn a_write_whose_stop_another_thread_relieves_waits_for_it() {
    let stats = Arc::new(Statistics::new());
    let mut load = Load::open(writers_relieve(&stats));
    load.level_one_due();
    load.fill_top();
    let claims = &load.db.engine().compaction_claims;
    let other = claims.tables(load.version().levels[0].clone());
    assert!(other.is_some(), "the tables of L0 are free");
    let before = stats.get_ticker(Ticker::CompactionCount);

    let mut batch = WriteBatch::new();
    batch.put(b"stopped", b"");
    let stopped = load.db.write(batch);
    assert!(
        matches!(stopped, Err(crate::Error::WouldBlock(_))),
        "{stopped:?}"
    );
    assert_eq!(stats.get_ticker(Ticker::CompactionCount), before);
    drop(other);
}
