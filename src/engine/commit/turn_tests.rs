//! The rotation check's byte accounting: folds are counted once, so a
//! memtable whose entries and folds together are below `write_buffer_size`
//! does not send every write through the drain-first check.

use std::num::NonZeroUsize;
use std::sync::Arc;

use tempfile::TempDir;

use crate::column_family::{DEFAULT_CF_ID, prefix_key};
use crate::engine::DurabilityMode;
use crate::{MergeOperator, WriteBatchOp};

use super::super::{EngineOptions, RegolithEngine};

/// Returns a fixed 256-byte value, so the fold bytes are large relative to
/// the entry that made them and a few hot keys fill a measurable share of
/// the buffer.
struct FixedFold;

impl MergeOperator for FixedFold {
    fn name(&self) -> &'static str {
        "fixed-fold"
    }

    fn full_merge(&self, _: &[u8], _: Option<&[u8]>, _: &[&[u8]]) -> Option<Vec<u8>> {
        Some(vec![0xab; 256])
    }

    fn partial_merge(&self, _: &[u8], _: &[u8], _: &[u8]) -> Option<Vec<u8>> {
        Some(vec![0xab; 256])
    }
}

const WBS: usize = 64 * 1024;

fn open(dir: &TempDir) -> Arc<RegolithEngine> {
    RegolithEngine::open(
        dir.path(),
        EngineOptions {
            write_buffer_size: WBS,
            arena_profile: crate::options::ArenaProfile::EMBEDDED,
            merge_operator: Some(Arc::new(FixedFold)),
            memtable_merge_fold: NonZeroUsize::new(2),
            max_background_compactions: 0,
            ..EngineOptions::default()
        },
    )
    .unwrap()
}

fn prefixed(name: &[u8]) -> Vec<u8> {
    prefix_key(DEFAULT_CF_ID, name)
}

fn merge(engine: &RegolithEngine, key: Vec<u8>, operand: u8) {
    engine
        .apply_batch(
            vec![WriteBatchOp::Merge {
                key,
                operand: vec![operand; 8],
            }],
            DurabilityMode::Eventual,
            false,
        )
        .expect("merge");
}

fn put(engine: &RegolithEngine, key: Vec<u8>, value: Vec<u8>) {
    engine
        .apply_batch(
            vec![WriteBatchOp::Put { key, value }],
            DurabilityMode::Eventual,
            false,
        )
        .expect("put");
}

#[test]
fn writes_below_the_entry_plus_fold_threshold_do_not_repeat_the_rotation_check() {
    let dir = TempDir::new().unwrap();
    let engine = open(&dir);
    let active_before = Arc::clone(&engine.view.load().active);

    // Record enough folds to make the double count visible: a quarter of the
    // buffer is far more than one correction's worth.
    let mut hot = 0u32;
    while engine.view.load().active.fold_bytes() < WBS / 4 {
        let key = prefixed(format!("h{hot}").as_bytes());
        merge(&engine, key.clone(), 1);
        merge(&engine, key.clone(), 2);
        assert!(
            engine.get(&key, engine.snapshot_seq()).unwrap().is_some(),
            "the hot key must fold on its read"
        );
        hot += 1;
        assert!(hot < 1000, "the fixture never reached its fold budget");
    }
    let folds = engine.view.load().active.fold_bytes();
    assert!((WBS / 4..WBS / 2).contains(&folds), "folds {folds}");

    // Fill entries into [wbs - 2F, wbs - F), with room left for the small
    // writes measured below, and stop once the pipeline's upper bound says
    // the next write's turn is due for a correction.
    let target = WBS - folds - 4096;
    let mut fill = 0u32;
    while {
        let active = Arc::clone(&engine.view.load().active);
        let entries = active.entries_bytes();
        let due = engine
            .pipeline_state()
            .unwrap()
            .after
            .mem_used
            .saturating_add(folds)
            >= WBS;
        !due && entries < target
    } {
        put(
            &engine,
            prefixed(format!("f{fill}").as_bytes()),
            vec![7u8; 512],
        );
        fill += 1;
        assert!(fill < 1000, "the fixture never filled the entry window");
    }
    let entries = engine.view.load().active.entries_bytes();
    let mem_used = engine.pipeline_state().unwrap().after.mem_used;
    assert!(
        entries >= WBS - 2 * folds && entries < WBS - folds,
        "entries {entries} must sit in [wbs-2F, wbs-F) for wbs {WBS} and folds {folds}"
    );
    assert!(
        mem_used.saturating_add(folds) >= WBS,
        "the first measured write must find the rotation check due: {mem_used} + {folds}"
    );

    // A handful of writes that keep entries + folds below the write buffer
    // size. Only the first may run the check, to correct the upper bound;
    // the rest must not pay the drain again.
    let baseline = engine.rotation_checks();
    for i in 0..8 {
        put(&engine, prefixed(format!("p{i}").as_bytes()), vec![1u8; 1]);
    }
    let checks = engine.rotation_checks() - baseline;
    assert_eq!(
        checks, 1,
        "only the first write may run the rotation check; {checks} ran"
    );
    assert!(
        Arc::ptr_eq(&active_before, &engine.view.load().active),
        "the memtable must not have rotated: entries {entries} + folds {folds} < {WBS}"
    );
}
