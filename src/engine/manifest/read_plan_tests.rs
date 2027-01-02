//! The read plan a version keeps for iterators, after every kind of edit.

use tempfile::TempDir;

use super::*;
use crate::engine::internal_key::{VALUE_TYPE_VALUE, encode_internal_key};
use crate::engine::sstable::SsTableWriter;
use crate::options::CompressionType;

struct Fixture {
    _dir: TempDir,
    db_dir: PathBuf,
    sst_dir: PathBuf,
}

impl Fixture {
    fn new() -> Self {
        let dir = TempDir::new().unwrap();
        let db_dir = dir.path().to_path_buf();
        let sst_dir = db_dir.join("sst");
        std::fs::create_dir_all(&sst_dir).unwrap();
        Self {
            _dir: dir,
            db_dir,
            sst_dir,
        }
    }

    fn open(&self) -> VersionSet {
        VersionSet::open(&self.db_dir, &self.sst_dir).unwrap()
    }

    /// A table with a value at each of `points`, and a delete of
    /// `[start, end)` when one is given.
    fn table(&self, id: u64, points: &[&[u8]], delete: Option<(&[u8], &[u8])>) -> Arc<LiveSst> {
        let path = self.sst_dir.join(sst_filename(id));
        let mut writer =
            SsTableWriter::new(&path, 4096, 10, CompressionType::None, None, false, 4096).unwrap();
        for key in points {
            writer
                .add(&encode_internal_key(key, id, VALUE_TYPE_VALUE), b"v")
                .unwrap();
        }
        if let Some((start, end)) = delete {
            writer.add_range_tombstone(start, end, id);
        }
        let summary = writer.finish().unwrap().unwrap();
        LiveSst::new(
            SsTableMeta {
                file_id: id,
                smallest_key: summary.smallest_user_key,
                largest_key: summary.largest_user_key,
                file_size: std::fs::metadata(&path).unwrap().len(),
                num_entries: summary.num_entries,
                global_seq: None,
                deletions: None,
                blob_files: Vec::new(),
            },
            Arc::new(SsTableReader::open(&path, id).unwrap()),
            summary.newest_seq,
        )
    }

    /// L0 holds a table of values and one of both kinds. L2 holds a table of
    /// values, then one holding a range delete alone.
    fn filled(&self) -> VersionSet {
        let mut versions = self.open();
        let add = |level, file| VersionEdit::AddFile { level, file };
        versions
            .apply(&[
                VersionEdit::SetLastSeq(100),
                add(0, self.table(1, &[b"a", b"c"], None)),
                add(0, self.table(2, &[b"b"], Some((b"d", b"f")))),
                add(2, self.table(3, &[b"a", b"k"], None)),
                add(2, self.table(4, &[], Some((b"m", b"p")))),
            ])
            .unwrap();
        versions
    }
}

fn ids(files: &[Arc<LiveSst>]) -> Vec<u64> {
    files.iter().map(|file| file.meta.file_id).collect()
}

/// The planned tables of `level`: those with points, those with tombstones.
fn planned(version: &Version, level: usize) -> (Vec<u64>, Vec<u64>) {
    let plan = &version.plan[level];
    (ids(&plan.points), ids(&plan.tombstoned))
}

fn is_untouched(before: &Version, after: &Version, level: usize) -> bool {
    let (before, after) = (&before.plan[level], &after.plan[level]);
    Arc::ptr_eq(&before.points, &after.points) && Arc::ptr_eq(&before.tombstoned, &after.tombstoned)
}

#[test]
fn an_added_table_is_planned_and_leaves_the_other_levels_alone() {
    let fixture = Fixture::new();
    let mut versions = fixture.filled();
    let before = versions.current();
    assert_eq!(planned(&before, 0), (vec![1, 2], vec![2]));
    assert_eq!(planned(&before, 2), (vec![3], vec![4]));

    let file = fixture.table(5, &[b"q"], None);
    versions
        .apply(&[VersionEdit::AddFile { level: 2, file }])
        .unwrap();

    let after = versions.current();
    assert_eq!(planned(&after, 2), (vec![3, 5], vec![4]));
    assert!(is_untouched(&before, &after, 0));
}

#[test]
fn a_removed_table_leaves_the_plan_of_its_level_only() {
    let fixture = Fixture::new();
    let mut versions = fixture.filled();
    let before = versions.current();

    let remove = VersionEdit::RemoveFile {
        level: 0,
        file_id: 2,
    };
    versions.apply(&[remove]).unwrap();

    let after = versions.current();
    assert_eq!(planned(&after, 0), (vec![1], vec![]));
    assert!(is_untouched(&before, &after, 2));
}

#[test]
fn a_counted_table_is_swapped_in_the_plan_and_no_tombstone_is_touched() {
    let fixture = Fixture::new();
    let mut versions = fixture.filled();
    let before = versions.current();

    let count = |level, file_id| VersionEdit::CountFile {
        level,
        file_id,
        deletions: Deletions::default(),
    };
    versions.apply(&[count(2, 3)]).unwrap();

    let after = versions.current();
    assert!(after.plan_is_current());
    assert!(after.plan[2].points[0].meta.deletions.is_some());
    assert!(Arc::ptr_eq(
        &before.plan[2].tombstoned,
        &after.plan[2].tombstoned
    ));
    assert!(is_untouched(&before, &after, 0));

    // The table of both kinds stands in both lists.
    versions.apply(&[count(0, 2)]).unwrap();
    let after = versions.current();
    assert!(after.plan_is_current());
    assert!(after.plan[0].tombstoned[0].meta.deletions.is_some());
}

#[test]
fn a_reset_empties_the_plan() {
    let fixture = Fixture::new();
    let mut versions = fixture.filled();

    let reset = VersionEdit::Reset {
        next_file_id: 9,
        min_wal_id: 9,
    };
    versions.apply(&[reset]).unwrap();

    let after = versions.current();
    assert!(after.plan_is_current());
    assert!((0..MAX_LEVELS).all(|level| planned(&after, level) == (vec![], vec![])));
}

#[test]
fn a_replayed_manifest_plans_what_was_planned_before_it_closed() {
    let fixture = Fixture::new();
    let versions = fixture.filled();
    let before: Vec<_> = (0..MAX_LEVELS)
        .map(|level| planned(&versions.current(), level))
        .collect();
    drop(versions);

    let after = fixture.open().current();
    assert!(after.plan_is_current());
    for (level, plan) in before.iter().enumerate() {
        assert_eq!(&planned(&after, level), plan, "level {level}");
    }
}
