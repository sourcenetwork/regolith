//! The range tombstones a scan honours, read where they already are.

use std::sync::Arc;

use super::manifest::{Version, covering};
use super::memtable::MemTable;
use super::range_tombstone::RangeTombstoneSet;
use super::sstable::LiveSst;

/// Every range tombstone of a scan's sources. The tables' are shared with
/// their readers, so an open copies only what the memtables hold.
pub(crate) struct ScanTombstones {
    memtables: RangeTombstoneSet,
    /// The tables of L0, whose ranges overlap in any way.
    young: Option<Arc<[Arc<LiveSst>]>>,
    /// The tables of each deeper level that has any.
    runs: Vec<Arc<[Arc<LiveSst>]>>,
}

impl ScanTombstones {
    pub(crate) fn new(active: &MemTable, frozen: &[Arc<MemTable>], version: &Version) -> Self {
        let mut buffered = Vec::new();
        for memtable in frozen.iter().map(Arc::as_ref).chain([active]) {
            if memtable.has_range_tombstones() {
                buffered.extend(memtable.clone_range_tombstones());
            }
        }
        let mut levels = version.plan.iter().map(|plan| &plan.tombstoned);
        let young = levels.next().filter(|files| !files.is_empty()).cloned();
        Self {
            memtables: RangeTombstoneSet::from_vec(buffered),
            young,
            runs: levels.filter(|files| !files.is_empty()).cloned().collect(),
        }
    }

    #[inline]
    pub(crate) fn is_empty(&self) -> bool {
        self.memtables.is_empty() && self.young.is_none() && self.runs.is_empty()
    }

    /// The largest `seq` of a range tombstone that covers `user_key` and is
    /// visible at `snapshot_seq`, 0 when none is.
    pub(crate) fn max_covering_seq(&self, user_key: &[u8], snapshot_seq: u64) -> u64 {
        let young = self.young.iter().flat_map(|files| files.iter());
        let older = self.runs.iter().flat_map(|files| covering(files, user_key));
        young
            .chain(older)
            .map(|file| {
                file.reader
                    .covering_range_tombstone_seq(user_key, snapshot_seq)
            })
            .fold(
                self.memtables.max_covering_seq(user_key, snapshot_seq),
                u64::max,
            )
    }
}
