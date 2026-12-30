//! Tables with the metadata a test gives them, for tests of what picks and
//! claims tables, which read nothing else of them.

use std::sync::Arc;

use tempfile::TempDir;

use super::LiveSst;
use crate::engine::internal_key::{VALUE_TYPE_VALUE, encode_internal_key};
use crate::engine::sstable::{SsTableMeta, SsTableReader, SsTableWriter};
use crate::options::CompressionType;

/// A table recorded as holding `first..=last` in `file_size` bytes.
pub(super) fn table(
    dir: &TempDir,
    file_id: u64,
    first: &str,
    last: &str,
    file_size: u64,
) -> Arc<LiveSst> {
    let path = dir.path().join(format!("{file_id}.sst"));
    let mut writer =
        SsTableWriter::new(&path, 4096, 10, CompressionType::None, None, false, 4096).unwrap();
    writer
        .add(&encode_internal_key(b"k", 1, VALUE_TYPE_VALUE), b"v")
        .unwrap();
    writer.finish().unwrap().unwrap();
    LiveSst::new(
        SsTableMeta {
            file_id,
            smallest_key: first.as_bytes().to_vec(),
            largest_key: last.as_bytes().to_vec(),
            file_size,
            num_entries: 1,
            global_seq: None,
            deletions: None,
        },
        Arc::new(SsTableReader::open(&path, file_id).unwrap()),
        1,
    )
}
