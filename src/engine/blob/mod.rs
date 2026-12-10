//! Value separation: the blob files large values live in, the pointers the
//! tree keeps in their place, and the sweeper that reclaims a file's space
//! once nothing live can read it.
//!
//! # The mechanism
//!
//! A `put` whose value is at least [`crate::Options::value_separation_threshold`]
//! bytes is appended to a blob file and the tree stores a
//! [`pointer::BlobPointer`] instead of the value. Everything downstream of
//! that choice sees an ordinary small value: the commit fast paths, the
//! merge folding, recovery, the transaction conflict rules and the
//! iterator all carry the pointer through unread. It is resolved at the
//! one place where a resolved value is handed to a caller, so `get`,
//! `get_slice`, `has`, `get_size`, the merge chain and every iterator
//! agree by construction rather than by four copies of the same rule.
//!
//! Compaction moves pointers, not values. A compaction that rewrites a
//! table copies the pointer bytes, which is why the bytes written to
//! compact a separated value do not grow with the value.
//!
//! # Why a file per file
//!
//! Blob files are [`Version`](super::manifest::Version) members with the
//! same lifetime rules as the SSTables already there, so the machinery
//! that already protects a live reader from a concurrent compaction, that
//! already removes what the manifest does not name at open, and that is
//! already model-checked, protects blob files too. A single global log
//! would need a second durable index of its own and a second set of rules
//! about when a record in it may be dropped, and a snapshot would have to
//! pin positions in it rather than pinning whole files.
//!
//! # Durability
//!
//! A pointer never travels in the write-ahead log. The log and the memtable
//! hold each value in full, exactly as they do with separation off; the
//! pointer is minted where the value leaves the memtable, in the flush
//! (`src/engine/flush.rs`). So a crash before a flush loses nothing but a
//! memtable, which the log replays as the values it recorded.
//!
//! The flush then orders three things: it appends each separated value to a
//! blob file and syncs that file (`Separation::finish`), and only then
//! publishes, in one MANIFEST batch, both the blob files it filled and the
//! table whose entries are the pointers into them. A version therefore
//! never names a table whose pointers have no file, and never names a file
//! whose bytes are not durable. A crash before that batch leaves blob
//! records no table points at; the open-time sweep removes them.
//!
//! # What the caller must uphold
//!
//! Value separation is off in every profile until a workload measures it
//! on. It is transparent when on: every read API returns the same bytes
//! whether a value was separated or not, and a database written with it
//! off is read correctly with it on. A database whose blob files are
//! damaged reports [`crate::Error::Corruption`]; it never returns another
//! key's bytes as a value.

// Every part of this module is reachable from the engine. The flush path
// appends separated values through `separation`, `manifest` names the files
// it finishes and reopens a reader for each on replay, `orphan_sweep` removes
// the ones it does not name, and `resolve` is where every read that hands a
// value body to a caller turns a pointer back into bytes.
//
// The sweeper that rewrites a blob file holding dead bytes is the one part
// with no producer yet: it is what walks a file, what bounds a file's size
// and what names the file it writes. The items it reaches for say so where
// they stand, and the allow goes with the commit that adds it.

use std::path::{Path, PathBuf};

pub(crate) mod file;
pub(crate) mod pointer;

pub(crate) mod record;
pub(crate) mod resolve;
pub(crate) mod separation;
pub(crate) mod write;

/// Bytes of the body a separated value leaves in the tree: the format
/// version, three 8-byte numbers, and a 4-byte checksum over the first 25.
pub(crate) const BLOB_POINTER_LEN: usize = 29;

/// Lower bound on a blob file's size. A file smaller than this would be
/// sealed by nearly every workload before it held enough records to make
/// a sequential scan worth it.
// No caller yet: it bounds a file the sweeper writes, which is not wired.
// Remove this allow with the commit that adds the sweeper.
#[allow(dead_code)]
pub(crate) const MIN_BLOB_FILE_SIZE: u64 = 1024 * 1024;

/// Name of a blob file inside the database's blob directory.
pub(crate) fn blob_filename(file_number: u64) -> String {
    format!("{file_number:06}.blob")
}

/// The directory a database's blob files live in, given its SSTable
/// directory: `blobs` beside `sst`, both under the database directory.
///
/// Siblings rather than one mixed directory, because the two are walked by
/// two sweeps with two rules and a `sst` file and a `blob` file are never
/// opened by the same reader.
pub(crate) fn blob_dir_for(sst_dir: &Path) -> PathBuf {
    match sst_dir.parent() {
        Some(db_dir) => db_dir.join("blobs"),
        None => sst_dir.join("blobs"),
    }
}

/// The file number `name` names, or `None` when it is not a blob file.
// Named by the sweeper's walk of the blob directory, which is not wired.
// `orphan_sweep` parses the same names off the entries it removes; this is
// the shape the sweeper's own walk wants. Remove the allow with it.
#[allow(dead_code)]
pub(crate) fn blob_file_number(name: &str) -> Option<u64> {
    name.strip_suffix(".blob")?.parse().ok()
}

/// An error about the bytes in a blob file or in a pointer.
///
/// Corrupt rather than `io::ErrorKind::InvalidData`, because a caller that
/// reads a damaged value must not confuse it with a disk that refused a
/// read: the first says the database's bytes are wrong and nothing will
/// retry, the second says the host failed a read and a retry may work.
pub(crate) fn corrupt(message: impl Into<String>) -> std::io::Error {
    std::io::Error::new(std::io::ErrorKind::InvalidData, message.into())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn file_names_round_trip() {
        assert_eq!(blob_filename(7), "000007.blob");
        assert_eq!(blob_file_number("000007.blob"), Some(7));
        assert_eq!(blob_file_number("000007.sst"), None);
        assert_eq!(blob_file_number("000007"), None);
        assert_eq!(blob_file_number("liveliness.blob"), None);
    }
}
