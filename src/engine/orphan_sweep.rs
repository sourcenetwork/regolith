//! Remove SSTables and blob files the manifest does not reference.
//!
//! Every path that deletes a table does so after the manifest stops naming
//! it, and best effort: a crash, a failed unlink, or a compaction that
//! failed after offering its outputs to the manifest can each leave a file
//! that nothing will ever read or delete. Left alone they accumulate
//! without bound, so a writable open removes them.
//!
//! A blob file is swept by the same rule and in the same walk, over its own
//! directory: a separated value is named by a pointer in some table, the
//! manifest names every blob file such a pointer can reach, and a file it
//! does not name is one no pointer this database still holds can name. The
//! two files a value occupies are therefore reclaimed by one rule, not by
//! two.
//!
//! Only ids below the replayed `next_file_id` are candidates. Those were
//! allocated by this database and are not named by the version it just
//! replayed, so nothing can reach them. A file at or above `next_file_id`
//! may belong to an allocation whose manifest record never became durable;
//! it is left in place, and the open moves `next_file_id` past it
//! ([`next_id_past_tables`]), so its id is never handed out again and no
//! later table, log or blob file is written over it. Tables and blob files
//! draw from one id space, so the open takes the highest id either
//! directory kept.
//!
//! The caller holds the exclusive directory lock and only sweeps where
//! that lock excludes other processes ([`crate::env::Capabilities::file_lock`]),
//! so no other writer can be creating one of these files. Removing them
//! is idempotent: a crash part way through leaves a directory the next
//! open sweeps the same way.
//!
//! The directory is walked one entry at a time and each orphan is removed
//! as the walk reaches it, so the sweep holds the version's live ids,
//! which the open holds anyway, and one entry, never the directory.

use std::collections::HashSet;
use std::io;
use std::path::Path;

use super::manifest::Version;
use crate::env::Env;

#[derive(Debug, Default, PartialEq, Eq)]
pub(crate) struct SweepReport {
    pub(crate) files: usize,
    pub(crate) bytes: u64,
    /// The highest id of a file the sweep left in the directory.
    pub(crate) highest_kept: Option<u64>,
}

/// The `next_file_id` an open hands ids out from: past every file in the
/// directory as well as past what the manifest recorded. A file the
/// manifest does not name, left by a crash or by a manifest that lost its
/// tail, is never written over by a table, a log or a blob file that takes
/// its id.
pub(crate) fn next_id_past_tables(next_file_id: u64, highest_table: Option<u64>) -> u64 {
    highest_table.map_or(next_file_id, |id| next_file_id.max(id.saturating_add(1)))
}

/// The kind of file a sweep walks a directory for.
#[derive(Clone, Copy)]
enum Kind {
    /// An SSTable, whose removal renames it aside when a handle still
    /// reads it (`env::open_file_limit`).
    Tables,
    /// A blob file, which `env::open_file_limit` manages for the same
    /// reason it manages a table: a version holds its reader for that
    /// version's lifetime.
    Blobs,
}

impl Kind {
    fn extension(self) -> &'static str {
        match self {
            Kind::Tables => "sst",
            Kind::Blobs => "blob",
        }
    }

    fn describe(self) -> &'static str {
        match self {
            Kind::Tables => "SSTables",
            Kind::Blobs => "blob files",
        }
    }
}

/// The highest id among the tables in `sst_dir`, for an open that does not
/// sweep it. One walk, one entry at a time; a directory that does not exist
/// holds none.
pub(crate) fn highest_table_id(env: &dyn Env, sst_dir: &Path) -> io::Result<Option<u64>> {
    highest_id(env, sst_dir, Kind::Tables)
}

/// The highest id among the blob files in `blob_dir` for an open that does
/// not sweep it: the counterpart of [`highest_table_id`] for the other
/// directory the manifest's id space numbers.
pub(crate) fn highest_blob_file_id(env: &dyn Env, blob_dir: &Path) -> io::Result<Option<u64>> {
    highest_id(env, blob_dir, Kind::Blobs)
}

pub(crate) fn sweep_unreferenced_tables(
    env: &dyn Env,
    sst_dir: &Path,
    version: &Version,
) -> io::Result<SweepReport> {
    let live: HashSet<u64> = version
        .levels
        .iter()
        .flat_map(|level| level.iter().map(|file| file.meta.file_id))
        .collect();
    sweep(env, sst_dir, Kind::Tables, &live, version.next_file_id)
}

/// Remove every blob file in `blob_dir` that `version` does not name.
pub(crate) fn sweep_unreferenced_blob_files(
    env: &dyn Env,
    blob_dir: &Path,
    version: &Version,
) -> io::Result<SweepReport> {
    let live: HashSet<u64> = version
        .blob_files
        .iter()
        .map(|file| file.file_number())
        .collect();
    sweep(env, blob_dir, Kind::Blobs, &live, version.next_file_id)
}

fn highest_id(env: &dyn Env, dir: &Path, kind: Kind) -> io::Result<Option<u64>> {
    if !env.exists(dir) {
        return Ok(None);
    }
    let mut highest = None;
    for entry in env.read_dir(dir)? {
        if let Some(id) = file_id(&entry?.path, kind) {
            highest = highest.max(Some(id));
        }
    }
    Ok(highest)
}

fn sweep(
    env: &dyn Env,
    dir: &Path,
    kind: Kind,
    live: &HashSet<u64>,
    next_file_id: u64,
) -> io::Result<SweepReport> {
    let mut report = SweepReport::default();
    if !env.exists(dir) {
        return Ok(report);
    }
    for entry in env.read_dir(dir)? {
        let entry = entry?;
        // A file renamed aside on removal while a handle read it (see
        // `env::open_file_limit`): its handles died with the process. Its
        // name still ends in the removed suffix, so `file_id` cannot read
        // an id out of it and the check below would keep it forever.
        let removed = crate::env::is_removed_file(&entry.path);
        if !removed {
            let Some(id) = file_id(&entry.path, kind) else {
                continue;
            };
            if live.contains(&id) || id >= next_file_id {
                report.highest_kept = report.highest_kept.max(Some(id));
                continue;
            }
        }
        let len = env.metadata(&entry.path).map(|m| m.len).unwrap_or(0);
        match env.remove_file(&entry.path) {
            Ok(()) => {
                report.files += 1;
                report.bytes += len;
            }
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => tracing::warn!(
                path = %entry.path.display(),
                error = %e,
                "could not remove an unreferenced {}",
                kind.describe()
            ),
        }
    }

    if report.files > 0 {
        env.sync_dir(dir)?;
        tracing::warn!(
            files = report.files,
            bytes = report.bytes,
            dir = %dir.display(),
            "removed {} the manifest does not reference",
            kind.describe()
        );
    }
    Ok(report)
}

fn file_id(path: &Path, kind: Kind) -> Option<u64> {
    match kind {
        Kind::Blobs => crate::engine::blob::blob_file_number(path.file_name()?.to_str()?),
        Kind::Tables => {
            if path.extension()? != kind.extension() {
                return None;
            }
            path.file_stem()?.to_str()?.parse().ok()
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::engine::blob::file::BlobReader;
    use crate::env::std_env;

    fn version_with_next_id(next_file_id: u64) -> Version {
        let mut version = Version::new();
        version.next_file_id = next_file_id;
        version
    }

    /// A version that names the blob file `file_number` in `dir`, the way a
    /// replayed one does.
    fn version_naming_blob_file(dir: &Path, next_file_id: u64, file_number: u64) -> Version {
        let mut version = version_with_next_id(next_file_id);
        let file = BlobReader::open_in(&*std_env(), dir, file_number, None).unwrap();
        version.add_blob_file(file);
        version
    }

    fn touch(dir: &Path, name: &str, len: usize) {
        std::fs::write(dir.join(name), vec![0u8; len]).unwrap();
    }

    #[test]
    fn removes_unreferenced_tables_below_the_next_file_id() {
        let dir = tempfile::tempdir().unwrap();
        touch(dir.path(), "000003.sst", 10);
        touch(dir.path(), "000007.sst", 20);
        let report =
            sweep_unreferenced_tables(&*std_env(), dir.path(), &version_with_next_id(10)).unwrap();
        assert_eq!(
            report,
            SweepReport {
                files: 2,
                bytes: 30,
                highest_kept: None,
            }
        );
        assert!(!dir.path().join("000003.sst").exists());
        assert!(!dir.path().join("000007.sst").exists());
    }

    #[test]
    fn keeps_ids_at_or_above_the_next_file_id() {
        let dir = tempfile::tempdir().unwrap();
        touch(dir.path(), "000010.sst", 1);
        touch(dir.path(), "000042.sst", 1);
        let report =
            sweep_unreferenced_tables(&*std_env(), dir.path(), &version_with_next_id(10)).unwrap();
        assert_eq!(report.files, 0);
        assert!(dir.path().join("000010.sst").exists());
        assert!(dir.path().join("000042.sst").exists());
    }

    #[test]
    fn removes_tables_renamed_aside_on_removal() {
        let dir = tempfile::tempdir().unwrap();
        touch(dir.path(), "000003.sst.removed-17", 10);
        touch(dir.path(), "000004.sst", 1);
        let report =
            sweep_unreferenced_tables(&*std_env(), dir.path(), &version_with_next_id(4)).unwrap();
        assert_eq!(report.files, 1);
        assert!(!dir.path().join("000003.sst.removed-17").exists());
        assert!(dir.path().join("000004.sst").exists());
    }

    /// A blob file's removal renames it aside for the same reason a table's
    /// does, so both sweeps have to reclaim one their handles outlived.
    #[test]
    fn removes_blob_files_renamed_aside_on_removal() {
        let dir = tempfile::tempdir().unwrap();
        touch(dir.path(), "000003.blob.removed-17", 10);
        touch(dir.path(), "000004.blob", 1);
        let report =
            sweep_unreferenced_blob_files(&*std_env(), dir.path(), &version_with_next_id(4))
                .unwrap();
        assert_eq!(report.files, 1);
        assert!(!dir.path().join("000003.blob.removed-17").exists());
        assert!(dir.path().join("000004.blob").exists());
    }

    #[test]
    fn ignores_files_that_are_not_tables() {
        let dir = tempfile::tempdir().unwrap();
        touch(dir.path(), "000001.tmp", 1);
        touch(dir.path(), "notes.sst", 1);
        touch(dir.path(), "LOCK", 0);
        let report =
            sweep_unreferenced_tables(&*std_env(), dir.path(), &version_with_next_id(10)).unwrap();
        assert_eq!(report.files, 0);
        for name in ["000001.tmp", "notes.sst", "LOCK"] {
            assert!(dir.path().join(name).exists(), "{name} removed");
        }
    }

    /// The sweep reports the highest table it kept, and the open's next id
    /// moves past it; with none kept, the manifest's next id stands.
    #[test]
    fn the_next_id_moves_past_every_table_left_in_the_directory() {
        let dir = tempfile::tempdir().unwrap();
        touch(dir.path(), "000003.sst", 0);
        touch(dir.path(), "000042.sst", 1);
        touch(dir.path(), "000007.tmp", 1);
        let report =
            sweep_unreferenced_tables(&*std_env(), dir.path(), &version_with_next_id(10)).unwrap();
        assert_eq!(report.highest_kept, Some(42));
        assert_eq!(next_id_past_tables(10, report.highest_kept), 43);
        assert_eq!(next_id_past_tables(10, None), 10);
        assert_eq!(next_id_past_tables(50, Some(42)), 50);

        assert_eq!(highest_table_id(&*std_env(), dir.path()).unwrap(), Some(42));
        assert_eq!(
            highest_table_id(&*std_env(), &dir.path().join("none")).unwrap(),
            None
        );
    }

    #[test]
    fn a_missing_directory_sweeps_nothing() {
        let dir = tempfile::tempdir().unwrap();
        let report = sweep_unreferenced_tables(
            &*std_env(),
            &dir.path().join("sst"),
            &version_with_next_id(10),
        )
        .unwrap();
        assert_eq!(report, SweepReport::default());
    }

    /// A blob file the manifest does not name is swept exactly as a table
    /// is, and a file it names is kept: a live version's pointers may name a
    /// record in it, so its bytes must survive the open.
    #[test]
    fn sweeps_unreferenced_blob_files_and_keeps_named_ones() {
        let dir = tempfile::tempdir().unwrap();
        touch(dir.path(), "000003.blob", 40);
        touch(dir.path(), "000005.blob", 60);
        touch(dir.path(), "000006.blob", 1);
        let version = version_naming_blob_file(dir.path(), 10, 6);
        let report = sweep_unreferenced_blob_files(&*std_env(), dir.path(), &version).unwrap();
        assert_eq!(
            report,
            SweepReport {
                files: 2,
                bytes: 100,
                highest_kept: Some(6),
            }
        );
        assert!(!dir.path().join("000003.blob").exists());
        assert!(!dir.path().join("000005.blob").exists());
        assert!(
            dir.path().join("000006.blob").exists(),
            "a blob file the version names was swept"
        );
    }

    /// A blob file whose manifest record never became durable is left where
    /// the next allocation cannot write over it.
    #[test]
    fn keeps_blob_file_ids_at_or_above_the_next_file_id() {
        let dir = tempfile::tempdir().unwrap();
        touch(dir.path(), "000010.blob", 1);
        touch(dir.path(), "000099.blob", 1);
        let report =
            sweep_unreferenced_blob_files(&*std_env(), dir.path(), &version_with_next_id(10))
                .unwrap();
        assert_eq!(
            report,
            SweepReport {
                files: 0,
                bytes: 0,
                highest_kept: Some(99),
            }
        );
        assert_eq!(
            highest_blob_file_id(&*std_env(), dir.path()).unwrap(),
            Some(99)
        );
        assert_eq!(next_id_past_tables(10, report.highest_kept), 100);
    }

    /// Each sweep walks its own directory for its own extension, so neither
    /// can remove the other's files.
    #[test]
    fn neither_sweep_removes_the_other_kind_of_file() {
        let dir = tempfile::tempdir().unwrap();
        touch(dir.path(), "000003.blob", 1);
        touch(dir.path(), "000004.sst", 1);
        let version = version_with_next_id(10);
        let tables = sweep_unreferenced_tables(&*std_env(), dir.path(), &version).unwrap();
        let blobs = sweep_unreferenced_blob_files(&*std_env(), dir.path(), &version).unwrap();
        assert_eq!((tables.files, blobs.files), (1, 1));
        assert!(!dir.path().join("000003.blob").exists());
        assert!(!dir.path().join("000004.sst").exists());
    }
}
