//! Shared by the value-separation crash and power-loss tests. Included with
//! `#[path = "common/vsep.rs"] mod vsep;` so only these binaries compile it.
#![allow(dead_code)]

use std::collections::BTreeSet;
use std::path::Path;
use std::time::Duration;

use regolith::{Db, DurabilityMode, Options};
use tempfile::TempDir;

use crate::common::fault::{
    self, Acks, ChildOutcome, ChildSpec, CrashRun, CutPoint, DieKind, History, Journal, OpKind,
    OpValue, Phase, PowerLossOptions, PowerLossReport, PrefixReport, Record, TearMode, Trigger,
};

pub const THRESHOLD: usize = 64;
pub const BLOB_FILE_SIZE: u64 = 4096;
pub const WRITE_BUFFER: usize = 8 * 1024;
pub const OPS: usize = 240;
/// The ops the inline-then-separating child writes; earlier ones are written by the parent with separation off.
pub const TAIL_START: usize = 120;
pub const TIMEOUT: Duration = Duration::from_secs(180);
pub const WORKLOAD: &str = "vsep_workload";
pub const TAIL: &str = "vsep_tail";
pub const COMPACT: &str = "vsep_compact";
pub const TEARS: [TearMode; 4] = [
    TearMode::Truncate,
    TearMode::Zero,
    TearMode::Garbage,
    TearMode::TornSector,
];
const NO_AUTO: usize = 1_000_000;

// ---- options -----------------------------------------------------------------------------

/// Separation on; reads resolve, so these tests assert on values.
pub fn on(options: Options) -> Options {
    options.value_separation(true)
}

pub fn separating(options: Options) -> Options {
    on(options)
        .value_separation_threshold(THRESHOLD)
        .blob_file_size(BLOB_FILE_SIZE)
}

/// What a parent reopens with: separation on, default background work.
pub fn reopen_options() -> Options {
    separating(Options::default().write_buffer_size(WRITE_BUFFER))
}

/// Separation off, as a database written before the feature existed is opened.
pub fn off_options() -> Options {
    Options::default().write_buffer_size(WRITE_BUFFER)
}

/// No automatic compaction, so `compact_range` is the only compaction in a run.
pub fn manual_options() -> Options {
    reopen_options()
        .durability(DurabilityMode::Immediate)
        .l0_compaction_trigger(NO_AUTO)
        .level0_slowdown_writes_trigger(NO_AUTO)
        .level0_stop_writes_trigger(NO_AUTO)
}

// ---- the history -------------------------------------------------------------------------

pub fn key(i: usize) -> Vec<u8> {
    format!("key_{i:06}").into_bytes()
}

/// Classes by `i % 4`: 300 B, 20 B, 29 B, 1500 B. First byte 0xFF so no value can pass for a pointer (0x01).
pub fn value(i: usize) -> Vec<u8> {
    let len = match i % 4 {
        0 => 300,
        1 => 20,
        2 => 29,
        _ => 1500,
    };
    let mut v = fault::garbage(i as u64, len);
    v[0] = 0xFF;
    v
}

pub fn history() -> History {
    let mut h = History::new();
    for i in 0..OPS {
        if i % 9 == 8 {
            h.delete(key(i - 3));
        } else {
            h.put(key(i), value(i));
        }
    }
    h
}

fn apply(db: &Db, from: usize, to: usize, mut acks: Option<&mut Acks>) {
    let h = history();
    for (i, op) in h.ops().iter().enumerate().take(to).skip(from) {
        match &op.value {
            OpValue::Put(v) => regolith::through_stalls(|| db.put(&op.key, v)).expect("child: put"),
            OpValue::Delete => {
                regolith::through_stalls(|| db.delete(&op.key)).expect("child: delete")
            }
        }
        if let Some(a) = acks.as_mut() {
            a.ack([i as u64]);
        }
    }
}

// ---- the child ---------------------------------------------------------------------------

pub fn spec(phase: &str, db: &Path) -> ChildSpec {
    ChildSpec::new(Phase::Custom(phase.to_string()), db)
        .durability(DurabilityMode::Immediate)
        .write_buffer_size(WRITE_BUFFER)
        .workers(0)
}

/// `fault::child_entrypoint(vsep::dispatch)` in every test file.
pub fn dispatch(spec: &ChildSpec) {
    let name = match &spec.phase {
        Phase::Custom(name) => name.as_str(),
        _ => return fault::builtin_workload(spec),
    };
    match name {
        WORKLOAD | TAIL => {
            let db = Db::open(&spec.db_path, separating(spec.options())).expect("child: open");
            let mut acks = Acks::open(&spec.ack_path);
            let from = if name == TAIL { TAIL_START } else { 0 };
            apply(&db, from, OPS, Some(&mut acks));
            db.close().expect("child: close");
        }
        COMPACT => {
            let db = Db::open(&spec.db_path, manual_options()).expect("child: open");
            db.compact_range(None, None)
                .wait()
                .expect("child: compact_range");
            db.close().expect("child: close");
        }
        other => panic!("unknown vsep phase {other}"),
    }
}

// ---- parent-side preparation (in process, no fault) -----------------------------------------

/// Ops `0..TAIL_START` written with separation OFF, then flushed: inline tables, 29-byte real values among them.
pub fn prepare_inline(db_dir: &Path) {
    let db = Db::open(db_dir, off_options().durability(DurabilityMode::Immediate))
        .expect("prepare: open");
    apply(&db, 0, TAIL_START, None);
    db.flush().expect("prepare: flush");
    db.close().expect("prepare: close");
}

/// Every op written with separation ON, one flush per 40 ops, no compaction: six pointer tables at L0.
pub fn prepare_for_compaction(db_dir: &Path) {
    let db = Db::open(db_dir, manual_options()).expect("prepare: open");
    for from in (0..OPS).step_by(40) {
        apply(&db, from, from + 40, None);
        db.flush().expect("prepare: flush");
    }
    db.close().expect("prepare: close");
}

// ---- cuts, computed from a clean run's journal -------------------------------------------------

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Stage {
    /// The flush's manifest batch is not written.
    Before,
    /// Written, not fsynced: a kill keeps it (page cache), a power cut loses it.
    Written,
    /// Fsynced: durable under both.
    Synced,
}

#[derive(Clone, Debug)]
pub struct Cut {
    pub name: &'static str,
    pub die: DieKind,
    pub needle: &'static str,
    pub nth: u64,
    pub before: bool,
    pub stage: Stage,
    /// File number of the blob file this cut is about (0 for compaction cuts).
    pub blob: u64,
}

impl Cut {
    /// Whether bytes that no sync covers exist here: right after a write, or
    /// right before the sync of a file. A power cut there has to lose some.
    pub fn leaves_unsynced(&self) -> bool {
        match self.die {
            DieKind::Write => !self.before,
            DieKind::Fsync => self.before && self.needle != "/blobs",
            _ => false,
        }
    }

    pub fn trigger(&self) -> Trigger {
        Trigger::Syscall {
            kind: self.die.clone(),
            path_contains: self.needle.to_string(),
            nth: self.nth,
            before: self.before,
        }
    }
    fn op(&self) -> OpKind {
        match self.die {
            DieKind::Write => OpKind::Write,
            DieKind::Fsync => OpKind::Sync,
            DieKind::Open => OpKind::Open,
            DieKind::Truncate => OpKind::Truncate,
        }
    }
}

fn is(r: &Record, op: OpKind) -> bool {
    r.kind == op && r.succeeded()
}
fn has(r: &Record, needle: &str) -> bool {
    r.path.to_string_lossy().contains(needle)
}
/// How many matching calls the shim has counted once record `upto` is done.
fn count(j: &Journal, op: OpKind, needle: &str, upto: u64) -> u64 {
    j.records
        .iter()
        .filter(|r| is(r, op) && r.seq <= upto && has(r, needle))
        .count() as u64
}
fn first<'a>(j: &'a Journal, what: &str, pred: impl Fn(&Record) -> bool) -> &'a Record {
    j.records
        .iter()
        .find(|r| pred(r))
        .unwrap_or_else(|| panic!("the clean run has no {what}\n{j}"))
}
fn creations(j: &Journal) -> Vec<&Record> {
    j.records
        .iter()
        .filter(|r| r.kind == OpKind::Open && r.opened_creating() && has(r, ".blob"))
        .collect()
}

pub fn blob_name(number: u64) -> String {
    format!("{number:06}.blob")
}

pub fn blob_number(j: &Journal, n: usize) -> u64 {
    let c = creations(j);
    let r = c.get(n).unwrap_or_else(|| {
        panic!(
            "the clean run created {} blob files, not {}\n{j}",
            c.len(),
            n + 1
        )
    });
    r.path
        .file_stem()
        .and_then(|s| s.to_str())
        .and_then(|s| s.parse::<u64>().ok())
        .expect("a blob file is named by its number")
}

/// Index of the first blob file created after the first flush's manifest batch was synced.
pub fn second_flush_index(j: &Journal) -> usize {
    let c = creations(j);
    let sync0 = first(j, "sync of the first blob file", |r| {
        is(r, OpKind::Sync) && r.seq > c[0].seq && r.path == c[0].path
    });
    let batch = first(j, "manifest sync after the first blob file", |r| {
        is(r, OpKind::Sync) && r.seq > sync0.seq && has(r, "MANIFEST")
    });
    c.iter()
        .position(|r| r.seq > batch.seq)
        .unwrap_or_else(|| panic!("the clean run has only one flush that separates\n{j}"))
}

/// Every durable step of the flush that writes blob file number `n` (0-based in creation order).
pub fn blob_cuts(j: &Journal, n: usize) -> Vec<Cut> {
    let blob = blob_number(j, n);
    let open = creations(j)[n];
    let writes: Vec<&Record> = j
        .records
        .iter()
        .filter(|r| is(r, OpKind::Write) && r.path == open.path)
        .collect();
    let file_sync = first(j, "sync of the blob file", |r| {
        is(r, OpKind::Sync) && r.seq > open.seq && r.path == open.path
    });
    let dir_sync = first(j, "fsync of the blobs directory", |r| {
        is(r, OpKind::Sync) && r.seq > open.seq && r.path.file_name().is_some_and(|f| f == "blobs")
    });
    let batch_sync = first(j, "manifest sync after the blob file", |r| {
        is(r, OpKind::Sync) && r.seq > file_sync.seq && has(r, "MANIFEST")
    });
    let batch_write = j
        .records
        .iter()
        .rev()
        .find(|r| is(r, OpKind::Write) && r.seq < batch_sync.seq && has(r, "MANIFEST"))
        .expect("the manifest batch has a write");
    let w = |r: &Record| count(j, OpKind::Write, ".blob", r.seq);
    let cut = |name: &'static str,
               die: DieKind,
               needle: &'static str,
               nth: u64,
               before: bool,
               stage: Stage| Cut {
        name,
        die,
        needle,
        nth,
        before,
        stage,
        blob,
    };
    let mut cuts = vec![
        cut(
            "before the blobs dir sync",
            DieKind::Fsync,
            "/blobs",
            count(j, OpKind::Sync, "/blobs", dir_sync.seq),
            true,
            Stage::Before,
        ),
        cut(
            "after the blobs dir sync",
            DieKind::Fsync,
            "/blobs",
            count(j, OpKind::Sync, "/blobs", dir_sync.seq),
            false,
            Stage::Before,
        ),
        cut(
            "after the first blob append, before any sync",
            DieKind::Write,
            ".blob",
            w(writes[0]),
            false,
            Stage::Before,
        ),
        cut(
            "after a middle blob append, before any sync",
            DieKind::Write,
            ".blob",
            w(writes[writes.len() / 2]),
            false,
            Stage::Before,
        ),
        cut(
            "before the last blob append",
            DieKind::Write,
            ".blob",
            w(writes[writes.len() - 1]),
            true,
            Stage::Before,
        ),
        cut(
            "after the last append, before the blob file sync",
            DieKind::Fsync,
            ".blob",
            count(j, OpKind::Sync, ".blob", file_sync.seq),
            true,
            Stage::Before,
        ),
        cut(
            "after the blob file sync, before the manifest batch",
            DieKind::Fsync,
            ".blob",
            count(j, OpKind::Sync, ".blob", file_sync.seq),
            false,
            Stage::Before,
        ),
        cut(
            "before the manifest batch write",
            DieKind::Write,
            "MANIFEST",
            count(j, OpKind::Write, "MANIFEST", batch_write.seq),
            true,
            Stage::Before,
        ),
        cut(
            "after the manifest batch write, before its sync",
            DieKind::Write,
            "MANIFEST",
            count(j, OpKind::Write, "MANIFEST", batch_write.seq),
            false,
            Stage::Written,
        ),
        cut(
            "after the manifest batch sync, before the WAL is removed",
            DieKind::Fsync,
            "MANIFEST",
            count(j, OpKind::Sync, "MANIFEST", batch_sync.seq),
            false,
            Stage::Synced,
        ),
    ];
    let unlink = j
        .records
        .iter()
        .find(|r| r.kind == OpKind::Unlink && r.seq > batch_sync.seq && has(r, "/wal/"));
    let next_wal = unlink.and_then(|u| {
        j.records
            .iter()
            .find(|r| is(r, OpKind::Write) && r.seq > u.seq && has(r, "/wal/"))
    });
    if let Some(next) = next_wal {
        cuts.push(cut(
            "after the WAL is removed",
            DieKind::Write,
            "/wal/",
            count(j, OpKind::Write, "/wal/", next.seq),
            true,
            Stage::Synced,
        ));
    }
    cuts
}

/// Cuts inside the one compaction `COMPACT` runs, over the pointer tables `prepare_for_compaction` left.
pub fn compact_cuts(j: &Journal) -> Vec<Cut> {
    let sst_write = first(j, "sst write", |r| is(r, OpKind::Write) && has(r, ".sst"));
    let sst_sync = first(j, "sst sync", |r| is(r, OpKind::Sync) && has(r, ".sst"));
    let edit_sync = first(j, "manifest sync after the output table", |r| {
        is(r, OpKind::Sync) && r.seq > sst_sync.seq && has(r, "MANIFEST")
    });
    let cut =
        |name: &'static str, die: DieKind, needle: &'static str, nth: u64, before: bool| Cut {
            name,
            die,
            needle,
            nth,
            before,
            stage: Stage::Before,
            blob: 0,
        };
    vec![
        cut(
            "inside the compaction's first table write",
            DieKind::Write,
            ".sst",
            count(j, OpKind::Write, ".sst", sst_write.seq),
            false,
        ),
        cut(
            "before the output table sync",
            DieKind::Fsync,
            ".sst",
            count(j, OpKind::Sync, ".sst", sst_sync.seq),
            true,
        ),
        cut(
            "after the output table sync",
            DieKind::Fsync,
            ".sst",
            count(j, OpKind::Sync, ".sst", sst_sync.seq),
            false,
        ),
        cut(
            "before the compaction's manifest sync",
            DieKind::Fsync,
            "MANIFEST",
            count(j, OpKind::Sync, "MANIFEST", edit_sync.seq),
            true,
        ),
        cut(
            "after the compaction's manifest sync",
            DieKind::Fsync,
            "MANIFEST",
            count(j, OpKind::Sync, "MANIFEST", edit_sync.seq),
            false,
        ),
    ]
}

// ---- running ----------------------------------------------------------------------------

/// A run that is allowed to finish; its journal is the map the cuts are read from.
pub fn clean_run(phase: &str, db_dir: &Path) -> ChildOutcome {
    let out = CrashRun::new(spec(phase, db_dir))
        .trigger(Trigger::None)
        .timeout(TIMEOUT)
        .run();
    out.assert_clean();
    out
}

pub fn clean_journal() -> Journal {
    let tmp = TempDir::new().unwrap();
    clean_run(WORKLOAD, &tmp.path().join("db")).journal
}
pub fn tail_clean_journal() -> Journal {
    let tmp = TempDir::new().unwrap();
    let db = tmp.path().join("db");
    prepare_inline(&db);
    clean_run(TAIL, &db).journal
}
pub fn compact_clean_journal() -> Journal {
    let tmp = TempDir::new().unwrap();
    let db = tmp.path().join("db");
    prepare_for_compaction(&db);
    clean_run(COMPACT, &db).journal
}

/// Fail unless the child died exactly on the call the cut names.
pub fn assert_landed(out: &ChildOutcome, cut: &Cut) {
    out.assert_killed();
    let seen = count(&out.journal, cut.op(), cut.needle, u64::MAX);
    let want = if cut.before { cut.nth - 1 } else { cut.nth };
    assert_eq!(
        seen, want,
        "{}: the child died after {seen} matching calls, expected {want}\n{}",
        cut.name, out.journal
    );
}

/// A run of `phase` cut at `cut`; the caller prepared the directory for `TAIL`/`COMPACT`.
pub fn run_cut(phase: &str, db_dir: &Path, cut: &Cut) -> ChildOutcome {
    let out = CrashRun::new(spec(phase, db_dir))
        .trigger(cut.trigger())
        .timeout(TIMEOUT)
        .run();
    assert_landed(&out, cut);
    if phase == WORKLOAD {
        assert!(
            out.acked_count() > 0,
            "{}: nothing was acknowledged before the cut",
            cut.name
        );
    }
    out
}

pub fn cut_power(
    out: &ChildOutcome,
    cut: &Cut,
    tear: TearMode,
    strict_creates: bool,
) -> PowerLossReport {
    let mut opts = PowerLossOptions::default().tear(tear);
    if strict_creates {
        opts = opts.strict_creates();
    }
    let report =
        fault::simulate_power_loss_with(&out.spec.db_path, &out.journal, CutPoint::End, &opts);
    assert!(
        report.discarded_anything() || !cut.leaves_unsynced(),
        "{}, {tear:?}: the power cut lost nothing, so it only modelled a kill\n{}",
        cut.name,
        report.summary()
    );
    report
}

// ---- checks: #324 (reads resolve pointers) ---------------------------------------------------

/// `get`, `get_size`, `has`, `multi_get` and the iterator (inside `assert_valid_prefix`) all agree with the history.
pub fn check_all(db: &Db, history: &History, acked: &[usize]) -> PrefixReport {
    let report = fault::assert_valid_prefix(db, history);
    fault::assert_acked_survived(&report, acked);
    let expect = history.state_after(report.k);
    let keys: Vec<Vec<u8>> = history
        .ops()
        .iter()
        .map(|o| o.key.clone())
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let refs: Vec<&[u8]> = keys.iter().map(|k| k.as_slice()).collect();
    let many = db.multi_get(&refs).expect("multi_get");
    for (key, got) in keys.iter().zip(many) {
        assert_eq!(
            got.as_ref(),
            expect.get(key),
            "multi_get {:?}",
            String::from_utf8_lossy(key)
        );
        assert_eq!(
            db.get(key).expect("get").as_ref(),
            expect.get(key),
            "get {:?}",
            String::from_utf8_lossy(key)
        );
        assert_eq!(
            db.get_size(key).expect("get_size"),
            expect.get(key).map(Vec::len),
            "get_size {:?}",
            String::from_utf8_lossy(key)
        );
        assert_eq!(
            db.has(key).expect("has"),
            expect.contains_key(key),
            "has {:?}",
            String::from_utf8_lossy(key)
        );
    }
    report
}

/// Reopen with separation off, check, close; reopen with it on, check, close.
pub fn reopen_both_ways(db_dir: &Path, history: &History, acked: &[usize]) {
    for (what, options) in [("off", off_options()), ("on", reopen_options())] {
        let db = Db::open(db_dir, options)
            .unwrap_or_else(|e| panic!("reopen with separation {what}: {e}"));
        check_all(&db, history, acked);
        db.close()
            .unwrap_or_else(|e| panic!("close after reopen with separation {what}: {e}"));
    }
}

// ---- checks shared by both halves --------------------------------------------------------------

fn le32(b: &[u8]) -> u32 {
    u32::from_le_bytes(b[..4].try_into().unwrap())
}
fn le64(b: &[u8]) -> u64 {
    u64::from_le_bytes(b[..8].try_into().unwrap())
}

/// A blob record's checksum over its key and value, as `BlobReader::read` computes it: XXH3 of the
/// domain, then each part behind its length as a little-endian `u64`. Repeated here because the
/// engine's copy is `pub(crate)`; a mismatch with `checksum::blob_record` fails every recovery test.
fn record_checksum(key: &[u8], value: &[u8]) -> u32 {
    let mut hasher = xxhash_rust::xxh3::Xxh3Default::new();
    hasher.update(b"regolith/blob-record/v1");
    for part in [key, value] {
        hasher.update(&(part.len() as u64).to_le_bytes());
        hasher.update(part);
    }
    hasher.digest() as u32
}

/// A stored body is a pointer when it is 29 bytes and starts with the format byte 1.
pub fn pointer_file(body: &[u8]) -> Option<u64> {
    (body.len() == 29 && body[0] == 1).then(|| le64(&body[1..9]))
}

/// The value a pointer names, read from its blob file with no engine code.
pub fn resolve(db_dir: &Path, key: &[u8], body: &[u8]) -> Vec<u8> {
    let (file, offset, len) = (
        le64(&body[1..9]),
        le64(&body[9..17]) as usize,
        le64(&body[17..25]) as usize,
    );
    let path = db_dir.join("blobs").join(blob_name(file));
    let bytes = std::fs::read(&path).unwrap_or_else(|e| {
        panic!(
            "a pointer names {}, which cannot be read: {e}",
            path.display()
        )
    });
    assert!(
        offset + 16 <= bytes.len(),
        "pointer past the end of {}",
        path.display()
    );
    let key_len = le32(&bytes[offset + 4..]) as usize;
    assert_eq!(
        le64(&bytes[offset + 8..]) as usize,
        len,
        "record length disagrees with its pointer in {}",
        path.display()
    );
    let (start, end) = (offset + 16, offset + 16 + key_len + len);
    assert!(
        end <= bytes.len(),
        "record runs past the end of {}",
        path.display()
    );
    let (stored_key, stored) = (&bytes[start..start + key_len], &bytes[start + key_len..end]);
    assert!(
        stored_key.ends_with(key),
        "record at {offset} in {} is for another key",
        path.display()
    );
    // What `BlobReader::read` refuses, this helper must refuse too, or the crash and power-loss
    // checks would accept a corrupted record the engine will not read back.
    assert_eq!(
        record_checksum(stored_key, stored),
        le32(&bytes[offset..]),
        "record at {offset} in {} failed its checksum",
        path.display()
    );
    stored.to_vec()
}

/// The blob files left in the blobs directory after the open's sweep: it removes every blob file
/// the version does not name, bar one whose id the version has not yet handed out from.
pub fn live_blob_files(db_dir: &Path) -> BTreeSet<u64> {
    let dir = db_dir.join("blobs");
    let entries = match std::fs::read_dir(&dir) {
        Ok(entries) => entries,
        Err(_) => return BTreeSet::new(),
    };
    entries
        .filter_map(|e| e.ok())
        .filter_map(|e| {
            e.file_name()
                .to_str()
                .and_then(|n| n.strip_suffix(".blob"))
                .and_then(|n| n.parse().ok())
        })
        .collect()
}

/// Whole records from byte 0 to the exact end of the file; the record count. Strict: for a file
/// the version names, which the open has already held to its recorded size.
pub fn walk_blob_file_exact(path: &Path) -> usize {
    walk_blob_file(path)
}

/// Whole records from byte 0 to the exact end of the file, each held to its checksum; the
/// record count. Strict: for a file the version names, which the open has already held to
/// its recorded size.
pub fn walk_blob_file(path: &Path) -> usize {
    let bytes = std::fs::read(path)
        .unwrap_or_else(|e| panic!("blob file {} unreadable: {e}", path.display()));
    let (mut at, mut records) = (0usize, 0usize);
    while at < bytes.len() {
        assert!(
            at + 16 <= bytes.len(),
            "{}: torn record header at {at}",
            path.display()
        );
        let end = at + 16 + le32(&bytes[at + 4..]) as usize + le64(&bytes[at + 8..]) as usize;
        assert!(
            end <= bytes.len(),
            "{}: record at {at} runs past the end of the file",
            path.display()
        );
        let key_len = le32(&bytes[at + 4..]) as usize;
        assert_eq!(
            record_checksum(
                &bytes[at + 16..at + 16 + key_len],
                &bytes[at + 16 + key_len..end]
            ),
            le32(&bytes[at..]),
            "{}: record at {at} failed its checksum",
            path.display()
        );
        at = end;
        records += 1;
    }
    assert!(
        records > 0,
        "{}: an empty blob file is published",
        path.display()
    );
    records
}

/// Prefix + acked check on the recovered state; the blob files left on disk after the sweep.
///
/// The bytes of a value are checked through the read path, which resolves the pointer the version
/// publishes; a file the sweep kept is one a cut may have left torn or empty, so walking one here
/// would assert what the format does not promise.
pub fn check_recovered(
    db: &Db,
    db_dir: &Path,
    history: &History,
    acked: &[usize],
) -> (PrefixReport, BTreeSet<u64>) {
    let state = fault::recovered_state(db).unwrap_or_else(|e| panic!("{e}"));
    let report = fault::validate_prefix_of_state(&state, history).unwrap_or_else(|e| panic!("{e}"));
    fault::assert_acked_survived(&report, acked);
    (report, live_blob_files(db_dir))
}
