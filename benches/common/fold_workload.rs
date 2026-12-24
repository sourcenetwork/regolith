//! Shared workload rows and reporting for the memtable fold measurements.
//!
//! This module compiles against both the branch and its base, using only the
//! public API the base has. A test on the branch runs it with folding off
//! (the branch default) and a copy on main runs it with main's code, so the
//! two can be interleaved on fixed CPUs; the fold-on rows live in the branch
//! bench that supplies the fold option through the opener closure.
//!
//! Interleaving sample by sample on fixed CPUs, with a binary per build:
//!
//! ```sh
//! for i in 1 2 3 4 5; do
//!   taskset -c 4 main-bench --quick --samples 1 --rep-ms 200 --row point_get
//!   taskset -c 4 branch-bench --quick --samples 1 --rep-ms 200 --row point_get
//! done
//! ```
//!
//! The 64-writer row wants the 16 CPUs of the host: `taskset -c 0-15`.
//!
//! Every sample is printed, with its min, median and max. Alongside the
//! timing are the counters that explain it: process CPU seconds (Linux),
//! resident set size, and the engine's own tickers for keys read, merges
//! written, flushes and compactions. A run that does not say its CPU affinity
//! was fixed is not a fixed-CPU run: the header prints the process's allowed
//! CPUs, so run it under `taskset -c <cpu>` (single-threaded rows) or
//! `taskset -c 0-15` (the 64-writer row on a 16 CPU host).
//!
//! The rows are:
//!
//! - `point_get`: one hot key with 10,000 memtable operands, 200 gets per
//!   sample, microseconds per get.
//! - `scan`: a scan of 1,000 keys, 10 of them hot, 10 scans per sample,
//!   milliseconds per scan.
//! - `hot_readers`: 16 concurrent readers of one hot key for a fixed window,
//!   gets per second.
//! - `writers_1` and `writers_64`: optimistic transactions committing one
//!   merge each on their own key for a fixed window, commits per second.
//! - `immediate`: the `writers_1` shape at [`DurabilityMode::Immediate`],
//!   commits per second.

use std::hint::black_box;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

use regolith::{
    Db, DurabilityMode, MergeOperator, OptimisticTransactionDb, Options, Statistics, StatsLevel,
    Ticker, TxnOptions,
};

use crate::common;

/// The operands stacked on each hot key.
pub const OPERANDS: usize = 10_000;
/// The keys a scan crosses.
pub const SCAN_KEYS: usize = 1_000;
/// How many of them carry the merged operands.
pub const HOT_KEYS: usize = 10;
/// The fold length the branch bench configures.
pub const FOLD_OPERANDS: usize = 16;
/// Reads per timing sample.
pub const READS: usize = 200;
/// Scans per timing sample.
pub const SCANS: usize = 10;
/// Concurrent readers of the hot key.
pub const READERS: usize = 16;
/// The merges each writer makes before the timed window, enough for a point
/// read to fold the run they build.
const WARMUP_COMMITS: u64 = 64;

/// A sum of one `u64` a write, so the fold's bytes are a value's.
struct Sum;

impl MergeOperator for Sum {
    fn name(&self) -> &'static str {
        "sum"
    }

    fn full_merge(&self, _key: &[u8], base: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
        let mut total = base.map_or(0u64, |base| u64::from_be_bytes(base.try_into().unwrap()));
        for operand in operands {
            total = total.wrapping_add(u64::from_be_bytes((*operand).try_into().unwrap()));
        }
        Some(total.to_be_bytes().to_vec())
    }

    fn partial_merge(&self, _key: &[u8], left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
        let left = u64::from_be_bytes(left.try_into().unwrap());
        let right = u64::from_be_bytes(right.try_into().unwrap());
        Some(left.wrapping_add(right).to_be_bytes().to_vec())
    }
}

/// The options every row builds on, with `statistics` attached at the ticker
/// level so no timing histogram perturbs the sample. A bench adds the fold
/// option when the build has one.
pub fn options_with(statistics: Arc<Statistics>) -> Options {
    Options::default()
        .merge_operator(Some(Arc::new(Sum)))
        .write_buffer_size(1 << 30)
        .max_background_compactions(0)
        .block_cache_size(8 * 1024 * 1024)
        .block_cache_num_shard_bits(0)
        .statistics(Some(statistics))
}

/// The statistics object with every ticker and no histogram.
pub fn statistics() -> Arc<Statistics> {
    Arc::new(Statistics::with_level(StatsLevel::ExceptHistogramOrTimers))
}

fn hot_key(i: usize) -> Vec<u8> {
    format!("hot/{i:05}").into_bytes()
}

/// One timed sample: its value, and the process CPU seconds it took when the
/// host can report them (Linux).
#[derive(Clone, Copy, Debug)]
pub struct Sample {
    pub value: f64,
    pub cpu_s: Option<f64>,
}

/// Command-line and environment settings shared by the fold benches and the
/// main-compatible gate test. Unknown arguments (libtest's own flags, for
/// one) are ignored.
#[derive(Clone, Debug)]
pub struct Cli {
    pub quick: bool,
    pub row: Option<String>,
    pub mode: Option<String>,
    pub samples: usize,
    pub rep_ms: u64,
}

impl Cli {
    pub fn parse() -> Self {
        let env = |name: &str| std::env::var(name).ok().filter(|v| !v.is_empty());
        let mut quick = env("REGOLITH_BENCH_QUICK").is_some();
        let mut row = env("REGOLITH_BENCH_ROW");
        let mut mode = env("REGOLITH_BENCH_MODE");
        let mut samples = env("REGOLITH_BENCH_REPS").and_then(|v| v.parse().ok());
        let mut rep_ms = env("REGOLITH_BENCH_REP_MS").and_then(|v| v.parse().ok());
        fn value(args: &[String], i: &mut usize) -> Option<String> {
            *i += 1;
            args.get(*i).cloned()
        }
        let args = common::args();
        let mut i = 0;
        while i < args.len() {
            let arg = args[i].clone();
            match arg.as_str() {
                "--quick" | "--test" => quick = true,
                "--row" => row = value(&args, &mut i),
                "--mode" => mode = value(&args, &mut i),
                "--samples" => samples = value(&args, &mut i).and_then(|v| v.parse().ok()),
                "--rep-ms" => rep_ms = value(&args, &mut i).and_then(|v| v.parse().ok()),
                _ => {
                    if let Some(v) = arg.strip_prefix("--row=") {
                        row = Some(v.to_string());
                    } else if let Some(v) = arg.strip_prefix("--mode=") {
                        mode = Some(v.to_string());
                    } else if let Some(v) = arg.strip_prefix("--samples=") {
                        samples = v.parse().ok();
                    } else if let Some(v) = arg.strip_prefix("--rep-ms=") {
                        rep_ms = v.parse().ok();
                    }
                }
            }
            i += 1;
        }
        Cli {
            quick,
            row,
            mode,
            samples: samples.unwrap_or(if quick { 1 } else { 5 }),
            rep_ms: rep_ms.unwrap_or(if quick { 30 } else { 200 }),
        }
    }

    pub fn row_matches(&self, name: &str) -> bool {
        self.row
            .as_deref()
            .is_none_or(|filter| name.contains(filter))
    }
}

/// The modes the branch bench runs: folding off and on, or one of them by
/// name. Gate runs use their own single-mode list.
pub fn select_modes(mode: Option<&str>) -> Vec<(&'static str, bool)> {
    match mode {
        None | Some("both") => vec![("unfolded", false), ("folded", true)],
        Some("off") | Some("unfolded") => vec![("unfolded", false)],
        Some("on") | Some("folded") => vec![("folded", true)],
        Some(other) => panic!("--mode expects off, on or both, got {other:?}"),
    }
}

/// Engine tickers that exist on both the branch and its base, and so explain
/// a row on any build.
#[derive(Clone, Copy, Debug, Default)]
pub struct Counters {
    pub keys_read: u64,
    pub keys_written: u64,
    pub merges_written: u64,
    pub bytes_read: u64,
    pub block_cache_hit: u64,
    pub block_cache_miss: u64,
    pub flush_count: u64,
    pub compaction_count: u64,
}

impl Counters {
    pub fn of(stats: &Statistics) -> Self {
        Self {
            keys_read: stats.get_ticker(Ticker::KeysRead),
            keys_written: stats.get_ticker(Ticker::KeysWritten),
            merges_written: stats.get_ticker(Ticker::MergesWritten),
            bytes_read: stats.get_ticker(Ticker::BytesRead),
            block_cache_hit: stats.get_ticker(Ticker::BlockCacheHit),
            block_cache_miss: stats.get_ticker(Ticker::BlockCacheMiss),
            flush_count: stats.get_ticker(Ticker::FlushCount),
            compaction_count: stats.get_ticker(Ticker::CompactionCount),
        }
    }

    pub fn sub(self, earlier: Self) -> Self {
        Self {
            keys_read: self.keys_read.saturating_sub(earlier.keys_read),
            keys_written: self.keys_written.saturating_sub(earlier.keys_written),
            merges_written: self.merges_written.saturating_sub(earlier.merges_written),
            bytes_read: self.bytes_read.saturating_sub(earlier.bytes_read),
            block_cache_hit: self.block_cache_hit.saturating_sub(earlier.block_cache_hit),
            block_cache_miss: self
                .block_cache_miss
                .saturating_sub(earlier.block_cache_miss),
            flush_count: self.flush_count.saturating_sub(earlier.flush_count),
            compaction_count: self
                .compaction_count
                .saturating_sub(earlier.compaction_count),
        }
    }

    pub fn add(self, other: Self) -> Self {
        Self {
            keys_read: self.keys_read + other.keys_read,
            keys_written: self.keys_written + other.keys_written,
            merges_written: self.merges_written + other.merges_written,
            bytes_read: self.bytes_read + other.bytes_read,
            block_cache_hit: self.block_cache_hit + other.block_cache_hit,
            block_cache_miss: self.block_cache_miss + other.block_cache_miss,
            flush_count: self.flush_count + other.flush_count,
            compaction_count: self.compaction_count + other.compaction_count,
        }
    }
}

/// Extra tickers a build supplies, such as the branch's fold counters. The
/// gate passes a closure returning an empty list.
pub type ExtraCounters<'a> = &'a dyn Fn(&Statistics) -> Vec<(&'static str, u64)>;

/// Subtract an earlier extra-counter snapshot, matching by name.
pub fn extra_delta(
    after: Vec<(&'static str, u64)>,
    before: &[(&'static str, u64)],
) -> Vec<(String, u64)> {
    after
        .into_iter()
        .map(|(name, value)| {
            let earlier = before
                .iter()
                .find(|(earlier, _)| *earlier == name)
                .map_or(0, |(_, value)| *value);
            (name.to_string(), value.saturating_sub(earlier))
        })
        .collect()
}

/// Add one sample's extra counters into a row total.
pub fn add_extra(total: &mut Vec<(String, u64)>, add: Vec<(String, u64)>) {
    for (name, value) in add {
        if let Some((_, slot)) = total.iter_mut().find(|(key, _)| *key == name) {
            *slot += value;
        } else {
            total.push((name, value));
        }
    }
}

fn format_extra(extra: &[(String, u64)]) -> String {
    if extra.is_empty() {
        String::new()
    } else {
        let text: Vec<String> = extra
            .iter()
            .map(|(name, value)| format!("{name}={value}"))
            .collect();
        format!(" {}", text.join(" "))
    }
}

pub fn print_counters(label: &str, counters: &Counters, extra: &[(String, u64)]) {
    println!(
        "  {label}: keys_read={} keys_written={} merges_written={} bytes_read={} block_cache_hit={} block_cache_miss={} flush={} compaction={}{}",
        counters.keys_read,
        counters.keys_written,
        counters.merges_written,
        counters.bytes_read,
        counters.block_cache_hit,
        counters.block_cache_miss,
        counters.flush_count,
        counters.compaction_count,
        format_extra(extra),
    );
}

pub fn cpu_seconds() -> Option<f64> {
    if cfg!(target_os = "linux") {
        Some(common::cpu_seconds())
    } else {
        None
    }
}

pub fn cpu_between(before: Option<f64>, after: Option<f64>) -> Option<f64> {
    match (before, after) {
        (Some(before), Some(after)) => Some((after - before).max(0.0)),
        _ => None,
    }
}

fn rss_kib() -> Option<u64> {
    if cfg!(target_os = "linux") {
        Some(common::rss_kib())
    } else {
        None
    }
}

fn peak_rss_kib() -> Option<u64> {
    if cfg!(target_os = "linux") {
        Some(common::peak_rss_kib())
    } else {
        None
    }
}

pub fn rss_text() -> String {
    match (rss_kib(), peak_rss_kib()) {
        (Some(rss), Some(peak)) => format!("rss_kib={rss} peak_rss_kib={peak}"),
        _ => "rss_kib=n/a peak_rss_kib=n/a".to_string(),
    }
}

pub fn allowed_cpus() -> String {
    #[cfg(target_os = "linux")]
    {
        if let Ok(text) = std::fs::read_to_string("/proc/self/status") {
            for line in text.lines() {
                if let Some(rest) = line.strip_prefix("Cpus_allowed_list:") {
                    return rest.trim().to_string();
                }
            }
        }
        "unknown (no Cpus_allowed_list)".to_string()
    }
    #[cfg(not(target_os = "linux"))]
    {
        "not fixed (not Linux; run on a fixed-CPU host under taskset)".to_string()
    }
}

pub fn storage_root() -> String {
    let probe = common::TempDb::new("root-probe");
    let dir = probe.path().parent().unwrap_or_else(|| probe.path());
    dir.display().to_string()
}

pub fn print_header(title: &str, cli: &Cli, rep_ms: Option<u64>, modes: &[(&'static str, bool)]) {
    let modes: Vec<&str> = modes.iter().map(|(label, _)| *label).collect();
    let work = match rep_ms {
        Some(ms) => format!("{ms} ms window"),
        None => "fixed work per sample".to_string(),
    };
    println!(
        "{title}: {} sample(s), {work}, modes {} {}",
        cli.samples,
        modes.join(","),
        if cli.quick { "(quick)" } else { "" },
    );
    println!("  storage root: {}", storage_root());
    println!("  allowed CPUs: {}", allowed_cpus());
}

pub fn print_sample(row: &str, mode: &str, index: usize, unit: &str, sample: &Sample) {
    match sample.cpu_s {
        Some(cpu) => println!(
            "  {row} {mode} sample {index}: {:.3} {unit}  cpu_ms {:.1}",
            sample.value,
            cpu * 1e3
        ),
        None => println!(
            "  {row} {mode} sample {index}: {:.3} {unit}  cpu_ms n/a",
            sample.value
        ),
    }
}

pub fn print_summary(row: &str, mode: &str, unit: &str, samples: &[Sample]) {
    let mut values: Vec<f64> = samples.iter().map(|sample| sample.value).collect();
    let (lo, hi) = common::min_max(&values);
    let median = common::median(&mut values);
    println!(
        "  {row} {mode}: min {lo:.3} median {median:.3} max {hi:.3} {unit} ({} samples) rss {}",
        samples.len(),
        rss_text(),
    );
}

/// What a row runner needs to open a database, supply extra counters, and
/// decide which samples run.
pub struct RowOptions<'a> {
    pub cli: &'a Cli,
    pub modes: &'a [(&'static str, bool)],
    pub open: &'a dyn Fn(bool, Arc<Statistics>) -> Options,
    pub extra: ExtraCounters<'a>,
}

struct ReadSide {
    db: Arc<Db>,
    _tmp: common::TempDb,
    stats: Arc<Statistics>,
    setup_counters: Counters,
    setup_extra: Vec<(&'static str, u64)>,
}

fn open_side(opts: &RowOptions<'_>, fold_on: bool) -> ReadSide {
    let stats = statistics();
    let tmp = common::TempDb::new("memtable-fold");
    let db = Db::open(tmp.path(), (opts.open)(fold_on, Arc::clone(&stats)))
        .unwrap_or_else(|e| panic!("open db at {}: {e}", tmp.path().display()));
    ReadSide {
        db: Arc::new(db),
        _tmp: tmp,
        stats,
        setup_counters: Counters::default(),
        setup_extra: Vec::new(),
    }
}

fn build_hot(opts: &RowOptions<'_>, fold_on: bool, hot_keys: usize, operands: usize) -> ReadSide {
    let side = open_side(opts, fold_on);
    for i in 0..hot_keys {
        side.db
            .put(&hot_key(i), &0u64.to_be_bytes())
            .expect("hot base put");
        for _ in 0..operands {
            side.db
                .merge(&hot_key(i), &1u64.to_be_bytes())
                .expect("hot merge");
        }
    }
    side
}

fn warm_hot(side: &ReadSide, hot_keys: usize, operands: usize) {
    // A read folds one run of FOLD_OPERANDS operands; reading enough times
    // folds the whole run before the timing starts.
    for _ in 0..operands / FOLD_OPERANDS {
        for i in 0..hot_keys {
            let _ = side.db.get(&hot_key(i)).expect("warm get");
        }
    }
}

fn mark_setup(side: &mut ReadSide, opts: &RowOptions<'_>) {
    side.setup_counters = Counters::of(&side.stats);
    side.setup_extra = (opts.extra)(&side.stats);
}

fn finish_read_mode(
    row: &str,
    label: &str,
    unit: &str,
    side: &ReadSide,
    samples: &[Sample],
    opts: &RowOptions<'_>,
) {
    print_summary(row, label, unit, samples);
    let setup_extra: Vec<(String, u64)> = side
        .setup_extra
        .iter()
        .map(|(name, value)| (name.to_string(), *value))
        .collect();
    print_counters(
        &format!("{row} {label} setup"),
        &side.setup_counters,
        &setup_extra,
    );
    let counters = Counters::of(&side.stats).sub(side.setup_counters);
    let extra = extra_delta((opts.extra)(&side.stats), &side.setup_extra);
    print_counters(&format!("{row} {label} samples"), &counters, &extra);
}

fn point_get_row(opts: &RowOptions<'_>) {
    let quick = opts.cli.quick;
    let operands = if quick { 2_000 } else { OPERANDS };
    let hot_keys = if quick { 4 } else { HOT_KEYS };
    let reads = if quick { 50 } else { READS };
    let mut sides: Vec<(ReadSide, Vec<Sample>)> = opts
        .modes
        .iter()
        .map(|&(_, fold_on)| {
            let mut side = build_hot(opts, fold_on, hot_keys, operands);
            warm_hot(&side, hot_keys, operands);
            mark_setup(&mut side, opts);
            (side, Vec::new())
        })
        .collect();
    for rep in 0..opts.cli.samples {
        for (idx, &(label, _)) in opts.modes.iter().enumerate() {
            let side = &sides[idx].0;
            let cpu0 = cpu_seconds();
            let started = Instant::now();
            for _ in 0..reads {
                black_box(side.db.get(black_box(&hot_key(0))).expect("hot get"));
            }
            let value = started.elapsed().as_secs_f64() * 1e6 / reads as f64;
            let sample = Sample {
                value,
                cpu_s: cpu_between(cpu0, cpu_seconds()),
            };
            print_sample("point_get", label, rep + 1, "us/get", &sample);
            sides[idx].1.push(sample);
        }
    }
    for (idx, &(label, _)) in opts.modes.iter().enumerate() {
        finish_read_mode(
            "point_get",
            label,
            "us/get",
            &sides[idx].0,
            &sides[idx].1,
            opts,
        );
    }
}

fn scan_row(opts: &RowOptions<'_>) {
    let quick = opts.cli.quick;
    let operands = if quick { 2_000 } else { OPERANDS };
    let hot_keys = if quick { 4 } else { HOT_KEYS };
    let scan_keys = if quick { 200 } else { SCAN_KEYS };
    let scans = if quick { 2 } else { SCANS };
    let mut sides: Vec<(ReadSide, Vec<Sample>)> = opts
        .modes
        .iter()
        .map(|&(_, fold_on)| {
            let mut side = build_hot(opts, fold_on, hot_keys, operands);
            for i in hot_keys..scan_keys {
                side.db
                    .put(&hot_key(i), &0u64.to_be_bytes())
                    .expect("cold put");
            }
            warm_hot(&side, hot_keys, operands);
            mark_setup(&mut side, opts);
            (side, Vec::new())
        })
        .collect();
    for rep in 0..opts.cli.samples {
        for (idx, &(label, _)) in opts.modes.iter().enumerate() {
            let side = &sides[idx].0;
            let cpu0 = cpu_seconds();
            let started = Instant::now();
            for _ in 0..scans {
                let snapshot = side.db.snapshot();
                let mut iter = snapshot.iter();
                iter.seek_to_first();
                while iter.valid() {
                    black_box(iter.value());
                    iter.next();
                }
            }
            let value = started.elapsed().as_secs_f64() * 1e3 / scans as f64;
            let sample = Sample {
                value,
                cpu_s: cpu_between(cpu0, cpu_seconds()),
            };
            print_sample("scan", label, rep + 1, "ms/scan", &sample);
            sides[idx].1.push(sample);
        }
    }
    for (idx, &(label, _)) in opts.modes.iter().enumerate() {
        finish_read_mode("scan", label, "ms/scan", &sides[idx].0, &sides[idx].1, opts);
    }
}

fn hot_readers_row(opts: &RowOptions<'_>) {
    let quick = opts.cli.quick;
    let operands = if quick { 2_000 } else { OPERANDS };
    let hot_keys = if quick { 4 } else { HOT_KEYS };
    let readers = if quick { 4 } else { READERS };
    let dur = Duration::from_millis(opts.cli.rep_ms);
    let mut sides: Vec<(ReadSide, Vec<Sample>)> = opts
        .modes
        .iter()
        .map(|&(_, fold_on)| {
            let mut side = build_hot(opts, fold_on, hot_keys, operands);
            warm_hot(&side, hot_keys, operands);
            mark_setup(&mut side, opts);
            (side, Vec::new())
        })
        .collect();
    for rep in 0..opts.cli.samples {
        for (idx, &(label, _)) in opts.modes.iter().enumerate() {
            let db = Arc::clone(&sides[idx].0.db);
            let line = Arc::new(common::start::StartLine::new(readers));
            let mut handles = Vec::with_capacity(readers);
            for _ in 0..readers {
                let db = Arc::clone(&db);
                let line = Arc::clone(&line);
                handles.push(std::thread::spawn(move || {
                    let key = hot_key(0);
                    let mut gets = 0u64;
                    let deadline = line.wait() + dur;
                    while Instant::now() < deadline {
                        black_box(db.get(black_box(&key)).expect("hot readers get"));
                        gets += 1;
                    }
                    gets
                }));
            }
            line.all_ready();
            let cpu0 = cpu_seconds();
            let started = line.go();
            let gets: u64 = handles
                .into_iter()
                .map(|handle| handle.join().expect("hot reader panicked"))
                .sum();
            let elapsed = started.elapsed().as_secs_f64();
            let value = gets as f64 / elapsed;
            let sample = Sample {
                value,
                cpu_s: cpu_between(cpu0, cpu_seconds()),
            };
            print_sample("hot_readers", label, rep + 1, "gets/s", &sample);
            sides[idx].1.push(sample);
        }
    }
    for (idx, &(label, _)) in opts.modes.iter().enumerate() {
        finish_read_mode(
            "hot_readers",
            label,
            "gets/s",
            &sides[idx].0,
            &sides[idx].1,
            opts,
        );
    }
}

fn writers_row(row: &str, writers: usize, durability: DurabilityMode, opts: &RowOptions<'_>) {
    let dur = Duration::from_millis(opts.cli.rep_ms);
    let mut samples: Vec<Vec<Sample>> = vec![Vec::new(); opts.modes.len()];
    let mut counters_sum: Vec<Counters> = vec![Counters::default(); opts.modes.len()];
    let mut extra_sum: Vec<Vec<(String, u64)>> = vec![Vec::new(); opts.modes.len()];
    for rep in 0..opts.cli.samples {
        for (idx, &(label, fold_on)) in opts.modes.iter().enumerate() {
            let stats = statistics();
            let tmp = common::TempDb::new(row);
            let options = (opts.open)(fold_on, Arc::clone(&stats)).durability(durability);
            let db = Arc::new(
                OptimisticTransactionDb::open(tmp.path(), options)
                    .unwrap_or_else(|e| panic!("open db at {}: {e}", tmp.path().display())),
            );
            let writer_key = |w: usize| format!("writer/{w:05}").into_bytes();
            // Setup: each writer's key gets a long enough run of operands, and
            // a point read folds that run when folding is on. The timed window
            // then writes on top of real folds, as a rotation-check regression
            // would see.
            for w in 0..writers {
                let key = writer_key(w);
                let operand = 1u64.to_be_bytes();
                for _ in 0..WARMUP_COMMITS {
                    let tx = db.begin(&TxnOptions::new());
                    tx.merge(&key, &operand).expect("warmup merge");
                    tx.commit().expect("warmup commit");
                }
                black_box(db.db().get(black_box(&key)).expect("warmup get folds"));
            }
            let setup_counters = Counters::of(&stats);
            let setup_extra = (opts.extra)(&stats);
            let line = Arc::new(common::start::StartLine::new(writers));
            let committed = Arc::new(AtomicU64::new(0));
            let mut handles = Vec::with_capacity(writers);
            for w in 0..writers {
                let db = Arc::clone(&db);
                let line = Arc::clone(&line);
                let committed = Arc::clone(&committed);
                handles.push(std::thread::spawn(move || {
                    let key = writer_key(w);
                    let operand = 1u64.to_be_bytes();
                    let mut count = 0u64;
                    let deadline = line.wait() + dur;
                    while Instant::now() < deadline {
                        let tx = db.begin(&TxnOptions::new());
                        tx.merge(&key, &operand).expect("txn merge");
                        tx.commit().expect("txn commit");
                        count += 1;
                    }
                    committed.fetch_add(count, Ordering::Relaxed);
                }));
            }
            line.all_ready();
            let cpu0 = cpu_seconds();
            let started = line.go();
            for handle in handles {
                handle.join().expect("writer thread panicked");
            }
            let elapsed = started.elapsed().as_secs_f64();
            let cpu1 = cpu_seconds();
            let commits = committed.load(Ordering::Relaxed) as f64;
            assert!(
                !common::rotated(db.db()),
                "a memtable was sealed inside a timed sample: raise write_buffer_size so every sample times the write path alone"
            );
            let counters = Counters::of(&stats).sub(setup_counters);
            let extra = extra_delta((opts.extra)(&stats), &setup_extra);
            if rep == 0 {
                let setup_extra_named: Vec<(String, u64)> = setup_extra
                    .iter()
                    .map(|(name, value)| (name.to_string(), *value))
                    .collect();
                print_counters(
                    &format!("{row} {label} setup"),
                    &setup_counters,
                    &setup_extra_named,
                );
            }
            db.db().close().expect("close db");
            drop(db);
            drop(tmp);
            let sample = Sample {
                value: commits / elapsed,
                cpu_s: cpu_between(cpu0, cpu1),
            };
            print_sample(row, label, rep + 1, "commits/s", &sample);
            samples[idx].push(sample);
            counters_sum[idx] = counters_sum[idx].add(counters);
            add_extra(&mut extra_sum[idx], extra);
        }
    }
    for (idx, &(label, _)) in opts.modes.iter().enumerate() {
        print_summary(row, label, "commits/s", &samples[idx]);
        print_counters(
            &format!("{row} {label} samples"),
            &counters_sum[idx],
            &extra_sum[idx],
        );
    }
}

/// The shared rows, in run order.
pub const ROWS: &[&str] = &[
    "point_get",
    "scan",
    "hot_readers",
    "writers_1",
    "writers_64",
    "immediate",
];

/// Run every selected shared row against the opener's options.
pub fn run_selected(opts: &RowOptions<'_>) {
    for row in ROWS {
        if !opts.cli.row_matches(row) {
            continue;
        }
        match *row {
            "point_get" => point_get_row(opts),
            "scan" => scan_row(opts),
            "hot_readers" => hot_readers_row(opts),
            "writers_1" => {
                writers_row("writers_1", 1, DurabilityMode::Eventual, opts);
            }
            "writers_64" => {
                writers_row("writers_64", 64, DurabilityMode::Eventual, opts);
            }
            "immediate" => {
                writers_row("immediate", 1, DurabilityMode::Immediate, opts);
            }
            other => panic!("unknown fold row {other}"),
        }
    }
}
