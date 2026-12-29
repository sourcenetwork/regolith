//! Large-value bench: put and get at 1, 16 and 64 MiB, with process memory
//! recorded around each size.
//!
//! 64 MiB is the default `max_value_size`, and the engine accepts a value of
//! exactly that length, so the standard sweep runs right up to the limit
//! without reconfiguring anything. The 1 GiB case has to raise the limit, and
//! costs multiples of the value in resident memory, so it is gated behind
//! `REGOLITH_BENCH_HUGE=1` and skipped by default.
//!
//! `VmHWM` is a process high-water mark that never decreases, so the peak
//! reported for one size includes every earlier size. Sizes therefore run in
//! ascending order, and the growth from one row to the next is the part
//! attributable to that row. Both memory figures come from `/proc` and are
//! reported as `null` on platforms that do not expose it.

mod common;

use std::time::Instant;

const MIB: usize = 1024 * 1024;
const SIZES_MIB: [usize; 3] = [1, 16, 64];
const HUGE_MIB: usize = 1024;
const PROCESS_METRICS: bool = cfg!(target_os = "linux");

struct SizeResult {
    mib: usize,
    put_secs: Vec<f64>,
    get_secs: Vec<f64>,
    rss_before_kib: u64,
    rss_after_kib: u64,
    peak_after_kib: u64,
}

impl SizeResult {
    fn json(&mut self) -> String {
        let put = common::median(&mut self.put_secs);
        let get = common::median(&mut self.get_secs);
        let mib = self.mib as f64;
        format!(
            "{{\"value_mib\":{},\"reps\":{},\
             \"put_secs_median\":{put:.4},\"put_mib_per_s\":{:.1},\
             \"get_secs_median\":{get:.4},\"get_mib_per_s\":{:.1},\
             \"rss_before_kib\":{},\"rss_after_kib\":{},\"peak_rss_after_kib\":{}}}",
            self.mib,
            self.put_secs.len(),
            mib / put,
            mib / get,
            metric(self.rss_before_kib),
            metric(self.rss_after_kib),
            metric(self.peak_after_kib),
        )
    }
}

/// Process memory is Linux-only. Reporting the 0 from another platform as a
/// measurement would be a fabricated number, so it goes out as JSON null.
fn metric(kib: u64) -> String {
    if PROCESS_METRICS {
        kib.to_string()
    } else {
        "null".to_string()
    }
}

fn secs(started: Instant) -> f64 {
    let s = started.elapsed().as_secs_f64();
    assert!(s > 0.0, "timed op reported a zero duration");
    s
}

fn run_size(mib: usize, reps: usize, opts: regolith::Options) -> SizeResult {
    let (_tmp, db) = common::open(&format!("large-value-{mib}mib"), opts);
    let mut rng = common::Rng::new(0x1A26_0000 ^ mib as u64);
    let value = common::rand_value(&mut rng, mib * MIB);

    let rss_before_kib = common::rss_kib();
    let mut put_secs = Vec::with_capacity(reps);
    let mut get_secs = Vec::with_capacity(reps);
    for rep in 0..reps {
        let key = common::key(rep as u64);

        let started = Instant::now();
        db.put(&key, &value)
            .unwrap_or_else(|e| panic!("put {mib} MiB value: {e}"));
        put_secs.push(secs(started));

        let started = Instant::now();
        let got = db
            .get(&key)
            .unwrap_or_else(|e| panic!("get {mib} MiB value: {e}"));
        get_secs.push(secs(started));

        let got = got.unwrap_or_else(|| panic!("{mib} MiB value missing after put"));
        assert!(
            got == value,
            "{mib} MiB value did not round-trip: {} bytes back",
            got.len()
        );
    }

    SizeResult {
        mib,
        put_secs,
        get_secs,
        rss_before_kib,
        rss_after_kib: common::rss_kib(),
        peak_after_kib: common::peak_rss_kib(),
    }
}

fn report(result: &mut SizeResult) -> String {
    let json = result.json();
    let mib = result.mib as f64;
    let put = common::median(&mut result.put_secs);
    let get = common::median(&mut result.get_secs);
    let memory = if PROCESS_METRICS {
        format!(
            "rss {} -> {} KiB, peak {} KiB",
            result.rss_before_kib, result.rss_after_kib, result.peak_after_kib
        )
    } else {
        "rss/peak not available on this platform".to_string()
    };
    println!(
        "{:>5} MiB  put {put:.4} s ({:.0} MiB/s)  get {get:.4} s ({:.0} MiB/s)  {memory}",
        result.mib,
        mib / put,
        mib / get
    );
    json
}

/// Value sizes the separated-value sweep reads: 4 KiB is the default
/// separation threshold, 1 MiB the largest small enough that a 16 MiB data set
/// still fits in one blob file.
const SEPARATED_KIB: [usize; 3] = [4, 64, 1024];
/// Bytes of value one separated case writes, split into as many keys as that
/// takes. Separated values are not in the block cache, but their blob file
/// pages may be in the OS page cache.
const SEPARATED_BYTES: usize = 16 * MIB;

struct SeparatedResult {
    kib: usize,
    separated: bool,
    write_secs: f64,
    compact_secs: f64,
    keys: usize,
    len: usize,
    get_hit_secs: Vec<f64>,
    get_miss_secs: Vec<f64>,
    multi_get_secs: Vec<f64>,
    scan_secs: Vec<f64>,
    key_scan_secs: Vec<f64>,
}

/// Keys one batched read asks for.
const BATCH: usize = 16;
/// Lookups of a missing key one sample times.
const MISSES: usize = 1024;

impl SeparatedResult {
    fn json(&mut self) -> String {
        let hit = common::median(&mut self.get_hit_secs);
        let miss = common::median(&mut self.get_miss_secs);
        let multi_get = common::median(&mut self.multi_get_secs);
        let key_scan = common::median(&mut self.key_scan_secs);
        let scan: f64 = self.scan_secs.iter().sum();
        let scan_bytes = (self.keys * self.len * self.scan_secs.len()) as f64;
        format!(
            "{{\"value_kib\":{},\"separated\":{},\"keys\":{},\
             \"write_secs\":{:.4},\"compact_secs\":{:.4},\
             \"multi_get_{BATCH}_median_secs\":{multi_get:.9},\
             \"key_scan_median_secs\":{key_scan:.9},\"get_hit_samples\":{},\
             \"get_hit_median_secs\":{hit:.9},\"get_hit_mib_per_s\":{:.1},\
             \"get_miss_samples\":{},\"get_miss_median_secs\":{miss:.9},\
             \"scan_secs\":{scan:.4},\"scan_mib_per_s\":{:.1}}}",
            self.kib,
            self.separated,
            self.keys,
            self.write_secs,
            self.compact_secs,
            self.get_hit_secs.len(),
            self.len as f64 / MIB as f64 / hit,
            self.get_miss_secs.len(),
            scan_bytes / MIB as f64 / scan,
        )
    }
}

/// Fill, compact, then read back values of `kib` KiB, every one of them in a
/// blob file when `separated`, and in the tables otherwise.
fn run_separated(kib: usize, reps: usize, separated: bool) -> SeparatedResult {
    let len = kib * 1024;
    let keys = (SEPARATED_BYTES / len).max(8);
    let opts = common::default_opts()
        .value_separation(separated)
        .value_separation_threshold(len);
    let (_tmp, db) = common::open(&format!("separated-{kib}kib"), opts);
    let mut rng = common::Rng::new(0x5E9A_0000 ^ kib as u64);
    let value = common::rand_value(&mut rng, len);
    let keys: Vec<Vec<u8>> = (0..keys as u64).map(common::key).collect();
    let started = Instant::now();
    for key in &keys {
        db.put(key, &value)
            .unwrap_or_else(|e| panic!("put {kib} KiB separated value: {e}"));
    }
    db.flush()
        .unwrap_or_else(|e| panic!("flush {kib} KiB separated values: {e}"));
    let write_secs = secs(started);
    let started = Instant::now();
    db.compact_range(None, None)
        .wait()
        .unwrap_or_else(|e| panic!("compact {kib} KiB separated values: {e}"));
    let compact_secs = secs(started);
    // One full pass first, so the pointer blocks are cached and what is timed
    // is the blob read alone.
    for key in &keys {
        let got = db
            .get(key)
            .unwrap_or_else(|e| panic!("get {kib} KiB separated value: {e}"));
        assert!(
            got.is_some_and(|v| v == value),
            "a {kib} KiB value did not round-trip"
        );
    }

    let missing = common::key(u64::MAX);
    let mut get_hit_secs = Vec::with_capacity(reps * keys.len());
    let mut get_miss_secs = Vec::with_capacity(reps);
    let mut multi_get_secs = Vec::new();
    let mut scan_secs = Vec::with_capacity(reps);
    let mut key_scan_secs = Vec::with_capacity(reps);
    for _ in 0..reps {
        for key in &keys {
            let started = Instant::now();
            let got = db
                .get(key)
                .unwrap_or_else(|e| panic!("get {kib} KiB separated value: {e}"));
            get_hit_secs.push(secs(started));
            assert!(got.is_some_and(|v| v.len() == len), "a get missed");
        }
        // Timed together: one miss can be shorter than a tick of the clock.
        let started = Instant::now();
        for _ in 0..MISSES {
            let got = db
                .get(&missing)
                .unwrap_or_else(|e| panic!("miss {kib} KiB separated value: {e}"));
            assert!(got.is_none(), "a key nothing wrote was found");
        }
        get_miss_secs.push(secs(started) / MISSES as f64);
        for batch in keys.chunks_exact(BATCH.min(keys.len())) {
            // Against the order the values were written in.
            let asked: Vec<&[u8]> = batch.iter().rev().map(Vec::as_slice).collect();
            let started = Instant::now();
            let got = db
                .multi_get(&asked)
                .unwrap_or_else(|e| panic!("multi_get {kib} KiB values: {e}"));
            multi_get_secs.push(secs(started));
            assert!(
                got.iter()
                    .all(|v| v.as_ref().is_some_and(|v| v.len() == len)),
                "a batched read missed"
            );
        }
        let started = Instant::now();
        let mut it = db.iter();
        it.seek_to_first();
        let mut listed = 0usize;
        while it.valid() {
            assert!(it.key().is_some(), "a scan step has no key");
            listed += 1;
            it.next();
        }
        it.status()
            .unwrap_or_else(|e| panic!("scan the keys of {kib} KiB values: {e}"));
        key_scan_secs.push(secs(started));
        assert_eq!(listed, keys.len(), "the key scan skipped a key");
        let started = Instant::now();
        let mut it = db.iter();
        it.seek_to_first();
        let mut seen = 0usize;
        while it.valid() {
            let got = it
                .value()
                .unwrap_or_else(|| panic!("a scan step has no value"));
            assert_eq!(got.len(), len, "a scan step read the wrong value");
            seen += 1;
            it.next();
        }
        it.status()
            .unwrap_or_else(|e| panic!("scan {kib} KiB separated values: {e}"));
        scan_secs.push(secs(started));
        assert_eq!(seen, keys.len(), "the scan skipped a key");
    }

    SeparatedResult {
        kib,
        separated,
        write_secs,
        compact_secs,
        keys: keys.len(),
        len,
        get_hit_secs,
        get_miss_secs,
        multi_get_secs,
        scan_secs,
        key_scan_secs,
    }
}

fn huge_requested() -> bool {
    std::env::var("REGOLITH_BENCH_HUGE")
        .map(|v| v == "1")
        .unwrap_or(false)
}

fn main() {
    let quick = std::env::args().any(|a| a == "--quick" || a == "--test");
    let reps = if quick { 1 } else { 3 };

    println!("large_value bench: default max_value_size is 64 MiB, the sweep runs up to it");
    let mut sizes = Vec::with_capacity(SIZES_MIB.len());
    // The separated sweep alone, for comparing it with the inline one.
    let only_separated = std::env::args().any(|a| a == "--separated");
    for mib in SIZES_MIB {
        if only_separated {
            break;
        }
        let mut result = run_size(mib, reps, common::default_opts());
        sizes.push(report(&mut result));
    }

    let mut separated = Vec::with_capacity(2 * SEPARATED_KIB.len());
    for (kib, apart) in SEPARATED_KIB
        .into_iter()
        .flat_map(|kib| [(kib, false), (kib, true)])
    {
        let mut result = run_separated(kib, reps, apart);
        let hit = common::median(&mut result.get_hit_secs);
        let miss = common::median(&mut result.get_miss_secs);
        let scan: f64 = result.scan_secs.iter().sum();
        let steps = (result.keys * result.scan_secs.len()) as f64;
        println!(
            "{:>5} KiB {}  {} keys  write {:.1} ms  compact {:.1} ms  \
             get {:.3} us ({:.1} MiB/s)  miss {:.3} us  multi_get({BATCH}) {:.3} us  \
             key scan {:.3} us/key  scan {:.3} us/key ({:.1} MiB/s)",
            result.kib,
            if apart { "separated" } else { "inline   " },
            result.keys,
            result.write_secs * 1e3,
            result.compact_secs * 1e3,
            hit * 1e6,
            result.len as f64 / MIB as f64 / hit,
            miss * 1e6,
            common::median(&mut result.multi_get_secs) * 1e6,
            common::median(&mut result.key_scan_secs) / result.keys as f64 * 1e6,
            scan / steps * 1e6,
            (steps * result.len as f64) / MIB as f64 / scan
        );
        separated.push(result.json());
    }

    let gib_case = if huge_requested() {
        println!(
            "REGOLITH_BENCH_HUGE=1: running the {HUGE_MIB} MiB case with max_value_size raised"
        );
        let opts = common::default_opts().max_value_size(HUGE_MIB * MIB);
        let mut result = run_size(HUGE_MIB, 1, opts);
        report(&mut result)
    } else {
        println!("{HUGE_MIB} MiB case skipped: set REGOLITH_BENCH_HUGE=1 to run it");
        "null".to_string()
    };

    common::write_family(
        "large_value",
        &format!(
            "{{\"quick\":{quick},\"process_metrics_available\":{PROCESS_METRICS},\
             \"compression\":\"{:?}\",\"default_max_value_mib\":{},\
             \"sizes\":[{}],\"separated\":[{}],\"gib_case\":{gib_case},\
             \"gib_note\":\"the {HUGE_MIB} MiB case raises max_value_size and runs only with REGOLITH_BENCH_HUGE=1\"}}",
            common::default_opts().get_compression(),
            common::default_opts().get_max_value_size() / MIB,
            sizes.join(","),
            separated.join(",")
        ),
    );
}
