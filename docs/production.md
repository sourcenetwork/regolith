# Production

Which options to set, which counters and events to watch, how to cap background I/O, and how the database tells you something is wrong.

> **Why it matters for agents**
>
> Agents run unattended, so when the disk fills or a compaction starts failing, there's nobody at a console to see it. Storage built for the human era counts on someone to notice a log line, wait out a stall or restart a service. Regolith reports each of those as something a program can read instead: per-thread counters and histograms, synchronous events, a typed error naming the failing job and its cause, and a write latch you check with a single atomic load.

## Options that matter

Start from `Options::default()` on a server, or from a [preset](https://sourcenetwork.github.io/regolith/docs/platforms.html) anywhere else, then change only what your workload needs. Every option is a builder method on [`Options`](https://docs.rs/regolith/latest/regolith/struct.Options.html), and every open calls `Options::validate`, which checks the whole set before any file is touched.

`src/main.rs`:

```rust
fn main() {
use regolith::{CompactionStyle, DurabilityMode, Options};

let options = Options::default()
    .write_buffer_size(128 * 1024 * 1024)
    .block_cache_size(2 * 1024 * 1024 * 1024)
    .max_background_compactions(2)
    .compaction_style(CompactionStyle::Level)
    .max_open_files(4096)
    .durability(DurabilityMode::Immediate);
assert_eq!(options.get_write_buffer_size(), 128 * 1024 * 1024);
assert_eq!(options.get_max_open_files(), 4096);
}
```

### Memory

| Option | Default | What it does |
|---|---|---|
| `write_buffer_size` | 64 MiB | Bytes a memtable holds before it's sealed and flushed. A single batch bigger than the room left overshoots by its own size. |
| `max_write_buffer_number` | 2 | Memtables in memory, active and sealed together. Past this count writes slow down, and at twice it they stop. `0` removes the cap. |
| `block_cache_size` | 512 MiB | Bytes of decompressed blocks kept. `0` allocates nothing and every read goes to the file. |
| `block_cache_num_shard_bits` | 6 (64 shards) | Readers contend only within a shard. At most `MAX_BLOCK_CACHE_SHARD_BITS` (8). |
| `bloom_bits_per_key` | 10 | Bloom filter density per table. |

### Compaction and stalls

| Option | Default | What it does |
|---|---|---|
| `compaction_style` | `Level` | `Level` for mixed reads and writes; `Universal` (size-tiered) for less write amplification at more space; `Fifo` to drop the oldest tables past `FifoCompactionOptions::max_table_files_size` (default 1 GiB). |
| `max_background_compactions` | 1 (0 on wasm) | Compaction worker threads. `0` runs compaction on the calling thread (see [Platforms](https://sourcenetwork.github.io/regolith/docs/platforms.html)). |
| `l0_compaction_trigger` | 4 | L0 tables before a compaction is due. |
| `level_base_bytes`, `level_size_multiplier` | 256 MiB, 10 | Size of L1 and the growth per level. |
| `target_file_size` | 64 MiB | Size of the tables compaction writes. |
| `level0_slowdown_writes_trigger` | 20 | L0 tables from which writes slow. |
| `level0_stop_writes_trigger` | 36 | L0 tables at which writes stop. |
| `soft_`/`hard_pending_compaction_bytes_limit` | 64 GiB, 256 GiB | The same two thresholds, counted in L0 bytes. |
| `compression` | `Lz4` | `None`, `Snappy` or `Lz4`; `compression_per_level` overrides it per level. |

Writes never sit and wait out a stall. What a write gets depends on which threshold has been crossed:

- **Slowed.** Writes aren't delayed. A write that sets `WriteOptions::no_slowdown` is refused with `Error::Busy`. If there's no worker and inline compaction is on, each write also runs one flush or compaction step.
- **Stopped.** The write applies nothing and returns `Error::WouldBlock` carrying a `StallWait`. That wait completes once compaction brings the count back under the threshold (see [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html)).
- **Count triggers are level-style.** With `Fifo` or `Universal`, nothing lowers the L0 table count these thresholds watch, so writes can keep getting refused with `Error::Busy`. If you use either style, set both L0 triggers to `0` and bound memory with `max_write_buffer_number` and `hard_pending_compaction_bytes_limit` instead.

### Files, durability and limits

| Option | Default | What it does |
|---|---|---|
| `max_open_files` | 0 (one descriptor per table) | A hard cap on table descriptors. The least recently read tables are closed and reopened on their next read. |
| `durability` | `Eventual` | `Immediate` returns a write once an fsync covers it (see [Durability](https://sourcenetwork.github.io/regolith/docs/durability.html)). |
| `max_key_size`, `max_value_size` | 8 MiB, 64 MiB | Larger keys and values are refused at the call. |
| `evict_compaction_data_from_page_cache` | `false` | Tell the OS to drop the pages compaction streams through. Linux only; a no-op elsewhere. |
| `statistics`, `rate_limiter`, `listeners` | none | The sinks below. |

- **Large stores should set `max_open_files`.** Every live table holds a descriptor, on top of the ones a running compaction is using. In a process with a low `RLIMIT_NOFILE` (256 under macOS launchd), they run out and compaction fails with EMFILE.
- **A miss on a closed table pays an `open`.** A `Blocking` read may wait for a descriptor to free up, while a `CacheOnly` read never waits and sits pending on its queue until one does.

## Statistics

Pass in an `Arc<Statistics>` and the engine records into it on every instrumented path; leave it out and each of those sites costs you a single branch.

`src/metrics.rs`:

```rust
use std::sync::Arc;

use regolith::{Db, Histogram, Options, Statistics, StatsLevel, Ticker};

fn main() -> regolith::Result<()> {
    let stats = Arc::new(Statistics::with_level(StatsLevel::All));
    let db = Db::open("data/agent", Options::default().statistics(Some(Arc::clone(&stats))))?;
    db.put(b"k", b"v")?;
    db.get(b"k")?;

    for ticker in Ticker::ALL {
        println!("{} {}", ticker.name(), stats.get_ticker(*ticker));
    }
    let gets = stats.get_histogram_snapshot(Histogram::DbGet);
    println!("get: {} calls, {} us average, {} us max", gets.count, gets.average(), gets.max);
    Ok(())
}
```

- **Tickers** are counters with stable names of the form `regolith.<surface>.<metric>`, where the surface is one of `write`, `read`, `iter`, `block_cache`, `bloom`, `compaction`, `flush`, `wal`, `snapshot`, `commit`, `manifest` and `policy`. `Ticker::ALL` lists them all. A write is counted only once it has committed, so a failed, refused or conflicting write adds nothing.
- **Histograms** record count, sum, min and max, but no percentiles. `DbGet`, `DbWrite`, `DbIterSeek`, `DbIterNext`, `CompactionTime`, `FlushTime` and `WalWriteTime` measure microseconds; `BytesPerRead` and `BytesPerWrite` measure bytes.
- **Levels.** `StatsLevel::ExceptTimers` skips the latency histograms, along with the clock reads they need. `ExceptHistogramOrTimers` goes further and skips every histogram. Whichever level you choose, the tickers keep counting.
- **Per thread.** Every thread writes to its own shard on its own cache lines, and a read adds the shards up. The result is exact when nothing is updating and monotonic while updates run, but it isn't a consistent snapshot across metrics.
- **One object.** `Db::statistics()` hands back the same `Arc` you passed in. `reset()` zeroes it, `dump()` renders everything as text, and the `regolith.stats` property includes that dump alongside the per-level table counts.

## PerfContext

When you want to know where one call on the current thread spent its time, ask [`PerfContext`](https://docs.rs/regolith/latest/regolith/struct.PerfContext.html). Its counters are thread-local, so the pattern is: set a level, reset, run the call, then capture.

`src/main.rs`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
db.put(b"plan/42", b"x")?;
use regolith::{PerfContext, PerfLevel};

PerfContext::set_level(PerfLevel::EnableTime);
PerfContext::reset();

let _ = db.get(b"plan/42")?;

let snap = PerfContext::capture();
println!("memtables: {} ns, tables: {} ns", snap.get_from_memtable_time_nanos,
    snap.get_from_output_files_time_nanos);
println!("block cache: {} of {} hit", snap.block_cache_hit_count, snap.block_cache_lookup_count);
Ok(())
}
```

- **Levels.** At `Disable`, the default, each site costs one thread-local read. `EnableCount` counts gets, writes, block-cache lookups and hits, and bloom checks. `EnableTime` adds timings for memtable, table and log work.
- **This thread only.** Anything the compaction worker does is counted in the worker's own context, not the caller's.
- **`set_level` returns the previous level**, so you can put it back when a scoped measurement is done.

## Events

An [`EventListener`](https://docs.rs/regolith/latest/regolith/trait.EventListener.html) hears about flushes, compactions, table files, ingests, conflicts and background errors. Since every method has an empty default, you implement just the events you want to hear about.

`src/health.rs`:

```rust
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, Ordering};

use regolith::{BackgroundErrorReason, Db, Error, EventListener, FlushJobInfo, Options};

#[derive(Default)]
struct Health {
    flushes: AtomicU64,
    background_errors: AtomicU64,
}

impl EventListener for Health {
    // Count and return: a listener must not block or call the database.
    fn on_flush_completed(&self, _info: &FlushJobInfo) {
        self.flushes.fetch_add(1, Ordering::Relaxed);
    }

    fn on_background_error(&self, _reason: BackgroundErrorReason, _err: &Error) {
        self.background_errors.fetch_add(1, Ordering::Relaxed);
    }
}

fn main() -> regolith::Result<()> {
    let health = Arc::new(Health::default());
    let db = Db::open("data/agent", Options::default().add_listener(health.clone()))?;
    db.put(b"k", b"v")?;
    Ok(())
}
```

| Method | When |
|---|---|
| `on_flush_completed` | A memtable is in a new L0 table and the manifest edit is applied. |
| `on_compaction_begin`, `on_compaction_completed` | Before a compaction reads its inputs; after it wrote its outputs and applied the edit. |
| `on_table_file_created`, `on_table_file_deleted` | Once per table a flush or compaction writes; once per table a compaction removes. |
| `on_external_file_ingested` | Once per ingested file, placed and in the manifest. |
| `on_background_error` | A flush, compaction, manifest or log operation failed. The engine keeps running. |
| `on_conflict` | A transaction commit lost a race, with the `Conflict` that says why. |
| `on_callback_panic` | A transaction callback panicked after its outcome was decided. |
| `on_wal_tail_discarded` | At open, when replay dropped the end of the newest log. |

- **Synchronous.** Each event runs on the thread that caused it: a flush on the thread that ran it, a compaction on the compaction thread, an ingest on the caller's thread.
- **Never block, never re-enter.** A slow listener stalls the engine, so keep the work cheap or hand it off.
- **Order.** Each event reaches listeners in the order you set and added them; `Options::listeners` replaces the whole list, while `add_listener` appends to it.
- **Panics.** If a listener panics while a commit's memtable rotation is running it, that commit fails with `Error::CallbackPanicked` and the database stays read-only until you reopen it.

## Rate limits

A [`RateLimiter`](https://docs.rs/regolith/latest/regolith/trait.RateLimiter.html) caps how many bytes background work writes, so a compaction burst can't take the disk away from foreground reads. Regolith ships one, `TokenBucketRateLimiter`: a single token bucket kept in a few atomics, with no lock.

`src/main.rs`:

```rust
fn main() {
use std::sync::Arc;

use regolith::{Options, Priority, RateLimiter, TokenBucketRateLimiter};

// 64 MiB/s sustained, 8 MiB served at once from a full bucket.
let limiter = Arc::new(TokenBucketRateLimiter::new(64 << 20, 8 << 20));
let options = Options::default().rate_limiter(Some(limiter.clone() as Arc<dyn RateLimiter>));
assert!(options.get_rate_limiter().is_some());

// Later, from any thread: takes effect for every byte not yet served.
limiter.set_bytes_per_second(16 << 20);
println!("{} bytes through", limiter.get_total_bytes_through(Priority::Low));
}
```

- **Workers only.** Regolith calls `request` only on its compaction worker threads. It makes one call for each table a flush or compaction wrote, with the table's size and `Priority::Low`, before the table is installed. Work that Regolith runs on a caller's thread (a flush, a `compact_step`, a job at a queue's poll) is never throttled.
- **So with no worker it does nothing.** With `max_background_compactions(0)`, every byte comes from the caller's own work, at the caller's pace.
- **`0` turns it off.** Set the rate to `0` and every request goes through immediately; turn it back on later and the bucket starts out full.
- **Your own.** Writing one yourself means implementing a single method. Any limiter can be shared between databases by passing each the same `Arc`. If your limiter panics, that flush fails with `Error::CallbackPanicked` and is retried.

## Health

A failing flush or compaction doesn't stop the engine; the job is simply retried. A lasting fault (a full disk, an exhausted descriptor table, a missing file) fails every retry the same way, though, so rather than let writers wait forever, Regolith reports it.

- **`Error::BackgroundFailed`.** A write that's stalled behind a job whose last attempt failed gets this error. It carries `job` (`"flush"` or `"compaction"`), `hazard` (for example `"disk full"`) and, as `source`, the I/O error with its OS code. Once the job succeeds, later writes do too.
- **`Db::write_latch()`.** While the database accepts writes, you get `None`. Once it refuses them until a reopen, you get `Some(error)`, holding either `Error::WalLatched` (a log failure the engine couldn't undo) or `Error::CallbackPanicked` with `latched` set. Checking costs one atomic load and no I/O. Once set, the latch stays for as long as that handle is open.
- **Disk space.** Once after open, Regolith checks the filesystem as background work, so the open itself never waits on it. You get a warning in the log when free space is under 1 GiB or 5% of the total, or free inodes are under 10,000 or 5% of a fixed inode table. Nothing is gated on what it finds; you just get the log line.
- **`Db::capabilities()`** tells you which crash guarantees the environment actually provides (see [Platforms](https://sourcenetwork.github.io/regolith/docs/platforms.html)).

Properties expose the engine's state, either as text (`Db::get_property`) or as a number (`Db::get_int_property`):

| Property | Value |
|---|---|
| `regolith.background-errors` | Failed background job attempts since open. |
| `regolith.disk-available-bytes`, `-inodes` | What the environment reports; absent where it reports nothing (`StdEnv` reports them on Unix, not on Windows or WASI). |
| `regolith.num-files-at-level<N>`, `regolith.total-sst-files-size` | Tables at level N; bytes in all tables. |
| `regolith.cur-size-all-mem-tables` | Bytes in the active and sealed memtables. |
| `regolith.block-cache-usage`, `-capacity` | Bytes held and the budget. |
| `regolith.num-snapshots`, `regolith.oldest-snapshot-time` | Live snapshots, and when the oldest was taken. |
| `regolith.num-uncounted-tables` | Tables whose deletions are still being counted in the background. |
| `regolith.stats`, `regolith.levelstats`, `regolith.sstables`, `regolith.options` | Text: the statistics dump, a per-level table, the tables, the options in effect. |

#### Built for people

- A stalled write waits, and someone reads the logs to learn why.
- Nobody learns the database went read-only until the next write fails.

#### Built for agents

- A stalled write behind a failing job returns `BackgroundFailed` with the job and the OS error.
- `write_latch()` reports the latch in one load, before anyone tries another write.

## Checklist

- **Durability.** Use `Immediate` wherever an acknowledged write has to survive a power cut, and check `Db::capabilities()` on the target.
- **Memory.** Budget for `write_buffer_size` times the number of memtables in memory, plus `block_cache_size`, then watch `regolith.cur-size-all-mem-tables` and `regolith.block-cache-usage` under load.
- **Descriptors.** On a large store, keep `max_open_files` under the process's descriptor limit.
- **Compaction.** Keep a compaction worker on any platform that has threads. If you use `Fifo` or `Universal`, set both L0 count triggers to `0`.
- **Background I/O.** Add a `TokenBucketRateLimiter` if compaction bursts hurt foreground latency.
- **Metrics.** Install `Statistics` and export every ticker in `Ticker::ALL` by name. Switch to `StatsLevel::ExceptTimers` if the clock reads cost more than you want to pay.
- **Alerts.** Count `on_background_error`, watch `regolith.background-errors` and the disk properties, and handle `Error::BackgroundFailed` and `Error::WouldBlock` in your write path.
- **Latch.** Check `write_latch()` before retrying writes, since only a reopen clears it.
- **Backups.** Schedule `BackupEngine::create_backup` and `purge_old_backups`, and test a restore (see [Backups and checkpoints](https://sourcenetwork.github.io/regolith/docs/backups.html)).
- **Shutdown.** Call `Db::close` when you're done, after `Db::wait_for_snapshots` if readers must finish first.
- **Numbers.** Measure on your own hardware. Reference figures are on the [performance page](https://sourcenetwork.github.io/regolith/perf.html).

The page: https://sourcenetwork.github.io/regolith/docs/production.html
