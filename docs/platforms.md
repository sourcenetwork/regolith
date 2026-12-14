# Platforms

One engine runs on servers, under WASI, in a browser tab and on small Linux boards, and writes the same files on each.

> **Why it matters for agents**
>
> Agents run where the work is: on a server, in a browser tab, in a sandboxed wasm host or on a device at the edge. Data tools built for people usually put a server in the middle. A tab or a device can't reach that server offline, and a sandbox may not allow the call in the first place. Regolith is a pure Rust library with no C toolchain. It reaches the host through a single trait, and where there are no other threads, it runs compaction on the calling thread.

## Targets

| Target | Start from | Environment | Compaction |
|---|---|---|---|
| Linux, macOS (x86_64, aarch64) | `Options::default()` | `StdEnv` | Background worker |
| `wasm32-wasip1` | `Options::wasm()` | `WasiEnv`, chosen for you | Calling thread |
| `wasm32-unknown-unknown` (browser) | `Options::wasm()` | `OpfsEnv`, mounted by you | Calling thread |
| Linux-class boards with `std` | `Options::embedded()` | `StdEnv` | Calling thread (set a worker if a core is spare) |
| Anywhere, in memory only | `Options::memory()` | `MemEnv` | Calling thread |

The presets are plain [`Options`](https://docs.rs/regolith/latest/regolith/struct.Options.html) values with no target-only fields, so any of them builds and opens on any host. Each one sizes the write buffer, block cache, tables and stall thresholds for its target. Its docs.rs entry lists every value, and you can adjust any of them through the usual builder methods.

## The Env trait

The engine never makes a filesystem or thread call of its own. Everything that touches the host goes through the [`Env`](https://docs.rs/regolith/latest/regolith/env/trait.Env.html) you set on `Options::env`. That covers directories, positional reads, writes, the write-ahead log, rename, hard links, directory sync, the directory lock, the two clocks, thread spawn and free disk space.

`src/main.rs`:

```rust
use std::sync::Arc;

use regolith::{Db, MemEnv, Options};

fn main() -> regolith::Result<()> {
    let env = MemEnv::new();
    let db = Db::open("scratch", Options::memory().env(Arc::new(env.clone())))?;
    db.put(b"k", b"v")?;

    // Clones share one filesystem, so the caller can look inside it.
    println!("{} files, {} bytes", env.file_count(), env.total_bytes());
    Ok(())
}
```

- **Shared across threads.** An `Env` must be `Send + Sync + Debug`, since the compaction worker holds the same `Arc` as a writer.
- **Paths are opaque.** Regolith only ever joins names onto the directory you gave it, so a backend with a flat namespace can treat each path as a key.
- **Streaming directory walks.** `read_dir` must hand back a bounded batch at a time, never the whole listing.
- **Override `open_log`.** The default write-ahead log puts every log write behind one lock. That's correct, but commits end up waiting on each other, and it breaks the promise that `IoQueue::poll` never waits on another thread. Every environment in the crate overrides it, and if yours can write at an offset, it should too.
- **The cached read path never reaches it.** A block-cache hit returns before any file is touched, so the `Env` never sees it.

## The backends

### StdEnv

[`StdEnv`](https://docs.rs/regolith/latest/regolith/struct.StdEnv.html) is the default. It's built on `std::fs`, `std::thread` and `std::time`, with positional reads and log writes at an offset. `regolith::env::std_env()` returns the right environment for the target, so if you never name one, you get `WasiEnv` under WASI.

### WasiEnv

Under `wasm32-wasip1` and `wasm32-wasip2`, `std::fs` works once the host preopens a directory for the module (`wasmtime run --dir=HOSTDIR::/data`). `WasiEnv` runs on real files by delegating to `StdEnv`, and it differs only where the platform does. There are no threads (`spawn` fails with a message that says so), no directory sync, no file lock and no page-cache hint. It's exported only when you compile for WASI.

### MemEnv

[`MemEnv`](https://docs.rs/regolith/latest/regolith/struct.MemEnv.html) keeps the filesystem in lock-free maps in memory, and nothing outlives the process. Its clocks only move when you move them (`advance_micros`, `set_clocks`), which keeps time-dependent tests deterministic. Because it starts no threads, `Options::memory()` sets `max_background_compactions(0)`.

### OpfsEnv

`wasm32-unknown-unknown` has no filesystem at all, and every `std::fs` call reports `Unsupported`. On that target, and only there, Regolith compiles `regolith::env::opfs::OpfsEnv`, which stores the database in the browser's Origin Private File System. See [In the browser](https://sourcenetwork.github.io/regolith/docs/platforms.html#browser).

## Host capabilities

Not every host has hard links, directory sync, cross-process locks or threads. Each backend reports what it has through [`Capabilities`](https://docs.rs/regolith/latest/regolith/env/struct.Capabilities.html), and `Db::capabilities()` passes that on to you, so the database never claims a guarantee it isn't giving.

`src/main.rs`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("scratch", Options::memory())?;
let caps = db.capabilities();
if !caps.durable_sync {
    // A sync here does not make bytes durable: treat every write as volatile.
}
if !caps.sync_dir {
    // File contents survive a crash, but a create, rename or unlink may not.
}
Ok(())
}
```

| Flag | StdEnv (Linux, macOS) | WasiEnv | MemEnv | OPFS, worker | OPFS, main thread |
|---|---|---|---|---|---|
| `hard_link` | yes | yes | no | no | no |
| `sync_dir` | yes | no | no | yes | no |
| `atomic_rename` | yes | yes | yes | yes | yes |
| `file_lock` | yes | no | no | no | no |
| `threads` | yes | no | no | no | no |
| `durable_sync` | yes | yes | no | yes | no |

- **No hard links.** [Checkpoints](https://sourcenetwork.github.io/regolith/docs/backups.html) copy the bytes instead of linking them.
- **No file lock.** Nothing keeps a second process out. Every environment still refuses a second `Db` on the same directory within one process, and on a single-process target that's the whole guarantee.
- **No threads.** If you ask for a compaction worker, `Options::validate` fails with `Error::InvalidArgument` naming `max_background_compactions`, and so does the open.

## Worker threads or inline compaction

Regolith starts no thread besides the compaction worker, plus one log writeback thread if you turn on `Options::log_writeback` alongside a worker. `Options::max_background_compactions` sets how many workers there are. The default is `1` where the target has threads (`DEFAULT_MAX_BACKGROUND_COMPACTIONS`) and `0` on every wasm target. With more than one, compactions that don't overlap run in parallel, though L0 compactions still run one at a time.

With `0`, no thread starts, and compaction runs on whichever thread asks for it. Which thread that is depends on `Options::inline_compaction`:

- **On** (the default when there's no worker). When a stall threshold stops a write, the write leaves one flush or compaction step on its thread's [`IoQueue`](https://sourcenetwork.github.io/regolith/docs/non-blocking.html), and each poll runs one step until the stall clears. A thread with no queue runs the steps inline, within a bound, and its write goes ahead once they've cleared the stall.
- **Off.** You drive compaction yourself. A stopped write returns its wait, and the wait completes once you clear the stall with `Db::compact_step` or `Db::flush`.

`src/main.rs`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("scratch", Options::default())?;
db.put(b"k", b"v")?;
use regolith::CompactionOutcome;

// Drain pending compaction between agent steps, on this thread.
loop {
    match db.compact_step()? {
        CompactionOutcome::DidWork => continue,
        CompactionOutcome::Contended => std::thread::yield_now(),
        CompactionOutcome::Idle => break,
    }
}
Ok(())
}
```

Neither mode needs an async runtime. Jobs like `compact_range`, `checkpoint` and `ingest_external_files` run on the worker if there is one. Otherwise they run on the caller's queue, or inline when there's no queue.

## In the browser

First mount OPFS, then open the database at the path the mount gives you. `Options::wasm()` can't do the mount for you, because mounting is async.

`src/lib.rs (wasm32-unknown-unknown)`:

```rust
async fn run() -> regolith::Result<()> {
use regolith::env::opfs::{OpfsEnv, OpfsOptions};
use regolith::{Db, Options};

let env = OpfsEnv::mount("agent-memory", OpfsOptions::default()).await?;
let db = Db::open(env.db_path(), Options::wasm().env(env.as_env()))?;

db.put(b"k", b"v")?;
db.close()?;
// Main-thread (mirror) mode only: close cannot await, so the host persists.
env.persist().await?;
Ok(())
}

fn main() {
    let _ = run;
}
```

Since the same module can run in a Worker or on the main thread, the mount checks where it's running and picks one of two modes (`env.mode()` tells you which):

| Mode | Where | How it stores | Durable |
|---|---|---|---|
| `OpfsMode::Sah` | Web Worker | A pool of synchronous access handles, served straight from storage | At each sync |
| `OpfsMode::Mirror` | Main thread | The whole database in linear memory, written back whole-file | Only once `persist()` resolves |

- **`OpfsOptions`.** In worker mode, the mount opens `initial_slots` handles (default 64), and `grow_pool` adds more. `max_resident_bytes` (default 32 MiB) caps the mirror, because wasm linear memory is never given back to the host. `force_mode` pins a mode, but forcing `Sah` anywhere other than a worker fails at mount with `OpfsError::SyncHandlesUnavailable`.
- **Use `db_path()`.** Regolith records the paths it's given, so a database written under one path won't show up under another.
- **Watch the mirror.** `pending_bytes()` tells you how much isn't persisted yet, and `resident_bytes()` how much is held in memory.

## Small devices

`Options::embedded()` is meant for Linux-class boards with `std`. It sets a 256 KiB write buffer, small tables, low stall thresholds and compaction on the calling thread. It skips the block cache, since the board's page cache absorbs re-reads, and it gives a page-cache hint so compaction doesn't evict hot pages. If your board has a spare core, set `max_background_compactions(1)`.

`Options::wasm()` differs from it on purpose. A wasm module has no page cache, so this preset keeps a 1 MiB block cache with one shard. Its arena also hands memory pages back to the next memtable: linear memory only ever grows, and this keeps the growth as small as it can be.

| Tier | Example targets | State |
|---|---|---|
| Server | `x86_64-unknown-linux-gnu`, `aarch64-unknown-linux-gnu` | Supported |
| wasm | `wasm32-wasip1`, `wasm32-unknown-unknown` | Supported, one thread |
| Embedded with `std` | `armv7-unknown-linux-gnueabihf`, `aarch64-unknown-linux-gnu`, esp-idf | Supported |
| Embedded `no_std` | `thumbv7em-none-eabi`, `thumbv6m-none-eabi`, `riscv32imac-unknown-none-elf` | Not supported: does not build today |

- **Atomics everywhere.** The engine's atomics are native where the target has them and fall back where it doesn't, so a server build pays nothing for the fallback.
- **The `critical-section` feature.** It forwards to the atomics fallback on cores without compare-and-swap, and your binary must also pick a `critical-section` implementation. It's one step toward `no_std`, not support for it.
- **Measure on the target.** The presets bound what Regolith reserves, not what your keys and values cost. You'll find measured figures on the [performance page](https://sourcenetwork.github.io/regolith/perf.html).

## The same files everywhere

Tables, logs and the manifest are encoded with explicit byte orders rather than the machine's own, so the on-disk format doesn't depend on the target. A directory written by a native build opens under `wasm32-wasip1`, and one written under `wasm32-wasip1` opens natively.

`shell`:

```sh
cargo run --release --example xplat_format -- --dir DIR --mode write
wasmtime run --dir=DIR::/data target/wasm32-wasip1/release/examples/xplat_format.wasm \
    -- --dir /data --mode verify
```

`examples/xplat_format.rs` writes a fixed dataset (puts, deletes, a range delete, overwrites) with identical options on both sides, then checks every key on the other side. Any difference in format would show up as a missing key or a wrong value. `tools/regolith-wasm-probe` runs a full lifecycle (write, read, scan, compact, close, reopen, read back) on a single-threaded host and exits non-zero on any mismatch.

Each change goes through these checks in CI:

- **WASI.** CI builds the probe for `wasm32-wasip1`, runs it under wasmtime with the embedded profile and publishes its linear-memory high-water mark.
- **Browser.** An OPFS round trip runs in a headless browser through `wasm-bindgen-test`.
- **Embedded.** CI checks the library, the tools and the examples for `aarch64-unknown-linux-gnu` and `armv7-unknown-linux-gnueabihf`. It also measures and publishes the memory high-water mark and the worst-case stack depth of each path.

The page: https://sourcenetwork.github.io/regolith/docs/platforms.html
