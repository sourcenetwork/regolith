# Setup

Add the crate, open a database, write and read your first keys.

> **Why it matters for agents**
>
> An agent that needs a store shouldn't have to provision a service, open a port or install a C toolchain first. Regolith is a single Rust dependency that opens a directory, or memory, inside the agent's own process. The same few calls work on a server, in a test, in a browser and on a device.

## Add the crate

Regolith is published on crates.io as `regolith`, and the current release is 0.2.6.

`Cargo.toml`:

```toml
[dependencies]
regolith = "0.2"
```

- **Rust 1.99 or newer.** The crate uses edition 2024, and its `rust-version` is 1.99.
- **Pure Rust.** You don't need a C or C++ toolchain, bindgen or any system library. Compression and encryption are pure Rust too.
- **No async runtime.** Calls are plain functions. Compaction runs on a background thread, or on the calling thread where there are no threads.

You can turn on two optional features:

| Feature | What it adds |
|---|---|
| `testing` | The `regolith::testing` module: property checks you run in your own test suite against your own implementations of Regolith's traits. Add it under `[dev-dependencies]`. Not built for wasm. |
| `critical-section` | Atomics for a target with no hardware compare-and-swap, such as `thumbv6m-none-eabi`. Your binary must also depend on `critical-section` and pick a platform implementation. |

## Open a database

[`Db::open`](https://docs.rs/regolith/latest/regolith/struct.Db.html#method.open) opens the database in a directory and creates it if it doesn't exist. It takes the path and an [`Options`](https://docs.rs/regolith/latest/regolith/struct.Options.html), and returns `regolith::Result<Db>`.

`src/main.rs`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
    let db = Db::open("my_db", Options::default())?;
    db.put(b"hello", b"world")?;
    db.close()
}
```

- **One handle per directory.** The directory stays locked while the database is open, so a second open of it fails, whether it comes from this process or another one.
- **Share the handle.** `Db` is `Send` and `Sync`, and every call takes `&self`, so you can put it in an `Arc` and hand it to as many threads as you like.
- **Options are checked first.** An invalid combination fails before any file is touched, and `Options::validate` runs the same check on its own.
- **A thread is started.** With the default options, open starts one compaction worker. On a platform that can't start a thread, open fails with `Error::Io` of kind `Unsupported`, so set `max_background_compactions(0)` there. Every wasm target already defaults to 0.
- **Read-only.** `Db::open_read_only` replays the log, so it sees every committed write, but it never creates, rewrites or deletes anything. A write through it fails with `Error::ReadOnly`.

## Write and read keys

Keys and values are byte slices. `put` sets a key, `get` returns a copy of its value, and `delete` removes it.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
db.put(b"user:1", b"ada")?;
assert_eq!(db.get(b"user:1")?.as_deref(), Some(&b"ada"[..]));
assert!(db.has(b"user:1")?);

db.delete(b"user:1")?;
assert_eq!(db.get(b"user:1")?, None);
Ok(())
}
```

`get` returns `Option<Vec<u8>>`. If you want to read without copying, `get_slice` returns a [`DbSlice`](https://docs.rs/regolith/latest/regolith/struct.DbSlice.html), which borrows the bytes the database already holds and derefs to `[u8]`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
db.put(b"user:1", b"ada")?;
if let Some(value) = db.get_slice(b"user:1")? {
    assert_eq!(&*value, b"ada");
}
Ok(())
}
```

When several writes must land together, put them in a [`WriteBatch`](https://docs.rs/regolith/latest/regolith/struct.WriteBatch.html), which applies all of its operations or none of them.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
use regolith::WriteBatch;

let mut batch = WriteBatch::new();
batch.put(b"plan:7", b"draft");
batch.put(b"plan:7:step:1", b"search");
batch.delete(b"plan:6");
db.write(batch)?;
Ok(())
}
```

- **Size limits.** By default a key can be up to 8 MiB and a value up to 64 MiB (`max_key_size`, `max_value_size`).
- **Visibility.** Once a write returns `Ok`, every read that starts after it sees it.
- **Durability.** By default a write is handed to the operating system but not synced, so it survives a crash of the process but not a power cut. See [Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html).

[Reads and writes](https://sourcenetwork.github.io/regolith/docs/reads-writes.html) covers the rest of the surface, including merges, range deletes and scans.

### When a write is stopped

No write waits on the engine. If background work falls far enough behind (too many level 0 tables, too many memtables, or too many bytes waiting for compaction), a write applies nothing and returns `Error::WouldBlock` with a stall wait. If your program would rather wait on its own thread, wrap the call in [`through_stalls`](https://docs.rs/regolith/latest/regolith/fn.through_stalls.html):

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
use regolith::through_stalls;

through_stalls(|| db.put(b"key", b"value"))?;
Ok(())
}
```

A program that must not block a thread can wait on the stall through its own I/O queue instead; see [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html). `through_stalls` isn't available on wasm32.

## Close or drop

[`close`](https://docs.rs/regolith/latest/regolith/struct.Db.html#method.close) syncs the write-ahead log, ends it with a record saying it's complete, and then stops the background work. Once it returns, every write survives a power cut, whichever durability mode you use.

- **Close is optional.** If you drop a database without calling `close`, the next open recovers it, just as it would after a crash.
- **Close is repeatable.** You may call it more than once. After close, every call on the handle that returns a `Result` fails with `Error::Closed`.
- **The lock outlives close.** The directory stays locked until the handle, and every snapshot, iterator and transaction made from it, have been dropped.
- **Open transactions are aborted.** A transaction that's open when `close` begins is aborted, and committing it later fails with `Error::Closed`. A transaction that had already begun to commit is left to finish.
- **A failed sync.** If the final sync fails, `close` returns the error, and the database refuses writes until you reopen it.

## Options

Start from a profile and chain one builder method per option; each method is named after the option it sets.

```rust
fn main() -> regolith::Result<()> {
use regolith::{CompressionType, DurabilityMode, Options};

let options = Options::default()
    .write_buffer_size(64 * 1024 * 1024)
    .block_cache_size(512 * 1024 * 1024)
    .compression(CompressionType::Lz4)
    .durability(DurabilityMode::Immediate);
regolith::Db::open("tuned", options)?;
Ok(())
}
```

| Profile | For |
|---|---|
| `Options::default()` | A server: one compaction worker, a 64 MiB memtable, a 512 MiB block cache. |
| `Options::embedded()` | A small device: small buffers, no block cache, no background worker, compaction run by the writers. |
| `Options::wasm()` | A wasm module, in a browser or under a WASI host: no background worker and a small block cache. |
| `Options::memory()` | A database that lives only in memory and goes with the handle. Sized from `embedded()`. |

Most programs only touch a handful of settings at first:

| Setting | Default | What it does |
|---|---|---|
| `durability` | `Eventual` | `Immediate` syncs the log before a write returns; many concurrent writers share one sync. |
| `write_buffer_size` | 64 MiB | How large the memtable grows before it is written to a table. |
| `block_cache_size` | 512 MiB | Bytes of decompressed blocks kept in memory. `0` turns the cache off. |
| `compression` | `Lz4` | Codec for table blocks: `Lz4`, `Snappy` or `None`. |
| `max_background_compactions` | 1 (0 on wasm) | Compaction worker threads. `0` runs compaction on the calling thread. |

The full list, with advice on tuning for production, is in [Production](https://sourcenetwork.github.io/regolith/docs/production.html) and on [`Options`](https://docs.rs/regolith/latest/regolith/struct.Options.html).

## Databases for tests

`Options::memory()` puts the whole database in memory: there's no directory, and nothing is left behind to clean up. It doesn't start a thread, and compaction runs on the calling thread.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("scratch", Options::memory())?;
db.put(b"k", b"v")?;
Ok(())
}
```

Regolith reaches its file system through an [`Env`](https://docs.rs/regolith/latest/regolith/env/trait.Env.html). [`MemEnv`](https://docs.rs/regolith/latest/regolith/env/struct.MemEnv.html) keeps a file system in memory, and every clone of it sees the same files. If you keep a clone, a test can drop the database and open it again to check what it recovers:

`tests/reopen.rs`:

```rust
use std::sync::Arc;
use regolith::{Db, MemEnv, Options};

#[test]
fn a_write_survives_a_reopen() -> regolith::Result<()> {
    let env = MemEnv::new();
    let options = || Options::memory().env(Arc::new(env.clone()));
    {
        let db = Db::open("/db", options())?;
        db.put(b"k", b"v")?;
    } // dropped without close: the next open replays the log
    let db = Db::open("/db", options())?;
    assert_eq!(db.get(b"k")?.as_deref(), Some(&b"v"[..]));
    Ok(())
}
```

- **Real files.** For tests against the disk, use a temporary directory and `Options::default()`.
- **Other environments.** `Options::env` also accepts the WASI and browser environments; see [Platforms](https://sourcenetwork.github.io/regolith/docs/platforms.html).

The page: https://sourcenetwork.github.io/regolith/docs/setup.html
