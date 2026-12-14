# Why Regolith

The data layer agents need, and why the tools built for people fall short.

> **Why it matters for agents**
>
> People pause between requests; agents don't. They run many at once, branch and retry, and keep going with nobody watching, on a server, in a browser tab or on a device. Most of the data tools agents use today were built for the human pace; Regolith is an embedded key-value engine built for theirs. Writers don't take turns, readers never wait, no call stalls a thread, and the engine recovers from a crash on its own.

## Software that waits for people

Most data tools were designed around a person at a keyboard. A request comes in, the tool answers, and then nothing happens until the next one. That pause hides a lot of cost. A writer can hold a lock while it works, and each commit can pay for its own sync to disk. Readers queue behind writers, and after a crash a person looks over the recovery before the service comes back.

Agents take the pause away: a planner hands work to many workers, and each one reads, calls a tool, writes down what it learned, and starts again. So the work comes in bursts, from many threads at once, and often from inside an async runtime. There, one blocked thread stops every task scheduled on it. At human speed nobody noticed those costs; at agent speed, they set the limit.

#### Built for people

- One request at a time, with a pause to think in between.
- A server you call over the network.
- Calls that block until the disk answers.
- Readers that wait for writers.
- An operator who watches recovery after a crash.

#### Built for agents

- Writers arriving in bursts, sharing one commit pipeline and one sync.
- A library inside the agent's own process.
- Calls that finish, or return `Pending` or `WouldBlock` right away.
- Readers that load a published view without taking a lock.
- Recovery that judges a torn log by itself and reports what it dropped.

## What agents do to a data layer

Each thing an agent does puts its own demand on storage. Regolith meets each one with a mechanism rather than a setting you have to find.

### Many writers, in bursts

Every commit goes through a single lock-free pipeline, where it claims a slot with one atomic add. Whichever thread reaches a slot moves it along, so no writer ever waits for some other thread to be scheduled. Commits whose records reach the log together share one sync, so a crowd of durable writers pays for far fewer syncs than it makes writes. Readers load the published view wait-free, which means they never wait on a writer. See [Reads and writes](https://sourcenetwork.github.io/regolith/docs/reads-writes.html) and [Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html).

### State that commits whole or vanishes

An agent tries things, and whatever it tries has to land as one unit or leave no trace. A [`WriteBatch`](https://docs.rs/regolith/latest/regolith/struct.WriteBatch.html) applies atomically. A transaction, optimistic or pessimistic, commits all of its writes or none of them. You choose its isolation, from `ReadCommitted` to `Serializable`, and savepoints let you undo part of the work. Because a [`Transaction`](https://docs.rs/regolith/latest/regolith/struct.Transaction.html) buffers reads and writes through `&self`, several workers can share one. When a transaction loses a race, the error names the key and the write that won, and `transact` retries with that reason in hand. And while writers carry on, a snapshot keeps reading one point in time. See [Transactions](https://sourcenetwork.github.io/regolith/docs/transactions.html) and [Snapshots](https://sourcenetwork.github.io/regolith/docs/snapshots.html).

### Calls from inside async runtimes

Agent frameworks run many tasks on a few threads, so a storage call that blocks one thread stalls every task on it. A read through `ReadMode::CacheOnly` never touches the device; on a cache miss it returns `WouldBlock` right away, and the block gets read later, when the thread polls its own [`IoQueue`](https://docs.rs/regolith/latest/regolith/struct.IoQueue.html). `commit_nowait` hands back a [`CommitTicket`](https://docs.rs/regolith/latest/regolith/struct.CommitTicket.html), a `Future` of the commit's outcome. When a stall stops a write, the call returns a wait instead of putting the thread to sleep. And none of it requires an async runtime. See [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html).

### Running everywhere

Agents run wherever the user is. Regolith is pure Rust, with no C toolchain and no foreign code, and the same engine runs on Linux, macOS and Windows. It runs on `wasm32-wasip1` through a preopened directory, and in a browser on `wasm32-unknown-unknown` through the origin private file system. Small boards get `Options::embedded()`, and `MemEnv` keeps the whole thing in memory. Where there are no threads, compaction runs on the calling thread. See [Platforms](https://sourcenetwork.github.io/regolith/docs/platforms.html).

### Running unattended

After a power cut, nobody is around to read the log and decide what happened. So every log record carries the offset that the last completed sync made durable. At open, recovery drops any tail that no sync covered: it truncates the tail and reports it through a warning, statistics tickers and an event. If a surviving record proves some bytes were synced and those bytes are damaged, Regolith refuses to open rather than guess. And if the log fails in a way the engine can't undo, writes stop with a typed error while reads carry on. See [Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html).

### Private data, keys the caller owns

Agents keep people's conversations, documents and credentials. With a [`KeyProvider`](https://docs.rs/regolith/latest/regolith/trait.KeyProvider.html) installed, every table block, log record and manifest batch is sealed with AES-256-GCM-SIV under the provider's current key. The keys stay with you: each file names the key it was sealed under, and a database opened without the key it needs refuses to open. See [Encryption at rest](https://sourcenetwork.github.io/regolith/docs/encryption.html).

### Replay and audit

You need to be able to replay what an agent did, in the order it did it. `Transaction::append` adds an entry to a commit-ordered log. At commit, the entry takes the next position, numbered densely from 1 in commit order. An append whose once key already holds a position writes nothing, so a retried step isn't recorded twice. A transaction's commit returns the sequence at which its writes became visible, and so does `write_sequenced`. A [`TailingIter`](https://docs.rs/regolith/latest/regolith/struct.TailingIter.html) keeps reading new keys as writers add them. See [Transactions](https://sourcenetwork.github.io/regolith/docs/transactions.html) and [Iterators and streams](https://sourcenetwork.github.io/regolith/docs/iterators.html).

## What Regolith is

Regolith is an embedded, ordered key-value engine for Rust. Keys and values are bytes, kept in a log-structured merge tree inside your process ([How it works](https://sourcenetwork.github.io/regolith/docs/how-it-works.html)). However many threads write, their commits share one lock-free pipeline, and readers never take a lock ([Reads and writes](https://sourcenetwork.github.io/regolith/docs/reads-writes.html)). Every write gets a sequence number, which lets a snapshot read one point in time without blocking any writer ([Snapshots](https://sourcenetwork.github.io/regolith/docs/snapshots.html)). Transactions come in optimistic and pessimistic forms, at any level from read committed up to serializable ([Transactions](https://sourcenetwork.github.io/regolith/docs/transactions.html)), and both reads and commits can run without blocking the calling thread ([Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html)). You shape the data with column families, merge operators, compaction filters, TTL and conflict-free counters ([Shaping data](https://sourcenetwork.github.io/regolith/docs/data-model.html)). A write-ahead log makes commits durable, and recovery settles a torn tail without anyone's help ([Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html)). You can seal data at rest under keys you own ([Encryption at rest](https://sourcenetwork.github.io/regolith/docs/encryption.html)), and back it up, checkpoint it and restore it ([Backups and checkpoints](https://sourcenetwork.github.io/regolith/docs/backups.html)). Regolith runs on servers, in browsers and on devices ([Platforms](https://sourcenetwork.github.io/regolith/docs/platforms.html)).

## What it is not

- **Not a server.** It's a library linked into your program. There's no network protocol and no process to run; if other machines need to reach it, you build the server.
- **Not SQL.** There's no query language, no schema and no secondary index. Keys sort as bytes, so you design the key layout and build any indexes on top.
- **Not a vector store.** There are no embeddings and no similarity search. If you need them, you build them on top.
- **Not replicated.** Each database lives on a single machine. Backups, checkpoints and table ingest move data around, but nothing keeps two copies in step.
- **Not tuned for very large values.** Values are stored inline, so every compaction that touches a key rewrites its value. The default `max_value_size` is 64 MiB.
- **Not 1.0.** The API is small and its shape is settled, but it can still break before 1.0.

## How it is checked

Trust in a storage engine should rest on evidence, and all of the evidence below lives in the source tree and runs in continuous integration.

- **TLA+ models.** The concurrent and durable protocols are specified in TLA+ and model checked: the commit pipeline, log recovery, compaction, the block cache, the lock table, backups and more. Each model has passing configurations, plus one configuration per guard that removes the guard and must then fail on a named invariant.
- **Lean proofs.** Data structures and rules that must hold at every size are proved in Lean. An audit fails the build if any proof rests on an unfinished step, or on an assumption beyond Lean's three standard axioms.
- **Loom models.** Loom explores every thread interleaving of the lock-free structures on production types: the memtable skip list and arena, the read view, the snapshot registry, the I/O queues and the sync primitives.
- **Crash, power-loss and corruption suites.** A harness kills a child process at byte-exact points in the write path. Power-loss tests run the child under a fault-injecting shim, which then throws away every byte the child never synced, and the shim has its own tests to prove each fault fired. Corruption sweeps truncate a log, a table and a manifest at every byte offset, and flip every single bit. After each one, the reopened database must hold a valid prefix of the history or refuse to open.
- **Transaction histories.** An independent consistency checker verifies recorded histories at each isolation level. Suites for serial histories and multi-version invariants run alongside it.
- **Fuzzing.** Fuzz targets cover the decoders for the log, manifest, table, block, range tombstones and write batches, plus sequences of API calls.
- **Unsafe code.** The few modules that use `unsafe` run under Rust's undefined-behaviour interpreter.
- **Every target.** The test suite runs on Linux, macOS and Windows, and separate jobs build and run the engine for WASI, the browser and embedded targets.

> **Counted from the tree**
>
> At version 0.2.6, the repository holds 60 TLA+ modules with 642 model-checking configurations, 58 Lean files and 7 fuzz targets. For speed, see [Performance](https://sourcenetwork.github.io/regolith/perf.html).

The page: https://sourcenetwork.github.io/regolith/docs/why.html
