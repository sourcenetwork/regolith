# Reads and writes

Put, get, delete, atomic batches, zero-copy values and range deletes: the calls every program makes.

> **Why it matters for agents**
>
> An agent run is many workers writing intermediate state at once: a plan, a tool result, a retry counter, a partial answer. Storage built for a person at a keyboard puts a server round trip, and often a write lock, in front of each of those writes, and it makes readers wait on writers. Regolith is a library inside your process instead. Any thread can call it through `&self`, a step's writes land together in one atomic batch, and reads take no lock.

## Put, get, delete

A [Db](https://docs.rs/regolith/latest/regolith/struct.Db.html) maps byte keys to byte values. Use `put` to set a key, `get` to read it and `delete` to remove it. Keys sort as bytes, and every key and value is a `&[u8]`.

`src/main.rs`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
    let db = Db::open("my_db", Options::default())?;

    db.put(b"task:42:state", b"running")?;
    assert_eq!(db.get(b"task:42:state")?.as_deref(), Some(&b"running"[..]));

    assert!(db.has(b"task:42:state")?);
    assert_eq!(db.get_size(b"task:42:state")?, Some(7));

    db.delete(b"task:42:state")?;
    assert_eq!(db.get(b"task:42:state")?, None);
    Ok(())
}
```

- **Every call takes `&self`.** `Db` is `Send` and `Sync`, so you can put it in an `Arc` and call it from as many threads as you like. There's no per-thread handle to open.
- **`get` copies, `get_slice` doesn't.** `get` is `get_slice` plus a copy, and it returns `Option<Vec<u8>>`. See [Zero-copy values](https://sourcenetwork.github.io/regolith/docs/reads-writes.html#zero-copy).
- **A miss is `None`, not an error.** Deleting a key that doesn't exist is fine too: it writes a tombstone and returns `Ok`.
- **`has` and `get_size` skip the copy.** They read the same sources and blocks as `get`. If a merge operator is set, they still collapse the merge chain, because the operator decides whether a value exists.
- **Each call reads the newest committed state.** To make several reads agree, read them through a [snapshot](https://sourcenetwork.github.io/regolith/docs/snapshots.html).

## Zero-copy values

`get_slice` returns a [DbSlice](https://docs.rs/regolith/latest/regolith/struct.DbSlice.html), a view of bytes the database already holds. A reference count on the bytes' owner keeps them alive, and nothing is copied on the way out. A slice derefs to `[u8]`, so it works anywhere a byte slice does.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
db.put(b"doc:7", b"draft")?;
use regolith::DbSlice;

if let Some(value) = db.get_slice(b"doc:7")? {
    assert_eq!(&*value, b"draft");
    let head: Option<DbSlice> = value.try_subslice(0..2); // same owner, no copy
    assert_eq!(head.as_deref(), Some(&b"dr"[..]));
    let owned: Vec<u8> = value.into_vec();                 // copy only when you keep it
    assert_eq!(owned, b"draft");
}

// A buffer you built yourself travels as the same type, also without a copy.
let assembled: DbSlice = b"built elsewhere".to_vec().into();
assert_eq!(&*assembled, b"built elsewhere");
Ok(())
}
```

- **Holding a slice pins its owner.** A slice over a table block keeps that block in memory even after the block cache evicts it, and a slice from the memtable keeps the memtable's value bytes alive across a flush. So hold slices briefly, and call `to_vec` or `into_vec` when a value has to outlive the read.
- **Values only.** There's no key slice. Keys are stored prefix-compressed, so every read rebuilds the key and has to copy it anyway.
- **Comparing slices.** A `DbSlice` compares with `[u8]`, `&[u8]`, `[u8; N]` and `Vec<u8>`. `Option<DbSlice>` doesn't compare with `Option<Vec<u8>>`, so compare the inner values instead.
- **Cloning is cheap.** A clone shares the owner, so it costs one reference count. `DbSlice` is `Send` and `Sync` too.

## Write options

Each write has an `_opt` form (`put_opt`, `delete_opt`, `delete_range_opt`, `write_opt`) that takes a [WriteOptions](https://docs.rs/regolith/latest/regolith/struct.WriteOptions.html). Without one, a write uses the database's `DurabilityMode`, which you set with `Options::durability` and which defaults to `Eventual`.

| Field | Default | What it does |
|---|---|---|
| `sync` | `false` | Fsync the write-ahead log before returning: `DurabilityMode::Immediate` for this one call. |
| `disable_wal` | `false` | Skip the log. A crash before the next memtable flush loses the write. Meant for bulk loads. |
| `no_slowdown` | `false` | Fail with `Error::Busy` under any write stall, a slowdown included, instead of going ahead. |
| `low_pri` | `false` | Accepted and ignored today. |

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
use regolith::WriteOptions;

// This one write must survive a power cut before the call returns.
db.put_opt(&WriteOptions::sync(), b"checkpoint", b"step-9")?;
Ok(())
}
```

The two common cases have shortcuts: `WriteOptions::sync()` and `WriteOptions::disable_wal()`. What survives a crash depends on the durability mode, and [Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html) spells out each one.

## Atomic batches

A [WriteBatch](https://docs.rs/regolith/latest/regolith/struct.WriteBatch.html) collects puts, deletes, range deletes and merges, and `Db::write` applies them as one unit: either every operation becomes visible at once, or none does. Recovery never shows half a batch after a crash.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
use regolith::WriteBatch;

// One agent step: record the result and move the cursor, together.
let mut batch = WriteBatch::new();
batch.put(b"task:42:result", b"{\"answer\":17}");
batch.put(b"task:42:state", b"done");
batch.delete(b"task:42:lease");
db.write(batch)?;
Ok(())
}
```

- **Operations apply in order.** A later put in the batch wins over an earlier one. A range delete shadows the earlier puts in its range and leaves later ones live.
- **Refused whole.** Nothing in a batch is applied if it holds an oversized key or value, a merge with no merge operator configured (`Error::NoMergeOperator`), or a write to a dropped column family.
- **One log record, at most 1 GiB.** The whole batch goes into the write-ahead log as one record. A larger batch is refused with `Error::InvalidArgument` before any of it is applied, so split it or use a [streaming writer](https://sourcenetwork.github.io/regolith/docs/iterators.html). With `disable_wal` nothing is logged, and the limit doesn't apply.
- **Memory grows with the batch.** `buffered_bytes` reports how much the batch holds, and `put_owned` takes a value you already own instead of copying it.
- **Column families.** `put_cf`, `delete_cf`, `delete_range_cf` and `merge_cf` write to other [column families](https://sourcenetwork.github.io/regolith/docs/data-model.html) in the same atomic batch.
- **An empty batch** commits nothing. It still counts as a write, though, so a read-only or closed handle rejects it.

### The commit sequence

Every commit takes a sequence number from one global counter. `write_sequenced` applies a batch just like `write`, then returns the sequence it committed at. `latest_sequence` returns the newest sequence that a snapshot taken right now would see, and it never decreases while the database is open.

```rust
use regolith::{Db, Options, WriteBatch};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
let mut batch = WriteBatch::new();
batch.put(b"k", b"v");
let seq: u64 = db.write_sequenced(batch)?;
assert!(db.snapshot().sequence() >= seq);
Ok(())
}
```

A layer above Regolith can use this to order its own versions against the store without a lock of its own, because the sequence is published inside the write. An empty batch returns the current sequence. Sequences order commits within one database; [Snapshots](https://sourcenetwork.github.io/regolith/docs/snapshots.html) shows how reads use them.

## Range deletes

`delete_range(start, end)` deletes every key in the half-open range `[start, end)`. It writes a single range tombstone rather than one per key, so its cost doesn't depend on how many keys the range covers.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
db.put(b"run:7:step:1", b"x")?;
// Drop everything one finished run wrote. `;` is the byte after `:`.
db.delete_range(b"run:7:", b"run:7;")?;
assert_eq!(db.get(b"run:7:step:1")?, None);
Ok(())
}
```

- **Atomic for readers.** A concurrent reader sees either the whole range deleted or none of it. Durability follows the same rules as `put`.
- **`start >= end` is a no-op** that returns `Ok`. The exception is a read-only or closed handle, which rejects it as it would any write.
- **In a batch**, `WriteBatch::delete_range` runs in order with the other operations and skips an empty range.
- **Per column family**, use `delete_range_cf`.

> **Deleted ranges and long snapshots**
>
> The space a range delete frees only comes back through compaction. A table holding a deletion newer than the oldest live snapshot isn't compacted for its deletions until that snapshot is dropped. Until then, scans over the range keep stepping over the deleted entries. See [Snapshots](https://sourcenetwork.github.io/regolith/docs/snapshots.html).

## Reading many keys

`multi_get` looks up a list of keys and returns one `Option<Vec<u8>>` per key, in the order you gave them, duplicates included. Every key in one call sees the same consistent view, so a concurrent writer can't make two of them disagree.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
db.put(b"task:1", b"x")?;
let keys: [&[u8]; 3] = [b"task:1", b"task:2", b"task:3"];
let values: Vec<Option<Vec<u8>>> = db.multi_get(&keys)?;
assert_eq!(values.len(), 3);
Ok(())
}
```

`multi_get_cf` does the same within one column family, and `Snapshot::multi_get` anchors the lookup at a snapshot's sequence.

## Limits and refusals

Every write is checked before any of it is applied. The table below lists each way a write can be refused.

| Case | Result |
|---|---|
| Key longer than `Options::max_key_size` (default `DEFAULT_MAX_KEY_SIZE`, 8 MiB) | `Error::InvalidArgument` |
| Value or merge operand longer than `Options::max_value_size` (default `DEFAULT_MAX_VALUE_SIZE`, 64 MiB) | `Error::InvalidArgument` |
| A logged write whose record would exceed 1 GiB | `Error::InvalidArgument` |
| A write stopped by a write stall | `Error::WouldBlock` with `WouldBlock::Stall` |
| Any stall, with `no_slowdown` set | `Error::Busy` |
| A database opened read-only | `Error::ReadOnly` |
| A closed database | `Error::Closed` |

`Options::embedded()` and `Options::memory()` lower the size limits to 16 KiB per key and 256 KiB per value. On those small memory budgets, that keeps any single accepted value within one write buffer.

No write waits on a stall. Writes stop when there are too many level-0 tables, too many unflushed memtables or too many bytes awaiting compaction. A write that meets a stall applies nothing and returns `WouldBlock::Stall` at once. The wait it carries completes on the writer's own I/O queue once background work clears the stall. You can run the write again at that point, or wrap it in [through_stalls](https://docs.rs/regolith/latest/regolith/fn.through_stalls.html) to wait on this thread:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
use regolith::through_stalls;

through_stalls(|| db.put(b"k", b"v"))?;
Ok(())
}
```

A slowdown threshold delays nothing. [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html) explains how the waits and queues work, and [Errors](https://sourcenetwork.github.io/regolith/docs/errors.html) lists every error.

The page: https://sourcenetwork.github.io/regolith/docs/reads-writes.html
