# Snapshots

Point-in-time reads that never block a writer, built on one global sequence number.

> **Why it matters for agents**
>
> An agent that plans over shared state needs that state to hold still while it reads, even as other workers keep writing. A plan built from half of one write and half of the next is wrong in ways nobody notices. Storage built for one person at a time gets consistency by making readers and writers wait for each other. A Regolith snapshot is a sequence number instead: taking one copies nothing, reading through it takes no lock, and no writer ever waits for it.

## Taking a snapshot

`Db::snapshot` gives you a [Snapshot](https://docs.rs/regolith/latest/regolith/struct.Snapshot.html), which marks a fixed point in the database's history. Every read through it sees the database exactly as it was when you took the snapshot, and later writes stay invisible to it.

`src/main.rs`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
    let db = Db::open("my_db", Options::default())?;
    db.put(b"plan", b"v1")?;

    let snap = db.snapshot();
    db.put(b"plan", b"v2")?;
    db.delete(b"plan")?;

    assert_eq!(snap.get(b"plan")?.as_deref(), Some(&b"v1"[..])); // still v1
    assert_eq!(db.get(b"plan")?, None);                          // now gone
    Ok(())
}
```

- **It's cheap to take.** No data is copied: the call reads the current sequence number and registers it, so compaction knows what to keep.
- **Share it.** `Snapshot` is `Send` and `Sync`, and its read methods take `&self`, so several threads can read through one snapshot.
- **One snapshot, one view.** When reads have to agree with each other (a check, then a decision), take a snapshot and do every read through it. Separate `Db::get` calls each read the newest state at the time of the call.

## Sequence numbers

Every commit takes a number from one global, increasing sequence, and each stored version carries the sequence of the commit that wrote it. A snapshot is one of those numbers (`Snapshot::sequence` returns it), and reading through it gives you, for each key, the newest version at or below that number.

```
seq 10  put plan=v1
seq 11  put plan=v2     snapshot at 10 sees v1
seq 12  delete plan     snapshot at 11 sees v2
                        snapshot at 12 sees nothing
```

- **Only finished commits.** A snapshot takes the newest sequence whose commit is fully written. That means its log record is written (and synced, under `DurabilityMode::Immediate`) and its operations are applied to the memtable, so a commit that's still in flight is never half visible.
- **Pairs with the write.** `Db::write_sequenced` returns the sequence a batch committed at. A snapshot taken afterwards reports at least that value, and one taken before reports less.
- **`Db::latest_sequence`** is the sequence a snapshot taken right now would read at, and it never decreases while the database is open.
- **Within one database.** A sequence orders commits only in the database that issued it. Don't carry one across `drop_all` or into a restored database.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
use regolith::WriteBatch;

let mut batch = WriteBatch::new();
batch.put(b"note", b"seen");
let seq = db.write_sequenced(batch)?;

let snap = db.snapshot();
assert!(snap.sequence() >= seq); // this snapshot sees the batch
Ok(())
}
```

## Reading through a snapshot

A snapshot has the read side of `Db`, with each method anchored at the snapshot's sequence.

| Method | Returns |
|---|---|
| `get`, `get_slice` | The value at the snapshot, copied or as a zero-copy `DbSlice` |
| `has`, `get_size` | Whether a value exists, or its length, without the copy |
| `multi_get` | One `Option<Vec<u8>>` per key |
| `iter`, `owned_iter`, `into_owned_iter` | A cursor over the snapshot (see [Iterators and streams](https://sourcenetwork.github.io/regolith/docs/iterators.html)) |
| `scan_stream`, `into_scan_stream` | A lazy scan of a key range |
| `scan_page` | At most `limit` entries, and the key to continue from |
| `scan` | The whole range as a `Vec` |

`get`, `get_slice`, `has`, `get_size`, `multi_get`, `iter`, `scan` and `scan_page` each have a `_cf` form for a [column family](https://sourcenetwork.github.io/regolith/docs/data-model.html); the owned iterators and the streams don't. There's no separate read-options type, because the snapshot is the read option. For a paged walk that must not shift between pages, call `Snapshot::scan_page` repeatedly and pass each page's `next_start` back as `start`.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
for i in 0..250u32 {
    db.put(format!("key/{i:04}").as_bytes(), b"v")?;
}
let snap = db.snapshot();
let mut start: Option<Vec<u8>> = None;
loop {
    let page = snap.scan_page(start.as_deref(), None, 100)?;
    for (key, value) in &page.entries {
        // every page reads the same point in time
        assert_eq!(snap.get(key)?.as_deref(), Some(&value[..]));
    }
    match page.next_start {
        Some(next) => start = Some(next),
        None => break,
    }
}
Ok(())
}
```

## Readers never block writers

A read loads the published view of the database (the memtables and the current set of tables) without taking a lock, and then walks it at the snapshot's sequence. Writers keep committing while snapshots are open. No snapshot waits for a writer, and no writer waits for a snapshot.

#### Built for people

- A reader takes a lock, or a writer waits for readers to finish.
- A long-running report stalls the edits queued behind it.
- You pay for consistency in waiting.

#### Built for agents

- A snapshot is a number; reading through it takes no lock.
- Readers and writers run side by side in one process.
- You pay for consistency in disk space, for the versions kept.

Call `with_read_mode(ReadMode::CacheOnly(queue.id()))` on a snapshot and its reads never touch the device: each one returns `Error::WouldBlock` instead of waiting on a block the cache doesn't hold. See [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html).

## What holding one costs

Taking a snapshot is free, and reading through one is cheap; you pay for holding it. While a snapshot at sequence `S` is alive, compaction keeps every version that a read at `S` needs, so overwritten and deleted data stays on disk until no snapshot can see it.

- **Space grows with age.** The older the snapshot and the busier the writers, the more old versions it holds back.
- **Deleted ranges wait.** A table holding a deletion newer than the oldest live snapshot isn't compacted for its deletions until that snapshot is dropped. Until then, scans over a range deleted since the snapshot keep stepping over the deleted entries.
- **Compaction still works.** It still drops what no reader can see, and it folds merge operands between one snapshot and the next.
- **Cursors pin too.** An iterator or stream made from a snapshot holds its own pin for as long as it lives, even after the `Snapshot` itself is dropped. An open transaction pins its snapshot as well.

> **A compaction filter isn't held back**
>
> Live snapshots don't stop a [compaction filter](https://sourcenetwork.github.io/regolith/docs/data-model.html) from running. If it changes or removes a value that a live snapshot can see, that snapshot reads the changed result from then on, and the same goes for a transaction's snapshot. A filter that only removes values readers already treat as absent, such as expired TTL values, changes nothing a snapshot sees.

To see what's pinned, check two properties. `db.get_int_property("regolith.num-snapshots")` counts live snapshot pins, and `"regolith.oldest-snapshot-time"` gives the Unix time, in seconds, of the oldest one, or `None` if there are none.

## Releasing a snapshot

Dropping a `Snapshot` releases it, on whichever thread drops it, so there's no release call to forget. Once the last pin on old versions is gone, later compactions can reclaim their space.

Before a clean shutdown, you can call `Db::wait_for_snapshots`. It returns a [SnapshotWait](https://docs.rs/regolith/latest/regolith/struct.SnapshotWait.html) that tracks every pin still live, including cursors and open transactions. You can ask it, await it, or block on it:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("my_db", Options::default())?;
use std::time::Duration;

let snapshot = db.snapshot();
let readers = db.wait_for_snapshots();
assert_eq!(readers.pinned(), 1);           // ask: never waits

drop(snapshot);
assert!(readers.is_ready());
assert_eq!(readers.wait(Duration::from_secs(5)), 0); // block, with a timeout
db.close()?;
Ok(())
}
```

- **`pinned` and `is_ready`** read the live pins and never wait.
- **As a `Future`**, it's ready once nothing is pinned. It doesn't need a runtime, because releasing the last pin wakes the task.
- **`wait(timeout)`** parks the thread and returns the number of pins still live when it stops.
- **Optional.** `Db::close` doesn't require it. A database closed while snapshots are live is consistent, just untidy: the tables they pin are left on disk with their readers open.

The page: https://sourcenetwork.github.io/regolith/docs/snapshots.html
