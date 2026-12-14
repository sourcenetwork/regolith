# Iterators and streams

Range scans, prefix scans, tailing iterators and bounded-memory write streams.

> **Why it matters for agents**
>
> Agents read history in ranges (every step of a run, every note under a prefix), follow logs that other workers append to, and write output whose size nobody knows in advance. Tools built for people tend to return a whole result set at once and count on someone noticing when memory runs out. In Regolith, a scan holds one entry at a time against a fixed snapshot, a tailing iterator picks up new keys without being reopened, and a streaming writer caps its own memory.

## Cursors

`Db::iter` returns a [CfIter](https://docs.rs/regolith/latest/regolith/struct.CfIter.html), a cursor that walks the default column family in ascending key order. It sees the database as it was when you made the cursor: later writes are invisible to it, deleted keys stay hidden, and background compaction can't invalidate it. Seek first: a fresh cursor doesn't sit on any key until you do.

`src/main.rs`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
    let db = Db::open("fruit", Options::memory())?;
    db.put(b"apple", b"red")?;
    db.put(b"banana", b"yellow")?;
    db.put(b"cherry", b"red")?;

    let mut it = db.iter();
    it.seek(b"b"); // first key at or after "b"
    while it.valid() {
        let (key, value) = (it.key().unwrap(), it.value().unwrap());
        println!("{} is {}", String::from_utf8_lossy(key), String::from_utf8_lossy(value));
        it.next();
    }
    it.status()?; // the walk ended at the last key, not on an error
    Ok(())
}
```

| Call | Positions the cursor at |
|---|---|
| `seek_to_first()` | The first key |
| `seek_to_last()` | The last key, walking backward |
| `seek(target)` | The first key `>= target` |
| `seek_bounded(target, upper)` | The first key `>= target`, and stops forward iteration before `upper` |
| `seek_for_prev(target)` | The last key `<= target`, walking backward |
| `seek_prefix(prefix)` | The first key starting with `prefix`, and stops when keys leave it |

- **Step with `next` and `prev`,** which switch direction when they need to and do nothing on a cursor that isn't valid.
- **`key` and `value` borrow the cursor** and change when it moves. If you need a value to outlive the step, `value_slice` returns a [DbSlice](https://sourcenetwork.github.io/regolith/docs/reads-writes.html) that stays valid after the cursor moves on.
- **Check `status` once the loop ends,** because `valid()` turns `false` at the end of the range and also on an error. Only `status` tells you which one happened.
- **Bound a range with `seek_bounded`,** not with a check in your loop. Internally, the cursor skips deleted entries and entries that aren't visible yet. Only a bound it knows about can stop that skipping at the end of the range.

## As a Rust iterator

A cursor also works as an ordinary Rust iterator. Each item is a `Result<(Vec<u8>, DbSlice)>`: the key is copied, but the value isn't.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("runs", Options::memory())?;
for step in 0..12 {
    db.put(format!("run:7:{step:02}").as_bytes(), b"step")?;
}
db.put(b"run:8:00", b"other")?;
// Forward from the first key.
for entry in db.iter() {
    let (key, value) = entry?;
    println!("{} = {} bytes", String::from_utf8_lossy(&key), value.len());
}

// Seek first, then iterate: iteration starts at the seek.
let mut it = db.iter();
it.seek_bounded(b"run:7:", Some(b"run:7;"));
let first_ten: Vec<_> = it.entries().take(10).collect::<regolith::Result<_>>()?;

// Backward from the last key.
let newest = db.iter().entries_rev().next().transpose()?;
assert_eq!(first_ten.len(), 10);
assert_eq!(newest.map(|(key, _)| key.to_vec()), Some(b"run:8:00".to_vec()));
Ok(())
}
```

- **Failures arrive as items.** A walk that fails part way yields one `Err` and then `None`, so a failed scan never passes for a short one. That's why `collect::<Result<Vec<_>>>()` hands back rows only when it read the whole range.
- **A seeked cursor stays where you put it.** `entries()` and `entries_rev()` pick up from wherever the cursor is, or from the first or last key if you never positioned it.
- **`into_cursor`** gives the cursor back, positioned wherever iteration stopped.
- **No async runtime needed.** Regolith doesn't implement `Stream`. If your async code wants a stream, wrap the iterator there.

### Owned cursors

`CfIter` borrows the `Db` or `Snapshot` it came from. When a cursor has to live in a struct, a trait object or another thread, take an [OwnedSnapshotIter](https://docs.rs/regolith/latest/regolith/struct.OwnedSnapshotIter.html) from a snapshot instead. `owned_iter()` takes its own pin and leaves the snapshot usable, while `into_owned_iter()` consumes the snapshot. Both give you the same seek and step calls over the default column family. And because cursors are `Send`, you can hand one to another thread.

## Scans

When a range has a start and an end, the scan methods do the seeking for you.

| Method | Memory | Use it for |
|---|---|---|
| `scan_stream(start, end)` | One entry at a time | The default. Stop early and pay only for what you read. |
| `scan_page(start, end, limit)` | At most `limit` entries | Page-sized reads, continued from `next_start`. |
| `scan(start, end)` | The whole range | Small ranges only. It reads everything up front. |

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("users", Options::memory())?;
db.put(b"user:1", b"ada")?;
db.put(b"user:2", b"grace")?;
db.put(b"vendor:1", b"acme")?;
let mut seen = 0;
// `;` is the byte after `:`, so this is every key under `user:`.
for entry in db.scan_stream(Some(b"user:"), Some(b"user;"))? {
    let (key, value) = entry?;
    // `value` is a DbSlice: no value bytes copied
    seen += 1;
    let _ = (key, value);
}
assert_eq!(seen, 2);
Ok(())
}
```

- **Ranges are half-open:** `start <= key < end`. Pass `None` to run from the start, or to the end, of the column family.
- **`scan_stream` runs against a pinned snapshot,** so the range can't shift while you drain it. Like a cursor's, its items are `Result`s.
- **Each `Db::scan_page` call takes its own snapshot.** If the pages must agree with each other, page through a [snapshot](https://sourcenetwork.github.io/regolith/docs/snapshots.html) with `Snapshot::scan_page` instead. Asking for a `limit` of zero gets you `Error::InvalidArgument`.
- **Column families** have their own forms: `iter_cf`, `scan_cf` and `scan_page_cf`.

> **Scans that never wait on the disk**
>
> A cursor or stream made from a snapshot in `ReadMode::CacheOnly` stops when it reaches a block the cache doesn't hold. A stream yields `Error::WouldBlock`, and a cursor reports it from `status`. Poll the I/O queue it names, then take the next item or call `resume`, and the walk picks up where it stopped without skipping or repeating anything. See [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html).

## Prefix scans

`seek_prefix(prefix)` puts a cursor on the first key that starts with `prefix` and ends forward iteration once keys stop matching. This works on any database, but if you configure a [PrefixExtractor](https://docs.rs/regolith/latest/regolith/trait.PrefixExtractor.html), each table also gets a bloom filter over key prefixes, and a prefix seek can skip tables that can't hold the prefix.

```rust
fn main() -> regolith::Result<()> {
use std::sync::Arc;
use regolith::{Db, FixedLengthPrefix, Options};

// Keys look like "run:0007:step:12": the first 9 bytes name the run.
let opts = Options::default().prefix_extractor(Some(Arc::new(FixedLengthPrefix(9))));
let db = Db::open("runs", opts)?;

let mut it = db.iter();
it.seek_prefix(b"run:0007:");
while it.valid() {
    // only keys under run:0007:
    it.next();
}
it.status()?;
Ok(())
}
```

- **`FixedLengthPrefix(n)`** takes the first `n` bytes of each key; keys shorter than `n` have no prefix and stay out of the prefix filter.
- **With `FixedLengthPrefix(n)`, the filter helps when the prefix you seek is at least `n` bytes long.** A shorter prefix still scans correctly; it just can't skip tables.
- **To write your own extractor,** implement `extract` and `name`. By default its filter is used only when the prefix you seek is exactly what `extract` returns for it; override `extract_query` to allow more.
- **Switching extractors is safe.** Each table records the extractor's name, and a table built under another name is read without its prefix filter until compaction rewrites it. That's why two extractors that carve different prefixes must have different names.
- **Point lookups are unaffected.** `get` uses the per-key filter and never calls the extractor.

## Tailing iterators

A regular cursor only ever sees the database as it was when you made it. A [TailingIter](https://docs.rs/regolith/latest/regolith/struct.TailingIter.html), from `Db::iter_tailing` or `Db::iter_tailing_cf`, keeps going instead: when it reaches the end of what it can see, it rebuilds its view and carries on strictly past the last key it returned. That makes it a good fit for keys that grow, like a log of agent events keyed by an increasing id.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("events", Options::memory())?;
db.put(b"event/1", b"a")?;
let handle = |key: &[u8]| assert!(key.starts_with(b"event/"));
let mut tail = db.iter_tailing();
tail.seek_to_first();
loop {
    while tail.valid() {
        let key = tail.key().unwrap();
        handle(key); // your code, for the event at `key`
        tail.next(); // at the end, refreshes once to pick up new keys
    }
    tail.status()?;
    // ... do other work, then look for keys written since ...
    tail.refresh();
    if !tail.valid() {
        break; // nothing new yet
    }
}
Ok(())
}
```

- **Forward only.** The calls are `seek`, `seek_to_first`, `next` and `refresh`; there's no `prev`, `seek_for_prev` or `seek_to_last`.
- **You never see a key twice,** because a refresh seeks strictly past the last key returned.
- **Keys behind the cursor are skipped for good.** A write to a key that sorts before the current position never shows up, so tail keys that only grow.
- **Not a snapshot.** A tailing iterator doesn't pin a point in time.
- **Refreshing is cheap, but not free.** In a polling loop, drain to the end before you refresh.
- **Owned.** A `TailingIter` owns its handle on the engine: you can move it to another thread, and it can outlive the `Db` value it came from.

## Streaming writes

A `WriteBatch` holds every operation until it's applied, so it takes as much memory as its input. For input whose size you don't control, `Db::streaming_writer` returns a [StreamingWriter](https://docs.rs/regolith/latest/regolith/struct.StreamingWriter.html) instead. It buffers writes until they reach a byte budget, applies them as one batch, and starts again. Peak memory is the budget plus one operation, however long the stream runs.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("bulk", Options::memory())?;
let tool_output: Vec<(Vec<u8>, Vec<u8>)> = (0..100u32)
    .map(|i| (format!("out/{i:04}").into_bytes(), vec![0u8; 64]))
    .collect();
use regolith::StreamOptions;

let mut writer = db.streaming_writer(StreamOptions {
    max_buffered_bytes: 1 << 20,
    ..Default::default()
});
for (key, value) in tool_output {
    writer.put_owned(&key, value)?; // takes the buffer, does not copy it
}
let sequence: u64 = writer.finish()?; // flushes the rest
assert!(sequence > 0);
assert!(db.get(b"out/0042")?.is_some());
Ok(())
}
```

| StreamOptions field | Default | What it does |
|---|---|---|
| `max_buffered_bytes` | `1 << 20` (1 MiB) | Flush once buffered keys and values reach this many bytes. |
| `durability` | `None` | Durability of each flush. `None` uses the database default; `Some(DurabilityMode::Immediate)` fsyncs every flush; `Some(DurabilityMode::Eventual)` adds no fsync of its own, so on an `Immediate` database each flush still syncs. |

- **Each flush is atomic; the stream is not.** After a crash part way through, recovery reaches a valid prefix of the stream: whole flushes in order, never half a flush. If the work must land all or nothing, it needs a single `WriteBatch`, memory cost included.
- **`put`, `put_owned` and `delete`** each buffer one operation and flush once the budget is reached; `buffered_bytes` tells you how much is waiting.
- **`flush`** applies whatever is buffered right now. On an empty buffer it does nothing, so calling it on your own schedule costs little.
- **`finish`** flushes the rest and returns the sequence of the last flush, or zero if the stream wrote nothing.
- **Dropping without `finish`** discards whatever is still buffered, though earlier flushes stay applied.
- **A budget smaller than your largest value bounds nothing,** because each write then flushes on its own.

> **A failed flush drops its operations**
>
> A flush hands its buffer to the write before the write runs. So if the write fails (a write stall's `Error::WouldBlock` included), you get the error back and that flush's operations are gone, while earlier flushes stay applied. Resend from the last point you know landed; `finish` or your own bookkeeping tells you where that is.

The page: https://sourcenetwork.github.io/regolith/docs/iterators.html
