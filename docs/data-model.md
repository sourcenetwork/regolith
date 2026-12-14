# Shaping data

Column families, merge operators, compaction filters, TTL and allocation: the tools that give keys a shape beyond put and get.

> **Why it matters for agents**
>
> Agent workloads open a keyspace per run or per tenant, bump shared counters from many workers at once, append to logs, and leave scratch state that should vanish on its own. Tools built for a person at a keyboard answer each of those with a server-side schema change, a read-modify-write under a lock, or a cleanup job someone has to watch. Regolith handles all of it inside the engine. You create or drop a family at run time and a drop costs one range delete; a merge needs no read, an allocation never conflicts, and expiry and garbage collection happen during compaction.

## Column families

A column family is a separate keyspace inside one database. The same key can hold different values in two families, and a scan of one family never sees the other. Every database has a family named `"default"`, which is what the plain `put`, `get` and `delete` calls use.

Call [`Db::create_column_family`](https://docs.rs/regolith/latest/regolith/struct.Db.html#method.create_column_family) to get a [`ColumnFamilyHandle`](https://docs.rs/regolith/latest/regolith/struct.ColumnFamilyHandle.html), which every `_cf` method takes.

`src/main.rs`:

```rust
use regolith::{Db, Options, WriteBatch};

fn main() -> regolith::Result<()> {
    let db = Db::open("agents", Options::default())?;
    let runs = db.create_column_family("runs")?;
    let scratch = db.create_column_family("scratch")?;

    // One key, two families, two values.
    db.put_cf(&runs, b"run/42", b"planning")?;
    db.put_cf(&scratch, b"run/42", b"step 3 notes")?;
    assert_eq!(db.get_cf(&runs, b"run/42")?.as_deref(), Some(&b"planning"[..]));

    // A batch may touch several families and is still atomic.
    let mut batch = WriteBatch::new();
    batch.put_cf(&runs, b"run/42", b"done");
    batch.delete_range_cf(&scratch, b"run/42", b"run/43");
    db.write(batch)?;
    Ok(())
}
```

The family API mirrors the default one: `put_cf`, `get_cf`, `get_slice_cf`, `multi_get_cf`, `delete_cf`, `delete_range_cf`, `merge_cf`, `scan_cf`, `scan_page_cf`, `iter_cf` and `iter_tailing_cf`, with `put_cf`, `delete_cf`, `delete_range_cf` and `merge_cf` on `WriteBatch` and the `_cf` reads on [snapshots](https://sourcenetwork.github.io/regolith/docs/snapshots.html). A family scan gives keys back exactly as you wrote them.

### Handles and lookup

- **Creating is idempotent.** Asking for a name that already exists returns the existing handle, and concurrent creates of one name all get the same handle. Any name works except an empty one.
- **Created means durable.** The call writes the new family to the database's own metadata before it returns, so the family survives a crash and a reopen.
- **Finding a family later.** `Db::column_family(name)` returns `Option<ColumnFamilyHandle>`, `Db::default_cf()` returns the default, and `Db::list_column_families()` lists the name of every live family, the default included.
- **Handles are cheap.** A handle carries nothing but a name and a numeric id, so clone it freely; `handle.name()` reads the name back.

### Dropping a family

`Db::drop_column_family(handle)` removes every key of the family with a single range delete, so the cost doesn't grow with the number of keys in the family. You get the space back the next time compaction runs over the range.

- **You can't drop the default family.** If you try, the call returns `Error::InvalidArgument`.
- **Racing writes are safe.** Nothing lands after the drop: a write that races it either commits first, in which case the drop deletes it, or gets refused with [`Error::InvalidColumnFamily`](https://docs.rs/regolith/latest/regolith/enum.Error.html).
- **Old handles stay refused.** Every later read, write or drop through a handle to a dropped family returns `Error::InvalidColumnFamily`. Ids are never reused, so creating the name again gives you a new, empty family.

### What families share

All families live in the same engine and share one memtable, one write-ahead log, one manifest and one block cache. That's why a batch across families is atomic and recovers from a crash as a unit. It also means you can't set a write buffer size or compaction style per family. `Options::atomic_flush` is accepted, but cross-family atomicity is always on, whatever you set it to.

## Merge operators

A merge writes an operand instead of a value. Readers and compaction both fold the operands onto the base value, using a [`MergeOperator`](https://docs.rs/regolith/latest/regolith/trait.MergeOperator.html) you install. That way a counter, a set or an append-only list never has to read before it writes.

`src/main.rs`:

```rust
use std::sync::Arc;

use regolith::{Db, Error, MergeOperator, Options};

struct SumCounter;

fn number(bytes: &[u8]) -> Option<u64> {
    Some(u64::from_be_bytes(bytes.try_into().ok()?))
}

impl MergeOperator for SumCounter {
    fn name(&self) -> &'static str {
        "sum-counter"
    }

    // An absent key counts from zero. Bytes that are no number are declined.
    fn full_merge(&self, _key: &[u8], base: Option<&[u8]>, operands: &[&[u8]]) -> Option<Vec<u8>> {
        let mut total = base.map_or(Some(0), number)?;
        for operand in operands {
            total = total.wrapping_add(number(operand)?);
        }
        Some(total.to_be_bytes().to_vec())
    }

    // Wrapping addition is exactly associative, so two amounts fold into one.
    fn partial_merge(&self, _key: &[u8], left: &[u8], right: &[u8]) -> Option<Vec<u8>> {
        Some(number(left)?.wrapping_add(number(right)?).to_be_bytes().to_vec())
    }
}

fn main() -> regolith::Result<()> {
    let options = Options::default().merge_operator(Some(Arc::new(SumCounter)));
    let db = Db::open("counters", options)?;

    db.merge(b"visits", &2u64.to_be_bytes())?;
    db.merge(b"visits", &3u64.to_be_bytes())?;
    assert_eq!(db.get(b"visits")?, Some(5u64.to_be_bytes().to_vec()));

    // A value the operator declines fails the read that needs it.
    db.put(b"visits", b"not a number")?;
    db.merge(b"visits", &1u64.to_be_bytes())?;
    assert!(matches!(db.get(b"visits"), Err(Error::MergeFailed { .. })));
    Ok(())
}
```

### The methods

| Method | Required | What it does |
|---|---|---|
| `full_merge` | yes | Folds a base value (or `None`) and the operands, oldest first, into the value a read returns. |
| `partial_merge` | no | Folds two adjacent operands into one, with no base. The default returns `None`, which leaves the operands as written. |
| `touches` | no | Says whether an operand changes named parts of a value, for a transaction that read by parts. The default is `true`. |
| `name` | yes | A stable identifier for tracing. |

### Rules

- **Deterministic and pure.** Given the same input, an operator must return the same output. It must not read from the database either, and it shouldn't block.
- **`None` means failure.** A read reports it as `Error::MergeFailed`, while compaction keeps the raw operands rather than lose data.
- **`partial_merge` must be associative.** Compaction folds a run of operands pairwise, oldest to newest, so every grouping has to give the same result as `full_merge` over the unfolded run. If your fold isn't exact (floating-point addition, for one), leave `partial_merge` at its default.
- **One operator per database.** The operator sees the key as you wrote it, without the column family, so the key alone has to tell it what shape the value has. If your values come in several shapes, dispatch on a key prefix of your own.
- **No operator, no merge.** If you haven't set `Options::merge_operator`, every merge is refused with `Error::NoMergeOperator` and nothing is written; a batch holding a merge is refused whole.
- **Test it.** Turn on the `testing` feature, and `regolith::testing::check_merge_operator` and `check_touches` run property checks of both laws against your operator.

[Transactions](https://sourcenetwork.github.io/regolith/docs/transactions.html) explains how `touches` lets two transactions both commit when they work on different parts of one value.

## Compaction filters

A [`CompactionFilter`](https://docs.rs/regolith/latest/regolith/trait.CompactionFilter.html) sees each entry when compaction rewrites it and returns a [`CompactionDecision`](https://docs.rs/regolith/latest/regolith/enum.CompactionDecision.html): `Keep`, `Remove`, or `Change(new_value)`, which lets you garbage-collect without writing a scan of your own.

`src/main.rs`:

```rust
use std::sync::Arc;

use regolith::{CompactionDecision, CompactionFilter, Db, Options};

struct DropDrafts;

impl CompactionFilter for DropDrafts {
    fn name(&self) -> &'static str {
        "drop-drafts"
    }

    fn filter(&self, _level: usize, _key: &[u8], value: &[u8]) -> CompactionDecision {
        if value.starts_with(b"draft:") {
            CompactionDecision::Remove
        } else {
            CompactionDecision::Keep
        }
    }
}

fn main() -> regolith::Result<()> {
    let options = Options::default().compaction_filter(Some(Arc::new(DropDrafts)));
    let db = Db::open("rows", options)?;
    db.put(b"row/1", b"draft:one")?;
    db.put(b"row/2", b"final:two")?;

    // Until compaction rewrites the entry, a read still finds the draft.
    assert!(db.get(b"row/1")?.is_some());

    db.compact_range(None, None).wait()?;
    assert_eq!(db.get(b"row/1")?, None);
    Ok(())
}
```

- **It runs at compaction, not at write.** The filter hasn't seen an entry until some compaction rewrites it, and it may see the same entry once per pass that rewrites it. So a decision has to hold no matter how many times it's made: count on being asked eventually, never on being asked exactly once.
- **Deterministic, no database reads.** The decision must depend only on `(level, key, value)`. Reading from the database is off limits for a filter too, and it shouldn't block.
- **Your entries, and only yours.** Each key arrives as you wrote it, without the column family. Neither the database's own entries nor the range delete that drops a family ever reach the filter.
- **`Remove` doesn't bring old versions back.** A removed entry is replaced with a deletion at the same sequence number, so the older versions below it stay hidden.
- **Snapshots aren't a shield.** If a filter removes or changes a value that an open snapshot can see, what the snapshot reads changes from then on.
- **Range deletes.** Your range deletes go to `filter_range_delete`, which keeps them by default, and `Change` counts as `Keep` there. Removing a range delete brings back every value it covered that compaction hasn't dropped yet.

## Expiring values with TTL

[`DbWithTtl`](https://docs.rs/regolith/latest/regolith/struct.DbWithTtl.html) wraps a `Db` and gives every value a lifetime in seconds. Once more than `ttl_seconds` have passed since a value was written, it reads as absent, and compaction removes it from disk.

`src/main.rs`:

```rust
use regolith::{DbWithTtl, Options};

fn main() -> regolith::Result<()> {
    // Scratch state lives for one hour.
    let db = DbWithTtl::open("scratch", Options::default(), 3600)?;
    db.put(b"task/7/plan", b"draft plan")?;
    assert_eq!(db.get(b"task/7/plan")?, Some(b"draft plan".to_vec()));
    Ok(())
}
```

Each stored value carries a 13-byte suffix: the bytes `RTTL`, a format version and the write time as a big-endian `u64` of Unix seconds. `get`, `get_slice` and `scan` strip the suffix and skip anything that has expired, and `open` installs a [`TtlCompactionFilter`](https://docs.rs/regolith/latest/regolith/struct.TtlCompactionFilter.html) that drops expired values as compaction comes across them.

- **The wrapper covers** `put`, `get`, `get_slice`, `delete`, `delete_range`, `scan`, `write`, `compact_range` and `close`. A `write` stamps each put and each merge operand in it with the same time.
- **Everything else goes through `inner()`.** Values you read there still carry the suffix, which [`strip_timestamp`](https://docs.rs/regolith/latest/regolith/fn.strip_timestamp.html) removes.
- **A TTL of 0 never expires,** but the suffix is still written.
- **You need a wall clock.** Opening on an `Env` that has none returns `Error::InvalidArgument` rather than stamping every value with the epoch.
- **Your filter keeps running.** A `CompactionFilter` set in the options runs behind the TTL filter and sees values with the suffix already stripped. Expired values are removed without consulting it.
- **Merges expire per write.** A put and each merge operand expire by their own write time. A merged key keeps every write from the last `ttl_seconds` separate and folds them with `full_merge` on each read, so `partial_merge` is never called.

## Counters without conflicts

[`Db::allocate(key, n)`](https://docs.rs/regolith/latest/regolith/struct.Db.html#method.allocate) reserves `n` consecutive values from a `u64` counter and returns them as a `Range<u64>`. This lets many workers draw unique ids with no read-modify-write and no conflict.

`src/main.rs`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
    let db = Db::open("ids", Options::default())?;

    // Ranges follow one another: no value comes back twice.
    assert_eq!(db.allocate(b"next-id", 3)?, 1..4);
    assert_eq!(db.allocate(b"next-id", 2)?, 4..6);
    // Asking for nothing reserves nothing.
    assert_eq!(db.allocate(b"next-id", 0)?, 6..6);
    // Each key is a counter of its own.
    assert_eq!(db.allocate(b"other", 1)?, 1..2);
    Ok(())
}
```

- **Never a conflict.** The reservation happens in the commit pipeline, outside any transaction, so concurrent callers all succeed and no transaction fails because of one.
- **Unique across crashes.** A commit that uses a value is never durable without its reservation, so after a crash, no value used by a surviving commit is handed out again. A value you only passed to the outside world, without any committed write using it, can come back after a crash.
- **Gaps are allowed.** If the code that reserved a value never commits a use of it (an aborted transaction, say), that value is skipped for good.
- **Leave the counter key to `allocate`.** It holds the last value reserved, as 8 big-endian bytes in the default family, and a key holding anything else is refused with `Error::InvalidArgument`. Don't write to it any other way, because Regolith can't tell.
- **Allocating without waiting.** `Db::allocate_nowait(queue, key, n)` returns `Error::WouldBlock` instead of waiting; see [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html).

## Commit-ordered logs

A commit-ordered log is a run of entries numbered 1, 2, 3, and so on, in the order their transactions commit, with no holes. You add an entry with [`Transaction::append`](https://docs.rs/regolith/latest/regolith/struct.Transaction.html#method.append), and Regolith picks its position while the commit is being ordered. A [`LogLayout`](https://docs.rs/regolith/latest/regolith/trait.LogLayout.html) that you implement tells Regolith where the log keeps its keys.

`src/main.rs`:

```rust
use std::sync::Arc;

use regolith::{LogLayout, OptimisticTransactionDb, Options, TxnOptions};

struct Journal;

impl LogLayout for Journal {
    fn head_key(&self) -> &[u8] {
        b"journal-head"
    }

    fn entry_key(&self, position: u64, out: &mut Vec<u8>) {
        out.extend_from_slice(b"journal/");
        out.extend_from_slice(&position.to_be_bytes());
    }

    fn max_entry_key_len(&self) -> usize {
        b"journal/".len() + 8
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let db = OptimisticTransactionDb::open("journal", Options::default())?;
    let journal: Arc<dyn LogLayout> = Arc::new(Journal);

    let txn = db.begin(&TxnOptions::new());
    txn.append(&journal, b"tool call 1", None)?;
    txn.append(&journal, b"tool call 2", Some(b"call/2"))?;
    txn.commit()?;
    Ok(())
}
```

- **Three kinds of key.** The head key holds the newest position as 8 big-endian bytes, and each position has its own entry key. Each `append` can also name an optional once key, which records the position its entry got. All three are written by the commit that numbers the entry.
- **Never a conflict.** An append isn't validated and takes no lock, so two transactions that append to one log and touch nothing else in common both commit.
- **At most once.** Of all appends sharing a once key, only the first to commit writes an entry, so a retry with the same once key adds nothing.
- **Read with a snapshot.** In a snapshot, read the head key and then the entries up to it. Every one of them is there unless a commit truncated it with `Transaction::truncate_log`.
- **Treat the layout as a contract.** Its methods run inside the commit's ordered step, so they must be quick, pure and deterministic, with no I/O, no panic and no call into the database, and they must give the same answer for the life of the database. Nothing but appends and truncates may write the log's keys.
- **Durability follows the database.** Under `DurabilityMode::Eventual`, a crash can lose committed appends, and their positions then go to later entries. If a consumer outside the database records positions, use `Immediate` (see [Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html)).

The page: https://sourcenetwork.github.io/regolith/docs/data-model.html
