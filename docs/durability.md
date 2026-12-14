# Durability and recovery

What a commit promises, when it reaches the disk, and how the next open tells a crash from damage.

> **Why it matters for agents**
>
> An agent runs unattended, so when a process dies or the power goes out, nobody is around to read the logs. Whatever retries next needs a plain answer about what survived. Storage built for people assumes an operator will look over a damaged log and decide what to keep. In Regolith, every log record says how far the last sync reached, so the open makes that call on its own: it keeps a gap-free prefix of the writes and reports exactly what it dropped, as an event your program can act on.

## Two durability modes

You pick when a write reaches the device with [`DurabilityMode`](https://docs.rs/regolith/latest/regolith/enum.DurabilityMode.html), set once for the database through `Options::durability`.

`src/main.rs`:

```rust
use regolith::{Db, DurabilityMode, Options};

fn main() -> regolith::Result<()> {
    let options = Options::default().durability(DurabilityMode::Immediate);
    let db = Db::open("ledger", options)?;
    // Returns once an fsync of the log covers this write.
    db.put(b"order/7", b"paid")?;
    Ok(())
}
```

| Mode | A write returns once | Survives a process crash | Survives a power cut |
|---|---|---|---|
| `Eventual` (default) | its log record is written to the operating system | yes | a gap-free prefix of the writes, possibly without the newest |
| `Immediate` | an fsync of the log covers it | yes | yes, every write that returned `Ok` |

`Options::memory()` keeps `Eventual`, since there's no device to sync.

## Per-write overrides

To change one call without touching the rest, pass a [`WriteOptions`](https://docs.rs/regolith/latest/regolith/struct.WriteOptions.html). The `_opt` methods take it: `put_opt`, `delete_opt`, `merge_opt`, `write_opt` and `write_sequenced_opt`.

`src/main.rs`:

```rust
use regolith::{Db, Options, WriteOptions};

fn main() -> regolith::Result<()> {
    let db = Db::open("state", Options::default())?;
    // The database default: Eventual.
    db.put(b"scratch/1", b"cheap")?;
    // Immediate, for this call only.
    db.put_opt(&WriteOptions::sync(), b"result/1", b"kept")?;
    Ok(())
}
```

| Field | Default | What it does |
|---|---|---|
| `sync` | `false` | Treat this call as `Immediate`, whatever the database default. |
| `disable_wal` | `false` | Skip the log, so a crash before the next memtable flush loses the write. It's meant for bulk loads. |
| `no_slowdown` | `false` | Fail with `Error::Busy` under any write stall instead of going ahead or returning a wait. |
| `low_pri` | `false` | Accepted and ignored. |

- **An override can make a write more durable, never less.** Setting `sync: false` on an `Immediate` database still syncs.
- **Batches are atomic in either mode.** Recovery never shows you half of a `WriteBatch`.

## One sync for many commits

All commits share one lock-free pipeline. Each one takes a slot in order; whichever thread gets to the slot writes the commit's record into the log at its own offset. At `Immediate`, a commit returns once an fsync covers its record, and a single fsync covers every commit written up to that point. The sync is run by whichever waiting thread claims it, so nobody waits on one particular thread. Readers don't see an `Immediate` commit until its sync has returned.

```
writer A --\
writer B ----> records written at their offsets --> one fsync --> all three return
writer C --/
```

If you'd rather not wait for the sync, a commit can hand back a ticket instead (see [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html)).

## What the log records

There's one record in the write-ahead log for each commit, and every record header carries `synced_through`: the end offset that the log's last completed sync had made durable at the moment the record was written.

```
stamp   "REGO" | format = 2 | reserved | head check | nonce | stamp check
record  len | kind | synced_through | payload check | header check | payload
```

- **Each header checks itself.** The check covers the header's fields, the log's random nonce and the record's own offset. A record copied from another log or another position never verifies, and neither does a value you stored that happens to look like a record.
- **A log is synced before the next one starts.** When the memtable is switched, the log it sealed becomes durable before the new log exists, so only the newest log can end in bytes that no sync covered.
- **A clean close leaves a mark.** `Db::close` syncs the log and ends it with a close record. Once `close` returns, every write survives a power cut, in either mode.

> **Upgrading from 0.1.x**
>
> Regolith 0.2 opens a database written by 0.1.x and rewrites its log in format 2, which 0.1.x refuses, so the upgrade is one-way.

## Crash or damage: how replay decides

When you open a database, Regolith replays its logs in order, one record at a time, into a fresh memtable. Suppose it hits the first unusable record of the newest log at offset O (torn, zeroed and garbled records all count the same). It then looks through every usable record in the file, including those after the damage, for the largest `synced_through`, P.

- **O < P: damage.** A surviving record proves the bytes at O were synced. A crash can't leave a log in that state, so the open is refused with [`Error::Corruption`](https://docs.rs/regolith/latest/regolith/enum.Error.html), which names the file.
- **Otherwise: a crash.** No surviving record proves those bytes were synced, so the open drops everything from O to the end of the file, truncates the file durably, and reports what it dropped.
- **Earlier logs are never cut.** They were synced whole, so any damage in them is media damage, and the open is refused.

Once replay finishes, the recovered writes are rewritten into a fresh log and the open carries on. Under `Immediate`, a dropped tail never holds an acknowledged write; under `Eventual`, the database keeps a gap-free prefix of the writes.

> **The one case it can't see**
>
> Rot inside the last synced group of a crashed log looks exactly like a sync that never finished, so it's dropped the same way. Even then, you're told about the drop.

### The dropped-tail report

Every discard is logged as a warning and counted in the `regolith.wal.tail_discarded` and `regolith.wal.tail_discarded_bytes` tickers. It's also passed to [`EventListener::on_wal_tail_discarded`](https://docs.rs/regolith/latest/regolith/trait.EventListener.html) on the opening thread before the open returns.

`src/main.rs`:

```rust
use std::sync::Arc;

use regolith::{Db, EventListener, Options, WalTailDiscardedInfo};

struct TailAlarm;

impl EventListener for TailAlarm {
    fn on_wal_tail_discarded(&self, info: &WalTailDiscardedInfo) {
        eprintln!(
            "dropped {} bytes of {} from offset {}; kept writes through sequence {}",
            info.discarded_bytes,
            info.file_path.display(),
            info.offset,
            info.last_sequence,
        );
    }
}

fn main() -> regolith::Result<()> {
    let options = Options::default().add_listener(Arc::new(TailAlarm));
    let _db = Db::open("state", options)?;
    Ok(())
}
```

[`WalTailDiscardedInfo`](https://docs.rs/regolith/latest/regolith/struct.WalTailDiscardedInfo.html) gives you the file, the offset of the first byte dropped, how many bytes were dropped, and `last_sequence`: every write at or below that sequence that was in the logs survived. A read-only open replays the same way but leaves the bytes in place, so the next open reports them again. If a listener panics, the open fails.

## The manifest

The manifest is the log of which tables the database holds at each level. A flush or compaction only becomes part of the database when its edit lands there. Until then the write-ahead log is the source of truth, so if the process crashes mid-flush, the reopen replays the writes.

- **Edits land whole or not at all.** Each edit is one batch under a single length and checksum, and recovery installs either all of it or none.
- **Edits are synced.** Each batch is synced before the edit returns. The exceptions are batches that only reserve file ids or retire logs.
- **A torn tail follows the log's rule.** A torn last batch is dropped when no later synced batch proves it durable; when one does, the open is refused. A drop is logged as a warning and counted in `regolith.manifest.tail_discarded` and `regolith.manifest.tail_discarded_bytes`.

## When a write or a sync fails

When a log write or sync fails, the commits it left unfinished fail with it, and the database keeps taking writes. The database latches only on a failure the engine can't undo: when the failed records couldn't be cut back out of the log, when the sync that seals or closes a log failed, or when the rollback couldn't finish.

- **A latched database refuses writes.** Every later write returns `Error::WalLatched`, which carries the first failure, until you reopen the database. Reads keep working.
- **A refused write changed nothing.** It reached neither the log nor the memtable, so it won't show up after a reopen.
- **The write that caused the latch gets its own failure.** Its record may be in the log, and you'll only know whether it committed after the reopen.
- **Ask without writing.** [`Db::write_latch()`](https://docs.rs/regolith/latest/regolith/struct.Db.html#method.write_latch) returns the refusal, or `None`, in one atomic load.
- **A failed close.** If the sync inside a close fails, the close returns the error and the database refuses writes until it's reopened. There's no telling what reached the device, so the next open recovers the database as it would after a crash.

[Errors](https://sourcenetwork.github.io/regolith/docs/errors.html) lists every variant and what to do about each one.

## What survives a power cut

| Write | After a power cut |
|---|---|
| Returned `Ok` under `Immediate`, or with `WriteOptions::sync()` | Present. |
| Returned `Ok` under `Eventual` | Present or lost. What survives is a prefix of the write history, in order, with no gaps. |
| Written with `disable_wal` | Lost if the crash comes before the next memtable flush. |
| Any write before `close` returned `Ok` | Present, in either mode. |
| A `WriteBatch` | All of it or none of it. |

- **Never a half state.** Recovery reaches a valid prefix: some number of writes applied in order, with no gaps and no half-applied batch.
- **Never silent.** Dropped bytes are reported with their file and offset. If a sync made the bytes durable, damage to them refuses the open instead of dropping them.
- **Positions and ids follow the mode.** Under `Eventual`, a crash can hand the positions of lost log appends to later entries; see [Shaping data](https://sourcenetwork.github.io/regolith/docs/data-model.html).

The page: https://sourcenetwork.github.io/regolith/docs/durability.html
