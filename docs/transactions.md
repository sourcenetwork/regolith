# Transactions

Group reads and writes into one atomic unit, pick how much of it the commit checks, and settle the races it loses.

> **Why it matters for agents**
>
> When many agents work on shared state, they read, decide and write at the same time, and most of their races have one winner that the loser can recover from without starting over. Tools built for one request at a time hide that behind a lock or a generic "retry" error, so a worker either waits or blindly redoes its whole step. Regolith lets each unit of work pick the isolation it needs, tells the loser exactly which key it lost and to what kind of write, and runs the retry loop for it, with or without a runtime.

## Two flavours

A transaction buffers its writes, reads from a snapshot taken when it began, and applies everything at once when it commits. There are two databases you can begin one from:

- [`OptimisticTransactionDb`](https://docs.rs/regolith/latest/regolith/struct.OptimisticTransactionDb.html) takes no locks. Every writer goes ahead in parallel, and the commit checks whatever the transaction depended on. If the commit lost a race, it fails with a conflict and the caller runs it again.
- [`TransactionDb`](https://docs.rs/regolith/latest/regolith/struct.TransactionDb.html) is pessimistic: `put`, `delete`, `merge` and `get_for_update` lock the key and hold the lock until the transaction ends, so contention waits instead of retrying.

Both wrap a [`Db`](https://docs.rs/regolith/latest/regolith/struct.Db.html), and `db()` borrows it for anything the wrapper doesn't cover (snapshots, flush, plain writes). You begin a [`Transaction`](https://docs.rs/regolith/latest/regolith/struct.Transaction.html) from either one by passing a [`TxnOptions`](https://docs.rs/regolith/latest/regolith/struct.TxnOptions.html).

`src/main.rs`:

```rust
use regolith::{OptimisticTransactionDb, Options, TxnOptions};

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let db = OptimisticTransactionDb::open("accounts", Options::default())?;
    db.db().put(b"balance", b"100")?;

    // A transaction reads its snapshot, with its own writes on top.
    let txn = db.begin(&TxnOptions::new());
    assert_eq!(txn.get(b"balance")?.as_deref(), Some(&b"100"[..]));
    txn.put(b"balance", b"90")?;
    assert_eq!(txn.get(b"balance")?.as_deref(), Some(&b"90"[..]));

    // Nobody else sees the write before the commit, and everybody after.
    assert_eq!(db.db().get(b"balance")?.as_deref(), Some(&b"100"[..]));
    let receipt = txn.commit()?;
    println!("visible at sequence {}", receipt.seq());

    // Dropping a transaction rolls it back.
    let abandoned = db.begin(&TxnOptions::new());
    abandoned.put(b"balance", b"0")?;
    drop(abandoned);
    assert_eq!(db.db().get(b"balance")?.as_deref(), Some(&b"90"[..]));
    Ok(())
}
```

- **Own writes first.** A read sees the snapshot from begin, except for keys the transaction has written: those read back its buffered writes, in the order it made them.
- **Shared without a lock.** `get`, `put`, `delete`, `merge` and the scans take `&self`, and a `Transaction` borrows nothing from its database. Wrap it in an `Arc` and several threads can read and write through it. Only `commit`, `rollback`, the savepoint calls, `prepare` and the callback registrations need the transaction to themselves.
- **Drop is rollback.** Dropping a transaction discards its buffered writes and releases its locks, and `on_abort` callbacks see `AbortReason::Dropped`.
- **Every commit gets a receipt.** `commit` returns a [`CommitReceipt`](https://docs.rs/regolith/latest/regolith/struct.CommitReceipt.html) whose `seq()` is the sequence at which the writes became visible (or the snapshot's sequence, if the transaction wrote nothing).
- **No range delete.** Calling `Transaction::delete_range` over a non-empty range returns `TransactionError::UnsupportedRangeDelete`, so delete the keys you know about one by one.

### Savepoints and callbacks

`set_savepoint` marks a point. `rollback_to_savepoint` discards every write made after it, while `release_savepoint` forgets the mark and keeps the writes. Both return `TransactionError::NoSavepoint` when no savepoint is set. Reads aren't rolled back, and locks taken after the savepoint stay held.

A transaction can carry callbacks. `before_commit` runs inside the commit and may write through the transaction (those writes are validated with the rest). `on_commit` runs once, with the receipt, when the commit is visible, and `on_abort` runs once with an [`AbortReason`](https://docs.rs/regolith/latest/regolith/enum.AbortReason.html) when it isn't. `prepare` runs the pending `before_commit` callbacks early. Database-wide hooks go in [`TransactionHooks`](https://docs.rs/regolith/latest/regolith/trait.TransactionHooks.html), installed with `Options::transaction_hooks`. None of these callbacks may block or call back into the database.

## Isolation levels

Every level reads from the snapshot taken at begin, so no level sees a dirty read. The one exception is a pessimistic `get_for_update`, which reads as of the moment it took the lock. What the level decides is what the commit validates, meaning which keys must still hold what the transaction saw. A stricter level refuses more and commits fewer.

| Level | What the commit validates | Write skew |
|---|---|---|
| `ReadCommitted` | Nothing beyond what the transaction wrote. | possible |
| `SnapshotIsolation` (default) | Its writes, and keys read through `get_for_update`. | possible |
| `RepeatableRead` | Every key a point read returned. A scan is recorded per stretch of keys it walked, not per key. | through a scan |
| `Serializable` | The whole read set, including every key a transactional scan yields. | prevented |
| `DefraLevel` | `RepeatableRead`, with the relaxations below for optimistic transactions. | through a scan |

Pick the level per unit of work, not per database: a read-mostly query and a read-modify-write want different answers.

```rust
fn main() -> Result<(), Box<dyn std::error::Error>> {
use regolith::{IsolationLevel, OptimisticTransactionDb, Options, TxnOptions};

// The default for transactions that set no level.
let db = OptimisticTransactionDb::open("rows", Options::default())?
    .with_isolation(IsolationLevel::RepeatableRead);

// One transaction that needs more.
let txn = db.begin(&TxnOptions::new().isolation(IsolationLevel::Serializable));
txn.commit()?;
Ok(())
}
```

- **Written keys.** The optimistic flavour validates every key it writes, at every level. The pessimistic flavour never validates a written key at commit, because the key's lock already orders it.
- **Scan, then write.** At every level, if a transactional scan walked a key and the transaction then writes it, that key is validated as a read, so a scan-then-write never loses an update.
- **Phantoms.** Validation covers a set of keys, not a predicate. If another transaction inserts a key into a range you scanned, it's caught only when this transaction also writes or point-reads that key. When a decision rests on what a range holds, scan it with `ScanCheck::Range` ([below](https://sourcenetwork.github.io/regolith/docs/transactions.html#scans)), which validates the range at any level.
- **Scans at Serializable.** Each yielded key is one entry in the read set until the transaction ends, and the commit checks every one of them while the writers behind it in the pipeline wait. A transaction that writes nothing does those checks on its own thread and holds up no writer.

### DefraLevel

`IsolationLevel::DefraLevel` is `RepeatableRead` plus relaxations that apply only to optimistic transactions; a pessimistic transaction at this level validates exactly as it would at `RepeatableRead`. The commit's checks depend on the kind of key:

- **Ordinary keys.** Every point read is validated by value, so the read holds as long as the key still holds the bytes it returned. A put or delete conflicts with any commit to the key since begin, unless the key already holds what the write would leave behind.
- **Blind merges commute.** A key the transaction only merges into (no read, no scan over it, no put or delete) conflicts only with a newer put, delete or covering range delete, never with another merge. Concurrent blind merges all commit, with their operands applied in commit order, and you don't need a classifier for this.
- **Commutative prefixes.** With a [`KeyClassifier`](https://docs.rs/regolith/latest/regolith/trait.KeyClassifier.html) installed, a scan stretch that stays inside one `KeyClass::CommutativePrefix` isn't recorded, and a put or merge made inside it is validated as a blind write.
- **Content-addressed keys.** A put or merge of a `KeyClass::ContentAddressed` key isn't validated, so two transactions that create the same key both commit. A put whose bytes differ from a newer commit of the same key fails with `Error::ContentMismatch`, and a read that found the key is only validated for presence.
- **Log keys.** A read of a `KeyClass::Log` key is never validated, and a put, delete or merge of one fails with `Error::LogKeyWrite`, because only `Transaction::append` writes the keys of a commit-ordered log.
- **Projected reads.** `Transaction::get_parts` names the parts of a value that a decision used, and only a newer write that changes one of those parts conflicts.
- **Write-free transactions.** A transaction that writes nothing validates none of its plain reads, since it read one snapshot; the only reads it checks are its `get_for_update` reads.

A classifier is a pure function from a key to a [`KeyClass`](https://docs.rs/regolith/latest/regolith/enum.KeyClass.html), installed with `OptimisticTransactionDb::with_policy`, and transactions at other levels ignore it.

```rust
fn main() -> Result<(), Box<dyn std::error::Error>> {
use std::sync::Arc;
use regolith::{IsolationLevel, KeyClass, KeyClassifier, OptimisticTransactionDb, Options};

struct ByPrefix;

impl KeyClassifier for ByPrefix {
    fn classify(&self, key: &[u8]) -> KeyClass {
        if key.starts_with(b"blob/") {
            KeyClass::ContentAddressed
        } else {
            KeyClass::Ordinary
        }
    }
}

let db = OptimisticTransactionDb::open("classes", Options::default())?
    .with_isolation(IsolationLevel::DefraLevel)
    .with_policy(Arc::new(ByPrefix));
db.db().put(b"blob/a", b"bytes")?;
Ok(())
}
```

> **The classes rest on your word**
>
> Only declare a prefix commutative when nothing the transaction writes outside it depends on which keys of the prefix a scan returned, and when its writes inside the prefix are unique keys or identical rewrites. Only declare a key content-addressed when the key determines its bytes. Regolith can't check these promises for you. Also, a write-free reader sees a state on a serial order only if every writer running beside it validates its reads; writers at `SnapshotIsolation` or `ReadCommitted` break that.

## TxnOptions

`TxnOptions` is plain, copyable data that you pass to `begin`. Anything it leaves unset falls back to the database's setting.

| Setting | Default | What it does |
|---|---|---|
| `isolation(level)` | the database's level | Runs this transaction at `level`. |
| `early_validation(on)` | `false` | Checks each write as it's made and fails it at once with a conflict when the commit could only lose. It costs one probe per write and applies to optimistic transactions only. |
| `read_mode(mode)` | `ReadMode::Blocking` | With `ReadMode::CacheOnly(queue)`, no read touches the device: a miss returns `TransactionError::WouldBlock`. A blocking `commit` still reads the device to validate; `commit_nowait` validates from the cache and reads a miss at the next poll of the queue. |
| `io_queue(id)` | none | The queue that delivers this transaction's `commit_nowait` ticket and its lock waits. |

The last two are covered in [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html).

## Scans inside a transaction

`scan_stream(start, end)` iterates `[start, end)` with the transaction's writes merged over its snapshot. `cursor(start, end, direction, check)` walks the same range a page at a time with `next_page(&txn, max_bytes)`, forward or in reverse. The cursor's [`ScanCheck`](https://docs.rs/regolith/latest/regolith/enum.ScanCheck.html) decides what the commit validates about the walk:

- `ScanCheck::Stretch`: the plain scan. If the transaction later writes a key inside a walked stretch, that key is validated as a read, but the keys yielded and the range itself aren't.
- `ScanCheck::Parts(parts)`: a stretch whose decisions used only these parts of the values. Outside an optimistic `DefraLevel` transaction, it behaves like `Stretch`.
- `ScanCheck::Range`: inside the part of the range the caller consumed, any put, delete, merge or range delete newer than the snapshot conflicts, phantoms included, at every level.

```rust
use regolith::{OptimisticTransactionDb, Options};

fn main() -> Result<(), Box<dyn std::error::Error>> {
let db = OptimisticTransactionDb::open("seats", Options::default())?;
db.db().put(b"seat/1", b"ada")?;
use regolith::{Access, ScanCheck, ScanDirection, TransactionError, TxnOptions};

let txn = db.begin(&TxnOptions::new());
let mut cursor = txn.cursor(Some(&b"seat/"[..]), Some(&b"seat0"[..]), ScanDirection::Forward, ScanCheck::Range);
let mut taken = 0;
loop {
    let page = cursor.next_page(&txn, 64 * 1024)?;
    taken += page.entries.len();
    if page.done {
        break;
    }
}
txn.put(b"seats-taken", taken.to_string().as_bytes())?;

// A seat written into the range since the snapshot makes this commit lose.
match txn.commit() {
    Err(TransactionError::Conflict(lost)) => assert_eq!(lost.mine(), Access::ScannedRange),
    other => { other?; }
}
Ok(())
}
```

If anything was committed since the snapshot, a `Range` check costs roughly a second walk of the range at commit time. That walk runs on the committing thread, before the commit enters the pipeline.

## Conflicts

When a commit loses a race, it returns `TransactionError::Conflict` carrying a [`Conflict`](https://docs.rs/regolith/latest/regolith/struct.Conflict.html). That value is only built when a commit actually conflicts, so a winning commit pays nothing for it.

| Method | Returns |
|---|---|
| `key()` | The key, as the caller wrote it. |
| `mine()` | An [`Access`](https://docs.rs/regolith/latest/regolith/enum.Access.html): what this transaction did with the key. |
| `theirs()` | A [`WriteKind`](https://docs.rs/regolith/latest/regolith/enum.WriteKind.html): the newer committed write that won. |
| `observed_seq()` | The sequence this transaction validated the key against. |
| `latest_seq()` | The sequence of the winning write. |

`Access` is one of `Read`, `ReadParts`, `ReadPresence`, `ReadForUpdate`, `ScannedThenWrote`, `ScannedRange`, `Put`, `Delete` or `Merge`. `WriteKind` is one of `Put`, `Delete`, `RangeDelete` or `Merge`.

```rust
use regolith::{OptimisticTransactionDb, Options, TransactionError, TxnOptions};

fn main() -> Result<(), Box<dyn std::error::Error>> {
let db = OptimisticTransactionDb::open("users", Options::default())?;
let late = db.begin(&TxnOptions::new());
late.put(b"user/zoe", b"2")?;
db.db().put(b"user/zoe", b"3")?;

let Err(TransactionError::Conflict(lost)) = late.commit() else {
    panic!("another write of the key committed first");
};
assert_eq!(lost.key(), b"user/zoe");
assert!(lost.observed_seq() < lost.latest_seq());
assert!(!lost.to_string().contains("zoe")); // the message never prints the key
Ok(())
}
```

- **Messages never include key bytes.** `Display` and `Debug` show the key's length and a short hash, which is enough to tell two conflicts on one key from two on different keys.
- **Counted once.** `EventListener::on_conflict` hears about each conflict once, after the commit has released its locks.
- **Not an engine error.** A conflict is an outcome you act on, while engine failures arrive separately as `TransactionError::Engine` (see [Errors](https://sourcenetwork.github.io/regolith/docs/errors.html)).

## Retries: transact and transact_async

`transact` runs a closure in a transaction and commits it. If the commit loses a race, `transact` runs the closure again in a fresh transaction and hands it the `Conflict` it lost to, up to the number of attempts the [`RetryPolicy`](https://docs.rs/regolith/latest/regolith/struct.RetryPolicy.html) allows. Both databases have it.

```rust
use regolith::{OptimisticTransactionDb, Options};

fn main() -> Result<(), Box<dyn std::error::Error>> {
let db = OptimisticTransactionDb::open("docs", Options::default())?;
db.db().put(b"doc", b"body")?;
use regolith::{RetryPolicy, TransactionError, WriteKind};

let (_, receipt) = db.transact(&RetryPolicy::default(), |txn, lost| {
    // `lost` is the conflict the previous attempt lost to, `None` on the first run.
    if lost.is_some_and(|conflict| conflict.theirs() == WriteKind::Delete) {
        return Ok(()); // the writer that won already deleted it
    }
    txn.get_for_update(b"doc")?;
    txn.delete(b"doc")?;
    Ok::<_, TransactionError>(())
})?;
println!("visible at sequence {}", receipt.seq());
Ok(())
}
```

- **Re-runs start at once.** A race with one winner settles on the re-run, because the re-run sees the winner, so there's no reason to sleep. If you want a wait before each re-run, `RetryPolicy::backoff(first, max)` starts at `first` and doubles, never going above `max`, with no random spread.
- **Attempts.** `RetryPolicy::new(n)` allows `n` runs, the first included (zero counts as one), and `RetryPolicy::default()` allows 8.
- **Outcomes.** Failures come back as a [`TransactError`](https://docs.rs/regolith/latest/regolith/enum.TransactError.html): `Closure(e)` when the closure returned an error (which isn't retried), `Exhausted(conflict)` when every attempt lost, and `Engine(e)` for anything else.
- **Stalls don't trigger a re-run.** A commit held up by a write stall waits it out and commits, and the closure doesn't run again.
- **The closure may run more than once,** so do any work with effects outside the transaction before the call, or make that work idempotent.

If your caller must never block, use `transact_async`, which keeps the same contract. Each attempt reads through a `CacheOnly` handle on the queue you name. You write a read that may miss as `ready(|| ...).await`, so a miss suspends the attempt instead of ending it, and the commit goes through `commit_nowait`. The future needs no runtime: poll it on the queue's thread, and poll the queue while it waits. `IoQueue::block_on` does both for you.

```rust
use regolith::{OptimisticTransactionDb, Options};

fn main() -> Result<(), Box<dyn std::error::Error>> {
let db = OptimisticTransactionDb::open("counter", Options::default())?;
use regolith::{RetryPolicy, TransactionError, ready};

let mut queue = db.db().io_queue();
let attempt = db.transact_async(queue.id(), &RetryPolicy::default(), async |txn, _lost| {
    let n = ready(|| txn.get_for_update(b"n"))
        .await?
        .map_or(0, |n| u64::from_be_bytes(n.try_into().expect("eight bytes")));
    txn.put(b"n", &(n + 1).to_be_bytes())?;
    Ok::<_, TransactionError>(n + 1)
});
let (n, _receipt) = queue.block_on(attempt)?;
assert_eq!(n, 1);
Ok(())
}
```

## Locks and timeouts

In a `TransactionDb`, `put`, `delete`, `merge` and `get_for_update` take the key's lock and keep it until the transaction commits or rolls back. The locks live in a lock-free table, where taking a free lock costs one compare-and-swap and no call takes a mutex or waits on a condition variable.

- **Timeout.** If another transaction holds the lock, the call waits up to the lock timeout (one second, unless you set it with `TransactionDb::with_lock_timeout`) and then fails with `TransactionError::Busy`. That's also what breaks a deadlock: roll back and retry, perhaps in a different order.
- **No wait at all.** `try_get_for_update` never waits. If the lock is held, it takes nothing and returns `TransactionError::WouldBlock` with `WouldBlock::Locked`, whose [`LockWait`](https://docs.rs/regolith/latest/regolith/struct.LockWait.html) becomes ready when the lock may be free; that's when you run the call again. Inside an async attempt, `ready(|| txn.try_get_for_update(key))` does both steps.
- **No starvation.** A free lock goes to whoever asks first, even while others wait; a waiter passed over [`regolith::sync::MAX_BYPASS`](https://docs.rs/regolith/latest/regolith/sync/constant.MAX_BYPASS.html) times is handed the lock, and a waiter keeps its place in line across calls.
- **Held through savepoints.** A rollback to a savepoint keeps the locks taken after it.
- **Optimistic means no locks.** On an `OptimisticTransactionDb`, `try_get_for_update` is just `get_for_update`, and the read joins the validation set.

```rust
fn main() -> Result<(), Box<dyn std::error::Error>> {
use std::time::Duration;
use regolith::{Options, TransactionDb, TransactionError, TxnOptions};

let db = TransactionDb::open("locks", Options::default())?
    .with_lock_timeout(Duration::from_millis(200));

let txn = db.begin(&TxnOptions::new());
match txn.get_for_update(b"job/7") {
    Ok(_) => { /* this transaction holds the lock until it ends */ }
    Err(TransactionError::Busy(_)) => { /* contended or deadlocked: roll back and retry */ }
    Err(other) => return Err(other.into()),
}
Ok(())
}
```

## Commits that don't wait

`Transaction::commit_nowait` decides and writes the commit, then hands back a [`CommitTicket`](https://docs.rs/regolith/latest/regolith/struct.CommitTicket.html) at once instead of waiting for the log's sync. Every outcome, including a conflict, arrives through the ticket.

```rust
use regolith::{OptimisticTransactionDb, Options, TxnOptions};

fn main() -> Result<(), Box<dyn std::error::Error>> {
let db = OptimisticTransactionDb::open("rows", Options::default())?;
let mut queue = db.db().io_queue(); // one per thread
let txn = db.begin(&TxnOptions::new().io_queue(queue.id()));
txn.put(b"row", b"1")?;
let ticket = txn.commit_nowait();
let receipt = queue.block_on(ticket)?; // or `ticket.await` while other tasks run
let _ = receipt;
assert_eq!(db.db().get(b"row")?, Some(b"1".to_vec()));
Ok(())
}
```

- **Where it completes.** The ticket completes when the queue named by `TxnOptions::io_queue` is polled (or, failing that, the queue its `CacheOnly` read mode names). With no queue at all, the commit syncs inline and the ticket is ready by the time you get it.
- **Locks.** A pessimistic transaction's locks are released when the commit lands, not when its ticket is delivered, so nobody has to wait for this owner to poll.
- **Dropping the ticket cancels nothing,** since the commit was decided before the ticket existed.

[Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html) covers the queue, the ticket and how to drive them.

The page: https://sourcenetwork.github.io/regolith/docs/transactions.html
