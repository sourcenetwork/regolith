# Errors

Every error Regolith returns, what it means, and what to do about it.

> **Why it matters for agents**
>
> An agent running unattended has to decide for itself whether to retry, wait, back off or stop, and the error is all it has to go on. Human-era storage writes its error strings for someone reading a log, which leaves an agent guessing and often leaks the data behind the failure. Regolith returns typed variants that tell "run it again" apart from "wait for this", "fix your call" and "the disk is in trouble". And no message or `Debug` output ever prints the bytes of a key or value.

## Two error types

Plain database calls return [`regolith::Result<T>`](https://docs.rs/regolith/latest/regolith/type.Result.html), whose error is [`Error`](https://docs.rs/regolith/latest/regolith/enum.Error.html), while transaction calls return [`TxResult<T>`](https://docs.rs/regolith/latest/regolith/type.TxResult.html), whose error is [`TransactionError`](https://docs.rs/regolith/latest/regolith/enum.TransactionError.html). Losing a race to another commit is something your code handles and moves on from, so it lives apart from engine failures.

`src/main.rs`:

```rust
use regolith::{Db, Error, Options, WouldBlock};

fn main() -> regolith::Result<()> {
    let db = Db::open("rows", Options::default())?;
    match db.put(b"key", b"value") {
        Ok(()) => {}
        Err(Error::WouldBlock(WouldBlock::Stall(wait))) => {
            println!("stalled: {}", wait.reason()); // wait, then write again
        }
        Err(Error::BackgroundFailed { job, hazard, source }) => {
            eprintln!("{job} is failing ({hazard}): {source}");
        }
        Err(other) => return Err(other),
    }
    Ok(())
}
```

- **Non-exhaustive.** `Error`, `TransactionError` and `WouldBlock` may gain variants later, so keep a catch-all arm in your match.
- **Keys stay out of messages.** When a variant names a key, it carries the key as data, and its message shows only the key's length and a short hash.
- **From `std::io::Error`.** Converting an I/O error into `Error` goes by its kind: `InvalidInput` becomes `InvalidArgument`, `InvalidData` and `UnexpectedEof` become `Corruption`, and every other kind becomes `Io`. If the I/O error is carrying one of Regolith's typed variants, you get that variant back unchanged.

## Problems with the call

These mean the request or the handle is wrong, so running the same call again will fail the same way.

| Variant | Means | Do |
|---|---|---|
| `InvalidArgument(String)` | An option, key, value, range or other argument is invalid. Also a `CacheOnly` handle or a transaction naming a queue not open on this database. | Fix the argument; the message says which. |
| `InvalidColumnFamily(String)` | A column-family handle or id is stale, dropped, or belongs to another database handle. | Get a fresh handle from this database. |
| `ReadOnly` | A write through a read-only handle. | Open the database writable if you need to write. |
| `Closed` | The handle was closed. | Stop using it; reopen if needed. |
| `NoMergeOperator` | A merge was written to a database with no merge operator. | Set `Options::merge_operator` before opening, or write with a put. |
| `MergeFailed(Vec<u8>)` | The merge operator returned `None` for this key: corrupt operands or failed merge logic. | Inspect the key's operands and your operator. |
| `DataBlockLimitExceeded { max_data_block_bytes }` | A sized read (`Db::get_size_with_limit`) met a data block larger than the limit you gave. The field is your limit, not the block's size. | Raise the limit, or read the value another way. |

## Waits and stalls

The request itself is fine here; what these report is that it can't go through yet. [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html) explains how each wait works.

| Variant | Means | Do |
|---|---|---|
| `WouldBlock(WouldBlock)` | The call returned instead of waiting: a `CacheOnly` read missed the cache (`Io`), or a write met a write stall (`Stall`). Nothing was left half done. | Poll the queue the wait names, or await the wait, then run the call again. A blocking caller can wrap writes in `through_stalls`. |
| `Busy(&'static str)` | A write stall refused the write and no wait would end it: `WriteOptions::no_slowdown` is set, or inline compaction ran its bound of steps without relieving a stop. The string names the stall. | Back off, or write without `no_slowdown`. |
| `BackgroundFailed { job, hazard, source }` | A write waits on a flush or compaction whose latest attempt failed. `job` is `"flush"` or `"compaction"`, `hazard` classes the failure (such as `"disk full"`), `source` carries the OS error. | Fix the cause (free disk space, raise the descriptor limit). The engine keeps retrying, and a later write succeeds once the job does. |

## Damage and the disk

| Variant | Means | Do |
|---|---|---|
| `Corruption(io::Error)` | On-disk database, log, table, manifest or backup data is malformed or truncated. | Do not keep writing blindly. Restore from a backup or checkpoint ([Backups and checkpoints](https://sourcenetwork.github.io/regolith/docs/backups.html)). |
| `Io(io::Error)` | The filesystem or operating system failed. | Check the kind and OS error code; fix the environment and retry. |
| `WalLatched { source }` | An earlier write-ahead-log failure could not be undone. The database takes no write until it is reopened; reads go on. `source` is the first failure. | Reopen the database. The refused write applied nothing; `Db::write_latch` asks whether the database is latched without writing. |

> **The write that latched gets its own error**
>
> When a write's own log failure latches the database, that write gets the original failure, never `WalLatched`. Its record may still be in the log, and there's no telling whether a reopen will replay it until the reopen happens. From then on, each write gets `WalLatched` and applies nothing. [Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html) walks through the whole sequence.

## Encryption

| Variant | Means | Do |
|---|---|---|
| `KeyProviderRequired` | The database is encrypted at rest and was opened without a key provider. | Set `Options::key_provider` to the provider it was written with. |
| `UnknownKey { id }` | A file names a key id the provider doesn't supply, or the provider's own current key is one it can't supply. Nothing sealed under that key can be read, and nothing new can be sealed. | Have the provider supply that `KeyId`. |

[Encryption at rest](https://sourcenetwork.github.io/regolith/docs/encryption.html) covers key providers and rotating keys.

## Transactions

`TransactionError` wraps every engine error as `Engine(Error)`. The one exception is a wait, which gets a variant of its own.

| Variant | Means | Do |
|---|---|---|
| `Conflict(Conflict)` | A key the transaction depended on was written by someone else after it observed it. The `Conflict` names the key, what this transaction did with it and the write that won. | Roll back and run again, or let `transact` do it. |
| `WouldBlock(WouldBlock)` | A `CacheOnly` read missed the cache, or `try_get_for_update` found the key locked (`Locked`). Not a reason to roll back. | Wait, then run the call again; `ready(\|\| ...)` does it in an async attempt. |
| `Busy(Vec<u8>)` | A pessimistic transaction could not take a key lock within its timeout: heavy contention or a deadlock. | Roll back and retry, perhaps in another order. |
| `NoSavepoint` | A rollback to, or release of, a savepoint when none is set. | Set one first. |
| `UnsupportedRangeDelete` | A transactional `delete_range` over a non-empty range. | Delete known keys one by one. |
| `Engine(Error)` | The engine failed, with the same typed `Error` a plain call reports. | As for that `Error`. |

Three `Error` variants can reach a transaction inside `Engine`. Two of them, `ContentMismatch` and `LogKeyWrite`, only ever come from transactions. The third, `CallbackPanicked`, can also fail a plain write or a flush.

| Variant | Means | Do |
|---|---|---|
| `ContentMismatch` | A transaction put a content-addressed key with bytes that differ from what a newer commit left there. The commit applied nothing. | Name the key by the bytes it holds. |
| `LogKeyWrite` | A put, delete or merge of a key the classifier declares part of a commit-ordered log. | Write it with `Transaction::append`. |
| `CallbackPanicked { callback, latched }` | Code you supplied (a `KeyClassifier`, a `before_commit` callback, an `EventListener` during a memtable switch, a `RateLimiter` during a flush) panicked, and the commit or flush applied nothing. With `latched` true the database is read-only until reopened; with it false only this transaction failed and can only be rolled back. | Fix the panicking code; reopen when latched. |

`transact` and `transact_async` return a [`TransactError<E>`](https://docs.rs/regolith/latest/regolith/enum.TransactError.html), with `E` being your closure's own error type. A failure inside the closure comes back as `Closure(E)` and isn't retried, `Exhausted(Conflict)` means every attempt lost a race, and `Engine(TransactionError)` covers anything a re-run can't fix. See [Transactions](https://sourcenetwork.github.io/regolith/docs/transactions.html).

## Other error types

- **[`UnreadableBackup`](https://docs.rs/regolith/latest/regolith/struct.UnreadableBackup.html)** is the entry a backup listing holds for a backup whose metadata couldn't be read. `id` names the backup. `reason` is `Error::Corruption` if the file is damaged or in a version this build can't read, and `Error::Io` if the read itself failed. See [Backups and checkpoints](https://sourcenetwork.github.io/regolith/docs/backups.html).
- **`env::opfs::OpfsError`** exists only on `wasm32-unknown-unknown`. It says why the browser's private file system couldn't be mounted: `Unavailable` (no storage in this realm; it needs a secure context), `SyncHandlesUnavailable` (sync handles exist only inside a Web Worker), `ResidencyExceeded { resident, limit }` (mirror mode's memory bound is smaller than the stored database), or `Js` (a browser call failed). It converts into `Error::Io`. See [Platforms](https://sourcenetwork.github.io/regolith/docs/platforms.html).
- **[`BackgroundErrorReason`](https://docs.rs/regolith/latest/regolith/enum.BackgroundErrorReason.html)** reaches you through a listener rather than a return value. `EventListener::on_background_error` receives it alongside the `Error`, and it names what failed: a `Flush`, a `Compaction`, a `Manifest` write, or a `WriteAheadLog` append or sync. See [Production](https://sourcenetwork.github.io/regolith/docs/production.html).

The page: https://sourcenetwork.github.io/regolith/docs/errors.html
