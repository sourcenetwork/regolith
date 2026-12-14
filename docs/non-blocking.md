# Calls that never block

Every call completes or returns at once with a wait, and the thread that asked does its own I/O when it chooses to.

> **Why it matters for agents**
>
> An agent runtime keeps many tasks in flight on a few threads, so one thread parked on a disk read or a slow fsync stalls every task queued behind it. Storage built around blocking calls assumes one request per thread and a person who can wait. Regolith never parks the caller: a read that misses the cache, a commit that needs a sync, a write that hits a stall and a lock another transaction holds all hand back a wait at once. Completions land on the asking thread's own queue, with no extra threads and no async runtime required, so the same code runs on a server, in a browser or on a device.

## The rule

No call blocks its caller: it either completes or returns at once with a [`WouldBlock`](https://docs.rs/regolith/latest/regolith/enum.WouldBlock.html) that tells you why, and what to wait on. A plain call delivers the wait inside `Error::WouldBlock`; a transaction delivers it inside `TransactionError::WouldBlock`.

| Variant | Wait | When |
|---|---|---|
| `WouldBlock::Io` | [`IoWait`](https://docs.rs/regolith/latest/regolith/struct.IoWait.html) | A `CacheOnly` read needs a block the cache doesn't hold, or `Db::allocate_nowait` finds device work in its way. |
| `WouldBlock::Stall` | [`StallWait`](https://docs.rs/regolith/latest/regolith/struct.StallWait.html) | A write met a write stall (too many level-0 tables, too many memtables waiting to flush, too much data waiting to compact). It applied nothing. |
| `WouldBlock::Locked` | [`LockWait`](https://docs.rs/regolith/latest/regolith/struct.LockWait.html) | `try_get_for_update` found the key locked by another transaction. It took nothing. |

- **Every wait is a future.** Each one is a `Future` with output `()`, so you can await it, or call `is_ready()`, which never waits.
- **Ready means "run it again".** It doesn't promise success. The database may have closed, or the block may fail its checksum; if so, running the call again tells you.
- **No call stops halfway.** A stalled write applied nothing and a lock call took nothing. A scan picks up where it stopped, without skipping or repeating an entry.
- **Dropping a wait cancels nothing.** If you drop one, the read still runs, the stall still clears, and a transaction keeps its place among a key's waiters.

## One queue per thread

Each thread that works this way holds an [`IoQueue`](https://docs.rs/regolith/latest/regolith/struct.IoQueue.html) from `Db::io_queue()` and polls it whenever it has nothing else to run. To point handles and transactions at the queue, give them its [`QueueId`](https://docs.rs/regolith/latest/regolith/struct.QueueId.html) from `queue.id()`.

A call to `poll(budget)` runs the reads and jobs this thread is waiting on, picks up what other threads completed for it, and wakes the waits recorded on the queue. The [`IoBudget`](https://docs.rs/regolith/latest/regolith/struct.IoBudget.html) caps how much device work one poll does: `IoBudget::ALL`, or `IoBudget::units(n)` for at most `n` reads (with `0`, the poll only picks up completions). The poll returns an [`IoProgress`](https://docs.rs/regolith/latest/regolith/struct.IoProgress.html):

| Field | Meaning |
|---|---|
| `completed` | Reads this queue waited on that finished during the poll, each counted once, plus the timed waits found due. |
| `more_pending` | The queue is still waiting on reads. Poll again, or register `idle_waker` and go idle. |
| `wake_in` | How long until the earliest timed wait is due (the backoff of a `transact_async` retry), or `None`. An owner that goes idle must poll again within this time. |
| `landed_bytes` | Bytes of blocks the queue keeps landed after the poll. |
| `retained_live_bytes` | Landed bytes held by completed waits whose callers are still live. |

- **Every completion goes to the queue that asked.** Only a poll of its own queue, on the owner's thread, wakes a wait.
- **A block is only read once.** However many queues miss on it, reading it is one unit of work: the first poll to reach it claims it with a single compare-and-swap, and every queue waiting on it is told.
- **Busy threads are left alone.** The only way a queue wakes its owner is through `idle_waker(&waker)`, and it does so once, for the next completion after the owner has said it's about to go idle.
- **No extra threads.** Each thread does its own I/O when it polls, and a poll never waits on another thread.
- **Bounded by bytes.** Once the reads a queue owes reach its bound, any further miss waits for room. Call `pending_bytes()` to see what it owes right now.
- **One owner.** An `IoQueue` is `Send` but not `Sync`: you can move it to the thread that will own it, but two threads can't poll it at once.
- **Dropping a queue settles it.** Every wait recorded on it completes on the dropping thread, and every commit ticket on it still gets its true outcome. After that, a handle that still names the queue fails with `Error::InvalidArgument`.

## Reads that never block

You set a [`ReadMode`](https://docs.rs/regolith/latest/regolith/enum.ReadMode.html) on each handle, and with the default, `ReadMode::Blocking`, a cache miss reads the device on the calling thread. `ReadMode::CacheOnly(queue)` never touches the device: on a miss, the read returns `WouldBlock::Io` and records the block on `queue`.

`src/main.rs`:

```rust
use regolith::{Db, Error, IoBudget, Options, ReadMode, WouldBlock};

fn main() -> regolith::Result<()> {
    let db = Db::open("rows", Options::default())?;
    db.put(b"key", b"value")?;
    db.flush()?;

    let mut queue = db.io_queue(); // one per thread
    let snapshot = db.snapshot().with_read_mode(ReadMode::CacheOnly(queue.id()));
    let value = loop {
        match snapshot.get(b"key") {
            Err(Error::WouldBlock(WouldBlock::Io(_wait))) => {
                // Nothing else to run: do this thread's I/O, then read again.
                queue.poll(IoBudget::ALL);
            }
            other => break other?,
        }
    };
    assert_eq!(value.as_deref(), Some(&b"value"[..]));
    Ok(())
}
```

- **Where to set it.** Use `Snapshot::with_read_mode` for a snapshot and `TxnOptions::read_mode` for a transaction. Iterators, cursors and streams made from them inherit the mode.
- **What it covers.** It applies to data, index and filter block reads, a scan's readahead, and reopening a file that `Options::max_open_files` closed.
- **Same answer on retry.** When you run a point read again, it reads at the same sequence, so it sees what the first attempt would have seen.
- **Wrong queue.** Naming a queue that isn't open on the handle's database fails with `Error::InvalidArgument`.

## Commits that never block

`Transaction::commit_nowait` decides and writes the commit, then hands back a [`CommitTicket`](https://docs.rs/regolith/latest/regolith/struct.CommitTicket.html) instead of waiting for the log's sync. The ticket is a `Future` of the outcome, and it completes when the queue named by `TxnOptions::io_queue` is polled.

```rust
fn main() -> Result<(), Box<dyn std::error::Error>> {
use regolith::{IoBudget, OptimisticTransactionDb, Options, TxnOptions};

let db = OptimisticTransactionDb::open("rows", Options::default())?;
let mut queue = db.db().io_queue();
let txn = db.begin(&TxnOptions::new().io_queue(queue.id()));
txn.put(b"row", b"1")?;

let ticket = txn.commit_nowait();
ticket.on_complete(|outcome| println!("committed: {}", outcome.is_ok()));
while !ticket.is_ready() {
    queue.poll(IoBudget::ALL);
}
let receipt = queue.block_on(ticket)?; // ready: returns the outcome at once
let _ = receipt;
Ok(())
}
```

- **One sync per group.** Commits from many threads share one log write and one fsync. That fsync is a unit: the first member thread to poll claims and runs it, then tells every member's queue. At `DurabilityMode::Immediate`, a commit becomes visible only after that fsync returns.
- **Ready at return.** A commit that owes no fsync (an `Eventual` commit, or a conflict found early) hands back a ticket that's ready the moment you get it, and so does a transaction with no queue.
- **Callbacks run once.** First the transaction's `on_commit` or `on_abort`, then the database hooks, then each `on_complete`: every one runs exactly once, on the thread that delivers the outcome.
- **Validation reads from the cache.** When you call `commit_nowait` on a `CacheOnly` transaction, its validation reads only the cache. A miss is read at a poll of its queue and the commit continues from there, so a miss never ends the commit.
- **Dropping the ticket cancels nothing.** If you await it again after it's ready, you get a copy of the same outcome.

For the form that retries, see `transact_async` in [Transactions](https://sourcenetwork.github.io/regolith/docs/transactions.html).

## Stalls and background jobs

A write that runs into a write stall doesn't wait for it to clear. It applies nothing and returns `Error::WouldBlock(WouldBlock::Stall(wait))` right away. Its `StallWait` completes once background work clears the stall, either on the writer's queue when that queue is polled or directly when the writer has no queue. Call `reason()` to see which stall it was.

- **Blocking is opt-in.** `StallWait::wait()` blocks the thread until the stall clears, and [`through_stalls`](https://docs.rs/regolith/latest/regolith/fn.through_stalls.html) keeps running a write until no stall stops it. Neither is available on `wasm32`.
- **Stalls clear without a worker, too.** If there's no compaction worker, `Options::inline_compaction(true)` has the stopped writer run the step that clears the stall, on its queue, or inline if it has none. With that option off, call `Db::compact_step` or `Db::flush` yourself.
- **Refusals a wait won't fix.** `WriteOptions::no_slowdown` turns a stall into `Error::Busy`, and a stall behind failing background work returns `Error::BackgroundFailed` (see [Errors](https://sourcenetwork.github.io/regolith/docs/errors.html)).

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("rows", Options::default())?;
use regolith::through_stalls;

through_stalls(|| db.put(b"key", b"value"))?;
Ok(())
}
```

`Db::compact_range`, `Db::ingest_external_files` and `Db::checkpoint` return a [`JobTicket`](https://docs.rs/regolith/latest/regolith/struct.JobTicket.html) straight away. The job runs on the compaction worker if there is one. Otherwise it runs as a job on the calling thread's queue when that queue is polled, or inline for a caller with neither. A `JobTicket` is a `Future` with `is_ready()` and `on_complete`, and if you'd rather block, `wait()` does that.

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("rows", Options::default())?;
db.put(b"key", b"value")?;
db.compact_range(None, None).wait()?;
Ok(())
}
```

## Driving it

There's no runtime to set up. Whatever already runs your code polls the futures, and the thread that owns a queue polls that queue.

### From a plain thread

`IoQueue::block_on(future)` runs a future to completion on this thread. It polls the queue whenever the future can't make progress, and when neither can, it idles without a busy wait. It's the executor to reach for when your thread has nothing else to run. A future waiting on some other queue that nobody polls will never return. `block_on` isn't available on `wasm32`, which has no thread to park.

### From an executor or an event loop

A task awaits the wait (`wait.await`, `ticket.await`), and it's woken when the owner's thread polls the queue. Put the poll at the point where your loop runs out of work. In the loop below, the `queue` calls are Regolith's, and `run_ready_tasks`, `has_ready_tasks` and `waker` stand in for your executor's own parts. Full program shows a minimal executor behind them, with one task that commits through `commit_nowait`.

`src/main.rs: an event loop that polls the queue when it runs out of work`:

```rust
use std::future::Future;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::task::{Context, Wake, Waker};
use std::thread::Thread;

use regolith::{IoBudget, OptimisticTransactionDb, Options, TxnOptions};

// A waker that marks the one task ready and unparks the thread.
struct Unpark {
    thread: Thread,
    woken: AtomicBool,
}

impl Wake for Unpark {
    fn wake(self: Arc<Self>) {
        self.wake_by_ref();
    }

    fn wake_by_ref(self: &Arc<Self>) {
        self.woken.store(true, Ordering::Release);
        self.thread.unpark();
    }
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let db = OptimisticTransactionDb::open("rows", Options::memory())?;
    let mut queue = db.db().io_queue();
    let txn = db.begin(&TxnOptions::new().io_queue(queue.id()));
    txn.put(b"row", b"1")?;

    // One task: commit without blocking, finish the program when it lands.
    let mut task = Box::pin(async move {
        let receipt = txn.commit_nowait().await;
        assert!(receipt.is_ok());
        std::process::exit(0);
    });
    let state = Arc::new(Unpark { thread: std::thread::current(), woken: AtomicBool::new(true) });
    let waker = Waker::from(state.clone());
    let mut run_ready_tasks = || {
        if state.woken.swap(false, Ordering::AcqRel) {
            let _ = task.as_mut().poll(&mut Context::from_waker(&waker));
        }
    };
    let has_ready_tasks = || state.woken.load(Ordering::Acquire);
loop {
    run_ready_tasks();
    let progress = queue.poll(IoBudget::units(32));
    if progress.completed > 0 {
        continue;
    }
    queue.idle_waker(&waker); // woken at once if work is already waiting
    if has_ready_tasks() {
        continue;
    }
    match progress.wake_in {
        Some(due_in) => std::thread::park_timeout(due_in),
        None => std::thread::park(),
    }
}
}
```

- **Poll on the owner thread.** A task on another thread that awaits a wait from this queue resumes only when this thread polls.
- **Mind `wake_in`.** Nothing wakes an idle owner when a timed wait comes due, so it has to poll again within that time.
- **Browser and single-threaded targets.** Poll the queue from your event loop whenever the loop has nothing else to run.

#### Built for people

- A thread per request, parked on the disk.
- Completions delivered on whatever thread finished the work.
- One fsync per commit, or a lock around a batch.

#### Built for agents

- The wait comes back at once, and the thread moves on to other tasks.
- Completions delivered only to the asking thread's queue, at its poll.
- One fsync per group, run by whichever member polls first.

## Regolith::sync

The engine does its own waiting through [`regolith::sync`](https://docs.rs/regolith/latest/regolith/sync/index.html), and the module is public, so you can use it too. Every wait in it is a `Future` that needs no runtime, and the locks and the semaphore have `try_` forms that never wait. Nothing in it makes a system call, though the kovan queues it builds on may yield the thread under contention.

- **Locks.** `Mutex`, `RwLock` (with upgradable reads), `ReentrantMutex` and `ReentrantRwLock`. The reentrant ones track reentry by an `Owner` token rather than by the thread.
- **Signals.** `Semaphore`, `Notify`, `Event`, `Latch`, `Barrier`, `OnceCell` and `Lazy`.
- **Structures.** Bounded and unbounded channels, `HopscotchMap`, `ArrayQueue`, `SegQueue` and `Atom`, re-exported.

- **Barging with bounded bypass.** A caller can take what's free even while others wait, but a waiter that loses `MAX_BYPASS` times is handed the next release.
- **Cancellation-safe.** Dropping a pending future withdraws its waiter and passes on anything already handed to it, so no wakeup is lost.
- **Lock-free.** Without contention, an acquire and a release cost one atomic read-modify-write each, and no call waits for another thread.

```rust
fn main() {
use regolith::sync::Mutex;

let counter = Mutex::new(0u32);
*counter.try_lock().expect("uncontended") += 1; // or `*counter.lock().await += 1`
assert_eq!(counter.into_inner(), 1);
}
```

The page: https://sourcenetwork.github.io/regolith/docs/non-blocking.html
