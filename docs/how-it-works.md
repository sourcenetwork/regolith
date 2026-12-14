# How it works

Memtable, write-ahead log, sorted tables and compaction: the few ideas the rest builds on.

> **Why it matters for agents**
>
> Storage built for one person at a keyboard could afford to make writers take turns. A crowd of agents can't: their writes arrive in bursts, and a reader shouldn't have to wait for any of them to finish. In Regolith, writes only append, readers load an immutable published view, and every version carries a sequence number, so many workers can write, read and branch at the same moment.

## The shape

Regolith is a log-structured merge tree. Each write goes to a log on disk and to a sorted table in memory called the memtable. When the memtable fills up, it's written out as a sorted, immutable file, which these docs call a table. In the background, compaction merges tables into larger ones, level by level, and drops versions that nobody can read any more.

```
writes --> write-ahead log      (durable record, one per commit)
       \-> active memtable      (sorted, in memory)
                |  full: sealed, a fresh one and a fresh log take over
                v
           frozen memtable
                |  flush
                v
           L0 tables            (may overlap)
                |  compaction
                v
           L1 .. L6             (sorted, no overlap, each level 10x the last)
```

- **Writes only add.** A put, a delete and a merge each add a new entry, and the newest visible entry wins.
- **Tables never change.** Once written, a table is only read, until compaction replaces it and it's deleted.
- **Readers see one view.** The set of memtables and tables a reader sees is a single immutable object. When the set changes, the whole object is replaced.

## Sequence numbers

Every write takes a sequence number from a single counter shared by the whole database. Each entry is stored under an internal key with three parts: the user key, the sequence, and the kind of entry (a value, a deletion or a merge operand). The sequence is stored inverted, so the newest entry for a user key sorts first.

That ordering is all multi-version reads need. A read at sequence `S` seeks to the user key at `S`. The first entry it finds for that key is the newest one at or below `S`. A [`Snapshot`](https://docs.rs/regolith/latest/regolith/struct.Snapshot.html) is a sequence held still. Anything written after it has a larger sequence, so the snapshot never sees it.

- **Only published commits are visible.** A plain read uses the published horizon, the newest sequence whose commit is complete, so a commit that's still being written stays invisible.
- **Sequences are public.** You can read them from `Db::latest_sequence`, `Snapshot::sequence`, `Db::write_sequenced` and a transaction's commit receipt.
- **Old versions stay while someone can read them.** For each live snapshot, compaction keeps the version that snapshot reads (see [Compaction](https://sourcenetwork.github.io/regolith/docs/how-it-works.html#compaction) below).

[Snapshots](https://sourcenetwork.github.io/regolith/docs/snapshots.html) covers this in more detail.

## The write path

Every write, batch and transaction commit goes through the same lock-free commit pipeline. A commit claims a slot in a ring with one atomic add. After that, no step belongs to any particular thread. Whichever thread reaches a slot does its next step, so a thread that gets descheduled doesn't hold anyone up.

```
put / write / commit
        |
        v
  take a slot in the ring          (one atomic add)
        |
        v
  decide, in ring order            sequences, place in the log, conflict check
        |
        +--> apply to the memtable (not yet visible)
        +--> write the record to the log at its offset
        |
        v
  sync round                       (Immediate durability: one sync for many commits)
        |
        v
  publish, in ring order           readers see it; the call returns
```

- **Decide.** Commits are decided in ring order. Each one is refused, loses a conflict, or takes its sequences and its byte range in the log. A commit that takes nothing leaves no hole in the log.
- **Apply.** The commit's operations go into the active memtable before the next slot is decided, so the next commit's conflict check can see them, even though readers won't until publication.
- **Write.** Whichever thread gets there writes the record at the offset fixed when the commit was decided. Records reach the log in runs, with one host write per run.
- **Sync.** At `Immediate` durability, one sync covers every record already written when it starts, so writers working at the same time share it.
- **Publish.** In ring order, the read horizon moves past a commit once its record is written (and, at `Immediate`, synced). Only then does a blocking call return.

A [`WriteBatch`](https://docs.rs/regolith/latest/regolith/struct.WriteBatch.html) is one commit with one record, so it lands whole or not at all.

## The write-ahead log

Until its memtable reaches a table, a commit exists on disk only as its log record, so the log is what carries it through a crash. There's one record per commit, and each memtable has its own log. When a memtable is sealed, a fresh log starts alongside the fresh memtable, and the old log is retired once its memtable has made it into a table.

- **Each record carries the durable offset.** A record says how far the last completed sync reached, and it never claims bytes that a sync didn't cover.
- **Replay tells a crash from damage.** At open, recovery replays the logs into a memtable. If the newest log ends in a torn tail that no sync covered, that tail is dropped, truncated and reported. If the damage is in bytes that a surviving record proves were synced, the open is refused.
- **Close is recorded.** `Db::close` syncs the log and ends it with a record saying the log is complete.
- **Sealed when encryption is on.** With a key provider, every record is sealed, and its authentication tag replaces the payload checksum.

[Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html) has the full rules.

## The memtable

The memtable is a skip list in an arena: a sorted structure whose nodes live in large chunks of memory that the memtable owns. Threads insert into it concurrently while readers walk it, and nobody takes a lock. Range deletes go next to it, into an append-only log of range tombstones.

- **Sized in bytes.** `write_buffer_size` (64 MiB by default) bounds the arena. When a write finds the arena full, the memtable is sealed and frozen, and a fresh one takes its place.
- **Flushed oldest first.** A frozen memtable is written out as a level 0 table. The compaction worker does this; if there's no worker, the write that sealed the memtable does it once that write has committed. Frozen memtables reach level 0 in the order they were sealed.
- **Bounded.** `max_write_buffer_number` (2 by default) sets how many memtables may wait. Past that number writes slow down, and at twice that number they stop until a flush frees one.
- **Swapped in one step.** A flush installs its table and retires its memtable in a single publication of the view, so no reader ever sees the data twice or misses it.

## Sorted tables and levels

A table is an immutable file of entries sorted by internal key. Its data blocks are 16 KiB by default (`block_size`). Inside a block, keys are prefix-compressed with restart points, and the whole block is compressed with LZ4 by default (`compression`: `Lz4`, `Snappy` or `None`). An index block maps keys to data blocks, and a filter block holds the table's bloom filters.

- **Level 0** holds tables just as they were flushed. Their key ranges may overlap, so a read has to check each one.
- **Levels 1 to 6** each hold one sorted run of tables that don't overlap, so a binary search finds the one table that may hold a key.
- **Each level is larger.** Level 1 targets `level_base_bytes` (256 MiB by default), and each level after it is `level_size_multiplier` (10) times larger. Compaction writes tables of about `target_file_size` (64 MiB).
- **The manifest** is a log of version edits that record which tables each level holds. Recovery reads it to rebuild the current version.

## The read path

A read loads the published view wait-free: one pointer load, no lock, and nothing written to shared memory. It then walks the view's sources from newest to oldest, and the first entry visible at its sequence decides the answer.

```
get(key) at sequence S
   1. active memtable
   2. frozen memtables, newest first
   3. every L0 table, newest first      bloom filter, then index and block
   4. L1 .. L6: the one table per level covering the key (binary search)

 the first entry with sequence <= S decides:
   a value       -> found
   a deletion    -> not found
   merge operand -> keep collecting down to a base, then fold
```

- **One walk for everything.** Point reads, merge reads and commit-time conflict checks all share the same newest-first walk, so they can't disagree about which source shadows which.
- **Range deletes count too.** The walk tracks the newest range tombstone that covers the key, and any entry older than that tombstone reads as deleted.
- **A held view stays valid.** A reader holding an older view keeps reading its tables even after compaction has removed them from the current version. The files are deleted only when the last reader lets go.

### Bloom filters

Each table has a bloom filter over its user keys. It's a bit array that answers either "definitely not here" or "maybe here". A read checks the filter before it touches the table's index or data, so most tables that don't hold the key cost no block read.

- **`bloom_bits_per_key`** sets its size: 10 by default, at most 64. More bits mean fewer false maybes.
- **No false negatives.** When the filter says no, the key really isn't in that table. A maybe is sometimes wrong, which just sends the read to a block where it finds nothing.
- **Prefix filters.** With a `prefix_extractor` set, tables also carry a filter over key prefixes, and `seek_prefix` uses it to skip tables that can't hold the prefix.

### The block cache

Decompressed blocks are kept in a shared cache, so a hot block is read and decompressed only once. The cache is split into shards, and each shard is a lock-free CLOCK ring that admits, evicts and serves blocks by compare-and-swap.

- **Bounded in bytes.** `block_cache_size` caps the cache at 512 MiB by default. Setting it to `0` turns the cache off, so every read goes to the file.
- **Sharded.** `block_cache_num_shard_bits` (6 by default, which gives 64 shards) spreads readers out, so they only contend within a shard.
- **Pinned blocks stay.** While a reader holds a block, the cache won't evict it.
- **Misses can wait elsewhere.** On a miss, a read through `ReadMode::CacheOnly` doesn't go to the device. It returns `WouldBlock` instead, and the block is read when the thread polls its queue. See [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html).

## Compaction

Compaction reads tables, merges their entries and writes new tables in their place. That keeps reads short and reclaims the space held by overwritten and deleted keys. Live snapshots cut each key's history into stripes. For each stripe, compaction keeps the newest state, folds merge operands where it can, and drops everything beneath it.

| Style | What it does |
|---|---|
| `Level` (default) | Level 0 is merged into level 1 once it holds `l0_compaction_trigger` tables (4 by default); a level over its target is merged into the next. |
| `Universal` | All tables stay in level 0 and are merged into larger runs by size ratio. Less rewriting, more space and more read work. |
| `Fifo` | Nothing is merged. Once all tables pass `max_table_files_size` (1 GiB by default), the oldest are deleted. Suits data whose oldest part matters least. |

- **Where it runs.** Compaction runs on `max_background_compactions` worker threads (1 by default, 0 on wasm). With no workers, writes run it in small bounded steps, either on the thread's I/O queue or inline.
- **Back-pressure.** Writes stop when there are too many level 0 tables (`level0_stop_writes_trigger`, 36 by default), too many memtables, or too many bytes waiting (`hard_pending_compaction_bytes_limit`, 256 GiB by default). A stopped write returns `Error::WouldBlock` until compaction catches up. The slowdown thresholds don't delay anything.
- **Your filter runs here.** A compaction filter judges the value at the end of each stripe, and it can keep, change or remove that value.
- **On demand.** `Db::compact_range` compacts a key range and returns a ticket, while `Db::compact_step` runs one step on the calling thread.

> **Count triggers under other styles**
>
> Only `Level` reduces the number of level 0 tables. Under `Universal` and `Fifo`, set both level 0 write triggers to `0`. Otherwise writes can reach the stop threshold with nothing to ever bring them back under it.

The page: https://sourcenetwork.github.io/regolith/docs/how-it-works.html
