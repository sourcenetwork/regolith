# Backups and checkpoints

Copy a live database three ways: a hardlinked checkpoint, an incremental backup you can restore, and tables built elsewhere that you ingest whole.

> **Why it matters for agents**
>
> A fleet of agents saves its state on a schedule, copies it before a risky step and loads results computed somewhere else. Other workers keep writing through all of it. Tools built for a person assume someone will stop the service, run a dump and watch the restore. Regolith copies a live database while writers carry on. It won't quietly restore a damaged or half-written backup, and it loads a prebuilt table without making writers wait for the copy.

## Checkpoints

A checkpoint is a directory holding the database as it stood at one moment, and you can open it with `Db::open` as a database of its own. Its tables are hard links rather than copies, so a checkpoint costs a few inodes instead of the size of your data.

`src/main.rs`:

```rust
use regolith::{Db, Options};

fn main() -> regolith::Result<()> {
    let db = Db::open("data/agent", Options::default())?;
    db.put(b"plan/42", b"step 3 of 7")?;

    // Returns a JobTicket at once; wait() blocks this thread for the result.
    db.checkpoint("branches/before-step-4").wait()?;

    let branch = Db::open("branches/before-step-4", Options::default())?;
    assert_eq!(branch.get(b"plan/42")?, Some(b"step 3 of 7".to_vec()));
    Ok(())
}
```

Like `compact_range` and `ingest_external_files`, [`Db::checkpoint`](https://docs.rs/regolith/latest/regolith/struct.Db.html#method.checkpoint) runs as a job and returns a [`JobTicket`](https://docs.rs/regolith/latest/regolith/struct.JobTicket.html). The ticket is a `Future`, and `wait()` is its blocking form (see [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html)). You can also write [`Checkpoint::new(&db)?.create(dir)`](https://docs.rs/regolith/latest/regolith/struct.Checkpoint.html), which does the same thing.

The job starts by flushing the memtables, so that every write acknowledged before the call is in a table. Then it takes sole hold of the compaction gate. While it holds the gate, it rewrites the manifest, captures the current version, links each table that version names into `dir/sst/`, and writes the manifest to `dir/MANIFEST`. Writers keep going throughout, and anything they write after the flush stays out of the checkpoint and can't tear it.

- **Same filesystem.** Hard links can't cross devices, so a target on another filesystem fails with the I/O error. Regolith doesn't quietly fall back to a copy.
- **Without hard links, it copies.** In an environment where `Capabilities::hard_link` is `false` (the in-memory and browser environments), the job copies the bytes instead, and you end up with the same checkpoint.
- **Empty target.** If the directory doesn't exist, the job creates it. If its `sst/` already holds a file, the checkpoint fails with an `AlreadyExists` I/O error.
- **Writable database.** You can't checkpoint a database opened read-only; it refuses.

## Backups

A [`BackupEngine`](https://docs.rs/regolith/latest/regolith/struct.BackupEngine.html) manages a directory of backups that share their table files. Each table is stored once, in `shared/`, under a content id. Each backup is a single metadata file in `meta/` listing the tables it needs. Back up an unchanged database a second time and all you add is one more metadata file.

`src/main.rs`:

```rust
use regolith::{BackupEngine, Db, Options};

fn main() -> regolith::Result<()> {
    let db = Db::open("data/agent", Options::default())?;
    db.put(b"plan/42", b"step 3 of 7")?;

    let mut backups = BackupEngine::open("backups/agent")?;
    let id = backups.create_backup(&db)?;
    println!("backup {id} written");
    Ok(())
}
```

```
backups/agent/
  meta/
    000001.backup      one file per backup
    000002.backup
  shared/
    <32-hex>.sst       each table once, named by its content id
```

- **Any filesystem.** Backups copy bytes and never link, so the backup directory can live on another disk. `BackupEngine::open_with_env` lets you put it on any [`Env`](https://sourcenetwork.github.io/regolith/docs/platforms.html).
- **Consistent.** `create_backup` flushes the memtables, then copies the tables of one captured version, all on the calling thread. Compaction waits while the copy runs, but writes carry on.
- **Crash safe.** The metadata file is written last, once every table it lists is durable in `shared/`. If a crash cuts a backup short, there's no backup at all, just some unlisted shared files. A later backup reuses them, and a later delete or purge removes them.
- **Needs a wall clock.** Every backup records when it was taken. In an environment without a wall clock, the call fails with `Error::InvalidArgument` instead of stamping the backup with the epoch.
- **One engine per directory.** Never point two `BackupEngine` instances at the same directory. Nothing locks it across processes, and a purge in one engine can remove tables the other has copied but not yet listed. One instance is enough for many backups.
- **A guard, not a seal.** The content id and the metadata checksum catch accidental damage, but they don't protect against tampering.

## Listing and pruning

`list_backups` returns [`Backups`](https://docs.rs/regolith/latest/regolith/struct.Backups.html), an iterator over every backup in id order. It streams: whatever the number of backups, it reads `meta/` one page of ids at a time and one backup's metadata at a time.

`src/main.rs`:

```rust
use regolith::{BackupEngine, Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("data/agent", Options::default())?;
db.put(b"plan/42", b"step 3 of 7")?;
let mut backups = BackupEngine::open("backups/agent")?;
backups.create_backup(&db)?;
for entry in backups.list_backups() {
    match entry? {
        Ok(info) => println!(
            "backup {}: {} tables, {} bytes, taken at {}",
            info.id, info.file_count, info.bytes, info.created_at_unix
        ),
        Err(unreadable) => eprintln!("{unreadable}"),
    }
}

// Keep the seven newest backups, delete the rest, then drop unused tables.
backups.purge_old_backups(7)?;
Ok(())
}
```

Each item is a result inside a result. The outer `Result` fails when the walk of `meta/` itself breaks, and that ends the listing, since there's no way to account for the backups after that point. The inner one is `Ok(BackupInfo)` for a backup that reads, or `Err(UnreadableBackup)` carrying its id and the reason: a damaged file, a version this build can't read, or a failed read. No backup is skipped, so the number of items equals the number of backups.

- **`delete_backup(id)`** removes one backup, then every shared table that no remaining backup lists. Even if the id doesn't exist, the call still collects unlisted tables.
- **`purge_old_backups(keep)`** deletes every backup except the `keep` newest by id, starting with the oldest, then collects. Unreadable backups count just like readable ones.
- **An unreadable backup blocks collection.** While one sits in the directory, there's no telling which tables it needs. A delete or purge still removes the backups you asked it to, but it leaves every shared table in place and fails with an error naming the unreadable backup. Once you delete or repair that backup, the next call collects.
- **Deletion is durable first.** Regolith syncs `meta/` before it removes any shared table, so a power cut can't leave behind a backup that lists a table that's gone.

## Restoring

`restore(id, target_dir, key_provider)` turns a backup into a directory you can open as a new database.

`src/main.rs`:

```rust
use regolith::{BackupEngine, Db, Options};

fn main() -> regolith::Result<()> {
let db = Db::open("data/agent", Options::default())?;
db.put(b"plan/42", b"step 3 of 7")?;
let mut backups = BackupEngine::open("backups/agent")?;
let id = backups.create_backup(&db)?;
drop(db);
backups.restore(id, "data/agent-restored", None)?;
let db = Db::open("data/agent-restored", Options::default())?;
assert_eq!(db.get(b"plan/42")?, Some(b"step 3 of 7".to_vec()));
Ok(())
}
```

- **Empty target.** If the directory doesn't exist, the restore creates it. Otherwise it must be empty, contain only empty `sst/` and `wal/` directories, or contain what an unfinished restore left behind. It won't restore over an existing database: a target that already has a `MANIFEST` gets `Error::InvalidArgument`.
- **Every table is checked.** Before copying a shared table, the restore verifies its size and content id, and fails with `Error::Corruption` on any mismatch.
- **Manifest last.** The restore holds back the `MANIFEST` until every table is durable in the target. So if a restore stops short of returning `Ok`, whether from an error or a crash, what's left isn't a database yet. Run the restore into it again before you open it.
- **Unreadable backups.** If a backup shows up in the listing as `UnreadableBackup`, the restore refuses it too, for the same reason.
- **Deletion counts.** Backups don't carry the tables' counts of deletions. Once it opens, the restored database recounts them in the background, and the integer property `regolith.num-uncounted-tables` tells you how many tables are still left to count.

## Encrypted databases

The engine holds no key. When you back up a database opened with a [key provider](https://sourcenetwork.github.io/regolith/docs/encryption.html), the tables are copied as they are, already sealed. The backup seals its own metadata under the provider's current key and records which key that was, so a backup taken before a key rotation still restores after it.

- **Create.** If the provider's current key is one it doesn't have, the backup is refused with `Error::UnknownKey` before anything is copied.
- **Restore.** Pass the provider you'll open the restored database with. Without one, a sealed backup is refused with `Error::KeyProviderRequired`. If the backup or one of its tables names a key the provider lacks, the error is `Error::UnknownKey`, and if the metadata or a table footer doesn't verify under its key, it's `Error::Corruption`. Regolith runs every one of these checks before it writes a byte.
- **The restored manifest.** With a provider, it's sealed under the provider's current key, whichever key the backup was taken under.
- **Managing backups needs no key.** Listing, deleting and purging read only the parts every backup leaves unsealed: each table's content id and size, how many tables there are, and when the backup was taken.

## Building tables elsewhere

[`SstFileWriter`](https://docs.rs/regolith/latest/regolith/struct.SstFileWriter.html) writes a valid table file with no database involved. You can build the file in another process, on another machine or in a batch job, and then hand it to a running database.

`src/bulk.rs`:

```rust
use regolith::{Db, IngestOptions, Options, SstFileWriter};

fn main() -> regolith::Result<()> {
    let options = Options::default();
std::fs::create_dir_all("bulk").unwrap();

    let mut writer = SstFileWriter::create("bulk/embeddings-0001.sst", &options)?;
    for i in 0..10_000u32 {
        let key = format!("doc/{i:08}");
        writer.put(key.as_bytes(), b"vector bytes")?;
    }
    let meta = writer.finish()?;

    let db = Db::open("data/agent", options)?;
    db.ingest_external_files(&[meta.path], IngestOptions::default()).wait()?;
    assert!(db.get(b"doc/00000042")?.is_some());
    Ok(())
}
```

- **Ascending keys.** Keys must arrive in strictly ascending order, and a duplicate or out-of-order key fails with `Error::InvalidArgument`.
- **Puts and deletes.** `put` and `delete` write to the default column family, and `put_cf` and `delete_cf` write to another one. Across families, entries are ordered by their stored form, which is the family's 4-byte big-endian id followed by the key.
- **Same limits as the database.** The writer reads `block_size`, `bloom_bits_per_key`, `compression` and the key and value size limits from the `Options` you pass. If those options carry a key provider, it seals the table as well.
- **Not empty.** Calling `finish` on a writer with no entries fails. When it succeeds, it returns an [`SstFileMeta`](https://docs.rs/regolith/latest/regolith/struct.SstFileMeta.html) with the path, the key bounds in stored form and the entry count.

## Ingesting

[`Db::ingest_external_files`](https://docs.rs/regolith/latest/regolith/struct.Db.html#method.ingest_external_files) installs one or more of these files as a job and returns a `JobTicket`. Each file gets one fresh sequence number, and every entry in it reads at that sequence. Nothing is rewritten. The file is copied into the database's table directory, or linked if `move_files` is set, without holding any lock, so writers never wait for the copy. All they wait for is the manifest edit that installs the file and, if a memtable holds a key in the file's range, that memtable's flush.

As a result, the ingested entries come after every write acknowledged before the call, and before every write acknowledged after it. Files go in one at a time, and if one fails, the files before it stay installed.

| IngestOptions field | Default | What it does |
|---|---|---|
| `move_files` | `false` | Hard-link the file in and remove the source once it's installed (or copy it, where links are missing or fail). With `false`, the source is copied and left untouched. |
| `snapshot_consistency` | `true` | Refuse the ingest while any snapshot is live. |
| `ingest_behind` | `false` | Put every file at the bottom level. If a file's range overlaps any table or a memtable key, the ingest is refused with `Error::InvalidArgument`. |

- **Placement.** Unless `ingest_behind` is set, each file goes to the deepest level where no table at that level or above overlaps it and no L0 table holds a key in its range. If there's no such level, it goes in front of every L0 table.
- **One entry per key.** A file that holds a key twice is refused, though a file from `SstFileWriter` never does.
- **Encrypted targets.** If a file is sealed under a key the provider has, it's installed as it is. A plaintext file gets sealed under the current key as it's written in, so an encrypted database never ends up holding a plaintext table. A file sealed under a key the provider lacks fails with `Error::UnknownKey`.
- **Told once per file.** An [`EventListener`](https://sourcenetwork.github.io/regolith/docs/production.html) gets `on_external_file_ingested` once for each file, after the file is placed and recorded in the manifest.

## Which one to use

| You want | Use | Cost |
|---|---|---|
| A branch of the state to try something, on the same disk | `Db::checkpoint` | One link per table, plus the manifest |
| Copies on another disk, kept on a schedule, restorable | `BackupEngine` | Only tables not already in `shared/` are copied |
| Data computed elsewhere, loaded in bulk | `SstFileWriter` + `ingest_external_files` | One copy (or link) per file; no rewrite |

Because a checkpoint shares its tables with the source through hard links, it won't survive losing that disk, so take a backup when you need a copy that will.

The page: https://sourcenetwork.github.io/regolith/docs/backups.html
