# Encryption at rest

Tables, logs and manifests sealed frame by frame, under keys from a provider you own.

> **Why it matters for agents**
>
> An agent holds user context, credentials and intermediate results, and it's as likely to run on a laptop, a phone, a browser tab or a shared host as on a managed server. Tools built for people tend to leave encryption to a disk layer an operator set up, or to a server the data has to travel to. Regolith seals every frame inside the engine, under keys your own code hands it, so the files stay protected wherever the agent happens to run.

## Turning it on

Encryption starts when you pass a [`KeyProvider`](https://docs.rs/regolith/latest/regolith/trait.KeyProvider.html) to `Options::key_provider`. Leave it out and nothing gets encrypted, so you pay nothing for the feature.

`src/main.rs`:

```rust
use std::sync::Arc;

use regolith::{Db, KeyId, KeyMaterial, KeyProvider, Options};

struct Keys(Vec<(KeyId, [u8; 32])>);

impl KeyProvider for Keys {
    // The newest key seals new files.
    fn current(&self) -> KeyId {
        self.0.last().map_or(KeyId(0), |(newest, _)| *newest)
    }

    fn key(&self, id: KeyId) -> Option<KeyMaterial> {
        let (_, bytes) = self.0.iter().find(|(held, _)| *held == id)?;
        Some(KeyMaterial::new(*bytes))
    }
}

fn main() -> regolith::Result<()> {
    // A real provider loads its keys from a key store before the open.
    let keys = Keys(vec![(KeyId(1), [7; 32])]);
    let db = Db::open("sealed", Options::default().key_provider(Arc::new(keys)))?;
    db.put(b"k", b"sealed under key 1")?;
    Ok(())
}
```

If you build tables with an [`SstFileWriter`](https://docs.rs/regolith/latest/regolith/struct.SstFileWriter.html) using these options, the same provider seals them too.

## The key provider

A provider answers two questions: which key seals new files, and which bytes belong to a given key id.

| Item | What it is |
|---|---|
| `KeyProvider::current()` | The `KeyId` that seals new files and manifest batches. Regolith asks for it every time it creates a file or writes a manifest batch. |
| `KeyProvider::key(id)` | The key that `id` names, or `None`. Regolith asks once per id and keeps what it derives until the database drops. |
| [`KeyId(u32)`](https://docs.rs/regolith/latest/regolith/struct.KeyId.html) | The name of a key. Files record the id, never the key. |
| [`KeyMaterial::new([u8; 32])`](https://docs.rs/regolith/latest/regolith/struct.KeyMaterial.html) | A 256-bit key, wiped from memory when it drops. `Debug` never prints the bytes. |

- **Answer from memory.** Both methods are synchronous, and any thread that creates or opens a file may call them: a committing thread when the log rotates, the flush and compaction threads, or the thread opening the database. Don't let them block, panic or call back into the database.
- **An id is forever.** Keep each id pointing at the same bytes for as long as some file still names it. Put different bytes under an id that's in use and every frame sealed with the old bytes fails to decrypt, which looks exactly like corruption.
- **`current` must be one you provide.** If it isn't, the open fails with `Error::UnknownKey`, and so does any later write that needs a new file.
- **Wipe your own copy.** `KeyMaterial` wipes the copy it holds, and Regolith wipes the key schedule it derives when the database drops. Any copy your provider keeps is yours to clear.

## What is sealed

Regolith seals every frame it writes with AES-256-GCM-SIV (RFC 8452), using a fresh random 96-bit nonce from the operating system for each one.

| File | Sealed | Records the key id in |
|---|---|---|
| Tables | Each data, index and filter block, and the footer | the footer |
| Write-ahead log | The stamp and each record | the stamp |
| Manifest | The stamp and each edit batch | each batch |
| Backups | Each backup's metadata | the metadata |

- **One block, one decrypt.** A random read of a table still opens exactly one block, so it costs one decrypt.
- **A bad tag counts as a bad checksum.** In tables, the tag takes the place of the checksum. In the log, it takes the place of the payload check, but each header keeps its own keyless check so replay can still find records after damage. A record whose tag fails is judged by the same crash-or-damage rule as one whose check fails (see [Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html)). Manifest batches keep their checksum and check it first. That's how Regolith tells a torn batch, which it drops, from a whole batch under the wrong key, which it refuses.
- **The log stamp is durable first.** When Regolith creates a log, it seals the stamp under the log's key and makes it durable right away. A wrong key then fails on the stamp and the open is refused, rather than the log reading as a torn tail.
- **Values are plain inside the engine.** The memtable, the block cache and your merge operator all see the bytes you wrote, so merges, byte comparisons, appends and allocations work just as they do without encryption.

### Why the nonces are random

A nonce derived from a frame's position would repeat in several ordinary situations. The engine rewrites offsets, truncating a failed group and writing the next one in its place, and it can reuse file ids after a crash. On top of that, a checkpoint or a restored backup is a second database, writing the same ids under the same keys. With random nonces, the chance of a repeat among n frames under one key is at most n2 / 297, and a new key starts the count again. Even if two frames do draw the same nonce, GCM-SIV is misuse resistant: all they reveal is whether the two frames were identical.

## Rotating keys

Every sealed file names its key, so rotating keys only means changing what `current` returns. New tables, new manifest batches and the next log (started at the next memtable switch) use the new key. Anything already written stays readable as long as your provider still has the key it names.

To retire an old key, run a manual compaction. On an encrypted database, [`Db::compact_range`](https://docs.rs/regolith/latest/regolith/struct.Db.html#method.compact_range) over any range does more than compact that range. It also rewrites every table that isn't sealed under the current key, the active log, and the manifest if any batch in it uses another key.

`src/main.rs`:

```rust
use std::sync::Arc;

use regolith::{Db, KeyId, KeyMaterial, KeyProvider, Options};

struct Keys(Vec<(KeyId, [u8; 32])>);

impl KeyProvider for Keys {
    fn current(&self) -> KeyId {
        self.0.last().map_or(KeyId(0), |(newest, _)| *newest)
    }

    fn key(&self, id: KeyId) -> Option<KeyMaterial> {
        let (_, bytes) = self.0.iter().find(|(held, _)| *held == id)?;
        Some(KeyMaterial::new(*bytes))
    }
}

fn main() -> regolith::Result<()> {
    {
        let old = Keys(vec![(KeyId(1), [7; 32])]);
        let db = Db::open("sealed", Options::default().key_provider(Arc::new(old)))?;
        db.put(b"k", b"sealed under key 1")?;
    }
// Key 2 is now current; key 1 stays for what it sealed.
let keys = Keys(vec![(KeyId(1), [7; 32]), (KeyId(2), [9; 32])]);
let db = Db::open("sealed", Options::default().key_provider(Arc::new(keys)))?;
assert_eq!(db.get(b"k")?.as_deref(), Some(&b"sealed under key 1"[..]));

// Rewrite everything under key 2. After this, the provider may drop key 1.
db.compact_range(None, None).wait()?;
Ok(())
}
```

- **Encrypting an existing database.** You can open a database written without encryption with a provider, and from then on every file it writes is sealed. The first read-write open rewrites the manifest, recovery rewrites the replayed log, and compaction re-seals tables as it rewrites them. Compaction may never get to cold data, though, so run `compact_range` once if you want nothing left in plaintext.
- **Ingesting tables.** If a table is sealed under any key the provider has, `Db::ingest_external_files` installs it as it is. A plaintext table gets sealed under the current key on its way in. To skip that rewrite, build your tables with `SstFileWriter` under the same provider.

## When an open is refused

Regolith never mistakes a missing key for an empty or damaged database: it refuses, with one of the errors below.

| Situation | Error |
|---|---|
| Opened without a provider | `Error::KeyProviderRequired` |
| A file names a key the provider doesn't have | `Error::UnknownKey { id }` |
| The provider's current key is one it doesn't have | `Error::UnknownKey { id }` |

The [Errors](https://sourcenetwork.github.io/regolith/docs/errors.html) chapter covers both, as does the API page for [`Error`](https://docs.rs/regolith/latest/regolith/enum.Error.html).

## Backups and checkpoints

[`BackupEngine`](https://docs.rs/regolith/latest/regolith/struct.BackupEngine.html) copies sealed tables byte for byte. It seals each backup's own metadata through the database's provider, under the current key. Each table's content id and size are left readable, since the file names and sizes in the backup directory show them anyway. That way you can list and delete backups without a key.

- **Restoring asks for a provider.** `BackupEngine::restore(backup_id, target_dir, key_provider)` takes an `Option<Arc<dyn KeyProvider>>`, which is the provider you'll open the restored database with.
- **It refuses before writing.** If the backup is sealed and you pass no provider, if a key is missing, or if the metadata doesn't verify under the key it names, the restore refuses before it writes anything to the target.
- **The restored manifest uses the current key.** That holds whatever key the backup was taken under.
- **Plain stays plain.** If the database has no provider, its backups stay plaintext.

[Backups and checkpoints](https://sourcenetwork.github.io/regolith/docs/backups.html) has the full guide to taking backups, restoring them and making checkpoints.

## What it doesn't hide

- **Shapes are visible.** Anyone who can read the disk can see how big each file is, how many frames it holds and how large they are, and which key id sealed it.
- **Whole-file replacement is out of scope.** Each frame is authenticated and bound to its file and position. But a database opened with a provider still reads files written before encryption was turned on, so this doesn't protect you from an attacker who can swap whole files for unsealed ones, or for older sealed ones.
- **Keys are yours.** Storing keys, deciding who may read them and holding on to every key a file still names is all up to your provider.

The page: https://sourcenetwork.github.io/regolith/docs/encryption.html
