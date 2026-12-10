---- MODULE ValueSeparation ----
\* THE STORY, for a reader who has never seen the code.
\* A database can store a large value outside its sorted tables, in a "blob
\* file", and keep a 29-byte pointer in the tree in its place. The bytes are
\* then written once, and a compaction copies the pointer rather than the
\* value. This module models the six things that can then go wrong, four on
\* the write and lifetime side and two on the read side, and shows what the
\* design does that makes each impossible.
\*
\* Tiny example of the first. A request appends a value to blob file 1 and
\* makes its log record durable, but the bytes of that record never reached
\* the disk. The power fails. Recovery replays a pointer that names bytes
\* which were never written: the key exists and its value is unreadable.
\* The design appends and syncs the record first, so that cannot happen.
\*
\* THE FILES. src/engine/blob/ holds the mechanism: pointer.rs (the 29-byte
\* pointer, its checksum, decode/encode), record.rs (the framed record, which
\* repeats the key), file.rs (BlobReader, one open handle per file, read at
\* offsets), write.rs (BlobWriter, which appends the current file), and
\* separation.rs (the writer one flush fills, sealed and synced at its end).
\* src/engine/flush.rs is the path that calls it: it appends each large value's
\* record and puts the pointer in the table, then carries the AddBlobFile edit
\* in front of the AddFile edit of the table that points into it.
\*
\* WHAT THE MODEL IS ABOUT. Blob files are Version members with the same
\* lifetime rules as the SSTables (src/engine/manifest.rs): a version names a
\* set of them, a reader holds a version, and the manifest is the durable
\* record of which files are live. So the four rules this module checks are
\* the rules the existing table machinery already keeps, applied to a second
\* directory that src/engine/orphan_sweep.rs walks with its own rule.
\*
\* THE FOUR GUARDS, and the invariant each protects.
\*   PointerHasBytes       a durable pointer names a file whose bytes are on
\*                         disk. RED PointerBeforeFile writes the pointer
\*                         before the bytes (write.rs's ordering).
\*   SnapshotFilesKept     a live snapshot's version names only files the
\*                         manifest still names. RED SnapshotFileDropped
\*                         collects a file under a live snapshot.
\*   ReplayKeepsFiles      the version replay builds names every file the
\*                         manifest names. RED ReplayForgetsFiles is a replay
\*                         that skips the AddBlobFile records.
\*   NoGcDuringCompaction  a running compaction reads only files the manifest
\*                         names. RED GcDuringCompaction collects one the
\*                         compaction is reading.
\*
\* THE READ SIDE, the second half of this stage. Two more guards, about what a
\* read hands back to its caller.
\*   ReadReturnsValue      a read of a separated value hands back the bytes the
\*                         value was written with, never the 29 bytes of the
\*                         pointer that stood in for them. RED ReadLeaksPointer
\*                         skips the resolve and hands the pointer back.
\*   InlineStaysInline     a real 29-byte value, held by a table whose
\*                         properties say it may not hold pointers, comes back
\*                         as itself. RED ResolveEvery29 tells a body by its
\*                         length alone and reads this value as a pointer.
\*
\* THE FLAG. A pointer is told from an inline value by its length alone, and 29
\* bytes is a legal value length, so the length cannot be enough. A table
\* records whether it may hold pointers (SsTableMeta::may_hold_pointers,
\* src/engine/sstable.rs), the flush and the compaction that copies its bodies
\* set it, and a read resolves a 29-byte body only out of a table that says yes
\* (resolve::body, src/engine/blob/resolve.rs). The flag is the table's own
\* record and not the current option, so a database written with separation on
\* and later read with it off still resolves every pointer it wrote, and a
\* table from an older build, which has no such property, reads as "no
\* pointers" and keeps its 29-byte values.
\*
\* THE TWO FIXES THIS STAGE MADE, and where they show here.
\*   Replay now opens every file the manifest names and adds each to the
\*   version (manifest.rs, after the tables are repaired). Without it the
\*   replayed version names nothing, every pointer reads as corruption, and
\*   the open-time sweep deletes every blob file. ReplayKeepsFiles.
\*   Open now sweeps blob files the way it sweeps tables (orphan_sweep.rs,
\*   Kind::Blobs, sweep_unreferenced_blob_files), so a file no version names
\*   is removed and every file one names is kept. The CollectFile step is
\*   that sweep's decision; SnapshotFilesKept and NoGcDuringCompaction are
\*   the two conditions it must respect.
\*
\* PROVED FOR EVERY SIZE in Lean, proofs/lean/Regolith/ValueSeparation.lean:
\*   pointer_round_trips            the encoding loses nothing, for any file
\*                                 number, offset and length
\*   parts_round_trip               and a decoded pointer hands back the
\*                                 numbers it was given
\*   live_set_add, live_set_remove  the live set grows by exactly one on an
\*                                 add and shrinks by exactly one on a remove
\*   live_set_covers_named          a file any live version names is in the
\*                                 live set, however many versions there are
\*
\* WHAT THE MODEL LEAVES OUT, and why that loses nothing.
\*   - Value lengths and offsets: the pointer's fields are opaque here. The
\*     encoding of them is the Lean module's subject, and a wrong offset is
\*     the record's key check (record.rs), not a lifetime question.
\*   - Record de-duplication: the collector walks a sealed file and asks the
\*     tree once per record. What matters for liveness is only whether any
\*     pointer still names the file, which is the `pointers` set.
\*   - The unlink itself: a reader holds an open handle to a file its version
\*     names, so the bytes stay readable after the name is gone. That is why
\*     a collected file stays in `onDisk` here rather than disappearing.
\*   - The crash itself: the durable sets only grow and the crash is a single
\*     final step, so checking the invariant in every state checks a power
\*     cut in every state.
\*   - A snapshot taken before any file is published: its version names no
\*     blob file, so no guard here can see it, and TakeSnapshot leaves that
\*     reader out. The other reader, one that pins a version naming a file
\*     another reader lets go, is the one the SnapshotFilesKept row is about.
\*
\* CONFIGURATIONS.
\*   MC_ValueSeparation_Green                     Mutant = "none"
\*   MC_ValueSeparation_Red_PointerBeforeFile     PointerHasBytes fails.
\*   MC_ValueSeparation_Red_SnapshotFileDropped   SnapshotFilesKept fails.
\*   MC_ValueSeparation_Red_ReplayForgetsFiles    ReplayKeepsFiles fails.
\*   MC_ValueSeparation_Red_GcDuringCompaction    NoGcDuringCompaction fails.
\*   MC_ValueSeparation_Red_ReadLeaksPointer      ReadReturnsValue fails.
\*   MC_ValueSeparation_Red_ResolveEvery29        InlineStaysInline fails.

\* Borrow the standard definitions of numbers and finite sets.
EXTENDS Naturals, FiniteSets

\* The knobs of a run. Each configuration file (MC_ValueSeparation_*.cfg)
\* gives them values.
CONSTANTS
  \* The blob files this run may create, each named by its number. In the
  \* code: the numbers a BlobWriter is created with, and the `.blob` names in
  \* the blob directory (blob_filename, src/engine/blob/mod.rs).
  Files,
  \* The snapshots readers may pin. In the code: the versions a live reader
  \* holds, each naming the blob files its Version names (Version::blob_files,
  \* src/engine/manifest.rs).
  Snaps,
  \* The keys this run writes a value for, each read back later. In the code:
  \* the keys of the entries a caller puts and gets.
  Keys,
  \* "none" for the design, or the name of a planted bug.
  Mutant

\* TLC refuses a configuration that names no known bug.
ASSUME Mutant \in
  {"none", "PointerBeforeFile", "DropUnderSnapshot", "ReplayForgetsFiles",
   "GcDuringCompaction", "ReadLeaksPointer", "ResolveEvery29"}

\* The state: everything that changes from one step to the next. Each line
\* says what the variable stands for in the real program.
VARIABLES
  \* The blob files whose bytes are durable on disk. In the code: what a
  \* reader finds in the blob directory after a crash, because
  \* BlobWriter::sync returned (src/engine/blob/write.rs).
  onDisk,
  \* The blob files a durable record names: some value the tree will read
  \* back is stored in one. In the code: the pointers the write-ahead log
  \* holds and the ones a flush writes into a table, which replay turns into
  \* table entries (src/engine/flush.rs, src/engine/manifest.rs).
  pointers,
  \* The blob files the durable manifest names, so a replayed version reopens
  \* each one. In the code: the AddBlobFile records (ManifestRecord::
  \* AddBlobFile, tag 10, src/engine/manifest.rs).
  manifest,
  \* What each snapshot's version names, as a set of blob files. In the code:
  \* the `blob_files` list of the Version a reader pinned
  \* (Version::add_blob_file, Version::blob_file, src/engine/manifest.rs).
  snapFiles,
  \* The blob files a running compaction reads. In the code: the tables a
  \* compaction's inputs point into, which it must not lose while it runs
  \* (src/engine/manifest.rs, compaction selection).
  compacting,
  \* The blob files the version built by replaying the manifest names. In the
  \* code: what VersionSet::open hands back
  \* (pub(crate) fn open, src/engine/manifest.rs).
  replayFiles,
  \* TRUE once a power cut has happened and the reopen has replayed the
  \* manifest. In the code: the state RegolithEngine::open returns in.
  replayed,
  \* The keys whose value was over the threshold, so it went into a blob file
  \* and a pointer stands in the tree in its place. In the code: the entries a
  \* flush wrote as pointers (Separation::separates, src/engine/flush.rs).
  separated,
  \* The keys whose value is exactly 29 bytes and was written into a table
  \* whose properties say it may not hold pointers. In the code: the entries a
  \* flush wrote with SsTableMeta::may_hold_pointers = false, which is what a
  \* table written with separation off, or by an older build, holds.
  inline29,
  \* What each key's most recent read handed back: the value, the pointer's own
  \* bytes, a corruption error, or nothing yet. In the code: what
  \* resolve::body returns (Body::Bytes or Body::Inline, or an error).
  read

\* Every variable, so a step that changes none of them is a stutter.
vars == <<onDisk, pointers, manifest, snapFiles, compacting, replayFiles, replayed,
          separated, inline29, read>>

\* Whether any live snapshot's version names blob file f.
NamedBySnapshot(f) ==
  \* It does when some snapshot's set contains it. An untaken snapshot's set
  \* is empty, so it names nothing.
  \E s \in Snaps : f \in snapFiles[s]

\* The start: nothing has been written, published, pinned, compacted or
\* replayed.
Init ==
  \* No blob file has its bytes on disk.
  /\ onDisk      = {}
  \* No log record names a blob file.
  /\ pointers    = {}
  \* The manifest names no blob file.
  /\ manifest    = {}
  \* Every snapshot is untaken, so it names nothing.
  /\ snapFiles   = [s \in Snaps |-> {}]
  \* No compaction is running.
  /\ compacting  = {}
  \* Nothing has been replayed.
  /\ replayFiles = {}
  \* No power cut has happened.
  /\ replayed    = FALSE
  \* No value has been separated into a blob file.
  /\ separated   = {}
  \* No 29-byte value has been written into an unflagged table.
  /\ inline29    = {}
  \* No key has been read.
  /\ read        = [k \in Keys |-> "unread"]

\* A value that was too large to keep in the tree is appended to blob file f
\* and the file is synced, so its bytes are durable. It is not named by the
\* manifest yet: it is the file being filled, and the manifest learns about it
\* when it is sealed (BlobWriter::finish, then the AddBlobFile edit).
AppendValue(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and f is a blob file of this run,
  /\ f \in Files
  \* and its bytes are not on disk yet.
  /\ f \notin onDisk
  \* Its bytes are durable now.
  /\ onDisk' = onDisk \cup {f}
  \* Nothing else changes.
  /\ UNCHANGED <<pointers, manifest, snapFiles, compacting, replayFiles, replayed, separated, inline29, read>>

\* Blob file f is sealed, finished and published: its manifest record is
\* synced, so the manifest names it and a replayed version reopens it. In the
\* code: Separation::finish syncs the file and hands back its reader, and the
\* AddBlobFile edit is the first record of the flush's batch (flush.rs,
\* src/engine/blob/separation.rs).
PublishFile(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and f's bytes are already durable, which is what finish syncing first
  \* guarantees,
  /\ f \in onDisk
  \* and the manifest does not name it yet.
  /\ f \notin manifest
  \* The manifest names it.
  /\ manifest' = manifest \cup {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, snapFiles, compacting, replayFiles, replayed, separated, inline29, read>>

\* A log record carrying a pointer to a record in blob file f becomes
\* durable: some key's value now lives in f, and a replay will look it up
\* there. The design appends and syncs f's record before this; the mutant
\* "PointerBeforeFile" makes the pointer durable first.
WritePointer(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and f is a blob file of this run,
  /\ f \in Files
  \* and, in the design, its bytes are on disk already.
  /\ (Mutant = "PointerBeforeFile" \/ f \in onDisk)
  \* A durable log record names it.
  /\ pointers' = pointers \cup {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, manifest, snapFiles, compacting, replayFiles, replayed, separated, inline29, read>>

\* A reader pins a version. Every blob file the version names is now held
\* open by that reader, so its bytes stay readable however the manifest moves
\* on. In the code: the Arc<BlobReader> list a Version carries, which a
\* cloned Version keeps (Version::add_blob_file).
TakeSnapshot(s) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and s is a snapshot of this run,
  /\ s \in Snaps
  \* and the manifest names at least one blob file, so the version s pins
  \* names one too. A snapshot taken before any file was published names
  \* nothing, no guard here looks at it, and the model leaves it out: that is
  \* the one reader this module does not represent.
  /\ manifest # {}
  \* that has not been taken yet.
  /\ snapFiles[s] = {}
  \* It names the blob files the manifest names now.
  /\ snapFiles' = [snapFiles EXCEPT ![s] = manifest]
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, manifest, compacting, replayFiles, replayed, separated, inline29, read>>

\* The reader holding snapshot s goes away, so s names nothing and stops
\* keeping any blob file alive.
DropSnapshot(s) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and s is a snapshot of this run
  /\ s \in Snaps
  \* that has been taken.
  /\ snapFiles[s] # {}
  \* It names nothing now.
  /\ snapFiles' = [snapFiles EXCEPT ![s] = {}]
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, manifest, compacting, replayFiles, replayed, separated, inline29, read>>

\* A compaction begins and reads blob file f: the tables it is rewriting hold
\* records in f, so it needs f's bytes and f's name until it is done.
StartCompaction(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and the manifest names f, which it must for a table to point into it,
  /\ f \in manifest
  \* and no compaction reads it yet.
  /\ f \notin compacting
  \* A compaction reads it.
  /\ compacting' = compacting \cup {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, replayFiles, replayed, separated, inline29, read>>

\* The compaction finishes: it no longer reads f.
EndCompaction(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and a compaction reads f.
  /\ f \in compacting
  \* It no longer does.
  /\ compacting' = compacting \ {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, replayFiles, replayed, separated, inline29, read>>

\* The last table naming a record in blob file f is compacted away, so no key
\* the tree can reach points into f any more. Its bytes are then dead.
DropPointers(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and a durable log record names f.
  /\ f \in pointers
  \* No durable record names it now.
  /\ pointers' = pointers \ {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, manifest, snapFiles, compacting, replayFiles, replayed, separated, inline29, read>>

\* The collector drops blob file f. This is the decision
\* sweep_unreferenced_blob_files makes at open (src/engine/orphan_sweep.rs),
\* and the design gives it three conditions: nothing durable points into f,
\* no live snapshot's version names it, and no running compaction reads it.
\* The file stays in `onDisk`: a snapshot's reader holds it open, so removing
\* the name does not take the bytes away from that reader.
CollectFile(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and the manifest names f,
  /\ f \in manifest
  \* and no durable log record names it,
  /\ f \notin pointers
  \* and, in the design, no live snapshot's version names it. The mutant
  \* "DropUnderSnapshot" collects it anyway, and that reader's next value
  \* read names a file the reopened version no longer has.
  /\ (Mutant = "DropUnderSnapshot" \/ ~NamedBySnapshot(f))
  \* In the design no running compaction reads it either. The mutant
  \* "GcDuringCompaction" collects it anyway, while a compaction is still
  \* copying records out of it.
  /\ (Mutant = "GcDuringCompaction" \/ f \notin compacting)
  \* The manifest stops naming it.
  /\ manifest' = manifest \ {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, snapFiles, compacting, replayFiles, replayed, separated, inline29, read>>

\* A power cut, then a reopen: the manifest is replayed and the version it
\* builds is what a reader starts from. The design opens every blob file the
\* manifest names and adds each to that version; the mutant
\* "ReplayForgetsFiles" skips them, so the version names nothing.
Replay ==
  \* When: no power cut has happened yet.
  /\ ~replayed
  \* The replayed version names every blob file the manifest names, unless the
  \* mutant drops them all.
  /\ replayFiles' = IF Mutant = "ReplayForgetsFiles" THEN {} ELSE manifest
  \* The reopen has happened.
  /\ replayed' = TRUE
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, compacting, separated, inline29, read>>

\* What a read of key k hands back. The two mutants are the two ways a read
\* goes wrong: "ReadLeaksPointer" hands the pointer's own bytes back for a
\* separated value, and "ResolveEvery29" tells a body by its length alone, so a
\* real 29-byte value fails the pointer's checksum and reads as corruption.
ReadOf(k) ==
  \* The pointer's bytes, when the resolve is skipped for a separated value,
  CASE Mutant = "ReadLeaksPointer" /\ k \in separated -> "pointer"
  \* a corruption error, when a real 29-byte value is taken for a pointer,
    [] Mutant = "ResolveEvery29" /\ k \in inline29 -> "error"
  \* and the value itself in every other case.
    [] OTHER -> "value"

\* A value of key k is over the separation threshold, so it is appended to a
\* blob file and a pointer to it is what the tree keeps. In the code: the flush
\* appends the record and writes the pointer as the entry's body
\* (src/engine/blob/separation.rs, src/engine/flush.rs).
SeparateValue(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* whose value has not been written yet, neither as a pointer
  /\ k \notin separated
  \* nor as an inline 29-byte body.
  /\ k \notin inline29
  \* Its body in the tree is a pointer now.
  /\ separated' = separated \cup {k}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, compacting, replayFiles,
                 replayed, inline29, read>>

\* A value of key k is written into a table too, but it is exactly 29 bytes and
\* the table is one that says it may not hold pointers. Its 29 bytes are the
\* value itself. In the code: the entry a flush writes while separation is off,
\* which records may_hold_pointers = false (src/engine/flush.rs,
\* src/engine/sstable.rs).
WriteInline29(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* whose value has not been written yet, neither as a pointer
  /\ k \notin separated
  \* nor as an inline 29-byte body.
  /\ k \notin inline29
  \* Its 29 bytes are the body the tree keeps.
  /\ inline29' = inline29 \cup {k}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, compacting, replayFiles,
                 replayed, separated, read>>

\* A read of key k hands its body back. A body that is a pointer out of a table
\* that may hold pointers is resolved through the version the reader holds, so
\* the caller is handed the value. A body out of a table that says it may not
\* hold pointers is the value itself, 29 bytes or not. In the code:
\* resolve::body, the one place a body becomes what a caller sees
\* (src/engine/blob/resolve.rs).
ReadValue(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* whose value has been written, either way.
  /\ k \in separated \cup inline29
  \* The caller is handed what ReadOf says.
  /\ read' = [read EXCEPT ![k] = ReadOf(k)]
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, compacting, replayFiles,
                 replayed, separated, inline29>>

\* Every step the system can take.
Next ==
  \* A value is appended to a blob file,
  \/ \E f \in Files : AppendValue(f)
  \* or a sealed file is published,
  \/ \E f \in Files : PublishFile(f)
  \* or a pointer to a record in one becomes durable,
  \/ \E f \in Files : WritePointer(f)
  \* or a reader pins a version,
  \/ \E s \in Snaps : TakeSnapshot(s)
  \* or a reader lets one go,
  \/ \E s \in Snaps : DropSnapshot(s)
  \* or a compaction begins,
  \/ \E f \in Files : StartCompaction(f)
  \* or a compaction finishes,
  \/ \E f \in Files : EndCompaction(f)
  \* or the last pointer into a file goes away,
  \/ \E f \in Files : DropPointers(f)
  \* or the collector drops a file nothing names,
  \/ \E f \in Files : CollectFile(f)
  \* or a value over the threshold is written as a pointer into a blob file,
  \/ \E k \in Keys : SeparateValue(k)
  \* or a 29-byte value is written into a table that may not hold pointers,
  \/ \E k \in Keys : WriteInline29(k)
  \* or a caller reads a key's value back,
  \/ \E k \in Keys : ReadValue(k)
  \* or the power fails and the database reopens.
  \/ Replay

\* Every behaviour: start in Init, then take Next steps or stutter.
Spec == Init /\ [][Next]_vars

----------------------------------------------------------------------------
\* Invariants.

\* Every variable holds what its comment says.
TypeOK ==
  \* Every file whose bytes are durable is a blob file of this run.
  /\ onDisk \subseteq Files
  \* Every file a durable record names is one of this run's.
  /\ pointers \subseteq Files
  \* Every file the manifest names is one of this run's.
  /\ manifest \subseteq Files
  \* Every file a compaction reads is one of this run's.
  /\ compacting \subseteq Files
  \* Every file the replayed version names is one of this run's.
  /\ replayFiles \subseteq Files
  \* Every snapshot names a set of this run's blob files.
  /\ \A s \in Snaps : snapFiles[s] \subseteq Files
  \* A yes or a no.
  /\ replayed \in BOOLEAN
  \* Every separated key is a key of this run.
  /\ separated \subseteq Keys
  \* Every 29-byte inline key is a key of this run.
  /\ inline29 \subseteq Keys
  \* A read reports one of the four things it can report.
  /\ \A k \in Keys : read[k] \in {"unread", "value", "pointer", "error"}

\* THE FIRST GUARD. A durable pointer names bytes that are on the disk, so a
\* reopen can read the value back. Example ruled out: a log record naming blob
\* file 1 becomes durable while file 1 holds nothing, and a power cut leaves a
\* key whose value is gone. The program needs this because the pointer is the
\* only record of where the value is, and the bytes it names cannot be
\* reconstructed.
PointerHasBytes ==
  \* Every blob file a durable log record names has its bytes on disk.
  \A f \in pointers : f \in onDisk

\* THE SECOND GUARD. A live snapshot's version names only files the manifest
\* still names, so a reader that pinned a version keeps every value it can
\* reach. Example ruled out: a reader takes a snapshot naming blob file 1, the
\* collector drops file 1, the reader reads a key whose value is in it. The
\* program needs this because a snapshot is a promise about what a reader
\* sees, and a file removed under it breaks that promise.
SnapshotFilesKept ==
  \* Every blob file a live snapshot's version names is in the manifest.
  \A s \in Snaps : snapFiles[s] \subseteq manifest

\* THE THIRD GUARD. Replaying the manifest restores every blob file it names,
\* so no pointer in a replayed table reads as corruption. Example ruled out:
\* the manifest names file 1, the reopen's version names nothing, and every
\* key whose value was separated becomes an error. This is Gap 1 of the stage
\* brief, and the fix is the replay loop that opens each file and adds it.
ReplayKeepsFiles ==
  \* Either no power cut has happened yet,
  \/ ~replayed
  \* or the replayed version names every blob file the manifest names.
  \/ replayFiles = manifest

\* THE FOURTH GUARD. A running compaction reads only files the manifest names,
\* so the collector never takes a file out from under it. Example ruled out: a
\* compaction is copying records out of file 1 when the collector drops file
\* 1, and the compaction writes a pointer into a file the reopened database
\* does not have. This is Gap 2 of the stage brief, stated as the condition
\* the open-time sweep must respect.
NoGcDuringCompaction ==
  \* Every blob file a running compaction reads is in the manifest.
  \A f \in compacting : f \in manifest

\* THE FIFTH GUARD. A read of a separated value hands back the bytes the value
\* was written with, never the pointer that stood in for them. Example ruled
\* out: a caller reads a key whose value was separated, is handed 29 bytes of
\* file number, offset and length, and writes them back, so the value itself is
\* gone; a merge operator that reads its base this way folds a pointer in place
\* of a value. The program needs this because the pointer is the engine's
\* bookkeeping and no caller can tell it from data.
ReadReturnsValue ==
  \* No read of a separated value hands back the pointer's bytes.
  \A k \in separated : read[k] # "pointer"

\* THE SIXTH GUARD. A real 29-byte value out of a table that says it may not
\* hold pointers comes back as itself. Example ruled out: a key holds an inline
\* 29-byte value in a table written with separation off, a read tells it by its
\* length, decodes it as a pointer, its checksum does not cover it, and the key
\* reports corruption although it never held a pointer. The flag is what makes
\* the difference, and it is the table's, not the option's.
InlineStaysInline ==
  \* A 29-byte inline value that has been read hands that value back, and one
  \* that has not been read yet is no evidence either way.
  \A k \in inline29 : read[k] \in {"unread", "value"}

====
