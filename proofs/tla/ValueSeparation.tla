---- MODULE ValueSeparation ----
\* THE STORY, for a reader who has never seen the code.
\* A database can store a large value outside its sorted tables, in a "blob
\* file", and keep a 29-byte pointer in the tree in its place. The bytes are
\* then written once, and a compaction copies the pointer rather than the
\* value. This module models the nine things that can then go wrong, seven on
\* the write and lifetime side and two on the read side, and shows what the
\* design does that makes each impossible.
\*
\* Tiny example of the first. A flush appends a value to blob file 1 and
\* mints the pointer that replaces it in the table, but the file's bytes
\* never reached the disk. The edit batch that puts that pointer in a table
\* becomes durable. The power fails. The replayed table holds a pointer that
\* names bytes which were never written: the key exists and its value is
\* unreadable. The design finishes and syncs the file before the batch that
\* publishes the pointer, so that cannot happen.
\*
\* Tiny example of a lifetime one. Blob file 3 sits on disk when the manifest's
\* last recorded file id is 3, so the reopen hands ids out from 3 and up, and no
\* version names file 3 because its AddBlobFile record never became durable.
\* The open-time sweep unlinks every file no version names, so it must also ask
\* whether the file's number is below that id; if it does not, it deletes a file
\* the database never recorded allocating, and one whose record was merely lost.
\* The design tests the number first, so only a file this database allocated and
\* no version names is removed.
\*
\* Tiny example of a read one. A key's value is 10 bytes over the threshold, so
\* it goes into blob file 1 and the tree keeps 29 bytes of file number, offset
\* and length instead. A caller reads the key. The read resolves those 29 bytes
\* through the version it holds and hands back the value; handing back the 29
\* bytes themselves would give the caller the engine's own bookkeeping.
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
\* record of which files are live. So the seven lifetime rules this module
\* checks are the rules the existing table machinery already keeps, applied
\* to a second directory that src/engine/orphan_sweep.rs walks with its own
\* rule; the two read-side rules are about what a read hands back.
\*
\* THE SEVEN LIFETIME GUARDS, and the invariant each protects.
\*   PointerHasBytes       a durable pointer names a file whose bytes are on
\*                         disk. RED PointerBeforeFile writes the pointer
\*                         before the bytes (write.rs's ordering).
\*   PointersArePublished  a durable pointer names a file the manifest names,
\*                         so the version a reopen builds can reach it. RED
\*                         UnpublishedPointer writes the pointer with no
\*                         AddBlobFile record behind it.
\*   SnapshotFilesKept     a live snapshot's version names only files the
\*                         manifest still names. RED SnapshotFileDropped
\*                         collects a file under a live snapshot.
\*   ReplayKeepsFiles      the version replay builds names every file the
\*                         manifest names. RED ReplayForgetsFiles is a replay
\*                         that skips the AddBlobFile records.
\*   NoGcDuringCompaction  a running compaction reads only files the manifest
\*                         names. RED GcDuringCompaction collects one the
\*                         compaction is reading.
\*   SweepKeepsNamedFiles  the open-time sweep removes only files the replayed
\*                         version does not name. RED SweepNamedFile removes
\*                         one it does.
\*   SweepKeepsForeignFiles the same sweep removes only files numbered BELOW
\*                         the id the reopen hands out from, so a file at or
\*                         above it (never allocated here, or its record lost)
\*                         survives. RED SweepForeignFile drops that test.
\*                         Witness NeverRemovesBelowBound proves the other
\*                         side: a file below the id and named by nothing is
\*                         still removed, so the guard is not vacuous.
\*
\* THE READ SIDE, the other two guards, about what a read hands back to its
\* caller.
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
\*   is removed and every file one names is kept. The SweepFile step is that
\*   sweep; SnapshotFilesKept, ReplayKeepsFiles, SweepKeepsNamedFiles and
\*   SweepKeepsForeignFiles are the conditions it must respect. It is NOT
\*   CollectFile: the sweep runs after the reopen, tests the replayed version
\*   rather than the manifest, leaves the manifest alone, and takes the bytes
\*   away. CollectFile is the manifest-based collector, whose record
\*   (RemoveBlobFile) has no producer yet, so it is modelled and checked but
\*   never runs in the code.
\*
\* CORRESPONDENCE. Every action, variable and invariant, and the Rust it
\* mirrors. Line numbers are at this change.
\*   Init          Version::new, src/engine/manifest.rs:116
\*   AppendValue   BlobWriter::append + sync, src/engine/blob/write.rs:97,121
\*   PublishFile   Separation::finish, src/engine/blob/separation.rs:102, then
\*                 VersionEdit::AddBlobFile in the flush's batch,
\*                 src/engine/flush.rs:449-455
\*   WritePointer  the flush's AddFile record in that same batch,
\*                 src/engine/flush.rs:456; the `pointers` entries a durable
\*                 table holds. No log record carries a pointer, so the
\*                 batch is the only way a pointer reaches the disk.
\*   TakeSnapshot  the Arc<BlobReader> list a pinned Version carries,
\*                 Version::add_blob_file, src/engine/manifest.rs:102,140
\*   DropSnapshot  those Arcs going away with the Version that held them,
\*                 src/engine/manifest.rs:102
\*   StartCompaction, EndCompaction
\*                 a compaction reading the tables' blob files, from the
\*                 version it started on: src/engine/manifest.rs:1163, and
\*                 src/engine/compaction.rs:713
\*   DropPointers  the last table holding a pointer being compacted away
\*   CollectFile   VersionSet::apply of RemoveBlobFile,
\*                 src/engine/manifest.rs:1250. Gap, explained: nothing
\*                 constructs that edit yet (src/engine/manifest.rs:297-301),
\*                 so the action models the machinery, not a call site.
\*   SweepFile     sweep_unreferenced_blob_files, src/engine/orphan_sweep.rs:120,
\*                 whose removal is sweep's unlink at :172; called from the
\*                 open at src/engine/manifest.rs:934, which is after replay.
\*   Replay        VersionSet::open_with_policy, src/engine/manifest.rs:893,
\*                 opening each named file at :1759 and adding it at :1781
\*   SeparateValue the flush's append of a record and its pointer body
\*                 (Separation::separates, src/engine/blob/separation.rs,
\*                 src/engine/flush.rs)
\*   WriteInline29 a flush writing a plain body into a table whose
\*                 may_hold_pointers is false (src/engine/flush.rs,
\*                 src/engine/sstable.rs)
\*   ReadValue     resolve::body, src/engine/blob/resolve.rs, the one place a
\*                 body becomes what a get, a scan or a merge fold sees
\*   onDisk        the `.blob` files the blob directory holds
\*                 (blob_dir_for, src/engine/blob/mod.rs:89)
\*   pointers      the pointer bodies durable tables hold (BLOB_POINTER_LEN,
\*                 src/engine/blob/mod.rs:69)
\*   manifest      the AddBlobFile records, src/engine/manifest.rs:292
\*   snapFiles     Version::blob_files, src/engine/manifest.rs:102
\*   compacting    the files a running compaction's inputs point into
\*   replayFiles   Version::add_blob_file from replay,
\*                 src/engine/manifest.rs:1781
\*   swept         the entries the sweep's directory walk saw, before any of
\*                 them is unlinked, src/engine/orphan_sweep.rs:157
\*   replayed      RegolithEngine::open having returned
\*   separated     the entries a flush wrote as pointers (Separation::separates,
\*                 src/engine/blob/separation.rs, src/engine/flush.rs)
\*   inline29      the 29-byte bodies in a table whose may_hold_pointers is
\*                 false (src/engine/sstable.rs)
\*   read          what resolve::body hands back for each key
\*                 (src/engine/blob/resolve.rs), which is what a `get` returns
\*   NextFileId    Version::next_file_id, src/engine/manifest.rs:103, the
\*                 value the sweep tests against at orphan_sweep.rs:166
\*   TypeOK, PointerHasBytes, PointersArePublished, SnapshotFilesKept,
\*   ReplayKeepsFiles, NoGcDuringCompaction, SweepKeepsNamedFiles,
\*   SweepKeepsForeignFiles, ReadReturnsValue, InlineStaysInline
\*                 properties of the state above; none is a separate check in
\*                 the code, each is the contract the code above must keep.
\*   NeverRemovesBelowBound
\*                 the witness, not a promise: a file below the id and named
\*                 by nothing IS the sweep's to remove, so this one breaks.
\*
\* PROVED FOR EVERY SIZE in Lean, proofs/lean/Regolith/ValueSeparation.lean:
\*   pointer_round_trips            the encoding loses nothing, for any file
\*                                 number, offset and length
\*   file_round_trip, offset_round_trip, len_round_trip
\*                                 and a decoded pointer hands back the
\*                                 numbers it was given
\*   encode_length, encode_injective
\*                                 the body is always the five fields, and no
\*                                 two pointers write the same bytes
\*   mem_addFile, mem_removeFile    the live set gains exactly the file an add
\*                                 names and loses exactly the one a remove
\*                                 names, keeping every other
\*   mem_union, liveSet_covers_named
\*                                 a file any live version names is in the
\*                                 live set, however many versions there are
\*   recordLen_of_fits, recordLen_none_of_wrap
\*                                 a record's declared key and value lengths
\*                                 give its extent, or nothing when they wrap
\*   recordEnd_of_fits, recordEnd_none_of_wrap, recordEnd_none_past_file_end,
\*   recordEnd_at_full_file, recordEnd_advances, recordEnd_within_file,
\*   walk_remaining_shrinks
\*                                 a record the walk accepts ends past its own
\*                                 offset and inside the file, so the walk of
\*                                 a bounded file always finishes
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
\*     a collected file stays in `onDisk` here rather than disappearing, and
\*     why only SweepFile takes bytes away: it runs before any reader exists.
\*   - The crash itself: every durable set only grows before the power cut,
\*     and the cut is a single final step, so checking the invariant in every
\*     state checks a power cut in every state. What happens after it is
\*     modelled as steps of its own (Replay, then SweepFile), each guarded on
\*     `replayed`, because a reopen is not atomic with respect to a crash.
\*   - The id arithmetic of `next_file_id`: it is a constant here, not a
\*     counter, because a `take_file_id` and the record it raises are one
\*     atomic step in the code (src/engine/version_store.rs:122) and no
\*     invariant below reads the intermediate value. What matters is only
\*     the test the sweep makes against it (orphan_sweep.rs:166).
\*   - A snapshot taken before any file is published: its version names no
\*     blob file, so no guard here can see it, and TakeSnapshot leaves that
\*     reader out. The other reader, one that pins a version naming a file
\*     another reader lets go, is the one the SnapshotFilesKept row is about.
\*
\* CONFIGURATIONS.
\*   MC_ValueSeparation_Green                     Mutant = "none"
\*   MC_ValueSeparation_Green_AtNextFileId        the design at the boundary:
\*                                                Files = {2, 3}, NextFileId = 3.
\*   MC_ValueSeparation_Green_ReachesBelowBound   witness: NeverRemovesBelowBound
\*                                                breaks, so the sweep really
\*                                                does remove below the bound.
\*   MC_ValueSeparation_Red_PointerBeforeFile     PointerHasBytes fails.
\*   MC_ValueSeparation_Red_UnpublishedPointer    PointersArePublished fails.
\*   MC_ValueSeparation_Red_SnapshotFileDropped   SnapshotFilesKept fails.
\*   MC_ValueSeparation_Red_ReplayForgetsFiles    ReplayKeepsFiles fails.
\*   MC_ValueSeparation_Red_GcDuringCompaction    NoGcDuringCompaction fails.
\*   MC_ValueSeparation_Red_SweepNamedFile        SweepKeepsNamedFiles fails.
\*   MC_ValueSeparation_Red_SweepForeignFile      SweepKeepsForeignFiles fails.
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
  Mutant,
  \* The id the open hands file ids out from: the last `SetNextFileId` the
  \* manifest recorded. In the code: `version.next_file_id` as the sweep sees
  \* it (src/engine/manifest.rs:934 passes the replayed version straight to
  \* `sweep_unreferenced_blob_files`), which the open only afterwards raises
  \* past every file it kept (src/engine/manifest.rs:953,
  \* orphan_sweep::next_id_past_tables). A blob file numbered at or above it
  \* was never allocated by this database, or its record was lost, so the
  \* sweep keeps it as well as one the version names.
  NextFileId

\* TLC refuses a configuration that names no known bug.
ASSUME Mutant \in
  {"none", "PointerBeforeFile", "UnpublishedPointer", "DropUnderSnapshot",
   "ReplayForgetsFiles", "GcDuringCompaction", "SweepNamedFile",
   "SweepForeignFile", "ReadLeaksPointer", "ResolveEvery29"}

\* The sweep compares a file's number with this one, so it is a positive
\* number and not something no file can be below.
ASSUME NextFileId \in Nat

\* The state: everything that changes from one step to the next. Each line
\* says what the variable stands for in the real program.
VARIABLES
  \* The blob files whose bytes are durable on disk. In the code: what a
  \* reader finds in the blob directory after a crash, because
  \* BlobWriter::sync returned (src/engine/blob/write.rs), less the files the
  \* open-time sweep unlinked (SweepFile).
  onDisk,
  \* The blob files a durable record names: some value the tree will read
  \* back is stored in one. In the code: the pointers a flush writes into a
  \* table, which replay turns into table entries (src/engine/flush.rs,
  \* src/engine/manifest.rs). No log record carries a pointer: the log and the
  \* memtable hold each value in full, and a pointer is minted only where the
  \* value leaves the memtable, in the flush.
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
  \* The blob files the sweep's directory walk saw, which is the set the
  \* reopen found on disk at the instant of the power cut. In the code: the
  \* entries `env.read_dir` returns to
  \* `sweep_unreferenced_blob_files`, before any of them is unlinked
  \* (src/engine/orphan_sweep.rs:157).
  swept,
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
vars == <<onDisk, pointers, manifest, snapFiles, compacting, replayFiles, swept,
          replayed, separated, inline29, read>>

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
  \* No durable table record names a blob file.
  /\ pointers    = {}
  \* The manifest names no blob file.
  /\ manifest    = {}
  \* Every snapshot is untaken, so it names nothing.
  /\ snapFiles   = [s \in Snaps |-> {}]
  \* No compaction is running.
  /\ compacting  = {}
  \* Nothing has been replayed.
  /\ replayFiles = {}
  \* No power cut has happened, so the sweep's walk saw no directory.
  /\ swept       = {}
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
  /\ UNCHANGED <<pointers, manifest, snapFiles, compacting, replayFiles, swept, replayed, separated, inline29, read>>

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
  /\ UNCHANGED <<onDisk, pointers, snapFiles, compacting, replayFiles, swept, replayed, separated, inline29, read>>

\* A durable table record carrying a pointer to a record in blob file f is
\* published: some key's value now lives in f, and a reopen will look it up
\* there. The flush mints the pointer and names the file in ONE batch, so in
\* the design a pointer is durable only once the manifest names the file it
\* points into (flush.rs: the AddBlobFile edits and the AddFile edit are
\* pushed onto one `edits` vector and applied together). The mutant
\* "PointerBeforeFile" makes the pointer durable before f's bytes are;
\* "UnpublishedPointer" makes it durable with no record naming f at all.
WritePointer(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and f is a blob file of this run,
  /\ f \in Files
  \* and, in the design, its bytes are on disk already.
  /\ (Mutant = "PointerBeforeFile" \/ f \in onDisk)
  \* and, in the design, the batch that carries the pointer names the file too,
  \* which is what makes the version a reopen builds able to reach it.
  /\ (Mutant \in {"PointerBeforeFile", "UnpublishedPointer"} \/ f \in manifest)
  \* A durable table record names it.
  /\ pointers' = pointers \cup {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, manifest, snapFiles, compacting, replayFiles, swept, replayed, separated, inline29, read>>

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
  /\ UNCHANGED <<onDisk, pointers, manifest, compacting, replayFiles, swept, replayed, separated, inline29, read>>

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
  /\ UNCHANGED <<onDisk, pointers, manifest, compacting, replayFiles, swept, replayed, separated, inline29, read>>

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
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, replayFiles, swept, replayed, separated, inline29, read>>

\* The compaction finishes: it no longer reads f.
EndCompaction(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and a compaction reads f.
  /\ f \in compacting
  \* It no longer does.
  /\ compacting' = compacting \ {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, replayFiles, swept, replayed, separated, inline29, read>>

\* The last table naming a record in blob file f is compacted away, so no key
\* the tree can reach points into f any more. Its bytes are then dead.
DropPointers(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and a durable table record names f.
  /\ f \in pointers
  \* No durable record names it now.
  /\ pointers' = pointers \ {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, manifest, snapFiles, compacting, replayFiles, swept, replayed, separated, inline29, read>>

\* The collector drops blob file f: the manifest stops naming it. This is
\* NOT the sweep that runs at open. It is manifest-based collection, whose
\* producer is not wired: `VersionEdit::RemoveBlobFile` is applied by replay
\* (src/engine/manifest.rs:1250) and nothing constructs it yet
\* (src/engine/manifest.rs:297-301), so the sweeper that would decide a file
\* is dead has no call site. The action is here because the machinery is here
\* and the two conditions it must respect (SnapshotFilesKept,
\* NoGcDuringCompaction) are conditions on the manifest the version holds.
\* The file stays in `onDisk`: a snapshot's reader holds it open, so removing
\* the name does not take the bytes away from that reader. The open-time sweep
\* is SweepFile below, and it is the one that takes bytes away.
CollectFile(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and the manifest names f,
  /\ f \in manifest
  \* and no durable table record names it,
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
  /\ UNCHANGED <<onDisk, pointers, snapFiles, compacting, replayFiles, swept, replayed, separated, inline29, read>>

\* The open-time orphan sweep removes blob file f from the disk. This is
\* `sweep_unreferenced_blob_files` (src/engine/orphan_sweep.rs:120), called
\* from the open AFTER the manifest has been replayed
\* (src/engine/manifest.rs:934). Its four properties, each a conjunct below:
\* the reopen happened first; f was allocated by this database, so its id is
\* below the `next_file_id` the reopen hands out from (orphan_sweep.rs:166);
\* the version the reopen BUILT does not name it (that is the membership test,
\* and it is not the manifest's); and the removal is physical — the file is
\* unlinked (orphan_sweep.rs:172) and no manifest edit is written. The bytes
\* go away, unlike CollectFile's. The mutant "SweepNamedFile" removes a file
\* the replayed version names, which is the bug that would break every
\* separated value in it.
SweepFile(f) ==
  \* When: the power cut has happened and the reopen has replayed the manifest,
  /\ replayed
  \* and f's bytes are still on disk,
  /\ f \in onDisk
  \* and f's id is below the one the reopen hands out from, so f was allocated
  \* before the crash and the manifest's silence about it is the final word.
  \* The mutant "SweepForeignFile" drops this test and sweeps a file whose
  \* number the manifest never recorded allocating.
  /\ (Mutant = "SweepForeignFile" \/ f < NextFileId)
  \* and, in the design, the replayed version does not name it. The mutant
  \* "SweepNamedFile" sweeps it anyway.
  /\ (Mutant = "SweepNamedFile" \/ f \notin replayFiles)
  \* The bytes go away.
  /\ onDisk' = onDisk \ {f}
  \* Nothing else changes: the sweep writes no manifest edit, and it runs
  \* before any reader exists, so no snapshot, compaction or pointer moves and
  \* the reopen stays done.
  /\ UNCHANGED <<pointers, manifest, snapFiles, compacting, replayFiles, swept, replayed,
                 separated, inline29, read>>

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
  \* The directory the sweep will walk holds the bytes that survived.
  /\ swept' = onDisk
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
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, compacting, replayFiles, swept,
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
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, compacting, replayFiles, swept,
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
  /\ UNCHANGED <<onDisk, pointers, manifest, snapFiles, compacting, replayFiles, swept,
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
  \* or the open's sweep removes a file the replayed version does not name,
  \/ \E f \in Files : SweepFile(f)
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
  \* The directory the walk saw holds only blob files of this run.
  /\ swept \subseteq Files
  \* A yes or a no.
  /\ replayed \in BOOLEAN
  \* Every separated key is a key of this run.
  /\ separated \subseteq Keys
  \* Every 29-byte inline key is a key of this run.
  /\ inline29 \subseteq Keys
  \* A read reports one of the four things it can report.
  /\ \A k \in Keys : read[k] \in {"unread", "value", "pointer", "error"}

\* THE FIRST GUARD. A durable pointer names bytes that are on the disk, so a
\* reopen can read the value back. Example ruled out: the edit batch carrying a
\* pointer to a record in blob file 1 becomes durable while file 1 holds
\* nothing, and a power cut leaves a key whose value is gone. The program needs
\* this because the pointer is the only record of where the value is, and the
\* bytes it names cannot be reconstructed.
PointerHasBytes ==
  \* Every blob file a durable table record names has its bytes on disk.
  \A f \in pointers : f \in onDisk

\* THE SECOND GUARD. A durable pointer names a file the manifest names, so the
\* version a reopen builds from that manifest can reach it. Example ruled out:
\* a table holding a pointer to a record in blob file 1 becomes durable while no
\* record names file 1: the reopen does not open it, and every value in it reads
\* as corruption. The program needs this because the flush mints the pointer and
\* names the file in one edit batch (src/engine/flush.rs:449-456), so the two
\* are durable together or not at all.
PointersArePublished ==
  \* Every blob file a durable table record names is one the manifest names,
  /\ pointers \subseteq manifest
  \* and, once the reopen has replayed that manifest, one the version replay
  \* builds names too. The second conjunct is the one the omitted-publication
  \* trace failed: a pointer whose file no record names leaves the reopen with
  \* nothing to open.
  /\ (~replayed \/ pointers \subseteq replayFiles)

\* THE THIRD GUARD. A live snapshot's version names only files the manifest
\* still names, so a reader that pinned a version keeps every value it can
\* reach. Example ruled out: a reader takes a snapshot naming blob file 1, the
\* collector drops file 1, the reader reads a key whose value is in it. The
\* program needs this because a snapshot is a promise about what a reader
\* sees, and a file removed under it breaks that promise.
SnapshotFilesKept ==
  \* Every blob file a live snapshot's version names is in the manifest.
  \A s \in Snaps : snapFiles[s] \subseteq manifest

\* THE FOURTH GUARD. Replaying the manifest restores every blob file it names,
\* so no pointer in a replayed table reads as corruption. Example ruled out:
\* the manifest names file 1, the reopen's version names nothing, and every
\* key whose value was separated becomes an error. This is Gap 1 of the stage
\* brief, and the fix is the replay loop that opens each file and adds it.
ReplayKeepsFiles ==
  \* Either no power cut has happened yet,
  \/ ~replayed
  \* or the replayed version names every blob file the manifest names.
  \/ replayFiles = manifest

\* THE FIFTH GUARD. A running compaction reads only files the manifest names,
\* so the collector never takes a file out from under it. Example ruled out: a
\* compaction is copying records out of file 1 when the collector drops file
\* 1, and the compaction writes a pointer into a file the reopened database
\* does not have. This is Gap 2 of the stage brief, stated as the condition
\* the open-time sweep must respect.
NoGcDuringCompaction ==
  \* Every blob file a running compaction reads is in the manifest.
  \A f \in compacting : f \in manifest

\* THE SIXTH GUARD. The open-time sweep removes only files the version the
\* reopen built does not name, so a file some table still points into keeps its
\* bytes. Example ruled out: the reopen names blob file 1, the sweep unlinks it
\* anyway, and every separated value in it reads as corruption twice over: the
\* name is gone from the next reopen's manifest and the bytes are gone from the
\* disk.
SweepKeepsNamedFiles ==
  \* Either no power cut has happened yet, so no sweep has run,
  \/ ~replayed
  \* or every blob file the replayed version names is still on disk. The sweep
  \* is the only step that takes bytes away, and it leaves the named ones.
  \/ replayFiles \subseteq onDisk

\* THE SEVENTH GUARD, on the same sweep but on its other test: it removes only
\* files numbered BELOW the id the reopen hands out from. A file at or above
\* that id was never allocated by this database, or its AddBlobFile record was
\* lost, so the reopen must keep it rather than judge it unreferenced. Example
\* ruled out: a blob file numbered 3 sits on disk when the last recorded id is
\* 3, and the sweep unlinks it because no version names it, destroying a file
\* the manifest may simply have failed to record. The program needs this
\* because the id test is the sweep's only evidence that a file is this
\* database's to delete (src/engine/orphan_sweep.rs:166).
SweepKeepsForeignFiles ==
  \* Either no power cut has happened yet, so no sweep has run,
  \/ ~replayed
  \* or every file the walk saw at or above that id is still on disk.
  \/ { f \in swept : f >= NextFileId } \subseteq onDisk

\* The witness for the OTHER side of that boundary, which the guard must not
\* make vacuous: a file BELOW the id and named by no replayed version IS the
\* sweep's to remove (src/engine/orphan_sweep.rs:172). Stated as the claim
\* that the sweep never removes such a file, which the design's sweep breaks:
\* AppendValue(2), Replay, SweepFile(2) with NextFileId = 3. A sweep that
\* simply kept everything would pass SweepKeepsForeignFiles and fail this.
NeverRemovesBelowBound ==
  \* Either no power cut has happened yet, so no sweep has run,
  \/ ~replayed
  \* or every file the walk saw is out of bounds, named, or still on disk.
  \/ \A f \in swept : f >= NextFileId \/ f \in replayFiles \/ f \in onDisk

\* THE EIGHTH GUARD. A read of a separated value hands back the bytes the value
\* was written with, never the pointer that stood in for them. Example ruled
\* out: a caller reads a key whose value was separated, is handed 29 bytes of
\* file number, offset and length, and writes them back, so the value itself is
\* gone; a merge operator that reads its base this way folds a pointer in place
\* of a value. The program needs this because the pointer is the engine's
\* bookkeeping and no caller can tell it from data.
ReadReturnsValue ==
  \* No read of a separated value hands back the pointer's bytes.
  \A k \in separated : read[k] # "pointer"

\* THE NINTH GUARD. A real 29-byte value out of a table that says it may not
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
