---- MODULE ValueSeparation ----
\* THE STORY, for a reader who has never seen the code.
\* A database can store a large value outside its sorted tables, in a "blob
\* file", and keep a 29-byte pointer in the tree in its place. The bytes are
\* then written once, and a compaction copies the pointer rather than the
\* value, and no longer has to guess from its length whether a body is one. This
\* module models the sixteen things that can then go wrong, ten on the write
\* and lifetime side and six on the read side, and shows what the design does
\* that makes each impossible.
\*
\* Tiny example of a read one. A key's value is 10 bytes over the threshold, so
\* it goes into blob file 1 and the tree keeps 29 bytes of file number, offset
\* and length instead. A caller reads the key. The read resolves those 29 bytes
\* through the version it holds and hands back the value; handing back the 29
\* bytes themselves would give the caller the engine's own bookkeeping. The
\* other read-side example: a caller's own value is exactly 29 bytes and was
\* written with separation off, and a compaction copies it beside a pointer, so
\* the table holds both. A read that told a body by its length would look those
\* 29 bytes up as an offset and report corruption for a key that never held a
\* pointer.
\*
\* Tiny example of the first. A flush appends a value to blob file 1 and
\* mints the pointer that replaces it in the table, but the file's bytes
\* never reached the disk. The edit batch that puts that pointer in a table
\* becomes durable. The power fails. The replayed table holds a pointer that
\* names bytes which were never written: the key exists and its value is
\* unreadable. The design finishes and syncs the file before the batch that
\* publishes the pointer, so that cannot happen.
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
\* WHAT A SEALED BLOB FILE SAYS ABOUT ITSELF. On an encrypted database the
\* blob file is sealed with the same AEAD frames the tables and the log use,
\* under a domain of its own (src/engine/blob/sealed.rs). Its header carries
\* the key id and a random salt, and each record is one frame whose associated
\* data names the domain, the salt and the record's offset: the plaintext is
\* the record this module already models (header, key and value), so a
\* pointer's offset and length still name the same bytes and one read opens
\* only the record it names. A flipped byte fails the tag and is corruption;
\* a record copied to another offset fails its tag as well. The seal changes
\* no lifetime rule this module checks: the file is still created, finished,
\* synced and published in the same order, and the key id is in the header so
\* a file rotates keys with the tables. What the model does not say, the
\* tests of `src/engine/blob/resolve_tests.rs` do: plaintext never reaches the
\* disk, and a damaged byte is refused rather than returned.
\*
\* WHAT A SEPARATED ENTRY SAYS ABOUT ITSELF. Every table entry is a user key, a
\* sequence number and a value type byte (src/engine/internal_key.rs). A
\* separated value's entry carries the blob-index type,
\* VALUE_TYPE_BLOB_INDEX = 3, a type of its own, so nothing has to guess from
\* the body's length whether 29 bytes are a pointer or a caller's value: the
\* type says which. A caller's value keeps VALUE_TYPE_VALUE however long it
\* is, the pointer's own width included, and a merge operand keeps
\* VALUE_TYPE_MERGE. That is the whole of this stage's change on the write
\* side: flush.rs retags the entry it separates, and nothing else moves.
\*
\* WHAT THE MODEL IS ABOUT. Blob files are Version members with the same
\* lifetime rules as the SSTables (src/engine/manifest.rs): a version names a
\* set of them, a reader holds a version, and the manifest is the durable
\* record of which files are live. So most of the rules this module checks are
\* the rules the existing table machinery already keeps, applied to a second
\* directory that src/engine/orphan_sweep.rs walks with its own rule. The two
\* that are not are about the value type a separated entry carries: what lets
\* the design drop the length test, and what a read, a merge fold and a
\* compaction filter are then handed.
\*
\* THE SIXTEEN GUARDS, and the invariant each protects.
\*   PointerIsTagged       every entry that points into a blob file carries
\*                         the blob-index value type, so a reader knows it
\*                         is a pointer without measuring its body. RED
\*                         UntaggedPointer writes the pointer as a plain
\*                         value, which is what a build before the type did.
\*   InlineNeverTagged     an inline body never carries the blob-index type,
\*                         whatever its length, so a caller's value of the
\*                         pointer's own width is never read as a pointer.
\*                         RED TagInline writes such a body with that type.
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
\*   DirEntriesDurable     a file the manifest names has a durable directory
\*                         entry, not only durable bytes, so a reopen can
\*                         find it at all. RED UnsyncedDirEntry publishes a
\*                         file whose entry never reached the disk.
\*
\* THE READ SIDE, the other six guards, about what the engine hands a caller,
\* a merge operator and a compaction filter, and about a read that must not
\* touch the device at all.
\*   ReadReturnsValue      a read of a separated value hands back the bytes it
\*                         was written with, never the 29 bytes of the pointer
\*                         that stood in for them. RED ReadLeaksPointer skips
\*                         the resolve and hands the pointer back.
\*   InlineStaysInline     a caller's own value of the pointer's own width
\*                         comes back as itself, in whatever table it sits
\*                         and beside whatever pointers. RED ResolveByLength
\*                         tells a body by its length alone and reads this
\*                         value as a pointer.
\*   MergeNeverFoldsPointer
\*                         a merge operator is handed bytes, so a chain that
\*                         reaches a pointer has resolved it first. RED
\*                         FoldPointer folds the pointer body itself.
\*   FilterNeverSeesPointer
\*                         a compaction filter judges the real value, so a
\*                         pointer's blob is read before the filter is called.
\*                         RED FilterSeesPointer hands the filter the 29 bytes.
\*   CacheOnlyReadsNothing a cache-only read never reads the device itself: a
\*                         cold record is queued as a unit on the caller's
\*                         IoQueue and the call is handed WouldBlock::Io. RED
\*                         CacheOnlyReadsDevice reads it on the caller's
\*                         thread, which is what the code did before this
\*                         change.
\*   ReplayReadSucceeds     a read after the reopen finds every separated
\*                         value, so replay naming every file the manifest
\*                         names is something a caller can observe. RED
\*                         ReplayReadFails replays nothing and then reads.
\*
\* WHY THE TYPE AND NOT A TABLE FLAG. A pointer is told from an inline body by
\* its length alone in the design this one replaced, and 29 bytes is a legal
\* value length, so the length cannot decide. That design gave each table a
\* flag saying whether it might hold pointers, and the flag could not survive a
\* compaction: the output table's flag is the OR of its inputs', so a table
\* merged from one written with separation on and one written with it off
\* claimed pointers it did not hold, and the caller's 29-byte value in it read
\* as an address (CompactMixed below, and InlineStaysInline is the guard).
\* The type byte is the entry's own, copied by a compaction like every other
\* byte of the entry, so no table-level fact is needed.
\*
\* THE FIXES THIS STAGE MADE, and where they show here.
\*   Every flush that separates syncs the `blobs` directory once its files are
\*   finished, and the directory's own entry with its first file, whoever made
\*   the directory (separation.rs, Separation::finish and append), so a file's
\*   entry reaches the disk before any batch can name the file.
\*   DirEntriesDurable.
\*   Replay now opens every file the manifest names and adds each to the
\*   version (manifest.rs, after the tables are repaired). Without it the
\*   replayed version names nothing, every pointer reads as corruption, and
\*   the open-time sweep deletes every blob file. ReplayKeepsFiles.
\*   Open now sweeps blob files the way it sweeps tables (orphan_sweep.rs,
\*   Kind::Blobs, sweep_unreferenced_blob_files), so a file no version names
\*   is removed and every file one names is kept. The SweepFile step is that
\*   sweep; SnapshotFilesKept, ReplayKeepsFiles and SweepKeepsNamedFiles are
\*   the conditions it must respect. It is NOT CollectFile: the sweep runs
\*   after the reopen, tests the replayed version rather than the manifest,
\*   leaves the manifest alone, and takes the bytes away. CollectFile is the
\*   manifest-based collector, which drops a file as the edit that removes the
\*   last table pointing into it is applied (RemoveBlobFile, manifest.rs).
\*
\* CORRESPONDENCE. Every action, variable and invariant, and the Rust it
\* mirrors. Line numbers are at this change.
\*   Init          Version::new, src/engine/manifest.rs:119
\*   AppendValue   BlobWriter::append + sync, src/engine/blob/write.rs:118,155
\*   DurableDirEntry
\*                 the sync of the `blobs` directory in Separation::finish,
\*                 src/engine/blob/separation.rs:127; the sync of the directory's
\*                 own entry into the database directory, in
\*                 Separation::append (:107), is not told apart by the model
\*   PublishFile   Separation::finish, src/engine/blob/separation.rs:124, then
\*                 VersionEdit::AddBlobFile in the flush's batch,
\*                 src/engine/flush.rs:476
\*   WritePointer  the flush's AddFile record in that same batch,
\*                 src/engine/flush.rs:481, for the entries whose body was
\*                 separated; the `pointers` entries a durable table holds.
\*                 No log record carries a pointer, so the batch is the only
\*                 way a pointer reaches the disk. The entry it writes
\*                 carries VALUE_TYPE_BLOB_INDEX, the re-encoded key of the
\*                 `writer.add` on the separating arm (src/engine/flush.rs:
\*                 382, src/engine/internal_key.rs:
\*                 VALUE_TYPE_BLOB_INDEX). Which bodies take that arm is
\*                 Separation::separates, src/engine/blob/separation.rs:73:
\*                 a VALUE_TYPE_VALUE body at or above the threshold, never
\*                 an operand's.
\*   WriteInline   the flush's other arm, `_ => writer.add(internal_key,
\*                 value)`, src/engine/flush.rs:385: the entry carries the
\*                 type the memtable gave it, VALUE_TYPE_VALUE for a value and
\*                 VALUE_TYPE_MERGE for an operand, whatever the body's
\*                 length, so a body of the pointer's own width keeps the
\*                 type that says it is a value.
\*   TakeSnapshot  the Arc<BlobReader> list a pinned Version carries,
\*                 Version::add_blob_file, src/engine/manifest.rs:105,143
\*   DropSnapshot  those Arcs going away with the Version that held them,
\*                 src/engine/manifest.rs:105
\*   StartCompaction, EndCompaction
\*                 a compaction reading the tables' blob files, from the
\*                 version it started on: Stripes::resolve_base,
\*                 src/engine/compaction/stripes.rs:186
\*   DropPointers  the last table holding a pointer being compacted away
\*   CollectFile   VersionSet::apply of RemoveBlobFile,
\*                 src/engine/manifest.rs:1230. The same function adds that
\*                 edit (:1354) once no table of the version points into the
\*                 file; when the bytes go is modelled in BlobReclaim.tla.
\*   SweepFile     sweep_unreferenced_blob_files, src/engine/orphan_sweep.rs:116,
\*                 whose removal is sweep's unlink at :170; called from the
\*                 open at src/engine/manifest.rs:952, which is after replay.
\*   Replay        VersionSet::open_with_policy, src/engine/manifest.rs:911,
\*                 opening each named file at :1826 and adding it at :1848
\*   RewriteManifest
\*                 VersionSet::compact_manifest, src/engine/manifest.rs, which
\*                 writes the current version's tables and blob files as one
\*                 image (encode_image) in place of every old record
\*   CompactShadowed
\*                 a compaction writing a key's older version under its
\*                 newer one, src/engine/compaction.rs, which keeps each
\*                 key's versions in order in the output table
\*   ReadReverse   Iterator::prev and materialize_prev_visible, which build
\*                 the group's raw bodies and resolve only the terminator
\*                 they return, src/engine/iterator.rs
\*   ReadHidden    a get, a merge read or a batched read of an entry at or
\*                 below its covering range tombstone's sequence, answered
\*                 before the body is resolved, src/engine/mod.rs
\*   CacheRead     a read under ReadMode::CacheOnly answering from the landed
\*                 table or parking on the caller's IoQueue,
\*                 src/engine/blob/file.rs, BlobReader::read, which hands a
\*                 call that may queue to BlobReader::read_queued
\*   CacheLength   `get_size` or `has` under ReadMode::CacheOnly,
\*                 BlobReader::value_len_at and open_sealed_at,
\*                 src/engine/blob/file.rs
\*   QueueLoad     the owner's poll reading a missed unit off the device on the
\*                 queue's thread and landing it, src/engine/io/mod.rs
\*                 (queue_miss and its retry path)
\*   ReadAfterReplay
\*                 a read through the version replay built, which reaches a
\*                 record only if replay named its file,
\*                 src/engine/manifest.rs and src/engine/blob/resolve.rs
\*   onDisk        the `.blob` files the blob directory holds
\*                 (blob_dir_for, src/engine/blob/mod.rs:82)
\*   pointers      the entries durable tables hold that point into a blob
\*                 file, each a `<<file, type>>` pair (BLOB_POINTER_LEN,
\*                 src/engine/blob/mod.rs:67; VALUE_TYPE_BLOB_INDEX,
\*                 src/engine/internal_key.rs)
\*   inline        the entries durable tables hold whose body is the value
\*                 itself, each a `<<key, type>>` pair under
\*                 VALUE_TYPE_VALUE or VALUE_TYPE_MERGE
\*                 (src/engine/internal_key.rs)
\*   manifest      the AddBlobFile records, src/engine/manifest.rs:328
\*   snapFiles     Version::blob_files, src/engine/manifest.rs:105
\*   compacting    the files a running compaction's inputs point into
\*   replayFiles   Version::add_blob_file from replay,
\*                 src/engine/manifest.rs:1848
\*   swept         the entries the sweep's directory walk saw, before any of
\*                 them is unlinked, src/engine/orphan_sweep.rs:153
\*   dirDurable    the entries a sync of the `blobs` directory put on the disk,
\*                 src/engine/blob/separation.rs:127
\*   replayed      RegolithEngine::open having returned
\*   SeparateValue the flush's separating arm writing the pointer under
\*                 VALUE_TYPE_BLOB_INDEX (src/engine/blob/separation.rs,
\*                 src/engine/flush.rs)
\*   CompactMixed  a compaction copying a pointer entry and a caller's 29-byte
\*                 entry into one output table, each key and type unchanged
\*                 (src/engine/compaction.rs)
\*   ReadValue     resolve::body, src/engine/blob/resolve.rs, the one place a
\*                 body becomes what a get or a scan sees
\*   MergeInto     the merge chain resolving a blob-index base before the
\*                 operator folds onto it, src/engine/mod.rs and
\*                 src/engine/iterator.rs
\*   Filter        Stripes::filter_value handing the filter the resolved
\*                 value, src/engine/compaction/stripes.rs
\*   separated     the entries a flush wrote under VALUE_TYPE_BLOB_INDEX
\*                 (src/engine/internal_key.rs)
\*   inlineBody    the entries under VALUE_TYPE_VALUE whose body is
\*                 BLOB_POINTER_LEN bytes (src/engine/blob/mod.rs)
\*   mixed         one table holding both, after a compaction merged a
\*                 separating table with a plain one (src/engine/compaction.rs)
\*   read, foldInput, filterInput
\*                 what each caller, operator and filter is handed, all from
\*                 resolve::body (src/engine/blob/resolve.rs)
\*   compacted     the keys whose entry a compaction has written into an
\*                 output table, the entries it decided to keep
\*                 (src/engine/compaction/stripes.rs)
\*   shadowed      the keys whose older version sits under a newer one in a
\*                 compaction's output, which a reverse scan must step over
\*                 without resolving (src/engine/iterator.rs,
\*                 materialize_prev_visible)
\*   reverseRead   what a reverse scan handed back per key, from the group it
\*                 built and the one version it resolves
\*                 (src/engine/iterator.rs)
\*   NextFileId    Version::next_file_id, src/engine/manifest.rs:106, the
\*                 value the sweep tests against at orphan_sweep.rs:164
\*   TypeOK, PointerIsTagged, InlineNeverTagged, PointerHasBytes,
\*   PointersArePublished, SnapshotFilesKept, ReplayKeepsFiles,
\*   NoGcDuringCompaction, SweepKeepsNamedFiles, SweepKeepsForeignFiles,
\*   DirEntriesDurable, ReadReturnsValue, InlineStaysInline,
\*   MergeNeverFoldsPointer, FilterNeverSeesPointer, FilterJudgedCompacted,
\*   RewriteKeepsFiles, ReverseReturnsNewest, CacheOnlyReadsNothing,
\*   HiddenNeverRead, ReplayReadSucceeds
\*                 properties of the state above; none is a separate check in
\*                 the code, each is the contract the code above must keep.
\*
\* PROVED FOR EVERY SIZE in Lean, proofs/lean/Regolith/ValueSeparation.lean:
\*   valueType_round_trips,         the type byte a writer writes reads back as
\*   blobIndex_byte_distinct,       that type, byte 3 is none of 0, 1 or 2, and
\*   unknown_byte_rejected          no byte above 3 names a type at all, which
\*                                  `is_known_value_type`
\*                                  (src/engine/internal_key.rs) refuses in
\*                                  `validate_restarts_and_entries`
\*                                  (src/engine/block.rs), the check every
\*                                  data-block read passes
\*   encode_length                  a pointer body is 29 bytes: the version at
\*                                  offset 0, `file` at 1, `offset` at 9 and
\*                                  `len` at 17 as eight little-endian bytes
\*                                  each, the u32 checksum at 25
\*   pointer_round_trips,           a pointer written and read back is the same
\*   file_round_trip,               pointer, each field is the number that went
\*   offset_round_trip,             in, and a file number past 32 bits survives
\*   len_round_trip,                its eight bytes rather than being truncated
\*   file_round_trips_past_32_bits
\*   encode_injective               two pointers with the same body are the same
\*                                  pointer
\*   takeField_leBytes              reading a field and writing it back is the
\*                                  identity, which the round trip is built from
\*   mem_addFile, mem_removeFile,    the live set grows by exactly one on an add,
\*   mem_union, liveSet_covers_named,
\*   add_then_remove_other          shrinks by exactly one on a remove, and a
\*                                  file any live version names is in it
\*   recordLen_of_fits,             an extent past the record header's 16 bytes
\*   recordLen_none_of_wrap,        is the length its key and body need, and a
\*   recordEnd_*,                   walk to the end of a blob file stops at its
\*   walk_remaining_shrinks         last byte and never wraps
\*
\* WHAT THE MODEL LEAVES OUT, and why that loses nothing.
\*   - Value lengths and offsets: the pointer's fields are opaque here. The
\*     byte-level encoding of them is the Lean module's subject (eight
\*     little-endian bytes each at offsets 1, 9 and 17, a u32 checksum at 25),
\*     and a wrong offset is
\*     the record's key check (record.rs), not a lifetime question. Body
\*     lengths are left out with them: what a body's length must NOT decide is
\*     whether it is a pointer, which is the type byte's job and is what
\*     PointerIsTagged and InlineNeverTagged state. A key in `inline` stands
\*     for a body of any length, the pointer's own width included.
\*   - The threshold's arithmetic: SeparateValue is not an action here but the
\*     name of a choice, and whether a 29-byte body lands on one side of the
\*     threshold or the other changes nothing either type guard says. Only the
\*     type each of the flush's two arms writes does, and those are
\*     WritePointer and WriteInline.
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
\*     atomic step in the code (src/engine/version_store.rs) and no
\*     invariant below reads the intermediate value. What matters is only
\*     the test the sweep makes against it (orphan_sweep.rs).
\*   - A snapshot taken before any file is published: its version names no
\*     blob file, so no guard here can see it, and TakeSnapshot leaves that
\*     reader out. The other reader, one that pins a version naming a file
\*     another reader lets go, is the one the SnapshotFilesKept row is about.
\*
\* CONFIGURATIONS.
\*   MC_ValueSeparation_Green                     Mutant = "none"
\*   MC_ValueSeparation_Red_UntaggedPointer       PointerIsTagged fails.
\*   MC_ValueSeparation_Red_TagInline             InlineNeverTagged fails.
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
\*   MC_ValueSeparation_Red_UnsyncedDirEntry      DirEntriesDurable fails.
\*   MC_ValueSeparation_Red_ReadLeaksPointer      ReadReturnsValue fails.
\*   MC_ValueSeparation_Red_ResolveByLength       InlineStaysInline fails.
\*   MC_ValueSeparation_Red_FoldPointer           MergeNeverFoldsPointer fails.
\*   MC_ValueSeparation_Red_FilterSeesPointer     FilterNeverSeesPointer fails.
\*   MC_ValueSeparation_Red_SkipFilter            the compaction writes an entry
\*                                                with no filter call at all:
\*                                                FilterJudgedCompacted fails.
\*   MC_ValueSeparation_Red_RewriteDropsBlobFiles the manifest's rewrite drops
\*                                                the blob files from its image:
\*                                                RewriteKeepsFiles fails.
\*   MC_ValueSeparation_Red_RewriteFollowsPointers
\*                                                the rewrite lists only files a
\*                                                table points into:
\*                                                RewriteKeepsFiles fails.
\*   MC_ValueSeparation_Red_ReadShadowedVersion   a reverse scan resolves a
\*                                                version a newer one shadows:
\*                                                ReverseReturnsNewest fails.
\*   MC_ValueSeparation_Red_CacheOnlyReadsDevice  a cache-only read reads a cold
\*                                                record on the caller's own
\*                                                thread: CacheOnlyReadsNothing
\*                                                fails.
\*   MC_ValueSeparation_Red_CacheOnlyLengthReadsDevice
\*                                                a cache-only length read does
\*                                                the same in a sealed file:
\*                                                CacheOnlyReadsNothing fails.
\*   MC_ValueSeparation_Red_ReadHiddenValue       a read fetches the record of
\*                                                a value a range delete hides:
\*                                                HiddenNeverRead fails.
\*   MC_ValueSeparation_Red_ReplayReadFails       replay names no blob file, so
\*                                                a read after the reopen reports
\*                                                corruption: ReplayReadSucceeds
\*                                                fails.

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
  \* The user keys a flush may write. In the code: the entries a flush walks
  \* out of the frozen memtable, each one taken by one of the two arms below
  \* (src/engine/flush.rs). The bodies are not modelled (WHAT THE MODEL
  \* LEAVES OUT, below): what matters here is only the value type an entry
  \* carries, and that a body of the pointer's own width may go either way.
  Keys,
  \* "none" for the design, or the name of a planted bug.
  Mutant,
  \* The id the open hands file ids out from: the last `SetNextFileId` the
  \* manifest recorded. In the code: `version.next_file_id` as the sweep sees
  \* it (src/engine/manifest.rs passes the replayed version straight to
  \* `sweep_unreferenced_blob_files`), which the open only afterwards raises
  \* past every file it kept (src/engine/manifest.rs,
  \* orphan_sweep::next_id_past_tables). A blob file numbered at or above it
  \* was never allocated by this database, or its record was lost, so the
  \* sweep keeps it as well as one the version names.
  NextFileId

\* TLC refuses a configuration that names no known bug.
ASSUME Mutant \in
  {"none", "UntaggedPointer", "TagInline", "PointerBeforeFile",
   "UnpublishedPointer", "DropUnderSnapshot", "ReplayForgetsFiles",
   "GcDuringCompaction", "SweepNamedFile", "SweepForeignFile",
   "UnsyncedDirEntry", "ReadLeaksPointer", "ResolveByLength", "FoldPointer",
   "FilterSeesPointer", "SkipFilter", "RewriteDropsBlobFiles",
   "RewriteFollowsPointers", "ReadShadowedVersion", "CacheOnlyReadsDevice",
   "CacheOnlyLengthReadsDevice", "ReadHiddenValue"}

\* The two value types an entry may carry. In the code: the last byte of an
\* internal key, VALUE_TYPE_BLOB_INDEX for a pointer and VALUE_TYPE_VALUE or
\* VALUE_TYPE_MERGE for a body stored in the entry itself
\* (src/engine/internal_key.rs). A merge operand and a value are one thing to
\* these guards, since neither may be tagged, so one name stands for both.
Types == {"blobindex", "value"}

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
  \* The entries a durable table holds that point into a blob file: a
  \* `<<file, type>>` pair, the blob file the entry names and the value type
  \* the entry carries. In the code: the pointers a flush writes into a table,
  \* which replay turns into table entries (src/engine/flush.rs,
  \* src/engine/manifest.rs), each under VALUE_TYPE_BLOB_INDEX
  \* (src/engine/internal_key.rs). No log record carries a pointer: the log
  \* and the memtable hold each value in full, and a pointer is minted only
  \* where the value leaves the memtable, in the flush.
  pointers,
  \* The entries a durable table holds whose body is the value itself: a
  \* `<<key, type>>` pair. In the code: the flush's other arm, `_ =>
  \* writer.add(internal_key, value)` (src/engine/flush.rs), which copies
  \* the type the memtable gave the entry. Bodies are not modelled (WHAT THE
  \* MODEL LEAVES OUT, below), so a key here may stand for a body of any
  \* length, the pointer's own width included: the type byte is what tells a
  \* pointer from a value, not the length.
  inline,
  \* The blob files the durable manifest names, so a replayed version reopens
  \* each one. In the code: the AddBlobFile records (ManifestRecord::
  \* AddBlobFile, tag 10, src/engine/manifest.rs).
  manifest,
  \* The blob files the open database's current version names, in memory. In the
  \* code: `blob_files` of VersionSet::current (src/engine/manifest.rs), which
  \* every edit batch changes together with the records it appends.
  live,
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
  \* (src/engine/orphan_sweep.rs).
  swept,
  \* The blob files whose NAME is durable, which is a different thing from
  \* their bytes: a file's bytes can be synced while the directory entry
  \* naming it is still only in the OS cache, and a power cut then loses the
  \* whole file. In the code: the entry that reaches the disk when
  \* `sync_dir` fsyncs the `blobs` directory (Separation::finish,
  \* src/engine/blob/separation.rs). The directory's own entry in the database
  \* directory is synced with the flush's first blob file (Separation::append).
  dirDurable,
  \* TRUE once a power cut has happened and the reopen has replayed the
  \* manifest. In the code: the state RegolithEngine::open returns in.
  replayed,
  \* The keys whose body in the tree is a pointer: the entries a flush wrote
  \* under VALUE_TYPE_BLOB_INDEX (src/engine/flush.rs). In the code: the
  \* entries any read must resolve before a caller sees them.
  separated,
  \* The keys whose body in the tree is a caller's own value exactly as wide
  \* as a pointer. In the code: an entry under VALUE_TYPE_VALUE whose body is
  \* BLOB_POINTER_LEN bytes, which the type byte is what keeps from being read
  \* as an address (src/engine/internal_key.rs).
  inlineBody,
  \* The keys whose entry now sits in a table that holds both a pointer and
  \* such a body, because a compaction merged a table written with separation
  \* on with one written with it off. In the code: a compaction copies every
  \* entry's value type and nothing else (src/engine/compaction.rs).
  mixed,
  \* What each key's most recent read handed back: the value, the pointer's
  \* own bytes, a corruption error, or nothing yet. In the code: what
  \* resolve::body returns (src/engine/blob/resolve.rs).
  read,
  \* What a merge fold was handed as its base, per key: the value, the
  \* pointer's bytes, or nothing yet. In the code: the base a merge chain
  \* folds its operands onto (src/engine/mod.rs), after the chain has
  \* resolved a pointer entry (src/engine/blob/resolve.rs).
  foldInput,
  \* What a compaction filter judged, per key: the value, the pointer's
  \* bytes, or nothing yet. In the code: the value CompactionFilter::filter
  \* is called with (src/engine/compaction/stripes.rs).
  filterInput,
  \* The keys whose entry a finished compaction has written into an output
  \* table. In the code: the entries a compaction decided to keep, which is
  \* what EndCompaction's guard needs to say a filter ran first
  \* (src/engine/compaction/stripes.rs).
  compacted,
  \* The keys with an older version under a newer one, which a reverse scan
  \* must step over without resolving. In the code: the shadowed versions a
  \* merged group holds (src/engine/iterator.rs, materialize_prev_visible).
  shadowed,
  \* What a reverse scan handed back per key while stepping over a shadowed
  \* version: the value, the shadowed version's pointer's bytes, a corruption
  \* error, or nothing yet. In the code: the group a reverse scan builds and
  \* the one version it resolves, src/engine/iterator.rs.
  reverseRead

\* The six things a read can be handed: nothing yet, the value, a pointer's
\* bytes, a corruption error, and the two CacheOnly alone gives - that the call
\* parked on the record, or, the bug, that it read the record itself.
ReadAnswers ==
  \* The six answers, as one set.
  {"unread", "value", "pointer", "error", "parked", "device", "absent", "deadRead"}

\* Every variable, so a step that changes none of them is a stutter.
vars == <<onDisk, pointers, inline, manifest, live, snapFiles, compacting, replayFiles,
          swept, dirDurable, replayed, separated, inlineBody, mixed, read, foldInput,
          filterInput, compacted, shadowed, reverseRead>>

\* Whether any live snapshot's version names blob file f.
NamedBySnapshot(f) ==
  \* It does when some snapshot's set contains it. An untaken snapshot's set
  \* is empty, so it names nothing.
  \E s \in Snaps : f \in snapFiles[s]

\* The blob files some durable table entry points into, each pair's first
\* component. Every guard about pointers is a guard about these files.
PointedFiles ==
  \* Take each pair's first component: the file it points into.
  { p[1] : p \in pointers }

\* The start: nothing has been written, published, pinned, compacted or
\* replayed.
Init ==
  \* No blob file has its bytes on disk.
  /\ onDisk      = {}
  \* No durable table record points into a blob file.
  /\ pointers    = {}
  \* No durable table record holds a body of its own.
  /\ inline      = {}
  \* The manifest names no blob file.
  /\ manifest    = {}
  \* Neither does the open version.
  /\ live        = {}
  \* Every snapshot is untaken, so it names nothing.
  /\ snapFiles   = [s \in Snaps |-> {}]
  \* No compaction is running.
  /\ compacting  = {}
  \* Nothing has been replayed.
  /\ replayFiles = {}
  \* No power cut has happened, so the sweep's walk saw no directory.
  /\ swept     = {}
  \* No directory entry naming a blob file has reached the disk.
  /\ dirDurable = {}
  \* No power cut has happened.
  /\ replayed    = FALSE
  \* No value has been separated into a blob file.
  /\ separated   = {}
  \* No caller's value of the pointer's own width has been written.
  /\ inlineBody  = {}
  \* No compaction has merged a separating table with a plain one.
  /\ mixed       = {}
  \* No key has been read.
  /\ read        = [k \in Keys |-> "unread"]
  \* No merge fold has run.
  /\ foldInput   = [k \in Keys |-> "unread"]
  \* No compaction filter has run.
  /\ filterInput = [k \in Keys |-> "unread"]
  \* No compaction has written an entry of its own.
  /\ compacted   = {}
  \* No key has an older version under a newer one.
  /\ shadowed    = {}
  \* No reverse scan has run.
  /\ reverseRead = [k \in Keys |-> "unread"]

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
  /\ UNCHANGED <<pointers, inline, manifest, live, snapFiles, compacting, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

\* Blob file f's directory entry is made durable: `sync_dir` fsyncs the
\* `blobs` directory, which is what puts the entry naming f on the disk. The
\* bytes may already be durable (`AppendValue`) while the name is not. A sync
\* that fails is not retried: the error fails the flush, so no batch ever
\* publishes f and no state of its own needs modelling. Every state here is
\* one where the sync returned Ok. In the code: the `sync_dir` in
\* Separation::finish (src/engine/blob/separation.rs).
DurableDirEntry(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and f is a blob file of this run,
  /\ f \in Files
  \* and its entry is not durable yet.
  /\ f \notin dirDurable
  \* The first such sync of the run also creates the `blobs` directory, whose
  \* own entry in the database directory is then durable as well; the model
  \* tracks file entries only, so that is this same step. The mutant
  \* "UnsyncedDirEntry" skips it and publishes the file anyway.
  /\ dirDurable' = dirDurable \cup {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, replayed, mixed, separated, inlineBody, read,
                 foldInput, filterInput, compacted, shadowed, reverseRead>>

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
  \* and, in the design, the directory entry naming it has reached the disk, so
  \* a power cut cannot take a file the manifest names away. The mutant
  \* "UnsyncedDirEntry" publishes on synced bytes alone, which is the
  \* file-synced directory-unsynced window a `kill -9` hides and a power cut
  \* does not.
  /\ (Mutant = "UnsyncedDirEntry" \/ f \in dirDurable)
  \* The manifest names it.
  /\ manifest' = manifest \cup {f}
  \* The same batch adds it to the open version.
  /\ live' = live \cup {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, snapFiles, compacting, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

\* A durable table entry pointing into blob file f is written: some key's
\* value now lives in f, and a reopen will look it up there. The flush mints
\* the pointer and names the file in ONE batch, so in the design a pointer is
\* durable only once the manifest names the file it points into (flush.rs:
\* the AddBlobFile edits and the AddFile edit are pushed onto one `edits`
\* vector and applied together). The entry carries VALUE_TYPE_BLOB_INDEX, so
\* a reader knows the body is an address without measuring it. The mutants:
\* "UntaggedPointer" writes the entry as a plain value, which is what a build
\* before the type did; "PointerBeforeFile" makes the pointer durable before
\* f's bytes are; "UnpublishedPointer" makes it durable with no record naming
\* f at all.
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
  \* and no durable entry points into it yet.
  /\ \A t \in Types : <<f, t>> \notin pointers
  \* A durable table entry points into it, under the blob-index type, unless
  \* the mutant leaves the type as the plain value it was.
  /\ pointers' = pointers \cup {<<f, IF Mutant = "UntaggedPointer" THEN "value" ELSE "blobindex">>}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, inline, manifest, live, snapFiles, compacting, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

\* The flush's other arm: a key's body stays in the table itself. The entry
\* keeps the type the memtable gave it, VALUE_TYPE_VALUE for a value and
\* VALUE_TYPE_MERGE for an operand, and the type does not depend on how long
\* the body is: a caller's value of the pointer's own width is a value like
\* any other. The mutant "TagInline" writes such a body under the
\* blob-index type, which is the mistake a length test makes: 29 bytes would
\* then be read as an address into a blob file that has no such record.
WriteInline(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* and no durable entry is under it yet,
  /\ \A t \in Types : <<k, t>> \notin inline
  \* and its body is not already a pointer into a blob file: a key has one
  \* body, whichever side of the threshold it fell on.
  /\ k \notin separated
  \* The entry is in the table, under the value type, unless the mutant tags
  \* it as a pointer.
  /\ inline' = inline \cup {<<k, IF Mutant = "TagInline" THEN "blobindex" ELSE "value">>}
  \* The model takes this body to be exactly as wide as a pointer, since that is
  \* the only width a read can get wrong, and records the key so the read-side
  \* guards have a caller's own 29 bytes to look at.
  /\ inlineBody' = inlineBody \cup {k}
  \* Nothing else changes: no blob file is created and no manifest record is
  \* written, which is why a flush that separates nothing writes no blob file.
  /\ UNCHANGED <<onDisk, pointers, manifest, live, snapFiles, compacting, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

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
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, compacting, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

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
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, compacting, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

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
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

\* The compaction finishes: it no longer reads f.
\*
\* It may not finish with an entry it wrote left unjudged. Every separated entry
\* that reached an output table went through the filter first, so
\* FilterNeverSeesPointer is a statement about something that happened rather
\* than one that is trivially true because no filter ever ran on a pointer: a
\* compaction that wrote a pointer entry without calling the filter cannot
\* complete here. That is the condition the mutant "SkipFilter" breaks (with
\* CompactUnfiltered), and FilterJudgedCompacted is the guard that catches it.
EndCompaction(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and a compaction reads f,
  /\ f \in compacting
  \* and every separated entry the compaction has written into an output table
  \* has been judged by the filter already, so no pointer entry slips past it.
  /\ \A k \in compacted \cap separated : filterInput[k] # "unread"
  \* It no longer reads f.
  /\ compacting' = compacting \ {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

\* The last table entry pointing into blob file f is compacted away, so no key
\* the tree can reach points into f any more. Its bytes are then dead.
DropPointers(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and a durable table entry points into f.
  /\ f \in PointedFiles
  \* No durable entry points into it now.
  /\ pointers' = { p \in pointers : p[1] # f }
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, inline, manifest, live, snapFiles, compacting, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

\* The collector drops blob file f: the manifest stops naming it. This is
\* NOT the sweep that runs at open. It is manifest-based collection: applying
\* an edit that leaves no table pointing into f adds a RemoveBlobFile for it
\* (VersionSet::apply, src/engine/manifest.rs). BlobReclaim.tla follows the
\* bytes from there. The action is here because the two conditions it must respect (SnapshotFilesKept,
\* NoGcDuringCompaction) are conditions on the manifest the version holds.
\* The file stays in `onDisk`: a snapshot's reader holds it open, so removing
\* the name does not take the bytes away from that reader. The open-time sweep
\* is SweepFile below, and it is the one that takes bytes away.
CollectFile(f) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and the manifest names f,
  /\ f \in manifest
  \* and no durable table entry points into it,
  /\ f \notin PointedFiles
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
  \* The same batch takes it out of the open version.
  /\ live' = live \ {f}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, snapFiles, compacting, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

\* The manifest is rewritten instead of appended to: the open version's files are
\* written out as one image, which replaces every old record. In the code:
\* VersionSet::compact_manifest, which hands `blob_files` of the current version
\* to encode_image (src/engine/manifest.rs). The image is built from the version
\* and not from the old records, so nothing but this step keeps the two alike.
\* Two mutants build a wrong image. "RewriteDropsBlobFiles" copies the tables and
\* forgets the blob files: the next reopen names none of them, every pointer
\* reads as corruption, and the sweep removes every blob file.
\* "RewriteFollowsPointers" takes the files the tables point into instead of the
\* files the version names, so a file no table points into any more is forgotten
\* while a snapshot still reads it.
RewriteManifest ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* The new records name what the image holds, and each mutant builds its own:
  /\ manifest' =
       \* the bug that forgets the blob files names none of them,
       CASE Mutant = "RewriteDropsBlobFiles" -> {}
         \* the bug that follows the pointers names the files tables point into,
         [] Mutant = "RewriteFollowsPointers" -> PointedFiles
         \* and the design names the open version's files.
         [] OTHER -> live
  \* Nothing else changes: a rewrite changes the records, not which files are
  \* live, so no version, pointer, snapshot or compaction moves.
  /\ UNCHANGED <<onDisk, pointers, inline, live, snapFiles, compacting, replayFiles, swept,
                 dirDurable, replayed, separated, inlineBody, mixed, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

\* The open-time orphan sweep removes blob file f from the disk. This is
\* `sweep_unreferenced_blob_files` (src/engine/orphan_sweep.rs), called
\* from the open AFTER the manifest has been replayed
\* (src/engine/manifest.rs). Its four properties, each a conjunct below:
\* the reopen happened first; f was allocated by this database, so its id is
\* below the `next_file_id` the reopen hands out from (orphan_sweep.rs);
\* the version the reopen BUILT does not name it (that is the membership test,
\* and it is not the manifest's); and the removal is physical, the file is
\* unlinked (orphan_sweep.rs) and no manifest edit is written. The bytes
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
  /\ UNCHANGED <<pointers, inline, manifest, live, snapFiles, compacting, replayFiles, swept,
                 replayed, dirDurable, mixed, separated, inlineBody, read, foldInput,
                 filterInput, compacted, shadowed, reverseRead>>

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
  \* A cut loses only the directory entries that never reached the disk, so the
  \* entries that did reach it are what the reopen finds, and it keeps them:
  \* dirDurable is what survived the cut, not something the reopen rebuilds.
  \* Nothing else changes: the surviving bytes, the pointers, the manifest, the
  \* snapshots, the compactions and those directory entries all stay as they
  \* were. The sweep that follows is SweepFile's own step.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting, dirDurable,
                 mixed, separated, inlineBody, read, foldInput, filterInput,
                 compacted, shadowed, reverseRead>>

\* A key's value is over the threshold, so it is appended to a blob file and a
\* pointer to it is what the tree keeps. In the code: the flush appends the
\* record and writes the entry re-encoded under VALUE_TYPE_BLOB_INDEX
\* (src/engine/blob/separation.rs, src/engine/flush.rs). The file it points
\* into is one a durable pointer already names, which is what WritePointer
\* put in `pointers`.
SeparateValue(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* whose entry is not already a body of its own
  /\ \A t \in Types : <<k, t>> \notin inline
  \* nor already a pointer,
  /\ k \notin separated
  \* and a durable entry points into a blob file, so there is a record a
  \* pointer can name.
  /\ PointedFiles # {}
  \* Its body in the tree is a pointer now.
  /\ separated' = separated \cup {k}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, inlineBody, mixed, read,
                 foldInput, filterInput, compacted, shadowed, reverseRead>>

\* A compaction merges a table written with separation on and one written with
\* it off into one output table, so that table holds a pointer and a caller's
\* body of the pointer's own width side by side. In the code: compaction copies
\* each entry's key and body unchanged, the type byte included
\* (src/engine/compaction.rs). The design this one replaced gave each table a
\* flag saying it might hold pointers and set the output's to the OR of its
\* inputs', so this caller's body read as an address; there is no such flag
\* here, and every entry's own type is what a read asks.
CompactMixed(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k's body is a caller's value of the pointer's own width,
  /\ k \in inlineBody
  \* and a durable entry points into a blob file, so the output table holds a
  \* pointer as well,
  /\ PointedFiles # {}
  \* and no compaction has put it beside one yet.
  /\ k \notin mixed
  \* It sits in a table that holds both now.
  /\ mixed' = mixed \cup {k}
  \* Nothing else changes: the type each entry carries is copied, so `separated`
  \* and `inlineBody` are the same before and after.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 read, foldInput, filterInput, compacted, shadowed, reverseRead>>

\* What a read of key k hands back. In the design a read asks the entry's value
\* type: a blob-index entry is resolved through the version the reader holds,
\* and every other entry is its own body. The two mutants are the two ways that
\* goes wrong. "ReadLeaksPointer" skips the resolve for a pointer and hands its
\* bytes back. "ResolveByLength" asks the body's width instead of its type, so
\* a caller's own 29 bytes are decoded as an address, fail the pointer's
\* checksum, and read as corruption.
ReadOf(k) ==
  \* The pointer's bytes, when the resolve is skipped for a separated value,
  CASE Mutant = "ReadLeaksPointer" /\ k \in separated -> "pointer"
  \* a corruption error, when a caller's own 29 bytes are taken for a pointer,
    [] Mutant = "ResolveByLength" /\ k \in inlineBody -> "error"
  \* and the value itself in every other case.
    [] OTHER -> "value"

\* A caller reads key k back. In the code: Db::get, which resolves whatever the
\* entry it finds points into (src/engine/blob/resolve.rs).
ReadValue(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* whose value has been written, either way.
  /\ k \in separated \cup inlineBody
  \* The caller is handed what ReadOf says.
  /\ read' = [read EXCEPT ![k] = ReadOf(k)]
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, foldInput, filterInput, compacted, shadowed, reverseRead>>

\* A read of key k at a snapshot a RANGE DELETE hides the key from. In the
\* design the delete is compared with the entry's sequence first, and the read
\* says the key is absent without looking at its body. The mutant
\* "ReadHiddenValue" resolves the body first: it reads the dead value's record,
\* so the read waits for the device, and fails if that record is damaged,
\* although the answer needs neither. In the code: the comparison with the
\* covering range tombstone in front of every resolve of a get, a merge read
\* and a batched read, src/engine/mod.rs.
ReadHidden(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k's value was separated, so its body is a pointer to a record,
  /\ k \in separated
  \* and this read has not answered yet.
  /\ read[k] = "unread"
  \* The design answers without the record; the mutant reads it.
  /\ read' = [read EXCEPT ![k] =
                IF Mutant = "ReadHiddenValue" THEN "deadRead" ELSE "absent"]
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, foldInput, filterInput, compacted, shadowed, reverseRead>>

\* What a CACHE-ONLY read of key k answers. In the design the record's bytes
\* come from the landed table when the queue's own read has put them there, and
\* a read that finds them absent parks the caller instead of reading the device:
\* the caller learns `WouldBlock::Io` and tries again after polling (the
\* existing IoQueue mechanism, src/engine/io/mod.rs). The mutant
\* "CacheOnlyReadsDevice" is the guard removed: the read that must never block
\* reads the record on the caller's own thread and hands the value back.
CacheRead(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k's value was separated into a blob file, so reading it means reading a
  \* record,
  /\ k \in separated
  \* and this read has not answered yet,
  /\ read[k] = "unread"
  \* In the design the queue has not put the record's bytes in the table yet, so
  \* the call parks and reads nothing; the mutant reads the record itself.
  /\ read' = [read EXCEPT ![k] =
                IF Mutant = "CacheOnlyReadsDevice" THEN "device" ELSE "parked"]
  \* Nothing else changes, and the bytes themselves are not a read's to move.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, foldInput, filterInput, compacted, shadowed, reverseRead>>

\* What a CACHE-ONLY question for the LENGTH of key k's value answers: `get_size`,
\* or `has`. In a sealed file the length is inside the record's sealed frame, so
\* the whole frame is needed, and it waits for the queue as a read of the value
\* does. The mutant "CacheOnlyLengthReadsDevice" queues the frame's first bytes
\* and then reads the frame on the caller's own thread. In the code:
\* BlobReader::value_len_at and open_sealed_at, src/engine/blob/file.rs.
CacheLength(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k's value was separated into a blob file,
  /\ k \in separated
  \* and this read has not answered yet,
  /\ read[k] = "unread"
  \* The design parks until the frame has landed; the mutant reads it itself.
  /\ read' = [read EXCEPT ![k] =
                IF Mutant = "CacheOnlyLengthReadsDevice" THEN "device" ELSE "parked"]
  \* Nothing else changes, and the bytes themselves are not a read's to move.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, foldInput, filterInput, compacted, shadowed, reverseRead>>

\* The owner's poll reads a record a cache-only read parked on, off the device
\* and on the queue's thread, and lands it, so the retry is served from the
\* landed bytes and never reads the device itself. In the code: the queue's own
\* read of the unit it queued, which lands in the same table a missed table
\* block does (src/engine/io/mod.rs, src/engine/io/queue.rs).
QueueLoad(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k's value was separated,
  /\ k \in separated
  \* and a cache-only read of it is parked on the record,
  /\ read[k] = "parked"
  \* The queue's thread reads the record, its bytes land in the table, and the
  \* retry is handed the value out of them: one step, because the landing is not
  \* something a caller can observe between the park and the retry.
  /\ read' = [read EXCEPT ![k] = "value"]
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, foldInput, filterInput, compacted, shadowed, reverseRead>>

\* What a read of key k hands back AFTER the reopen replayed the manifest. The
\* read resolves through the version replay built, so it can reach the record
\* only if replay named the file the pointer names: a record whose file the
\* replayed version does not name cannot be opened, and the read fails. The
\* mutant "ReplayForgetsFiles" leaves exactly that version, so a read after it
\* is the step that turns a forgotten file into a caller's error rather than a
\* fact about a set nothing reads.
PostReplayOf(k) ==
  \* An error, when the pointer names a file the replayed version does not,
  CASE \E p \in pointers : p[1] \notin replayFiles -> "error"
  \* the pointer's bytes, when the resolve is skipped for a separated value,
    [] Mutant = "ReadLeaksPointer" -> "pointer"
  \* and the value itself in every other case.
    [] OTHER -> "value"

\* A caller reads key k back after the reopen. In the code: any read through
\* the version RegolithEngine::open built; the record is reachable only through
\* the blob files replay added (src/engine/manifest.rs, src/engine/blob/resolve.rs).
ReadAfterReplay(k) ==
  \* When: the power cut has happened and the reopen has replayed the manifest,
  /\ replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* whose value was separated into a blob file,
  /\ k \in separated
  \* and the read is the caller's own: whatever a read before the cut handed
  \* back, this one goes through the version the reopen built.
  /\ read' = [read EXCEPT ![k] = PostReplayOf(k)]
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, foldInput, filterInput, compacted, shadowed, reverseRead>>

\* A compaction writes an older version of key k under a newer one, so the
\* older body is now shadowed: only a scan that walks back over it ever sees it,
\* and no reader is entitled to its value. In the code: compaction keeps each
\* key's versions in order in the output table (src/engine/compaction.rs), and a
\* reverse scan's group holds both (src/engine/iterator.rs,
\* materialize_prev_visible).
CompactShadowed(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* whose value has been written, either way, so there is a version to shadow,
  /\ k \in separated \cup inlineBody
  \* and no older version of it has been put under a newer one yet.
  /\ k \notin shadowed
  \* Its older version is shadowed now.
  /\ shadowed' = shadowed \cup {k}
  \* Nothing else changes: the versions themselves are what the compaction
  \* copied and the entry's type comes with them.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, read, foldInput, filterInput, compacted, reverseRead>>

\* What a reverse scan of key k hands back while stepping over its shadowed
\* version. In the design the scan collects the group's raw bodies and resolves
\* only the version it returns, so a shadowed version's blob is never read: a
\* damaged record under a key whose newest version is inline is not an error,
\* it is a body nobody asks for. The mutants are the two ways that goes wrong.
\* "ReadShadowedVersion" resolves the shadowed version too and hands back what
\* that record says, so a scan of a live key reports the dead version's bytes;
\* "ResolveByLength" is the shared mutant: it tells a body by its width, so an
\* inline body of the pointer's own width under a shadowed version fails the
\* pointer's checksum.
ReverseOf(k) ==
  \* The shadowed version's own bytes, when the scan resolves it,
  CASE Mutant = "ReadShadowedVersion" /\ k \in shadowed /\ k \in separated
         -> "pointer"
  \* a corruption error, when a body is told apart by its length,
    [] Mutant = "ResolveByLength" /\ k \in shadowed /\ k \in inlineBody
         -> "error"
  \* and the version the scan returns otherwise.
    [] OTHER -> "value"

\* A reverse scan walks back over key k's versions and returns the newest. In
\* the code: Iterator::prev and materialize_prev_visible, which resolve the
\* terminator of the group it built and nothing else (src/engine/iterator.rs).
ReadReverse(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* with an older version under a newer one,
  /\ k \in shadowed
  \* its value having been written, either way,
  /\ k \in separated \cup inlineBody
  \* and no reverse scan has returned it yet.
  /\ reverseRead[k] = "unread"
  \* The scan is handed what ReverseOf says.
  /\ reverseRead' = [reverseRead EXCEPT ![k] = ReverseOf(k)]
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, read, foldInput, filterInput, compacted, shadowed>>

\* A merge operand over key k is folded onto the base the chain found. In the
\* design the chain resolves a blob-index base before the operator sees
\* anything, so the operator is handed bytes (src/engine/mod.rs, the chain
\* rewrite; src/engine/iterator.rs). The mutant "FoldPointer" folds the
\* pointer's own bytes, which the operator then treats as the value.
MergeInto(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* whose chain has not been folded yet.
  /\ foldInput[k] = "unread"
  \* The operator is handed the base's bytes, unless the mutant hands it a
  \* pointer's.
  /\ foldInput' = [foldInput EXCEPT ![k] =
       IF Mutant = "FoldPointer" /\ k \in separated THEN "pointer" ELSE "value"]
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, read, filterInput, compacted, shadowed, reverseRead>>

\* A compaction filter judges key k's entry and decides whether to keep it, and
\* the compaction writes the entry it kept into an output table. In the design a
\* blob-index entry's blob is read before the filter is called, so the filter
\* judges the value the caller wrote (src/engine/compaction/stripes.rs, and the
\* TTL filter that has to expire a large value, src/ttl.rs). The mutant
\* "FilterSeesPointer" calls it with the pointer's 29 bytes; the mutant
\* "SkipFilter" is CompactUnfiltered below, which writes the entry with no
\* call at all.
Filter(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* whose entry a filter has not judged yet.
  /\ filterInput[k] = "unread"
  \* and the compaction is not the mutant that skips the filter.
  /\ Mutant # "SkipFilter"
  \* The filter is handed the value's bytes, unless the mutant hands it a
  \* pointer's.
  /\ filterInput' = [filterInput EXCEPT ![k] =
       IF Mutant = "FilterSeesPointer" /\ k \in separated THEN "pointer" ELSE "value"]
  \* The entry it kept is written into the compaction's output table.
  /\ compacted' = compacted \cup {k}
  \* Nothing else changes.
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, read, foldInput, shadowed, reverseRead>>

\* The mutant "SkipFilter": the compaction writes key k's entry into its output
\* table without calling the filter on it at all. In the code that is the
\* filter's early return for a blob-index entry (src/engine/compaction/stripes.rs,
\* the `continue` a pointer short-circuits), which is the bug the fourteenth
\* guard's other half is about: a filter that is never called cannot be seen to
\* be handed the wrong bytes, so FilterNeverSeesPointer would hold while every
\* separated value escapes it. The design has no such step.
CompactUnfiltered(k) ==
  \* When: no power cut has happened yet,
  /\ ~replayed
  \* and k is a key of this run,
  /\ k \in Keys
  \* and this is the mutant that skips the filter,
  /\ Mutant = "SkipFilter"
  \* and a filter has not judged it, which is the point,
  /\ filterInput[k] = "unread"
  \* and the compaction has not written its entry yet.
  /\ k \notin compacted
  \* Its entry is written all the same.
  /\ compacted' = compacted \cup {k}
  \* Nothing else changes; in particular filterInput stays "unread".
  /\ UNCHANGED <<onDisk, pointers, inline, manifest, live, snapFiles, compacting,
                 replayFiles, swept, dirDurable, replayed, separated, inlineBody,
                 mixed, read, foldInput, filterInput, shadowed, reverseRead>>


\* Every step the system can take.
Next ==
  \* A value is appended to a blob file,
  \/ \E f \in Files : AppendValue(f)
  \* or the directory entry naming one is made durable,
  \/ \E f \in Files : DurableDirEntry(f)
  \* or a sealed file is published,
  \/ \E f \in Files : PublishFile(f)
  \* or a pointer to a record in one becomes durable,
  \/ \E f \in Files : WritePointer(f)
  \* or a body stays in the table itself,
  \/ \E k \in Keys : WriteInline(k)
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
  \* or a compaction puts it beside a pointer,
  \/ \E k \in Keys : CompactMixed(k)
  \* or a caller reads a key's value back,
  \/ \E k \in Keys : ReadValue(k)
  \* or a caller reads a key a range delete hides,
  \/ \E k \in Keys : ReadHidden(k)
  \* or a merge operand is folded onto its base,
  \/ \E k \in Keys : MergeInto(k)
  \* or a compaction filter judges an entry,
  \/ \E k \in Keys : Filter(k)
  \* or the mutant's compaction writes one with no filter call at all,
  \/ \E k \in Keys : CompactUnfiltered(k)
  \* or an older version of a key is put under a newer one,
  \/ \E k \in Keys : CompactShadowed(k)
  \* or a reverse scan returns a key with a shadowed version,
  \/ \E k \in Keys : ReadReverse(k)
  \* or the manifest is rewritten from an image of the live files,
  \/ RewriteManifest
  \* or a cache-only read of a separated key answers, parking if it must,
  \/ \E k \in Keys : CacheRead(k)
  \* A cache-only question for a value's length waits the same way.
  \/ \E k \in Keys : CacheLength(k)
  \* or the owner's poll reads the record a parked call waits on and lands it,
  \/ \E k \in Keys : QueueLoad(k)
  \* or a caller reads a separated key back through the replayed version,
  \/ \E k \in Keys : ReadAfterReplay(k)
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
  \* A pointer entry names a blob file of this run and carries one of the two
  \* value types an entry may have.
  /\ \A p \in pointers : p[1] \in Files /\ p[2] \in Types
  \* An inline entry is under a key of this run and carries one of those types.
  /\ \A e \in inline : e[1] \in Keys /\ e[2] \in Types
  \* Every file the manifest names is one of this run's.
  /\ manifest \subseteq Files
  \* Every file the open version names is one of this run's.
  /\ live \subseteq Files
  \* Every file a compaction reads is one of this run's.
  /\ compacting \subseteq Files
  \* Every file the replayed version names is one of this run's.
  /\ replayFiles \subseteq Files
  \* Every snapshot names a set of this run's blob files.
  /\ \A s \in Snaps : snapFiles[s] \subseteq Files
  \* The directory the walk saw holds only blob files of this run.
  /\ swept \subseteq Files
  \* Every file whose name is durable is a blob file of this run.
  /\ dirDurable \subseteq Files
  \* A yes or a no.
  /\ replayed \in BOOLEAN
  \* Every separated key is a key of this run.
  /\ separated \subseteq Keys
  \* Every key whose body is the pointer's width is a key of this run.
  /\ inlineBody \subseteq Keys
  \* Every key a compaction put beside a pointer is a key of this run.
  /\ mixed \subseteq Keys
  \* A read reports one of the four things any read reports, or - under
  \* CacheOnly - the two more only it can: that it parked the caller on the
  \* record, or, the bug, that it read the record off the device itself. A
  \* read of a key under a range delete says the key is absent, or, the bug,
  \* that it read the dead value's record first. Every key of the run has been
  \* handed one of those eight.
  /\ \A k \in Keys : read[k] \in ReadAnswers
  \* A fold was handed a value, a pointer's bytes, or nothing yet.
  /\ \A k \in Keys : foldInput[k] \in {"unread", "value", "pointer"}
  \* A filter judged a value, a pointer's bytes, or nothing yet.
  /\ \A k \in Keys : filterInput[k] \in {"unread", "value", "pointer"}
  \* Every key a compaction wrote is a key of this run.
  /\ compacted \subseteq Keys
  \* Every key with a shadowed version is a key of this run.
  /\ shadowed \subseteq Keys
  \* A reverse scan reports one of the four things a read can report.
  /\ \A k \in Keys : reverseRead[k] \in {"unread", "value", "pointer", "error"}

\* THE FIRST GUARD, and the point of this change: a table entry that points
\* into a blob file carries the blob-index value type, so a reader knows the
\* body is an address without measuring it. Example ruled out: a 29-byte
\* caller value and a 29-byte pointer are told apart by a length test, and the
\* read side hands the caller a record offset as its own bytes. The program
\* needs this because `VALUE_TYPE_BLOB_INDEX` is the only mark a separated
\* entry carries (src/engine/internal_key.rs): the flush re-encodes the key it
\* writes under it (src/engine/flush.rs) and nothing else in the entry
\* says "this is a pointer". A build before the type wrote the pointer as a
\* plain value, which is the mutant UntaggedPointer.
PointerIsTagged ==
  \* Every durable pointer entry carries the blob-index type.
  \A p \in pointers : p[2] = "blobindex"

\* THE SECOND GUARD. An inline body never carries the blob-index type,
\* however long it is. Example ruled out: a caller stores a 29-byte value, a
\* length test decides it must be a pointer, and the read side looks its bytes
\* up in a blob file that has no such record. The program needs this because
\* the body's length says nothing about what the body is: the flush's other
\* arm copies the key unchanged, so the type the memtable gave the entry, a
\* value or an operand, is what a reader sees (src/engine/flush.rs).
InlineNeverTagged ==
  \* No durable entry whose body is the value itself carries that type.
  \A e \in inline : e[2] # "blobindex"

\* THE THIRD GUARD. A durable pointer names bytes that are on the disk, so a
\* reopen can read the value back. Example ruled out: the edit batch carrying a
\* pointer to a record in blob file 1 becomes durable while file 1 holds
\* nothing, and a power cut leaves a key whose value is gone. The program needs
\* this because the pointer is the only record of where the value is, and the
\* bytes it names cannot be reconstructed.
PointerHasBytes ==
  \* Every blob file a durable table entry points into has its bytes on disk.
  \A f \in PointedFiles : f \in onDisk

\* THE FOURTH GUARD. A durable pointer names a file the manifest names, so the
\* version a reopen builds from that manifest can reach it. Example ruled out:
\* a table holding a pointer to a record in blob file 1 becomes durable while no
\* record names file 1: the reopen does not open it, and every value in it reads
\* as corruption. The program needs this because the flush mints the pointer and
\* names the file in one edit batch (src/engine/flush.rs), so the two
\* are durable together or not at all.
PointersArePublished ==
  \* Every blob file a durable table entry points into is one the manifest names,
  /\ PointedFiles \subseteq manifest
  \* and, once the reopen has replayed that manifest, one the version replay
  \* builds names too. The second conjunct is the one the omitted-publication
  \* trace failed: a pointer whose file no record names leaves the reopen with
  \* nothing to open.
  /\ (~replayed \/ PointedFiles \subseteq replayFiles)

\* THE FIFTH GUARD. A live snapshot's version names only files the manifest
\* still names, so a reader that pinned a version keeps every value it can
\* reach. Example ruled out: a reader takes a snapshot naming blob file 1, the
\* collector drops file 1, the reader reads a key whose value is in it. The
\* program needs this because a snapshot is a promise about what a reader
\* sees, and a file removed under it breaks that promise.
SnapshotFilesKept ==
  \* Every blob file a live snapshot's version names is in the manifest.
  \A s \in Snaps : snapFiles[s] \subseteq manifest

\* THE SIXTH GUARD. Replaying the manifest restores every blob file it names,
\* so no pointer in a replayed table reads as corruption. Example ruled out:
\* the manifest names file 1, the reopen's version names nothing, and every
\* key whose value was separated becomes an error. This is Gap 1 of the stage
\* brief, and the fix is the replay loop that opens each file and adds it.
ReplayKeepsFiles ==
  \* Either no power cut has happened yet,
  \/ ~replayed
  \* or the replayed version names every blob file the manifest names.
  \/ replayFiles = manifest

\* THE SEVENTH GUARD. A running compaction reads only files the manifest names,
\* so the collector never takes a file out from under it. Example ruled out: a
\* compaction is copying records out of file 1 when the collector drops file
\* 1, and the compaction writes a pointer into a file the reopened database
\* does not have. This is Gap 2 of the stage brief, stated as the condition
\* the open-time sweep must respect.
NoGcDuringCompaction ==
  \* Every blob file a running compaction reads is in the manifest.
  \A f \in compacting : f \in manifest

\* THE EIGHTH GUARD. The open-time sweep removes only files the version the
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

\* THE NINTH GUARD, on the same sweep but on its other test: it removes only
\* files numbered BELOW the id the reopen hands out from. A file at or above
\* that id was never allocated by this database, or its AddBlobFile record was
\* lost, so the reopen must keep it rather than judge it unreferenced. Example
\* ruled out: a blob file numbered 3 sits on disk when the last recorded id is
\* 3, and the sweep unlinks it because no version names it, destroying a file
\* the manifest may simply have failed to record. The program needs this
\* because the id test is the sweep's only evidence that a file is this
\* database's to delete (src/engine/orphan_sweep.rs).
SweepKeepsForeignFiles ==
  \* Either no power cut has happened yet, so no sweep has run,
  \/ ~replayed
  \* or every file the walk saw at or above that id is still on disk.
  \/ { f \in swept : f >= NextFileId } \subseteq onDisk

\* THE TENTH GUARD. A file the manifest names has a durable directory entry,
\* so a reopen can find it at all: synced bytes are not reachable bytes. A
\* file's bytes can reach the disk while the directory entry that names it is
\* still in the OS cache, and a power cut then leaves the manifest naming a
\* file no directory holds. Example ruled out: blob file 1 is created, its
\* bytes are synced, the flush's batch naming it becomes durable, the power
\* fails, and the reopen refuses to open because blob file 1 is gone.
\* The program needs this because the entry is only made durable by a sync of
\* the `blobs` directory, which nothing but Separation::finish does
\* (src/engine/blob/separation.rs).
DirEntriesDurable ==
  \* Either no power cut has happened yet,
  \/ ~replayed
  \* or every blob file the manifest names still has its directory entry on
  \* the disk. Only the cut can lose one, and it loses only the entries that
  \* never reached the disk before it; the sweep runs after and cannot take an
  \* entry away.
  \/ manifest \subseteq dirDurable

\* THE ELEVENTH GUARD. A read of a separated value hands back the bytes the
\* value was written with, never the pointer that stood in for them. Example
\* ruled out: a caller reads a key whose value was separated, is handed 29
\* bytes of file number, offset and length, and writes them back, so the value
\* itself is gone. The program needs this because the pointer is the engine's
\* bookkeeping and no caller can tell it from data
\* (src/engine/blob/resolve.rs, which every read path goes through).
ReadReturnsValue ==
  \* No read of a separated value hands back the pointer's bytes.
  \A k \in separated : read[k] # "pointer"

\* THE TWELFTH GUARD. A caller's own value of the pointer's own width comes
\* back as itself, in whatever table it sits: alone, or beside a pointer a
\* compaction copied next to it. Example ruled out: a key holds a 29-byte
\* value written with separation off, a read tells it by its length, decodes
\* it as an address, its checksum does not cover it, and the key reports
\* corruption although it never held a pointer. The program needs this
\* because 29 bytes is a legal value length, so only the entry's type byte can
\* settle it (src/engine/internal_key.rs, VALUE_TYPE_BLOB_INDEX).
InlineStaysInline ==
  \* A caller's 29-byte value that has been read hands that value back, and one
  \* that has not been read yet is no evidence either way.
  \* (A read under a range delete hands back no value at all.)
  \A k \in inlineBody : read[k] \in {"unread", "value", "absent"}

\* THE THIRTEENTH GUARD. A merge operator is handed bytes, never a pointer, so
\* a chain whose base was separated folds onto the value. Example ruled out: a
\* key has a 5000-byte value in a blob file and an operand over it, the chain
\* hands the operator the 29 pointer bytes, and the operator appends them to
\* the operand: the value is replaced by bookkeeping. The program needs this
\* because the operator's result is what the tree keeps
\* (src/engine/mod.rs, the chain rewrite to VALUE_TYPE_VALUE).
MergeNeverFoldsPointer ==
  \* No fold was handed a pointer's bytes.
  \A k \in Keys : foldInput[k] # "pointer"

\* THE FOURTEENTH GUARD. A compaction filter judges the real value, never a
\* pointer, so a filter that expires or rewrites a value sees the bytes the
\* caller wrote. Example ruled out: a database with TTL turns separation on,
\* every large value is separated, the filter's early return skips each
\* pointer entry, and no large value ever expires while every small one does.
\* The program needs this because the filter's decision is what the compaction
\* writes (src/engine/compaction/stripes.rs, src/ttl.rs).
FilterNeverSeesPointer ==
  \* No filter judged a pointer's bytes.
  \A k \in Keys : filterInput[k] # "pointer"


\* The witness for the OTHER side of that boundary, which the guard must not
\* make vacuous: a file BELOW the id and named by no replayed version IS the
\* sweep's to remove (src/engine/orphan_sweep.rs). Stated as the claim
\* that the sweep never removes such a file, which the design's sweep breaks:
\* AppendValue(2), Replay, SweepFile(2) with NextFileId = 3. A sweep that
\* simply kept everything would pass SweepKeepsForeignFiles and fail this.
NeverRemovesBelowBound ==
  \* Either no power cut has happened yet, so no sweep has run,
  \/ ~replayed
  \* or every file the walk saw is out of bounds, named, or still on disk.
  \/ \A f \in swept : f >= NextFileId \/ f \in replayFiles \/ f \in onDisk



\* THE FILTER'S OTHER HALF, the guard that keeps the fourteenth from being
\* vacuous. A compaction may not finish with a separated entry it wrote left
\* unjudged, so every pointer that reached an output table was handed to the
\* filter first. Example ruled out: a compaction's filter returns early for
\* every blob-index entry, so no separated value is ever expired and
\* FilterNeverSeesPointer holds while the filter never ran at all. The program
\* needs this because the guard is only worth having if it is a statement about
\* a filter call that happened (src/engine/compaction/stripes.rs).
FilterJudgedCompacted ==
  \* Every separated entry written into an output table has been judged,
  \* and, once the compaction that wrote it has finished, judged as its value:
  \* a finished compaction leaves no pointer entry unjudged.
  \A k \in compacted \cap separated :
        \* Its filter saw it, whatever the filter was handed.
        filterInput[k] # "unread"
        \* And once the compaction is over, saw it as the value itself.
        /\ (compacting = {} => filterInput[k] = "value")

\* THE MANIFEST REWRITE. The records on disk name exactly the blob files the open
\* version names, after a rewrite as after an append. Example ruled out: a file is
\* still named by the version, because a snapshot reads it, but no table points
\* into it any more; a rewrite that lists only the files tables point into leaves
\* it out, the next open sweeps it as an orphan, and nothing that looks at
\* pointers notices. The program needs this because the image is built from the
\* version in memory and replaces every record there was
\* (VersionSet::compact_manifest, src/engine/manifest.rs).
RewriteKeepsFiles ==
  \* Until the power cut, what is written and what is open name the same files.
  ~replayed => manifest = live

\* THE REVERSE SCAN. A reverse scan hands back the newest version's value and
\* never reads a shadowed version's record, so a scan of a live key cannot
\* report the dead version's bytes, nor an error from a record nobody asked
\* for. Example ruled out: a key's newest version is a small inline value and
\* an older version holds a blob pointer whose record was damaged by a torn
\* write, and the scan resolves the old body on its way past and reports
\* corruption for a key whose value is fine. The program needs this because the
\* group the scan builds holds several versions and only one is the answer
\* (src/engine/iterator.rs, materialize_prev_visible).
ReverseReturnsNewest ==
  \* No reverse scan handed back a shadowed version's pointer bytes, and none
  \* reported an error for a version it was not asked about.
  \A k \in shadowed : reverseRead[k] # "pointer" /\ reverseRead[k] # "error"

\* THE FIFTEENTH GUARD. A cache-only read never reads the device itself: under
\* ReadMode::CacheOnly a miss is queued as a unit on the caller's IoQueue, the
\* call is handed WouldBlock::Io, and the retry after the owner's poll finds the
\* bytes landed, exactly as a table block's miss does. Example ruled out: a
\* thread-per-core server runs reads under CacheOnly so that no thread ever
\* blocks on the device, a separated value's record is cold, and the get calls
\* read_exact_at on the caller's own thread: that one thread stalls the core it
\* drives. The program needs this because the record is device bytes like a
\* table block and the queue is the only thing that may fetch either
\* (src/engine/blob/file.rs, BlobReader::read -> read_queued, and
\* src/engine/io/mod.rs).
CacheOnlyReadsNothing ==
  \* No cache-only read read a record off the device on the caller's thread.
  \A k \in Keys : read[k] # "device"

\* THE SIXTEENTH GUARD. A read after the reopen finds every separated value,
\* so replay naming every file the manifest names is not a fact about a set but
\* a promise a caller can observe. Example ruled out: the manifest names blob
\* file 1, replay opens nothing, every table still holds its pointers, and
\* every read of a separated key reports corruption although the file is on
\* disk and named. The program needs this because the version the open builds
\* is the only handle a read has on a record (src/engine/manifest.rs, replay).
ReplayReadSucceeds ==
  \* No read of a separated value reports corruption: the entry the read found
  \* points into a file the version it read through names, before the cut and
  \* after it.
  \A k \in separated : read[k] # "error"

\* THE SEVENTEENTH GUARD. A read never fetches the record of a value a range
\* delete hides. Example ruled out: a range of large values is deleted, one of
\* their records is damaged, and reading that deleted key reports corruption
\* instead of saying the key is not there. The program needs this because a
\* body is resolved only once the entry is known to be visible
\* (src/engine/mod.rs).
HiddenNeverRead ==
  \* No read fetched a hidden value's record.
  \A k \in Keys : read[k] # "deadRead"

====
