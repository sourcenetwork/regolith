---- MODULE BlobReclaim ----
\* THE STORY, for a reader who has never seen the code.
\* A database keeps its large values in blob files, and a table holds a
\* 29-byte pointer into one of them instead of the value. A blob file is a
\* member of the version exactly as a table is: the version names the files it
\* may read, the manifest is the durable record of which are live, and a
\* reader holds a version. When no table of the newest version points into a
\* blob file any more, VersionSet::apply (src/engine/manifest.rs) drops it:
\* the version stops naming it, a RemoveBlobFile record joins the same
\* manifest batch as the edit that dropped the last pointer, and only after
\* that batch is synced is the file removed from the disk.
\*
\* Tiny example of the first mistake. A compaction rewrites the last table
\* pointing into blob file 1, so the new version names no file 1. The removal
\* batch is written but not synced, and the file is unlinked anyway. The power
\* fails. The replayed manifest still names file 1, the tables it kept still
\* point into it, and the bytes are gone: the key exists and its value reads
\* as corruption. The design syncs the batch first, so the reopen names no
\* file 1 and the sweep finds the file by its silence about it.
\*
\* Tiny example of the second. A compaction drops a table and adds its output
\* in one batch, and the output happens to hold no pointer into blob file 1,
\* so a collector that checked only "did the batch mention file 1" would drop
\* it while another table of the same version still points into it. The
\* design collects the blob ids from every table of the NEW version and drops
\* only a file absent from that set.
\*
\* Tiny example of the third. A reader pinned a version naming blob file 1,
\* the collector synced the removal and unlinked the file, and the reader
\* reads a key whose value was in it. The design removes the file through the
\* environment (Env::remove_file), which renames it aside to a grave while
\* any handle holds it and lets the last handle unlink the grave
\* (src/env/open_file_limit/mod.rs), so the reader's own BlobReader keeps the
\* bytes reachable until it goes.
\*
\* THE FILES. src/engine/manifest.rs holds Version::blob_files, the
\* AddBlobFile/RemoveBlobFile records and VersionSet::apply; src/env/
\* open_file_limit/mod.rs holds retire_path and release_entry, the grave
\* rename and its unlink; src/engine/orphan_sweep.rs holds the open-time sweep
\* that removes a file the replayed manifest does not name.
\*
\* THE THREE GUARDS, and the invariant each protects.
\*   VersionNamesPointed  every blob file a live table points into is named by
\*                        the version that holds the table, so a read resolves
\*                        its pointer instead of reporting corruption. RED
\*                        NoPointedCheck drops a file a table still points
\*                        into.
\*   ReplayNamesOnDisk    every blob file the replayed manifest names is on
\*                        disk under its own name, so the reopen opens it. RED
\*                        UnlinkBeforeDurable unlinks a file whose removal
\*                        record was not synced, and a crash then keeps the
\*                        name while the bytes are already a grave.
\*   PinnedVersionReads   a reader's pinned version still has the bytes of
\*                        every file it names: the file is at its own name or
\*                        at its grave. RED UnlinkDirect unlinks the file
\*                        rather than renaming it aside, taking the bytes out
\*                        from under the reader.
\*
\* THE CONFIGURATIONS, and what each shows.
\*   MC_BlobReclaim_Green                    every guard holds.
\*   MC_BlobReclaim_Red_UnlinkBeforeDurable  ReplayNamesOnDisk fails.
\*   MC_BlobReclaim_Red_NoPointedCheck       VersionNamesPointed fails.
\*   MC_BlobReclaim_Red_UnlinkDirect         PinnedVersionReads fails.
\*
\* A compaction is not modelled here: what it may read is NoGcDuringCompaction
\* in ValueSeparation.tla, and this module takes the pointers as the version's
\* tables having them or not.
EXTENDS Naturals

\* The knobs of a run. Each configuration file (MC_BlobReclaim_*.cfg) gives
\* them values.
CONSTANTS
  \* The blob files this run may create, each named by its number. In the
  \* code: the numbers BlobWriter::create_in is created with and the `.blob`
  \* names in the blob directory (blob_filename, src/engine/blob/mod.rs). One
  \* file is enough: each guard below names one file the collector must keep
  \* or must remove.
  Files,
  \* The planted bug under test: the design ("none") or one of the three.
  Mutant
\* Only the calibrated mutations are admitted.
ASSUME Mutant \in {"none", "UnlinkBeforeDurable", "NoPointedCheck", "UnlinkDirect"}

\* Where each blob file's bytes sit right now: not written yet ("absent"), at
\* its own name, at the grave a removal renamed it to, or unlinked ("gone").
\* In the code: env::open_file_limit::PathEntry, whose `names` move to the
\* grave in retire_path and whose last handle unlinks it in release_entry
\* (src/env/open_file_limit/mod.rs).
VARIABLE place
\* The blob files the manifest's durable records name, which is what a reopen
\* replays. In the code: the AddBlobFile/RemoveBlobFile records
\* VersionSet::open_with_policy reads, src/engine/manifest.rs.
VARIABLE named
\* Removals written into a manifest batch but not yet synced, which a crash
\* therefore drops. In the code: the records VersionSet::apply builds, writes
\* and syncs before it publishes the version, src/engine/manifest.rs.
VARIABLE written
\* The blob files the published version names. In the code:
\* Version::blob_files, src/engine/manifest.rs.
VARIABLE version
\* Which blob files a table of the published version points into. In the code:
\* the blob ids VersionSet::apply collects from every table of the new
\* version, src/engine/manifest.rs.
VARIABLE pointed
\* The blob files a reader's pinned version names. In the code: the
\* Arc<Version> a reader holds and its Arc<BlobReader>, whose environment
\* handle is what keeps the grave alive.
VARIABLE pinned
\* Whether a crash has happened and the reopen over the replayed manifest
\* has returned. In the code: RegolithEngine::open having returned.
VARIABLE replayed

\* The complete model state.
vars == <<place, named, written, version, pointed, pinned, replayed>>

\* The blob files whose bytes sit at their own name, which is the only place a
\* reopen can open one from.
Live == {f \in Files : place[f] = "live"}

\* Nothing has been written yet: no file on disk, no name recorded, no reader.
Init ==
  \* Every blob file is absent.
  /\ place = [f \in Files |-> "absent"]
  \* The manifest's records name nothing.
  /\ named = {}
  \* No removal is written and unsynced.
  /\ written = {}
  \* The published version names nothing.
  /\ version = {}
  \* No table points into a blob file.
  /\ pointed = {}
  \* No reader holds a version.
  /\ pinned = {}
  \* No crash has happened.
  /\ replayed = FALSE

\* A flush writes blob file f and the table that points into it: the bytes and
\* the directory entry are synced and the AddBlobFile record and the table
\* land in one manifest batch. In the code: BlobWriter::create_in and append
\* (src/engine/blob/write.rs), Separation::finish
\* (src/engine/blob/separation.rs), and the flush's edit batch
\* (src/engine/flush.rs).
Append(f) ==
  \* When: no crash has happened,
  /\ ~replayed
  \* and f has not been written yet.
  /\ place[f] = "absent"
  \* f's bytes are at its own name.
  /\ place' = [place EXCEPT ![f] = "live"]
  \* The manifest names f.
  /\ named' = named \cup {f}
  \* The published version names f.
  /\ version' = version \cup {f}
  \* and the table the flush wrote points into it.
  /\ pointed' = pointed \cup {f}
  \* Nothing else changes: no removal was written, no reader pinned anything,
  \* and no crash has happened.
  /\ UNCHANGED <<written, pinned, replayed>>

\* A reader pins the version it reads at. In the code: Db::snapshot and the
\* Arc<Version> in a ReadView a read or scan holds, src/engine/read_view.rs.
TakeSnapshot ==
  \* When: no crash has happened
  /\ ~replayed
  \* and no reader holds a version yet.
  /\ pinned = {}
  \* The reader's version names what the published one names.
  /\ pinned' = version
  \* Nothing else changes.
  /\ UNCHANGED <<place, named, written, version, pointed, replayed>>

\* The reader lets its version go. In the code: reading the pinned version
\* out of scope or dropping its snapshot, which drops the Arc<BlobReader>s
\* and the environment handles they hold.
DropSnapshot ==
  \* When: no crash has happened
  /\ ~replayed
  \* and a reader holds a version.
  /\ pinned # {}
  \* It names nothing now.
  /\ pinned' = {}
  \* Nothing else changes.
  /\ UNCHANGED <<place, named, written, version, pointed, replayed>>

\* A compaction rewrites the last table pointing into blob file f and writes an
\* output holding no pointer into it, so no table of the version points into f
\* any more. In the code: the new version's table metas, whose blob ids
\* VersionSet::apply collects (src/engine/manifest.rs).
CompactAway(f) ==
  \* When: no crash has happened
  /\ ~replayed
  \* and a table of the published version points into f.
  /\ f \in pointed
  \* No table points into it now.
  /\ pointed' = pointed \ {f}
  \* Nothing else changes: the file is still named, on disk and in the version
  \* until the removal batch lands.
  /\ UNCHANGED <<place, named, written, version, pinned, replayed>>

\* A removal record for blob file f is written into a manifest batch that
\* nothing has synced yet. In the code: VersionSet::apply building the batch's
\* records, src/engine/manifest.rs.
WriteRemoval(f) ==
  \* When: no crash has happened,
  /\ ~replayed
  \* the published version names f,
  /\ f \in version
  \* no removal of it is written already,
  /\ f \notin written
  \* and no table of that version points into it. This last conjunct is the
  \* collector's own test, the blob ids VersionSet::apply collects from every
  \* table of the new version. The mutant "NoPointedCheck" drops it.
  /\ (Mutant = "NoPointedCheck" \/ f \notin pointed)
  \* The removal is written and unsynced.
  /\ written' = written \cup {f}
  \* Nothing else changes: not the version, not the manifest's durable
  \* records, not the disk.
  /\ UNCHANGED <<place, named, version, pointed, pinned, replayed>>

\* The manifest batch carrying the removal of f is synced, and the version that
\* no longer names f is published. In the code: the write_all and sync_all of
\* VersionSet::apply followed by `self.current = Arc::new(version)`,
\* src/engine/manifest.rs.
SyncRemoval(f) ==
  \* When: no crash has happened
  /\ ~replayed
  \* and the removal of f is written and unsynced.
  /\ f \in written
  \* It is durable now.
  /\ written' = written \ {f}
  \* The manifest's durable records stop naming f.
  /\ named' = named \ {f}
  \* and the published version stops naming it.
  /\ version' = version \ {f}
  \* Nothing else changes: the bytes are still on the disk.
  /\ UNCHANGED <<place, pointed, pinned, replayed>>

\* The unlisted blob file is removed from the disk. In the code: the
\* remove_file_if_exists call VersionSet::apply makes after the batch, into the
\* blob directory, src/engine/manifest.rs.
Unlink(f) ==
  \* When: no crash has happened,
  /\ ~replayed
  \* f's bytes are still at their own name,
  /\ place[f] = "live"
  \* and its removal is durable. The mutant "UnlinkBeforeDurable" unlinks while
  \* the removal is only written, which a crash then drops.
  /\ (Mutant = "UnlinkBeforeDurable" \/ (f \notin named /\ f \notin written))
  \* While a version or a reader holds a handle on the file, the removal
  \* renames it aside to a grave and the last handle unlinks it later: that is
  \* Env::remove_file through OpenFileLimit::retire_path
  \* (src/env/open_file_limit/mod.rs). The mutant "UnlinkDirect" unlinks the
  \* bytes under the holder.
  /\ place' = [place EXCEPT ![f] =
       IF (f \in version \/ f \in pinned) /\ Mutant # "UnlinkDirect"
         THEN "grave"
         ELSE "gone"]
  \* Nothing else changes: neither the manifest nor the version names a file
  \* its removal has left behind.
  /\ UNCHANGED <<named, written, version, pointed, pinned, replayed>>

\* The last handle on the grave of blob file f goes, so the grave is unlinked.
\* In the code: Shared::release_entry, called from Record::drop when the last
\* handle of the doomed path goes, src/env/open_file_limit/mod.rs.
DropGrave(f) ==
  \* When: no crash has happened,
  /\ ~replayed
  \* f sits at its grave,
  /\ place[f] = "grave"
  \* no version names it, so no BlobReader of it is held,
  /\ f \notin version
  \* and no reader's version names it either.
  /\ f \notin pinned
  \* The bytes go.
  /\ place' = [place EXCEPT ![f] = "gone"]
  \* Nothing else changes.
  /\ UNCHANGED <<named, written, version, pointed, pinned, replayed>>

\* The power fails and the reopen replays the manifest. In the code: the
\* records VersionSet::open_with_policy reads (src/engine/manifest.rs) and the
\* sweep that follows it (orphan_sweep::sweep_unreferenced_blob_files).
Crash ==
  \* When: no crash has happened yet.
  /\ ~replayed
  \* The removals that were never synced are lost.
  /\ written' = {}
  \* The published version is the one the replayed manifest builds.
  /\ version' = named
  \* No reader held a version across the crash.
  /\ pinned' = {}
  \* The reopen has returned.
  /\ replayed' = TRUE
  \* The disk is what it was.
  /\ UNCHANGED <<place, named, pointed>>

\* Any step of the program may be next: a flush, a reader pinning or letting
\* go, a compaction dropping the last pointer, a removal written, synced and
\* unlinked, a grave unlinked, or a crash and its reopen.
Next ==
  \* A flush writes a blob file and the table pointing into it.
  \/ \E f \in Files : Append(f)
  \* A reader pins the version it reads at.
  \/ TakeSnapshot
  \* The reader lets its version go.
  \/ DropSnapshot
  \* A compaction drops the last pointer into a blob file.
  \/ \E f \in Files : CompactAway(f)
  \* The collector writes the removal of a blob file into a batch.
  \/ \E f \in Files : WriteRemoval(f)
  \* The batch carrying a removal is synced.
  \/ \E f \in Files : SyncRemoval(f)
  \* An unlisted blob file is removed from the disk.
  \/ \E f \in Files : Unlink(f)
  \* The last handle on a grave goes, unlinking it.
  \/ \E f \in Files : DropGrave(f)
  \* The power fails and the reopen replays the manifest.
  \/ Crash

\* Steps happen in any interleaving, and a run that stops is fine: nothing
\* forces a crash or a reader to let go.
Spec == Init /\ [][Next]_vars

\* Every variable holds the kind of value its comment says.
TypeOK ==
  \* Each file sits at one of the four places, or was never written.
  /\ place \in [Files -> {"absent", "live", "grave", "gone"}]
  \* Each of these name sets holds blob files of this instance.
  /\ named \subseteq Files
  \* The removals written and unsynced.
  /\ written \subseteq Files
  \* The files the published version names.
  /\ version \subseteq Files
  \* The files its tables point into.
  /\ pointed \subseteq Files
  \* and the files a reader's version names.
  /\ pinned \subseteq Files
  \* and the reopened flag is a Boolean.
  /\ replayed \in BOOLEAN

\* THE FIRST GUARD. Every blob file a table of the published version points
\* into is one that version names, so a read of the pointer resolves the file
\* through the version that holds the table. Example ruled out: the collector
\* drops a file a surviving table still points into, and its key reads as
\* corruption. The mutant "NoPointedCheck" drops the collector's own test and
\* breaks this.
VersionNamesPointed ==
  \* Every pointed-into file is named by the published version.
  pointed \subseteq version

\* THE SECOND GUARD. Once the reopen has returned, every blob file the
\* replayed manifest names is on the disk under its own name, so the reopen
\* opened it and a read into it lands. Example ruled out: the file of a
\* removal that was never synced is unlinked, the crash drops the removal, and
\* the reopen names a file whose bytes were renamed aside to a grave no
\* reopen can find. The mutant "UnlinkBeforeDurable" unlinks before the sync
\* and breaks this.
ReplayNamesOnDisk ==
  \* Either no crash has happened yet, so nothing was replayed,
  \/ ~replayed
  \* or every file the replayed manifest names is at its own name.
  \/ named \subseteq Live

\* THE THIRD GUARD. A reader's pinned version still has the bytes of every
\* blob file it names: the file is at its own name, or at the grave the
\* removal renamed it to while a handle held it. Example ruled out: the
\* collector unlinks the file while a reader's BlobReader still names it, and
\* the reader's next value read fails. The mutant "UnlinkDirect" breaks this.
PinnedVersionReads ==
  \* Every file a reader's version names is present, live or at its grave.
  \A f \in pinned : place[f] \in {"live", "grave"}

====
