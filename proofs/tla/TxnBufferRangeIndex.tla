---- MODULE TxnBufferRangeIndex ----
\* ===========================================================================
\* THE STORY
\* ===========================================================================
\* A transaction buffers its uncommitted writes in a lock-free append-only
\* list (src/txn_buffer.rs). Point reads use a concurrent hash map (`spill`)
\* once the list outgrows `spill_at`, and follow per-key back-links for merge
\* chains. Range scans (`TxnCursor::fold` -> `TxnBuffer::chains_in_range`)
\* need all keys inside a contiguous range `[lo, hi]` without walking the
\* whole list on every scan.
\*
\* To stay lock-free and avoid blocking or raw-pointer index entries, range
\* scans lazily publish an immutable sorted key snapshot through kovan's
\* `AtomOption<RangeIndex<K>>` (src/txn_buffer/range_index.rs):
\*   - writers stay lock-free on the list and `spill`; they never touch
\*     `range_index`;
\*   - a scanner checks how many new entries sit past `covered`; when enough
\*     have gathered (or no snapshot exists yet), one thread takes the
\*     `range_rebuilding` flag with a compare-and-swap, walks only the new
\*     entries `order >= covered`, merges their keys with the previous
\*     snapshot's sorted runs, drops its own guard, publishes the new snapshot
\*     through `AtomOption::store_some` (retiring the old snapshot to kovan),
\*     stores `range_covered`, and releases `range_rebuilding`;
\*   - every scanner loads the snapshot through `AtomOption::load` (pinning an
\*     epoch guard so kovan cannot reclaim it while the scan reads it), copies
\*     matching `Arc<K>` handles out of the snapshot, drops the kovan guard,
\*     THEN walks the short unindexed tail `order >= covered` capturing a
\*     single head cutoff, deduplicates, and reads each matched key's chain
\*     one key at a time through `walk_chain_placed` (`spill`) capped at the
\*     sampled head cutoff;
\*   - an exclusive savepoint rollback (`truncate_into`, `&mut self`) runs
\*     with no concurrent writers or scanners; if the surviving length drops
\*     below `range_covered`, it clears `range_index` to `AtomOption::none()`
\*     so later writes reusing lower `order` numbers are never skipped as
\*     already covered.
\*
\* Tiny example. Keys 1 and 2 are pushed and linked into `spill` (orders 1, 2).
\* Scanner s1 builds snapshot #1 covering 2 entries (`keys = {1, 2}`) and
\* stores it in `atom`. Writer w1 pushes and links key 3 (order 3). Scanner s2
\* pins snapshot #1, reads `{1, 2}` and unpins, then walks the tail `order > 2`
\* (sees key 3), unions `{1, 2, 3}`, and reads each key's chain from `spill`
\* (allowing concurrent pushes and links between key reads). Meanwhile s1 can
\* publish snapshot #2 covering 3 entries, retiring #1; kovan reclaims #1 only
\* after s2 unpins its guard.
\*
\* What can go wrong, and what this model checks cannot happen:
\*   - a scanner misses a write that completed before the scan began
\*     (CompletedWritesSeen);
\*   - a scanner reads a snapshot after kovan has reclaimed it
\*     (NoUseAfterReclaim);
\*   - two concurrent builders overwrite a newer snapshot with an older one or
\*     leave `range_covered` out of sync with `atom`
\*     (IndexMonotone, CoveredMatchesAtom);
\*   - a scanner exposes an unlinked write inconsistent with `spill` chains
\*     (ScanAgreesWithSpill);
\*   - a scanner observes a write pushed past its sampled head cutoff
\*     (NoWritesPastCutoff);
\*   - a published snapshot omits a key from its covered prefix
\*     (SnapshotCoversPrefix).
\*
\* WHAT IS MODELLED, and the code each piece mirrors (src/ unless named):
\*   | Model                | Rust                                                 |
\*   |----------------------|------------------------------------------------------|
\*   | list                 | txn_buffer.rs:108 `head` list (1-indexed; order=i-1) |
\*   | list[i].linked       | txn_buffer.rs:290 `link` into `spill`                |
\*   | atom                 | txn_buffer.rs:136 `range_index` (`kovan::AtomOption`)|
\*   | rangeCovered         | txn_buffer.rs:140 `range_covered`                    |
\*   | rebuilding           | txn_buffer.rs:143 `range_rebuilding`                 |
\*   | scutoff              | txn_buffer.rs:781, :784 `cutoff_order`               |
\*   | snaps, retired,      | kovan epoch reclamation (`AtomOption::load`,         |
\*   | reclaimed, spin      | `AtomOption::store_some`, `reclaim::submit`)         |
\*   | Push, Link           | txn_buffer.rs:235 `insert` (`push`, then `link`)     |
\*   | StartRebuild,        | txn_buffer.rs:826 `maybe_rebuild_range_index`,       |
\*   | StoreAtom,           | range_index.rs:63 `RangeIndex::with_merged`,         |
\*   | StoreCovered         | txn_buffer.rs:865 `store_some`, :866 `range_covered` |
\*   | StartScan,           | txn_buffer.rs:744 `chains_in_range_indexed`,         |
\*   | ReadSnapAndTail,     | range_index.rs:85 `collect_matching_keys`,           |
\*   | ReadKey, FinishScan  | txn_buffer.rs:777 `drop(snapshot)`, :808 walk_chain  |
\*   | Truncate             | txn_buffer.rs:591 `truncate_into` (`&mut self`)      |
\*   | CompletedWritesSeen  | txn_buffer.rs:770..792 load snapshot then tail walk  |
\*   | NoUseAfterReclaim    | txn_buffer.rs:770..777 `AtomGuard` pinned for reads  |
\*   | IndexMonotone        | txn_buffer.rs:827 `range_rebuilding` CAS gate        |
\*   | CoveredMatchesAtom   | txn_buffer.rs:865..866 `store_some` + `range_covered`|
\*   | ScanAgreesWithSpill  | txn_buffer.rs:523, :808 `walk_chain_placed` (`spill`)|
\*   | NoWritesPastCutoff   | txn_buffer.rs:809 `if order > cutoff_order` skip     |
\*   | SnapshotCoversPrefix | txn_buffer.rs:619..623 rollback clear + :865 store   |
\*
\* WHAT IS LEFT OUT, and why that loses nothing:
\*   - Geometric splitting of `runs: Box<[Arc<[Arc<K>]>]>`. Binary-searching
\*     all runs yields the exact union of their keys; here each snapshot keeps
\*     that set directly, while `proofs/lean/Regolith/TxnBufferRangeIndex.lean`
\*     proves at every size that `withMerged` preserves strict sorting and the
\*     2x geometric run bound, `collectMatchingKeys` matches the exact union,
\*     and `inv_reachable` / `reachable_completed_writes_seen` hold across all
\*     `push`, `rebuild`, and `rollback` transitions.
\*   - The inline linear path (`chains_in_range_linear` when `len <= spill_at`
\*     or `!spill_seeded`, txn_buffer.rs:727, :870) and `drain_with` (:663,
\*     which resets the buffer to `Init`). This spec models the indexed
\*     `kovan::AtomOption` regime once `spill_seeded` holds.
\*   - Reverse scan order, `done` terminators, and internal per-key `older`
\*     back-link stepping inside pre-existing `walk_chain_placed` (:523).
\*     `ReadKey` steps one key at a time (allowing concurrent `Push`/`Link`
\*     between keys) while treating each pre-existing `walk_chain_placed`
\*     traversal as one step; `link`'s `order`-sorted splice is pinned by
\*     `txn_buffer::scan_tests` and reverse/terminator equivalence by
\*     `txn_buffer::range_tests`.
\*   - Builder pin mechanics (`NoUseAfterReclaim` checks kovan's scanner pin
\*     contract; the single builder copies `O(log U)` run handles and drops
\*     its `current` guard at :843 before cloning keys, sorting, or calling
\*     `store_some` and `reclaim::submit`).
\*
\* CONFIGURATIONS (each GREEN must pass, each RED must break the one
\* invariant it names):
\*   MC_TxnBufferRangeIndex_Green                 full concurrent protocol.
\*   MC_TxnBufferRangeIndex_Green_Rollback        savepoint rollbacks above,
\*                                                onto, below `covered` & to 0.
\*   MC_TxnBufferRangeIndex_Red_NoTailScan        skips tail past `covered`:
\*                                                CompletedWritesSeen breaks.
\*   MC_TxnBufferRangeIndex_Red_NoClearOnRollback rollback leaves stale atom:
\*                                                CompletedWritesSeen breaks.
\*   MC_TxnBufferRangeIndex_Red_NoPinReclaim      reclaims pinned snapshot:
\*                                                NoUseAfterReclaim breaks.
\*   MC_TxnBufferRangeIndex_Red_TwoBuilders       skips rebuilding CAS gate:
\*                                                IndexMonotone breaks.
\*   MC_TxnBufferRangeIndex_Red_BypassSpill       reads unlinked list node:
\*                                                ScanAgreesWithSpill breaks.
\*   MC_TxnBufferRangeIndex_Red_NoCutoff          drops head cutoff cap:
\*                                                NoWritesPastCutoff breaks.

\* Numbers, sequences, and finite sets.
EXTENDS Naturals, Sequences, FiniteSets

\* The fixed inputs of a configuration.
CONSTANTS
  \* Ordered key domain (integers, e.g. 1..2).
  Keys,
  \* Maximum total writes issued in a run.
  MaxWrites,
  \* Writer threads calling `insert`.
  Writers,
  \* Scanner threads calling `chains_in_range` and `maybe_rebuild_range_index`.
  Scanners,
  \* Entries past `covered` before another rebuild runs.
  RebuildDelta,
  \* Maximum snapshot allocations in a run.
  MaxSnaps,
  \* Maximum exclusive savepoint rollbacks in a run.
  MaxTruncates,
  \* "Green" for the real code, or the name of one planted bug.
  Mode

\* The bug modes this model understands.
ASSUME Mode \in {"Green", "NoTailScan", "NoClearOnRollback", "NoPinReclaim", "TwoBuilders", "BypassSpill", "NoCutoff"}
\* Key domain is a non-empty set of natural numbers.
ASSUME Keys \subseteq Nat /\ Keys # {}
\* Bounds are positive naturals.
ASSUME MaxWrites \in Nat /\ MaxWrites >= 1
\* Snapshot budget is positive.
ASSUME MaxSnaps \in Nat /\ MaxSnaps >= 1
\* Rebuild delta is at least 1.
ASSUME RebuildDelta \in Nat /\ RebuildDelta >= 1
\* Truncation budget is a natural number.
ASSUME MaxTruncates \in Nat

\* Snapshot IDs that can ever be allocated.
SnapIds == 1..MaxSnaps
\* Write IDs that can ever be issued.
WriteIds == 1..MaxWrites
\* Empty snapshot placeholder for unused slots.
EmptySnap == [covered |-> 0, keys |-> {}]

\* The state that changes from step to step.
VARIABLES
  \* Sequence of buffered entries; entry i has Rust order i - 1.
  list,
  \* Next write ID to assign.
  nextId,
  \* Write IDs whose `insert` (both push and link) completed and survive.
  completed,
  \* Published snapshots by ID: [covered |-> Nat, keys |-> SUBSET Keys].
  snaps,
  \* Next snapshot ID to allocate.
  nextSnap,
  \* Current snapshot ID in `kovan::AtomOption` (0 means None).
  atom,
  \* `range_covered` mirror on `TxnBuffer`.
  rangeCovered,
  \* `range_rebuilding` single-builder flag.
  rebuilding,
  \* Retired snapshot IDs awaiting kovan reclamation.
  retired,
  \* Reclaimed snapshot IDs already freed by kovan.
  reclaimed,
  \* Ghost: highest `covered` published since the last rollback clear.
  highCovered,
  \* Ghost: TRUE if a rebuild ever published a smaller `covered` than `highCovered`.
  regressed,
  \* How many exclusive rollbacks have occurred.
  truncates,
  \* Writer phase: "idle" or "pushed" (between `push` and `link`).
  wstate,
  \* Writer's 1-based position in `list` while in "pushed".
  wpos,
  \* Scanner phase: "idle", "building", "publishing", "pinned", or "reading".
  sstate,
  \* Kovan epoch guard: snapshot ID pinned by scanner s (0 if unpinned).
  spin,
  \* Builder's staged covered count while in "building" or "publishing".
  sbCovered,
  \* Builder's staged key set while in "building".
  sbKeys,
  \* Scanner's query lower bound (0 when idle).
  slo,
  \* Scanner's query upper bound (0 when idle).
  shi,
  \* Scanner's sampled head cutoff length (`cutoff_order + 1` in Rust).
  scutoff,
  \* Ghost: surviving completed write IDs in `[slo, shi]` at scan start.
  sreq,
  \* Remaining matched keys whose `spill` chains the scanner has yet to read.
  srem,
  \* Write IDs accumulated across per-key chain reads in this scan.
  sobserved,
  \* Ghost: TRUE if any completed scan missed a write in `sreq`.
  smissed,
  \* Ghost: TRUE if scanner dereferenced a reclaimed snapshot.
  sbadReclaim,
  \* Ghost: TRUE if any per-key chain read disagreed with `spill`.
  sspillMismatch,
  \* Ghost: TRUE if any per-key chain read observed a write past `scutoff`.
  spastCutoff

\* All variables together for stuttering steps.
vars == <<list, nextId, completed, snaps, nextSnap, atom, rangeCovered,
          rebuilding, retired, reclaimed, highCovered, regressed, truncates,
          wstate, wpos, sstate, spin, sbCovered, sbKeys, slo, shi, scutoff,
          sreq, srem, sobserved, smissed, sbadReclaim, sspillMismatch,
          spastCutoff>>

\* Buffer and index variables.
bufVars == <<list, nextId, completed, snaps, nextSnap, atom, rangeCovered,
             rebuilding, retired, reclaimed, highCovered, regressed, truncates>>
\* Writer variables.
writerVars == <<wstate, wpos>>
\* Scanner variables.
scannerVars == <<sstate, spin, sbCovered, sbKeys, slo, shi, scutoff, sreq,
                 srem, sobserved, smissed, sbadReclaim, sspillMismatch,
                 spastCutoff>>

\* Keys present in the first `n` entries of `list`.
PrefixKeys(n) == {list[i].key : i \in 1..n}

\* Surviving write IDs in `list` up to `cutoff` that are linked into `spill` for key `k`.
SpillChainIds(k, cutoff) ==
  \* Collect linked IDs for `k` at or below the scan's single-head cutoff.
  {list[i].id : i \in {j \in 1..cutoff : j <= Len(list) /\ list[j].key = k /\ list[j].linked}}

\* All surviving write IDs in `list` up to `cutoff` (linked or unlinked) for key `k`.
ListChainIds(k, cutoff) ==
  \* Collect all list IDs for `k` at or below the scan's single-head cutoff.
  {list[i].id : i \in {j \in 1..cutoff : j <= Len(list) /\ list[j].key = k}}

\* Keys in `[lo, hi]` from a set `ks`.
InRange(ks, lo, hi) == {k \in ks : lo <= k /\ k <= hi}

\* Completed surviving write IDs inside `[lo, hi]`.
CompletedInRange(lo, hi) ==
  \* Collect IDs of every completed entry whose key lies in `[lo, hi]`.
  {list[i].id : i \in {j \in 1..Len(list) :
    list[j].id \in completed /\ lo <= list[j].key /\ list[j].key <= hi}}

\* True when no writer or scanner is active (required for `&mut self` calls).
Quiescent ==
  \* Every writer has finished its insert.
  /\ \A w \in Writers : wstate[w] = "idle"
  \* Every scanner is idle.
  /\ \A s \in Scanners : sstate[s] = "idle"

\* Initial state: empty buffer, empty AtomOption, all threads idle.
Init ==
  \* Empty list.
  /\ list = <<>>
  \* First write ID is 1.
  /\ nextId = 1
  \* No completed writes yet.
  /\ completed = {}
  \* All snapshot slots start empty.
  /\ snaps = [id \in SnapIds |-> EmptySnap]
  \* First snapshot ID is 1.
  /\ nextSnap = 1
  \* `AtomOption::none()`.
  /\ atom = 0
  \* No entries covered yet.
  /\ rangeCovered = 0
  \* No rebuild in progress.
  /\ rebuilding = FALSE
  \* No retired snapshots.
  /\ retired = {}
  \* No reclaimed snapshots.
  /\ reclaimed = {}
  \* No snapshot published yet.
  /\ highCovered = 0
  \* No regression yet.
  /\ regressed = FALSE
  \* No rollbacks yet.
  /\ truncates = 0
  \* Every writer starts idle.
  /\ wstate = [w \in Writers |-> "idle"]
  \* No writer holds a list position.
  /\ wpos = [w \in Writers |-> 0]
  \* Every scanner starts idle.
  /\ sstate = [s \in Scanners |-> "idle"]
  \* No scanner pins a snapshot.
  /\ spin = [s \in Scanners |-> 0]
  \* No builder has staged a covered count.
  /\ sbCovered = [s \in Scanners |-> 0]
  \* No builder has staged keys.
  /\ sbKeys = [s \in Scanners |-> {}]
  \* Default lower bound (0 when idle).
  /\ slo = [s \in Scanners |-> 0]
  \* Default upper bound (0 when idle).
  /\ shi = [s \in Scanners |-> 0]
  \* No sampled head cutoff.
  /\ scutoff = [s \in Scanners |-> 0]
  \* No required writes yet.
  /\ sreq = [s \in Scanners |-> {}]
  \* No remaining keys yet.
  /\ srem = [s \in Scanners |-> {}]
  \* No observed writes yet.
  /\ sobserved = [s \in Scanners |-> {}]
  \* No missed writes yet.
  /\ smissed = [s \in Scanners |-> FALSE]
  \* No bad reclamation access.
  /\ sbadReclaim = [s \in Scanners |-> FALSE]
  \* No spill mismatch.
  /\ sspillMismatch = [s \in Scanners |-> FALSE]
  \* No write past sampled cutoff observed.
  /\ spastCutoff = [s \in Scanners |-> FALSE]

\* Writer `w` pushes a new node for key `k` onto the list (`TxnBuffer::push`).
\* The node is visible on `list` immediately but not yet linked into `spill`.
Push(w, k) ==
  \* Writer is idle.
  /\ wstate[w] = "idle"
  \* Write budget remains.
  /\ nextId <= MaxWrites
  \* Append new unlinked entry at order = Len(list).
  /\ list' = Append(list, [key |-> k, id |-> nextId, linked |-> FALSE])
  \* Advance write ID counter.
  /\ nextId' = nextId + 1
  \* Writer now waits to link its node into `spill`.
  /\ wstate' = [wstate EXCEPT ![w] = "pushed"]
  \* Remember the 1-based position of the pushed node.
  /\ wpos' = [wpos EXCEPT ![w] = Len(list) + 1]
  \* Everything else stays unchanged.
  /\ UNCHANGED <<completed, snaps, nextSnap, atom, rangeCovered, rebuilding,
                 retired, reclaimed, highCovered, regressed, truncates, scannerVars>>

\* Writer `w` links its pushed node into `spill` (`TxnBuffer::link`), completing
\* the `insert` call.
Link(w) ==
  \* Writer has a pushed node.
  /\ wstate[w] = "pushed"
  \* Mark the node linked in `spill`.
  /\ list' = [list EXCEPT ![wpos[w]].linked = TRUE]
  \* Record the write ID as completed.
  /\ completed' = completed \cup {list[wpos[w]].id}
  \* Writer returns to idle.
  /\ wstate' = [wstate EXCEPT ![w] = "idle"]
  \* Clear writer position.
  /\ wpos' = [wpos EXCEPT ![w] = 0]
  \* Everything else stays unchanged.
  /\ UNCHANGED <<nextId, snaps, nextSnap, atom, rangeCovered, rebuilding,
                 retired, reclaimed, highCovered, regressed, truncates, scannerVars>>

\* Scanner `s` starts rebuilding the range index (`maybe_rebuild_range_index`):
\* takes the `range_rebuilding` CAS gate (unless Mode = "TwoBuilders"), loads
\* the current snapshot, and collects keys from the unindexed tail.
StartRebuild(s) ==
  \* Scanner is idle.
  /\ sstate[s] = "idle"
  \* Snapshot budget remains.
  /\ nextSnap <= MaxSnaps
  \* Buffer is non-empty.
  /\ Len(list) > 0
  \* Real code enforces one builder at a time via CAS; bug skips the gate.
  /\ (Mode = "TwoBuilders" \/ ~rebuilding)
  \* Current snapshot's covered count.
  /\ LET curCov == IF atom = 0 THEN 0 ELSE snaps[atom].covered
         \* Current snapshot's key set.
         curKeys == IF atom = 0 THEN {} ELSE snaps[atom].keys
         \* Current number of entries in the list.
         headLen == Len(list)
     \* Only rebuild on first index or once RebuildDelta entries gathered.
     IN /\ (curCov = 0 \/ headLen - curCov >= RebuildDelta)
        \* List actually advanced past curCov.
        /\ headLen > curCov
        \* Take the rebuilding flag (in TwoBuilders mode, flag stays unguarded).
        /\ rebuilding' = IF Mode = "TwoBuilders" THEN rebuilding ELSE TRUE
        \* Stage the new covered count.
        /\ sbCovered' = [sbCovered EXCEPT ![s] = headLen]
        \* Stage the merged key set: previous snapshot keys plus tail keys.
        /\ sbKeys' = [sbKeys EXCEPT ![s] = curKeys \cup {list[i].key : i \in (curCov + 1)..headLen}]
        \* Move scanner into building phase.
        /\ sstate' = [sstate EXCEPT ![s] = "building"]
  \* Everything else stays unchanged.
  /\ UNCHANGED <<list, nextId, completed, snaps, nextSnap, atom, rangeCovered,
                 retired, reclaimed, highCovered, regressed, truncates, writerVars,
                 spin, slo, shi, scutoff, sreq, srem, sobserved, smissed,
                 sbadReclaim, sspillMismatch, spastCutoff>>

\* Builder `s` stores its new immutable snapshot via `AtomOption::store_some`,
\* retiring the previous snapshot to kovan, before updating `range_covered`.
StoreAtom(s) ==
  \* Scanner is ready to store the new snapshot.
  /\ sstate[s] = "building"
  \* Snapshot budget remains.
  /\ nextSnap <= MaxSnaps
  \* Allocate the new immutable snapshot slot.
  /\ snaps' = [snaps EXCEPT ![nextSnap] = [covered |-> sbCovered[s], keys |-> sbKeys[s]]]
  \* Advance snapshot ID counter.
  /\ nextSnap' = nextSnap + 1
  \* Swap the new snapshot into `atom`.
  /\ atom' = nextSnap
  \* Retire the previous snapshot to kovan if one was installed.
  /\ retired' = IF atom = 0 THEN retired ELSE retired \cup {atom}
  \* Detect whether covered ever regressed below a previously published snapshot.
  /\ regressed' = (regressed \/ (sbCovered[s] < highCovered))
  \* Track highest covered count published since last rollback clear.
  /\ highCovered' = IF sbCovered[s] > highCovered THEN sbCovered[s] ELSE highCovered
  \* Clear staged keys now that the snapshot owns them.
  /\ sbKeys' = [sbKeys EXCEPT ![s] = {}]
  \* Advance to the covered-mirror update step.
  /\ sstate' = [sstate EXCEPT ![s] = "publishing"]
  \* Everything else stays unchanged.
  /\ UNCHANGED <<list, nextId, completed, rangeCovered, rebuilding, reclaimed,
                 truncates, writerVars, spin, sbCovered, slo, shi, scutoff,
                 sreq, srem, sobserved, smissed, sbadReclaim, sspillMismatch,
                 spastCutoff>>

\* Builder `s` publishes `range_covered` and releases `range_rebuilding`.
StoreCovered(s) ==
  \* Builder stored the snapshot and now updates `range_covered`.
  /\ sstate[s] = "publishing"
  \* Mirror covered count.
  /\ rangeCovered' = sbCovered[s]
  \* Release the single-builder gate.
  /\ rebuilding' = FALSE
  \* Builder returns to idle.
  /\ sstate' = [sstate EXCEPT ![s] = "idle"]
  \* Clear staged covered count.
  /\ sbCovered' = [sbCovered EXCEPT ![s] = 0]
  \* Everything else stays unchanged.
  /\ UNCHANGED <<list, nextId, completed, snaps, nextSnap, atom, retired,
                 reclaimed, highCovered, regressed, truncates, writerVars,
                 spin, sbKeys, slo, shi, scutoff, sreq, srem, sobserved,
                 smissed, sbadReclaim, sspillMismatch, spastCutoff>>

\* Scanner `s` starts a range scan over `[lo, hi]`: pins the current snapshot
\* via `AtomOption::load`.
StartScan(s, lo, hi) ==
  \* Scanner is idle.
  /\ sstate[s] = "idle"
  \* Valid non-empty range.
  /\ lo <= hi
  \* Under NoTailScan require a published snapshot so the failure witnesses a
  \* real published snapshot missing its unindexed tail.
  /\ (Mode # "NoTailScan" \/ atom # 0)
  \* Pin the current snapshot (0 if `AtomOption::none()`).
  /\ spin' = [spin EXCEPT ![s] = atom]
  \* Save query bounds.
  /\ slo' = [slo EXCEPT ![s] = lo]
  \* Save upper bound.
  /\ shi' = [shi EXCEPT ![s] = hi]
  \* Record all completed writes in `[lo, hi]` that exist as the scan begins.
  /\ sreq' = [sreq EXCEPT ![s] = CompletedInRange(lo, hi)]
  \* Flag if the snapshot was already reclaimed before pinning it.
  /\ sbadReclaim' = [sbadReclaim EXCEPT ![s] = @ \/ (atom # 0 /\ atom \in reclaimed)]
  \* Advance scanner to pinned phase.
  /\ sstate' = [sstate EXCEPT ![s] = "pinned"]
  \* Everything else stays unchanged.
  /\ UNCHANGED <<bufVars, writerVars, sbCovered, sbKeys, scutoff, srem,
                 sobserved, smissed, sspillMismatch, spastCutoff>>

\* Scanner `s` reads matching keys from its pinned snapshot (checking it was
\* not reclaimed while pinned), drops its kovan guard (`drop(snapshot)`), then
\* samples the single-head cutoff and walks the unindexed tail `order >= cov`
\* (omitted in Mode = "NoTailScan").
ReadSnapAndTail(s) ==
  \* Scanner holds a pinned snapshot.
  /\ sstate[s] = "pinned"
  \* Verify the pinned snapshot was not reclaimed before we read its keys.
  /\ sbadReclaim' = [sbadReclaim EXCEPT ![s] = @ \/ (spin[s] # 0 /\ spin[s] \in reclaimed)]
  \* Read covered count and matching keys from the pinned snapshot.
  /\ LET cov == IF spin[s] = 0 THEN 0 ELSE snaps[spin[s]].covered
         \* Keys matched inside the pinned snapshot.
         snapKeys == IF spin[s] = 0 THEN {} ELSE InRange(snaps[spin[s]].keys, slo[s], shi[s])
         \* Keys matched in the unindexed tail past `cov`.
         tailKeys == IF Mode = "NoTailScan" \/ cov >= Len(list)
                     \* Bug skips tail, or list has no entries past `cov`.
                     THEN {}
                     \* Real code unions every in-range key past `cov`.
                     ELSE InRange({list[i].key : i \in (cov + 1)..Len(list)}, slo[s], shi[s])
     \* Remaining keys to look up one by one through `walk_chain_placed`.
     IN srem' = [srem EXCEPT ![s] = snapKeys \cup tailKeys]
  \* Drop kovan `AtomGuard`, unpinning the snapshot before chain walks.
  /\ spin' = [spin EXCEPT ![s] = 0]
  \* Record single-head cutoff sampled when reading `self.head`.
  /\ scutoff' = [scutoff EXCEPT ![s] = Len(list)]
  \* Start per-key result accumulation empty.
  /\ sobserved' = [sobserved EXCEPT ![s] = {}]
  \* Advance scanner to per-key chain reading phase.
  /\ sstate' = [sstate EXCEPT ![s] = "reading"]
  \* Everything else stays unchanged.
  /\ UNCHANGED <<bufVars, writerVars, sbCovered, sbKeys, slo, shi, sreq,
                 smissed, sspillMismatch, spastCutoff>>

\* Scanner `s` reads ONE matched key `k` through `walk_chain_placed` (`spill`
\* capped at `scutoff`). Because each key is a separate step, writers can
\* interleave `Push` and `Link` between key reads.
ReadKey(s, k) ==
  \* Scanner is reading matched keys.
  /\ sstate[s] = "reading"
  \* Key `k` is still pending for this scan.
  /\ k \in srem[s]
  \* Effective cutoff: real code caps at `scutoff`; NoCutoff reads through `Len(list)`.
  /\ LET effCutoff == IF Mode = "NoCutoff" THEN Len(list) ELSE scutoff[s]
         \* Expected `spill` chain IDs for key `k` at the effective cutoff.
         spillIds == SpillChainIds(k, effCutoff)
         \* Actual IDs read: raw list under BypassSpill, else `spill` chain.
         readIds == IF Mode = "BypassSpill"
                    \* Planted bug reads unlinked list nodes directly.
                    THEN ListChainIds(k, effCutoff)
                    \* Real code reads linked chains through `walk_chain_placed`.
                    ELSE spillIds
         \* IDs of writes for `k` pushed strictly past this scan's sampled head cutoff.
         pastIds == {list[i].id : i \in {j \in (scutoff[s] + 1)..Len(list) : list[j].key = k}}
     \* Accumulate observed write IDs across keys.
     IN /\ sobserved' = [sobserved EXCEPT ![s] = @ \cup readIds]
        \* Check whether this key's chain agreed with `spill`.
        /\ sspillMismatch' = [sspillMismatch EXCEPT ![s] = @ \/ (readIds # spillIds)]
        \* Check whether any write past `scutoff` leaked into the walk.
        /\ spastCutoff' = [spastCutoff EXCEPT ![s] = @ \/ (readIds \cap pastIds # {})]
  \* Mark key `k` read.
  /\ srem' = [srem EXCEPT ![s] = @ \ {k}]
  \* Everything else stays unchanged.
  /\ UNCHANGED <<bufVars, writerVars, sstate, spin, sbCovered, sbKeys, slo, shi,
                 scutoff, sreq, smissed, sbadReclaim>>

\* Scanner `s` finishes once every matched key has been read, checking that
\* every required completed write was observed, and resets to "idle".
FinishScan(s) ==
  \* Scanner finished reading all matched keys.
  /\ sstate[s] = "reading"
  \* No matched keys remain unread.
  /\ srem[s] = {}
  \* Record if any required completed write was missed across the scan.
  /\ smissed' = [smissed EXCEPT ![s] = @ \/ ~(sreq[s] \subseteq sobserved[s])]
  \* Return to idle and reset per-scan scratch fields.
  /\ sstate' = [sstate EXCEPT ![s] = "idle"]
  \* Clear lower bound.
  /\ slo' = [slo EXCEPT ![s] = 0]
  \* Clear upper bound.
  /\ shi' = [shi EXCEPT ![s] = 0]
  \* Clear sampled head cutoff.
  /\ scutoff' = [scutoff EXCEPT ![s] = 0]
  \* Clear required write set.
  /\ sreq' = [sreq EXCEPT ![s] = {}]
  \* Clear observed write set.
  /\ sobserved' = [sobserved EXCEPT ![s] = {}]
  \* Everything else stays unchanged.
  /\ UNCHANGED <<bufVars, writerVars, spin, sbCovered, sbKeys, srem,
                 sbadReclaim, sspillMismatch, spastCutoff>>

\* Kovan reclaims a retired snapshot `id`. Real kovan waits until no active
\* scanner pins `id`; Mode = "NoPinReclaim" reclaims without checking pins.
Reclaim(id) ==
  \* Snapshot was retired and not yet reclaimed.
  /\ id \in retired \ reclaimed
  \* Real kovan requires no active guard pins `id`; bug ignores pins.
  /\ (Mode = "NoPinReclaim" \/ \A s \in Scanners : spin[s] # id)
  \* Mark snapshot reclaimed.
  /\ reclaimed' = reclaimed \cup {id}
  \* Everything else stays unchanged.
  /\ UNCHANGED <<list, nextId, completed, snaps, nextSnap, atom, rangeCovered,
                 rebuilding, retired, highCovered, regressed, truncates,
                 writerVars, scannerVars>>

\* Exclusive savepoint rollback (`truncate_into`, `&mut self`): requires
\* quiescence (no concurrent writers or scanners), truncates `list` to `target`,
\* drops popped write IDs from `completed`, and clears `atom` when `target`
\* drops below `rangeCovered` (unless Mode = "NoClearOnRollback").
Truncate(target) ==
  \* Exclusive `&mut self`: no writer or scanner may be active.
  /\ Quiescent
  \* Truncation budget remains.
  /\ truncates < MaxTruncates
  \* Strictly shrinks the list.
  /\ target < Len(list)
  \* Keep only the surviving prefix `1..target`.
  /\ LET kept == SubSeq(list, 1, target)
         \* Write IDs still present in the surviving prefix.
         keptIds == {kept[i].id : i \in 1..target}
         \* Clear the index when rollback drops below covered (real code only).
         mustClear == (Mode # "NoClearOnRollback") /\ (target < rangeCovered)
     \* Update list to surviving prefix.
     IN /\ list' = kept
        \* Retain only completed write IDs that survived truncation.
        /\ completed' = completed \cap keptIds
        \* Clear `AtomOption` if rollback crossed into the covered prefix.
        /\ atom' = IF mustClear THEN 0 ELSE atom
        \* Update `range_covered` mirror.
        /\ rangeCovered' = IF mustClear THEN 0 ELSE rangeCovered
        \* Retire old snapshot when cleared.
        /\ retired' = IF mustClear /\ atom # 0 THEN retired \cup {atom} ELSE retired
        \* Reset monotonicity high-water mark when index is cleared.
        /\ highCovered' = IF mustClear THEN 0 ELSE highCovered
        \* Count this rollback.
        /\ truncates' = truncates + 1
  \* Everything else stays unchanged.
  /\ UNCHANGED <<nextId, snaps, nextSnap, rebuilding, reclaimed, regressed,
                 writerVars, scannerVars>>

\* Every step the system can take.
Next ==
  \* A writer pushes a new entry.
  \/ \E w \in Writers : \E k \in Keys : Push(w, k)
  \* A writer links its pushed entry into `spill`.
  \/ \E w \in Writers : Link(w)
  \* A scanner starts, stores, or completes rebuilding the range index.
  \/ \E s \in Scanners : StartRebuild(s) \/ StoreAtom(s) \/ StoreCovered(s)
  \* A scanner starts a range scan over any `[lo, hi]`.
  \/ \E s \in Scanners : \E lo \in Keys : \E hi \in Keys : StartScan(s, lo, hi)
  \* A scanner reads its snapshot and tail, or finishes once all keys are read.
  \/ \E s \in Scanners : ReadSnapAndTail(s) \/ FinishScan(s)
  \* A scanner reads one matched key's chain from `spill`.
  \/ \E s \in Scanners : \E k \in Keys : ReadKey(s, k)
  \* Kovan reclaims a retired snapshot.
  \/ \E id \in SnapIds : Reclaim(id)
  \* An exclusive savepoint rollback truncates the buffer.
  \/ \E target \in 0..MaxWrites : Truncate(target)

\* Complete temporal specification.
Spec == Init /\ [][Next]_vars

\* ===========================================================================
\* INVARIANTS
\* ===========================================================================

\* TypeOK: every variable holds values of its expected shape.
TypeOK ==
  \* `list` holds valid entry records up to `MaxWrites` entries.
  /\ Len(list) <= MaxWrites
  \* Each list entry has a valid key, write ID, and boolean linked flag.
  /\ \A i \in 1..Len(list) : list[i].key \in Keys /\ list[i].id \in WriteIds /\ list[i].linked \in BOOLEAN
  \* `nextId` stays in range.
  /\ nextId \in 1..(MaxWrites + 1)
  \* `completed` is a subset of valid write IDs.
  /\ completed \subseteq WriteIds
  \* `snaps` maps each slot to a valid covered count and key subset.
  /\ \A id \in SnapIds : snaps[id].covered \in 0..MaxWrites /\ snaps[id].keys \subseteq Keys
  \* `nextSnap` stays in range.
  /\ nextSnap \in 1..(MaxSnaps + 1)
  \* `atom` is 0 or an allocated snapshot ID.
  /\ atom \in 0..MaxSnaps
  \* `rangeCovered` stays within the write bound.
  /\ rangeCovered \in 0..MaxWrites
  \* `rebuilding` is boolean.
  /\ rebuilding \in BOOLEAN
  \* `retired` is a subset of snapshot IDs.
  /\ retired \subseteq SnapIds
  \* Reclaimed snapshots were retired first.
  /\ reclaimed \subseteq retired
  \* `highCovered` stays within the write bound.
  /\ highCovered \in 0..MaxWrites
  \* `regressed` is boolean.
  /\ regressed \in BOOLEAN
  \* `truncates` respects its bound.
  /\ truncates \in 0..MaxTruncates
  \* Writer states and positions are valid.
  /\ \A w \in Writers : wstate[w] \in {"idle", "pushed"} /\ wpos[w] \in 0..MaxWrites
  \* Scanner states and per-scanner fields are valid.
  /\ \A s \in Scanners :
       \* Scanner state is one of the five lifecycle phases.
       /\ sstate[s] \in {"idle", "building", "publishing", "pinned", "reading"}
       \* Pin holds 0 or a snapshot ID.
       /\ spin[s] \in 0..MaxSnaps
       \* Builder staged fields are in range.
       /\ sbCovered[s] \in 0..MaxWrites /\ sbKeys[s] \subseteq Keys
       \* Query bounds are 0 (idle) or in `Keys`.
       /\ slo[s] \in Keys \cup {0} /\ shi[s] \in Keys \cup {0}
       \* Sampled head cutoff is in range.
       /\ scutoff[s] \in 0..MaxWrites
       \* Ghost and per-scan sets have their expected types.
       /\ sreq[s] \subseteq WriteIds /\ srem[s] \subseteq Keys /\ sobserved[s] \subseteq WriteIds
       \* Boolean violation flags.
       /\ smissed[s] \in BOOLEAN /\ sbadReclaim[s] \in BOOLEAN /\ sspillMismatch[s] \in BOOLEAN /\ spastCutoff[s] \in BOOLEAN

\* CompletedWritesSeen: every write in `[lo, hi]` that completed before a scan
\* started (and survived) is observed in the scan's result.
CompletedWritesSeen ==
  \* No scanner ever missed a write required when its scan began.
  \A s \in Scanners : ~smissed[s]

\* NoUseAfterReclaim: no scanner ever dereferences a snapshot after kovan
\* reclaims it.
NoUseAfterReclaim ==
  \* No scanner ever flagged a reclaimed-snapshot read.
  \A s \in Scanners : ~sbadReclaim[s]

\* IndexMonotone: concurrent builders never overwrite a newer published
\* snapshot with an older `covered` count.
IndexMonotone ==
  \* No rebuild ever regressed `covered`.
  ~regressed

\* CoveredMatchesAtom: when no builder is publishing, `range_covered` agrees
\* with the installed snapshot's `covered` count (which `truncate_into` relies
\* on under `&mut self`).
CoveredMatchesAtom ==
  \* At quiescence (`~rebuilding`), the mirror matches `atom`.
  (~rebuilding /\ \A s \in Scanners : sstate[s] # "publishing") =>
    \* `rangeCovered` equals 0 when `atom = 0`, else `snaps[atom].covered`.
    rangeCovered = IF atom = 0 THEN 0 ELSE snaps[atom].covered

\* ScanAgreesWithSpill: every per-key chain read agrees with `spill` chains
\* at the sampled head cutoff (never exposing unlinked nodes).
ScanAgreesWithSpill ==
  \* No scanner ever disagreed with `spill`.
  \A s \in Scanners : ~sspillMismatch[s]

\* NoWritesPastCutoff: no per-key chain walk ever observes a write pushed
\* strictly past the scanner's sampled head cutoff.
NoWritesPastCutoff ==
  \* No scanner ever read an entry past `scutoff`.
  \A s \in Scanners : ~spastCutoff[s]

\* SnapshotCoversPrefix: whenever `atom` holds a snapshot, its covered count
\* does not exceed `Len(list)` and its key set contains every key in that
\* prefix.
SnapshotCoversPrefix ==
  \* Check the installed snapshot when `atom` is non-empty.
  atom # 0 =>
    \* Covered count never exceeds the current list length.
    /\ snaps[atom].covered <= Len(list)
    \* Every key in the covered prefix is present in the snapshot.
    /\ PrefixKeys(snaps[atom].covered) \subseteq snaps[atom].keys

====
