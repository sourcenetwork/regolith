---- MODULE IteratorSkipVersions ----
\* ===========================================================================
\* THE STORY
\* ===========================================================================
\* A forward iterator walks the versions of user keys in internal-key order.
\* When it has emitted the newest visible version of a key `u`, it must move
\* past every older version of `u`. It has two ways to do that for a level
\* sitting on a version of `u`: step forward one version at a time, or seek
\* the level to a probe key that sorts above every version of `u` and below
\* every version of a greater user key.
\*
\* The scan is not on a frozen list. The iterator's read view holds the
\* active memtable, which writers keep inserting into while the scan runs;
\* `TailingIter` reads at `u64::MAX` (src/tailing.rs:89, 215), so versions
\* written during the skip are visible to the scan. The commit pipeline
\* applies sequence numbers in ring order as the last act of deciding
\* (src/engine/commit/pipeline.rs:17-22). A newer version of `u` has a higher
\* sequence number, and a higher sequence number sorts BEFORE a lower one of
\* the same user key, so it goes in behind a cursor already on `u`. A key
\* greater than `u` can appear ahead of the cursor at any moment. The model's
\* Insert lets a version of any key go in anywhere, which over-approximates
\* what the pipeline produces.
\*
\* Two walks run over one memtable, one for each way of skipping. A walk
\* records what it lands on in the step in which it lands, as the code does:
\* a memtable level fixes `curr` when its advance or its seek runs
\* (src/engine/iterator.rs:386, 363) and does not look again. With the record
\* goes the set of greater user keys the memtable held at that moment.
\*
\* Tiny example. User key `1` was written at sequence 3 (the version the
\* caller saw) and user key `3` at sequence 1; user key `2` is not there yet.
\* The internal-key order is newest sequence first inside one user key, then
\* the next user key: `[1/3, 3/1]`. A writer inserts `1/2`, an older version:
\* the stepping walk consumes it and goes on. The stepping walk then lands on
\* key 3, the smallest greater key there is. A writer now inserts `2/4`. The
\* seeking walk, landing later, lands on key 2. The two walks differ and both
\* are right, each for the memtable it landed in.
\*
\* What must never happen: a walk landing on anything but the smallest user
\* key greater than `u` in the memtable at the moment it lands (or on nothing
\* when there is none). Landing further on loses a key; landing on `u` again
\* repeats one. Two walks that land with the same greater keys present
\* therefore land on the same key. Three bugs break the promise, and each has
\* a RED configuration that plants it and must break `LandsOnNextKey`: a
\* probe whose position sorts at or above the next user key; a stepping walk
\* that does not stop at a different user key; and a stepping walk that stops
\* only at the key that was next when the skip began, so it consumes a key a
\* writer put in before that one. That last walk is right on a list that does
\* not change and goes wrong only when a writer inserts during the skip. (The
\* probe bug also needs an insert in this model, because key 2 is not in the
\* memtable at the start, but it is wrong on any list that holds key 2.)
\*
\* CORRESPONDENCE TO THE CODE (src/engine/iterator.rs unless noted):
\*   action/variable         Rust it mirrors
\*   entries                 the internal entries of the active memtable, in
\*                           the order of compare_internal_keys
\*                           (src/engine/internal_key.rs:75)
\*   stepPos                 the level cursor of the walk that steps,
\*                           MemtableLevelIter::curr (:267): it starts on the
\*                           newest version of `u` the caller emitted and is
\*                           the last entry consume_curr_user_key_forward
\*                           (:2305) or consume_user_key_forward (:2648) has
\*                           gone past or is about to go past
\*   Step                    an advance that lands on an entry the loop goes
\*                           on to consume: self.inner.advance() (:2340,
\*                           2667), or a table level's lvl.advance() in
\*                           skip_user_key (:1503)
\*   StepLand                the advance that lands on the entry the loop
\*                           stops at, or past the last entry; the loop then
\*                           returns (:2326, 2653)
\*   Stop = "AtOtherKey"     that stop test: the entry's user key is not the
\*                           one being skipped (:2326, 2653)
\*   stepLand                what that advance left in the level: `curr`, which
\*                           MemtableLevelIter::advance sets (:386)
\*   Seek                    above_all_versions_into (:127) followed by
\*                           lvl.seek in skip_user_key (:1490), which sets
\*                           `curr` (:363)
\*   ProbePos                above_all_versions_into (:127): user key `u`
\*                           followed by nine 0xff trailer bytes, rebuilt for
\*                           the current key once per skip (:1484)
\*   seekLand                what that seek left in the level
\*   Insert                  a writer's entry going into the active memtable:
\*                           Pipeline::settle (src/engine/commit/pipeline.rs:765)
\*                           runs Ops::apply (src/engine/commit/request.rs:237),
\*                           which calls MemTable::put_hinted
\*                           (src/engine/memtable.rs:460) or, for each
\*                           operation of a batch, apply_batch_op_to_memtable
\*                           (src/engine/mod.rs:291); both end in
\*                           SkipList::insert_with_hint
\*                           (src/engine/skiplist/mod.rs:454)
\*   LandsOnNextKey          a skip ends on the next user key: on a list that
\*                           does not change this is the posted skip law,
\*                           proved for every list in
\*                           proofs/lean/Regolith/IteratorSkipVersions.lean
\*
\* WHAT IS LEFT OUT, and why that loses nothing:
\*   - Other levels. The model is one level's cursor. Each level is skipped
\*     by the same rule and pick_smallest then takes the smallest head, so
\*     the same argument applies per level.
\*   - The mix the scan runs, a step and then a seek. A seek lands by the
\*     probe alone, wherever the cursor was, so it is the seek walk's move.
\*   - Value types and the exact trailer bytes. Only the order matters:
\*     newer sequence numbers sort first within a user key, and any real
\*     trailer sorts below the probe's all-0xff trailer.
\*   - The inside of one advance or seek. Each is one step here; that a
\*     traversal running beside an insert sees a sorted list is the skip
\*     list's own contract (src/engine/skiplist/).
\*
\* CONFIGURATIONS (Keys 1, 2, 3; `u` is 1; key 3 is there from the start and
\* key 2 only once a writer inserts it):
\*   MC_IteratorSkipVersions_Green  the exact probe and the stop at a
\*                                  different user key: every landing is the
\*                                  smallest greater key of its moment.
\*   MC_IteratorSkipVersions_Red_ProbeCrossesNext
\*                                  the probe's position sorts at or above
\*                                  key 2: once key 2 is in, seeking lands on
\*                                  key 3, and LandsOnNextKey breaks.
\*   MC_IteratorSkipVersions_Red_StepCrossesNext
\*                                  the stepping walk has no stop at a
\*                                  different user key: it consumes key 3 and
\*                                  lands on nothing, and LandsOnNextKey
\*                                  breaks.
\*   MC_IteratorSkipVersions_Red_StepStopsAtStartKey
\*                                  the stepping walk stops only at key 3,
\*                                  the next key when the skip began: a writer
\*                                  inserts key 2, the walk consumes it and
\*                                  lands on key 3, and LandsOnNextKey breaks.
\*                                  Without Insert this run passes.
\* Numbers, sequences and sets of entries.
EXTENDS Naturals, FiniteSets

\* The fixed inputs of a configuration.
CONSTANTS
  \* The user keys in the database: `u` and two greater user keys.
  Keys,
  \* The current user key whose older versions are being skipped.
  U,
  \* The highest sequence number a writer may assign.
  MaxSeq,
  \* The sequence number of the version the caller already emitted.
  StartSeq,
  \* "Exact" for the real probe, or "TooHigh" for a probe at or above the next key.
  Probe,
  \* "AtOtherKey" for the real stepping loop, "Never" for one that walks on, or
  \* "AtStartKey" for one that stops only at the key that was next at the start.
  Stop

\* The current key is one of the user keys.
ASSUME U \in Keys
\* The next two numeric user keys are in the database, so a walk that goes too far reads another key.
ASSUME {U + 1, U + 2} \subseteq Keys
\* The caller's version has a sequence number a writer can assign.
ASSUME StartSeq \in 1..MaxSeq
\* The probe is either exact or the planted bug.
ASSUME Probe \in {"Exact", "TooHigh"}
\* The stepping loop either stops at a different user key or has one of the planted bugs.
ASSUME Stop \in {"AtOtherKey", "Never", "AtStartKey"}

\* No user key: what a walk lands on when nothing is left.
NoKey == 0

\* One internal entry: a user key and its sequence number.
Entry(k, s) == [key |-> k, seq |-> s]

\* A cursor position on an entry, with a tag saying it is an entry.
EntryAt(k, s) == [kind |-> "entry", key |-> k, seq |-> s]

\* The position just above all versions of the current key, or, for the
\* planted bug, just above all versions of the next user key too.
ProbePos ==
  \* The position the probe compares at: just above U for Exact, at U + 1 for TooHigh.
  [kind |-> "probe", key |-> IF Probe = "TooHigh" THEN U + 1 ELSE U, seq |-> 0]

\* Internal-key order: smaller user key first, then newer sequence first.
Less(a, b) == a.key < b.key \/ (a.key = b.key /\ a.seq > b.seq)

\* True when entry `e` sorts strictly after position `pos`.
After(pos, e) ==
  \* An entry cursor orders by the internal-key order.
  IF pos.kind = "entry"
  \* Compare user key, then newer sequence first.
  THEN pos.key < e.key \/ (pos.key = e.key /\ pos.seq > e.seq)
  \* A probe cursor orders every entry with a key above its boundary key.
  ELSE e.key > pos.key

\* The entries of `es` that sort strictly after `pos`.
EntriesAfter(pos, es) == {e \in es : After(pos, e)}

\* The first entry of `es` in internal-key order.
MinEntry(es) ==
  \* Any entry with no other entry sorting before it.
  CHOOSE e \in es : \A f \in es : ~Less(f, e)

\* Some entry exists after `pos`.
HasNext(pos, es) == EntriesAfter(pos, es) # {}

\* The entry immediately after `pos`, when one exists.
NextEntry(pos, es) == MinEntry(EntriesAfter(pos, es))

\* The user key of the first entry after `pos`: what a walk moving there lands on.
KeyAfter(pos, es) == IF HasNext(pos, es) THEN NextEntry(pos, es).key ELSE NoKey

\* The user keys greater than U that `es` holds.
GreaterKeys(es) == {e.key : e \in {f \in es : f.key > U}}

\* The smallest of the user keys `ks`, or NoKey when there is none.
SmallestKey(ks) == IF ks = {} THEN NoKey ELSE CHOOSE k \in ks : \A j \in ks : k <= j

\* The memtable when the skip begins: the caller's version of U and one
\* version of U + 2. Key U + 1 and older versions of U are for writers to add.
InitEntries == {Entry(U, StartSeq), Entry(U + 2, 1)}

\* The next user key when the skip begins, which only the "AtStartKey" bug uses.
StartKey == SmallestKey(GreaterKeys(InitEntries))

\* The state that changes from step to step.
VARIABLES
  \* The internal entries in the active memtable, a set in no stored order.
  entries,
  \* Where the stepping walk is: on the last entry it consumed.
  stepPos,
  \* What the stepping walk landed on, and what the memtable held then.
  stepLand,
  \* What the seeking walk landed on, and what the memtable held then.
  seekLand

\* All variables, for "nothing else changes".
vars == <<entries, stepPos, stepLand, seekLand>>

\* The record of a walk that has not landed yet.
NotLanded == [landed |-> FALSE, key |-> NoKey, greater |-> {}]

\* The record a walk takes as it lands on user key `k`: the key, and the
\* greater user keys the memtable holds in this very step.
Landing(k) == [landed |-> TRUE, key |-> k, greater |-> GreaterKeys(entries)]

\* The start: the caller has just emitted U at StartSeq and neither walk has
\* moved off it.
Init ==
  \* The memtable holds the caller's version and the far greater key.
  /\ entries = InitEntries
  \* The stepping walk starts on the version the caller just emitted.
  /\ stepPos = EntryAt(U, StartSeq)
  \* The stepping walk has landed on nothing yet.
  /\ stepLand = NotLanded
  \* The seeking walk has landed on nothing yet.
  /\ seekLand = NotLanded

\* A writer inserts a version of any key with any sequence number not yet
\* present, at any moment; it may go in before or after either walk's position,
\* which over-approximates what the pipeline produces.
Insert(k, s) ==
  \* A user key the database knows and a sequence number a writer may use.
  /\ k \in Keys /\ s \in 1..MaxSeq
  \* That exact version is not already in the memtable.
  /\ Entry(k, s) \notin entries
  \* The new version joins the memtable.
  /\ entries' = entries \cup {Entry(k, s)}
  \* Inserting moves neither walk and changes nothing a walk has landed on.
  /\ UNCHANGED <<stepPos, stepLand, seekLand>>

\* Whether the stepping loop stops at entry `e` instead of consuming it.
Stops(e) ==
  \* The real loop stops at a different user key.
  \/ Stop = "AtOtherKey" /\ e.key # U
  \* The planted bug: stop only at the key that was next at the start. The
  \* other bug, "Never", stops at no entry.
  \/ Stop = "AtStartKey" /\ e.key = StartKey

\* The stepping strategy: one advance onto an entry the loop goes on to consume.
Step ==
  \* The loop has not returned yet.
  /\ ~stepLand.landed
  \* There is an entry after the stepping walk's position.
  /\ HasNext(stepPos, entries)
  \* It is not one the loop stops at.
  /\ ~Stops(NextEntry(stepPos, entries))
  \* Move the stepping walk onto that entry.
  /\ stepPos' = EntryAt(NextEntry(stepPos, entries).key, NextEntry(stepPos, entries).seq)
  \* The memtable and both landing records do not change.
  /\ UNCHANGED <<entries, stepLand, seekLand>>

\* The stepping walk finishes: the advance that reaches an entry the loop stops
\* at, or that finds nothing left. What it lands on is fixed here.
StepLand ==
  \* The loop has not returned yet.
  /\ ~stepLand.landed
  \* The next entry, if there is one, is one the loop stops at.
  /\ IF HasNext(stepPos, entries) THEN Stops(NextEntry(stepPos, entries)) ELSE TRUE
  \* Record what this advance lands on.
  /\ stepLand' = Landing(KeyAfter(stepPos, entries))
  \* The memtable, the stepping position and the seeking walk do not change.
  /\ UNCHANGED <<entries, stepPos, seekLand>>

\* The seek strategy: one seek to the probe above all versions of U.
Seek ==
  \* The seeking walk has not sought yet.
  /\ ~seekLand.landed
  \* Record what this seek lands on: the first entry after the probe.
  /\ seekLand' = Landing(KeyAfter(ProbePos, entries))
  \* The memtable and the stepping walk do not change.
  /\ UNCHANGED <<entries, stepPos, stepLand>>

\* A writer inserts some version.
Write == \E k \in Keys, s \in 1..MaxSeq : Insert(k, s)

\* Everything that can happen: a writer, the stepping walk, or the seek.
Next == Write \/ Step \/ StepLand \/ Seek

\* The run: start in Init and take steps of Next, with stuttering allowed.
Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------------------
\* What must be true
\* ---------------------------------------------------------------------------

\* A landing record is either empty or a key with the greater keys it saw.
IsRecord(r) ==
  \* A flag, a user key or NoKey, and a set of user keys.
  r \in [landed : BOOLEAN, key : Keys \cup {NoKey}, greater : SUBSET Keys]

\* Every variable holds the kind of thing its comment says.
TypeOK ==
  \* The memtable holds only real entries for the configured keys and sequences.
  /\ entries \subseteq {Entry(k, s) : k \in Keys, s \in 1..MaxSeq}
  \* The stepping walk is always on an entry.
  /\ stepPos.kind = "entry" /\ stepPos.key \in Keys /\ stepPos.seq \in 1..MaxSeq
  \* Both landing records have the record shape.
  /\ IsRecord(stepLand) /\ IsRecord(seekLand)

\* Every walk that has landed is on the smallest user key greater than U that
\* the memtable held when it landed, or on nothing when it held none.
LandsOnNextKey ==
  \* The same promise for the stepping walk and the seeking walk.
  \A land \in {stepLand, seekLand} : land.landed => land.key = SmallestKey(land.greater)

====
