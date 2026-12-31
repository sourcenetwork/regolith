---- MODULE IteratorSkipVersions ----
\* ===========================================================================
\* THE STORY
\* ===========================================================================
\* A forward iterator walks the versions of user keys in internal-key order.
\* When it has emitted the newest visible version of a key `u`, it must move
\* past every older version of `u` without visiting them one by one. It has
\* two ways to do that for a level sitting on a version of `u`: step forward
\* one version at a time, or seek the level to a probe key that sorts above
\* every version of `u` and below every version of a greater user key.
\*
\* The scan is not on a frozen list. The iterator's read view holds the
\* active memtable, which writers keep inserting into while the scan runs;
\* `TailingIter` reads at `u64::MAX` (src/tailing.rs:89, 215), so versions
\* written during the skip are visible to the scan. The commit pipeline
\* applies sequence numbers in ring order as the last act of deciding
\* (src/engine/commit/pipeline.rs:17-22), so a new version of `u` normally
\* sorts before the cursor. The model's Insert lets a version of any key land
\* anywhere, before or after either walk's position, which over-approximates
\* what the pipeline produces.
\*
\* The model runs both ways over one memtable. Each walk has a position of
\* its own, which only its own action moves, and each reads its next user key
\* from the first entry after that position.
\*
\* Tiny example. User key `1` was written at sequence 3 (the version the
\* caller saw), at sequence 2 and at sequence 1, and user keys `2` and `3`
\* were written at sequence 1. The internal-key order is newest sequence
\* first inside one user key, then the next user key:
\*   `[1/3, 1/2, 1/1, 2/1, 3/1]`.
\* Stepping past `1` consumes `1/2` and `1/1` and reads `2/1` next. Seeking
\* to the exact probe of `1` reads `2/1` next after one move. If a writer
\* inserts `1/4`, it sorts before both walks and both still read key 2. If a
\* writer inserts `1/0` (an older version), the stepping walk has one more
\* version to consume and the probe is already past it: both read key 2. If a
\* writer inserts `2/2` or `2/3`, both still read key 2.
\*
\* What must never happen: once both walks have finished, they must never
\* read different next user keys from one state of the memtable. Two bugs can
\* cause that, and each has a RED configuration that plants it and must break
\* `SameNextUserKey`: a probe whose position sorts at or above the next user
\* key, so seeking goes past that key; and a stepping walk that does not stop
\* at a different user key, so it consumes that key too.
\*
\* CORRESPONDENCE TO THE CODE (src/engine/iterator.rs):
\*   action/variable         Rust it mirrors
\*   entries                 the internal entries of the active memtable,
\*                           sorted by compare_internal_keys
\*                           (src/engine/internal_key.rs:75)
\*   stepPos                 the level cursor of the walk that steps: it
\*                           starts on the newest version of `u` the caller
\*                           emitted, current_idx (src/engine/iterator.rs:1367),
\*                           and is the last entry
\*                           consume_curr_user_key_forward (:2304) or
\*                           consume_user_key_forward (:2647) has consumed
\*   seekPos                 the level cursor of the walk that seeks: on the
\*                           same version, then at the probe
\*   Step                    one advance past a version of `u`: those loops'
\*                           self.inner.advance() (:2339, 2666), or a table
\*                           level's lvl.advance() in skip_user_key (:1502)
\*   Stop = "AtOtherKey"     the loops' stop at a different user key
\*                           (:2325, 2652)
\*   Seek                    above_all_versions_into (:126) followed by
\*                           lvl.seek in skip_user_key (:1489)
\*   ProbePos                above_all_versions_into (:126): user key `u`
\*                           followed by nine 0xff trailer bytes
\*   Insert                  a writer's insertion into the active memtable
\*                           while the iterator is pinned to it; the probe is
\*                           rebuilt for the current key once per skip
\*                           (:1483)
\*   StepDone                the stepping loop has nothing of `u` left to
\*                           consume
\*   SeekDone                the memtable seek to the probe has run
\*                           (:1488-1495)
\*   KeyAfter(stepPos)       the user key the stepping loop stops on
\*   KeyAfter(seekPos)       the user key the memtable seek lands on
\*   SameNextUserKey         the posted skip law: a seek and repeated
\*                           advances land on the same next user key;
\*                           proved for every static list in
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
\*   - Two walks read in different states of the memtable. A walk that runs
\*     later may see a key the earlier one did not, so the invariant compares
\*     the two only within one state.
\*
\* CONFIGURATIONS:
\*   MC_IteratorSkipVersions_Green  the exact probe and the stop at a
\*                                  different user key, writers inserting
\*                                  versions of keys 1, 2 and 3 in any order:
\*                                  both walks read key 2.
\*   MC_IteratorSkipVersions_Red_ProbeCrossesNext
\*                                  the probe's position sorts at or above
\*                                  the next user key 2: seeking reads key 3
\*                                  while stepping reads key 2, and
\*                                  SameNextUserKey breaks.
\*   MC_IteratorSkipVersions_Red_StepCrossesNext
\*                                  the stepping walk has no stop at a
\*                                  different user key: it consumes key 2 and
\*                                  reads key 3 while seeking reads key 2,
\*                                  and SameNextUserKey breaks.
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
  \* "AtOtherKey" for the real stepping loop, or "Never" for one that walks on.
  Stop

\* The current key is one of the user keys.
ASSUME U \in Keys
\* The next two numeric user keys are in the database, so a walk that goes too far reads another key.
ASSUME {U + 1, U + 2} \subseteq Keys
\* The caller's version has a sequence number a writer can assign.
ASSUME StartSeq \in 1..MaxSeq
\* The probe is either exact or the planted bug.
ASSUME Probe \in {"Exact", "TooHigh"}
\* The stepping loop either stops at a different user key or has the planted bug.
ASSUME Stop \in {"AtOtherKey", "Never"}

\* No next user key exists.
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

\* The state that changes from step to step.
VARIABLES
  \* The internal entries in the active memtable, a set in no stored order.
  entries,
  \* Where the stepping walk is: on the last entry it consumed.
  stepPos,
  \* Where the seeking walk is: on the caller's version of U, or at the probe.
  seekPos

\* All variables, for "nothing else changes".
vars == <<entries, stepPos, seekPos>>

\* The start: the caller has seen U at StartSeq and a writer has already put
\* one version of each of the two next keys in the memtable; no older version
\* of U is there yet, so the inserter must add it during the skip.
Init ==
  \* The memtable holds the caller's version and one version of each greater key.
  /\ entries = {Entry(U, StartSeq), Entry(U + 1, 1), Entry(U + 2, 1)}
  \* The stepping walk starts on the version the caller just emitted.
  /\ stepPos = EntryAt(U, StartSeq)
  \* The seeking walk starts on the same version.
  /\ seekPos = EntryAt(U, StartSeq)

\* A writer inserts a version of any key with any sequence number not yet
\* present; it may land anywhere, before or after either walk's position,
\* which over-approximates what the pipeline produces.
Insert(k, s) ==
  \* A user key the database knows and a sequence number a writer may use.
  /\ k \in Keys /\ s \in 1..MaxSeq
  \* That exact version is not already in the memtable.
  /\ Entry(k, s) \notin entries
  \* The new version joins the memtable.
  /\ entries' = entries \cup {Entry(k, s)}
  \* Inserting moves neither walk.
  /\ UNCHANGED <<stepPos, seekPos>>

\* The stepping strategy: the loop consumes the next entry, one at a time.
Step ==
  \* There is an entry after the stepping walk's position.
  /\ HasNext(stepPos, entries)
  \* The loop's stop: it consumes only versions of U. "Never" is the planted bug.
  /\ (Stop = "AtOtherKey" => NextEntry(stepPos, entries).key = U)
  \* Move the stepping walk onto that entry.
  /\ stepPos' = EntryAt(NextEntry(stepPos, entries).key, NextEntry(stepPos, entries).seq)
  \* The memtable and the seeking walk do not change.
  /\ UNCHANGED <<entries, seekPos>>

\* The seek strategy: jump to the probe above all versions of U.
Seek ==
  \* The seeking walk has not sought yet.
  /\ seekPos.kind = "entry"
  \* Jump it to the probe position.
  /\ seekPos' = ProbePos
  \* The memtable and the stepping walk do not change.
  /\ UNCHANGED <<entries, stepPos>>

\* Everything that can happen: the inserter, a step, or the seek.
Next == \E k \in Keys, s \in 1..MaxSeq : Insert(k, s) \/ Step \/ Seek

\* The run: start in Init and take steps of Next, with stuttering allowed.
Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------------------
\* What the walks read
\* ---------------------------------------------------------------------------

\* The user key of the first entry after `pos`: the key a walk there reads next.
KeyAfter(pos) == IF HasNext(pos, entries) THEN NextEntry(pos, entries).key ELSE NoKey

\* The stepping walk has finished: no version of U is right after its position.
StepDone == KeyAfter(stepPos) # U

\* The seeking walk has finished: it is at the probe.
SeekDone == seekPos.kind = "probe"

\* ---------------------------------------------------------------------------
\* What must be true
\* ---------------------------------------------------------------------------

\* Every variable holds the kind of thing its comment says.
TypeOK ==
  \* The memtable holds only real entries for the configured keys and sequences.
  /\ entries \subseteq {Entry(k, s) : k \in Keys, s \in 1..MaxSeq}
  \* The stepping walk is always on an entry.
  /\ stepPos.kind = "entry" /\ stepPos.key \in Keys /\ stepPos.seq \in 1..MaxSeq
  \* The seeking walk is either on an entry or at the probe.
  /\ seekPos.kind \in {"entry", "probe"}
  \* Its key is one of the configured keys, the bad probe's included.
  /\ seekPos.key \in Keys
  \* On an entry, it carries a real sequence number.
  /\ (seekPos.kind = "entry" => seekPos.seq \in 1..MaxSeq)

\* Once both walks have finished, the next key stepping reads is the next key
\* seeking reads, whatever the inserter added before. Both are read from one
\* state of the memtable: two walks that see different insertions may still
\* read different keys.
SameNextUserKey == StepDone /\ SeekDone => KeyAfter(stepPos) = KeyAfter(seekPos)

====
