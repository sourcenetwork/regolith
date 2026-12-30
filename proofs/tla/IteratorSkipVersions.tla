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
\* lands below the cursor. The model's Insert lets a version of `u` or of a
\* later key land anywhere, including below the cursor: it over-approximates
\* what the pipeline produces, so the GREEN result covers the real case. The
\* exact probe sorts below every greater user key, so only versions of `u`
\* can land between the cursor and the probe.
\*
\* Tiny example. User key `1` was written at sequence 3 (the version the
\* caller saw), at sequence 2 and at sequence 1, and user key `2` was
\* written at sequence 1. The internal-key order is newest sequence first
\* inside one user key, then the next user key:
\*   `[1/3, 1/2, 1/1, 2/1]`.
\* Stepping past `1` consumes `1/2` and `1/1` and lands on `2/1`. Seeking to
\* the exact probe of `1` lands on `2/1` in one step. If a writer inserts
\* `1/4` while the cursor is at `1/3`, it sorts before the cursor and both
\* ways still land on `2/1`. If a writer inserts `1/0` (an older version),
\* it sorts between the cursor and the probe and both ways still land on
\* `2/1`. If a writer inserts `2/2` or `2/3`, both ways still land on key 2.
\*
\* What must never happen: the two ways must never land on different next
\* user keys. A probe whose position sorts at or above the next user key
\* crosses into it, so seeking skips that key's first version while stepping
\* lands on it; MC_*_Red_* plants that bug and must break
\* `SameNextUserKey`.
\*
\* CORRESPONDENCE TO THE CODE (src/engine/iterator.rs):
\*   action/variable         Rust it mirrors
\*   entries                 the internal entries of the active memtable's
\*                           level cursor, sorted by compare_internal_keys
\*                           (src/engine/internal_key.rs:75)
\*   cursor EntryAt(u, s)    the level cursor sitting on the newest version
\*                           of `u` the caller already emitted,
\*                           current_idx (src/engine/iterator.rs:1367) and
\*                           consume_curr_user_key_forward (:2304) or
\*                           consume_user_key_forward (:2647)
\*   Step                    one lvl.advance() inside the caller's loop
\*                           (src/engine/iterator.rs:2339, 2666), which
\*                           table levels and the no-skip path use
\*   Seek                    above_all_versions_into (:126) followed by
\*                           lvl.seek in skip_user_key (:1489)
\*   ProbePos                above_all_versions_into (:126): user key `u`
\*                           followed by nine 0xff trailer bytes
\*   Insert                  a writer's insertion into the active memtable
\*                           while the iterator is pinned to it; the probe is
\*                           rebuilt for the current key once per skip
\*                           (:1483)
\*   AdvanceLanding          where the caller's advance loop stops: the
\*                           first key of a user key greater than `u`
\*                           (the `uk != user_key` stop at :2325, 2652)
\*   SeekLanding             where the memtable seek to the probe lands:
\*                           the key after the probe (:1488-1495)
\*   SameNextUserKey         the posted skip law: a seek and repeated
\*                           advances land on the same next user key;
\*                           proved for every static list in
\*                           proofs/lean/Regolith/IteratorSkipVersions.lean
\*
\* WHAT IS LEFT OUT, and why that loses nothing:
\*   - Other levels. The model is one level's cursor. Each level is skipped
\*     by the same rule and pick_smallest then takes the smallest head, so
\*     the same argument applies per level.
\*   - Value types and the exact trailer bytes. Only the order matters:
\*     newer sequence numbers sort first within a user key, and any real
\*     trailer sorts below the probe's all-0xff trailer.
\*   - A scan that stops before seeing the next key. The invariant concerns
\*     what the two strategies do to the cursor, not when the caller reads.
\*
\* CONFIGURATIONS:
\*   MC_IteratorSkipVersions_Green  the exact probe, writers inserting
\*                                  versions of `u` and the next key in any
\*                                  order: both strategies land on key 2.
\*   MC_IteratorSkipVersions_Red_ProbeCrossesNext
\*                                  the probe's position sorts at or above
\*                                  the next user key 2: seeking lands past
\*                                  key 2 while stepping lands on it, and
\*                                  SameNextUserKey breaks.
\* Numbers, sequences and sets of entries.
EXTENDS Naturals, FiniteSets

\* The fixed inputs of a configuration.
CONSTANTS
  \* The user keys in the database, `u` and the next user key.
  Keys,
  \* The current user key whose older versions are being skipped.
  U,
  \* The highest sequence number a writer may assign.
  MaxSeq,
  \* The sequence number of the version the caller already emitted.
  StartSeq,
  \* "Exact" for the real probe, or "TooHigh" for a probe at or above the next key.
  Probe

\* The current key is one of the user keys.
ASSUME U \in Keys
\* The next numeric user key is in the database, so a bad probe can cross it.
ASSUME U + 1 \in Keys
\* The caller's version has a sequence number a writer can assign.
ASSUME StartSeq \in 1..MaxSeq
\* The probe is either exact or the planted bug.
ASSUME Probe \in {"Exact", "TooHigh"}

\* No next user key exists, for the advance and seek landings.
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
  \* Where the scan's cursor is: on a version of U, or at the probe.
  cursor

\* Both variables, for "nothing else changes".
vars == <<entries, cursor>>

\* The start: the caller has seen U at StartSeq and a writer has already put
\* one version of the next key in the memtable; no older version of U is
\* there yet, so the inserter must add it during the skip.
Init ==
  \* The memtable holds the caller's version and one version of the next key.
  /\ entries = {Entry(U, StartSeq), Entry(U + 1, 1)}
  \* The cursor sits on the version the caller just emitted.
  /\ cursor = EntryAt(U, StartSeq)

\* A writer inserts a version of any key with any sequence number not yet
\* present; it may land anywhere, including below the cursor, which
\* over-approximates what the pipeline produces.
Insert(k, s) ==
  \* A user key the database knows and a sequence number a writer may use.
  /\ k \in Keys /\ s \in 1..MaxSeq
  \* That exact version is not already in the memtable.
  /\ Entry(k, s) \notin entries
  \* The new version joins the memtable.
  /\ entries' = entries \cup {Entry(k, s)}
  \* Inserting does not move the cursor.
  /\ UNCHANGED cursor

\* The stepping strategy: consume the next version of U one at a time.
Step ==
  \* The cursor sits on an entry.
  /\ cursor.kind = "entry"
  \* There is a next entry after it, and that entry is another version of U.
  /\ HasNext(cursor, entries) /\ NextEntry(cursor, entries).key = U
  \* Move the cursor onto that next version of U.
  /\ cursor' = EntryAt(NextEntry(cursor, entries).key, NextEntry(cursor, entries).seq)
  \* The memtable does not change.
  /\ UNCHANGED entries

\* The seek strategy: jump the cursor to the probe above all versions of U.
Seek ==
  \* The cursor sits on an entry.
  /\ cursor.kind = "entry"
  \* Jump it to the probe position.
  /\ cursor' = ProbePos
  \* The memtable does not change.
  /\ UNCHANGED entries

\* The next user key reached by stepping past every version of U from the
\* start entry, ignoring newer versions that sort before the start entry.
AdvanceLanding ==
  \* Entries strictly after the version the caller emitted.
  LET after == EntriesAfter(EntryAt(U, StartSeq), entries)
  \* Entries after the start that are not older versions of U.
      others == {e \in after : e.key # U}
  \* If none remain, there is no next key; otherwise take the smallest.
  IN IF others = {} THEN NoKey ELSE MinEntry(others).key

\* The next user key reached by seeking to the probe.
SeekLanding ==
  \* Entries strictly after the probe position.
  LET after == EntriesAfter(ProbePos, entries)
  \* If none remain, there is no next key; otherwise take the smallest.
  IN IF after = {} THEN NoKey ELSE MinEntry(after).key

\* Everything that can happen: the inserter, the stepping strategy, or the
\* seek strategy.
Next == \E k \in Keys, s \in 1..MaxSeq : Insert(k, s) \/ Step \/ Seek

\* The run: start in Init and take steps of Next, with stuttering allowed.
Spec == Init /\ [][Next]_vars

\* ---------------------------------------------------------------------------
\* What must be true
\* ---------------------------------------------------------------------------

\* Every variable holds the kind of thing its comment says.
TypeOK ==
  \* The memtable holds only real entries for the configured keys and sequences.
  /\ entries \subseteq {Entry(k, s) : k \in Keys, s \in 1..MaxSeq}
  \* The cursor is either on an entry or at the probe.
  /\ cursor.kind \in {"entry", "probe"}
  \* The cursor's key is one of the keys or the crossed-to key of the bad probe.
  /\ cursor.key \in Keys \cup {U + 1}
  \* A cursor on an entry carries a real sequence number.
  /\ (cursor.kind = "entry" => cursor.seq \in 1..MaxSeq)

\* Once the cursor sits at the probe, the next key it lands on is the key
\* repeated advances past U find in the same memtable, whatever the inserter
\* added before. Both landings read one state: two scans that see different
\* insertions may still land on different keys.
SameNextUserKey == cursor.kind = "probe" => AdvanceLanding = SeekLanding

====
