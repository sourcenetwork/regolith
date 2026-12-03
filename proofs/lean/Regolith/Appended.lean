/-!
# Appended: a transaction reads its own appends back, oldest first

This file backs `proofs/tla/AppendedEntries.tla`, invariants
`INV_AppendedIsCommitOrder`, `INV_RollbackRestores`, `INV_WithdrawTakes` and
`INV_AppendAdds` (configurations `MC_AppendedEntries_Green*`), and the REDs
`MC_AppendedEntries_Red_NewestFirst` and
`MC_AppendedEntries_Red_NoteOutlivesRollback`.

## The story, for a reader who has never seen the code

`Transaction::append` (src/transaction/append.rs) does not write anything at
once. It puts the entry on a queue, the append buffer, and the commit later
gives the queued entries their positions in the log, in the order they were
queued. A position does not exist before that, so the transaction cannot
read its own appends from the log.

`Transaction::appended` reads the queue instead. The queue is kept newest
first (the buffer's chain walk starts at the newest), so `appended` walks it,
keeps the entries of the one log it was asked about, and reverses the result
to give oldest first.

Tiny example. The queue, newest first, is: `(log 2, "x")`, `(log 1, "b")`,
`(log 1, "a")`. Then `appended 1` is `["a", "b"]` and `appended 2` is `["x"]`.
A savepoint taken when the queue held only `(log 1, "a")` and then a
rollback gives the queue back, so `appended 1` is `["a"]` again.

What could go wrong, and what the theorems here show cannot happen, for any
number of appends and logs:

1. `appended_push_same`: an append to a log adds its entry last.
2. `appended_push_other`: an append to another log leaves the answer alone.
3. `rollback_restores`: a rollback to a savepoint gives the queue the
   savepoint saw, so `appended` returns what it returned then
   (`appended_after_rollback`).
4. `appended_is_commit_order`: the answer is the entries of the log among the
   queue taken in the order the commit numbers them, so entry number `i` of
   the answer is the one that takes the `i`-th of this transaction's
   positions in the log.
5. `newest_first_breaks_order`: a RED as a concrete counterexample. Without
   the reversal the answer is newest first and differs from commit order.
6. `appended_is_reversed_with_appended` and `with_appended_is_reversed_appended`:
   `with_appended` hands over exactly the entries `appended` returns, in the
   reverse order, which is how `appended` is built from it.

## Taking an append back

`Transaction::withdraw_appended` (src/transaction/withdraw.rs) takes appends
back before the commit. Nothing leaves the queue: a withdrawal puts a *note*
on it that names the places of the appends it takes back, and a place is an
append's number counted from the oldest end, starting at 0. A reader walks
the queue newest first, meets a note before the appends it names, and leaves
those out. What is left after that is the queue of the first part of this
file, so everything proved there holds for it.

Tiny example. The queue, newest first, is: a note naming place 0, then
`(log 1, "b")` at place 1, then `(log 1, "a")` at place 0. What is pending is
`(log 1, "b")` alone, so `appended 1` is `["b"]`.

7. `live_push_append`: an append made after a note is pending, and changes
   nothing about the older ones.
8. `withdraw_only_removes`: a note only removes; what stays keeps its order.
9. `withdraw_takes_named`: an append a note names counts for nothing, as if a
   blank sat in its place.
10. `withdraw_keeps_unnamed`: an append no note names is pending.
11. `live_after_rollback`: a rollback to a savepoint gives back what was
    pending at the savepoint, whatever appends and notes came after.
12. `appended_live_is_commit_order`: the commit numbers exactly the pending
    entries `appended` lists.
13. `note_outliving_rollback_hides`: a RED as a concrete counterexample. A
    rollback that kept a note made after the savepoint would leave an append
    of before it withdrawn.

How to read the Lean: `def` defines a function, `theorem` states a fact and
its proof follows `:= by`. Lines starting with `--` are comments. A log and an
entry are plain natural numbers.
-/

-- Everything below is named Regolith.Appended.<name>.
namespace Regolith.Appended

/-- One queued append: the log it names and its entry. Mirrors `PendingAppend`
in src/engine/commit/append.rs. -/
abbrev Pending := Nat × Nat

/-- The append buffer, newest append first. Mirrors the chain `walk_chain`
visits: the head of the list is the newest. -/
abbrev Queue := List Pending

/-- `Transaction::append` of `entry` to `log`: the new append goes on the
front, because the front is the newest. -/
def push (log entry : Nat) (q : Queue) : Queue :=
  -- The new append is the newest.
  (log, entry) :: q

/-- The order the commit numbers a queue in: oldest first. -/
def commitOrder (q : Queue) : Queue :=
  -- The queue is newest first, so reversing it gives oldest first.
  q.reverse

/-- `Transaction::appended` for `log`: the entries of that log, oldest first.
The code walks the chain newest first, keeps the entries of the log, and
reverses them. -/
def appended (log : Nat) (q : Queue) : List Nat :=
  -- Keep the entries that name this log, newest first, then reverse them.
  ((q.filter (fun p => decide (p.1 = log))).map (fun p => p.2)).reverse

/-- `Transaction::with_appended` for `log`: the same entries, newest first,
as the walk finds them. Correct for a reader that does not care about order,
and the bug (`newest_first_breaks_order`) when taken for commit order. -/
def appendedNewestFirst (log : Nat) (q : Queue) : List Nat :=
  -- The same walk and filter, with no reversal.
  (q.filter (fun p => decide (p.1 = log))).map (fun p => p.2)

/-- What the commit does with a queue: it numbers the entries of the log among
it, in commit order. This is the list of entries in the order they take
positions. -/
def numbered (log : Nat) (q : Queue) : List Nat :=
  -- Take the oldest-first queue, keep this log's appends, drop the log names.
  ((commitOrder q).filter (fun p => decide (p.1 = log))).map (fun p => p.2)

/-- `appended` keeps the entries of the log, last append last: appending to
the same log adds the entry at the end of the answer. -/
theorem appended_push_same (log entry : Nat) (q : Queue) :
    -- The statement: the old answer with the new entry at the end.
    appended log (push log entry q) = appended log q ++ [entry] := by
  -- Unfold the definitions and let the simplifier do the list algebra.
  simp [appended, push]

/-- An append to another log leaves the answer for this log unchanged. -/
theorem appended_push_other {log other : Nat} (entry : Nat) (q : Queue)
    -- The other append names a different log.
    (h : other ≠ log) :
    -- The statement: the answer for this log is unchanged.
    appended log (push other entry q) = appended log q := by
  -- The new pair names another log, so the filter drops it.
  simp [appended, push, h]

/-- Queueing a list of appends one after another, in the order given. -/
def pushAll (es : List Pending) (q : Queue) : Queue :=
  -- Each one goes on the front of what is there.
  es.foldl (fun acc e => e :: acc) q

/-- Pushing a list one at a time puts the list, reversed, on the front. -/
theorem pushAll_eq (es : List Pending) (q : Queue) :
    -- The statement: the pushes are the reversed list in front of the queue.
    pushAll es q = es.reverse ++ q := by
  -- Generalise the queue, then go through the list one element at a time.
  induction es generalizing q with
  -- No appends: nothing changes.
  | nil => simp [pushAll]
  -- One more append: the induction hypothesis handles the rest.
  | cons e es ih => simp [pushAll] at ih ⊢

/-- A savepoint remembers how many appends the queue held. A rollback to it
drops the newest appends beyond that count. Mirrors `truncate_appends`. -/
def rollback (mark : Nat) (q : Queue) : Queue :=
  -- The extra appends are the newest, which are at the front.
  q.drop (q.length - mark)

/-- A rollback to a savepoint gives the queue back exactly as the savepoint
saw it, whatever was appended after. -/
theorem rollback_restores (q : Queue) (es : List Pending) :
    -- The statement: the rollback gives back the savepoint's queue.
    rollback q.length (pushAll es q) = q := by
  -- Rewrite the pushes as a reversed list on the front.
  rw [pushAll_eq]
  -- The number to drop is the number of appends pushed since the savepoint.
  have hlen : (es.reverse ++ q).length - q.length = es.reverse.length := by
    -- Lengths add, and the extra one cancels.
    simp
  -- Unfold the rollback, then use the length fact.
  unfold rollback
  -- Replace the number to drop by that count.
  rw [hlen]
  -- Dropping exactly the front part leaves the rest.
  exact List.drop_left' rfl

/-- After a rollback to a savepoint, `appended` returns what it returned at
the savepoint. -/
theorem appended_after_rollback (log : Nat) (q : Queue) (es : List Pending) :
    -- The statement: the answer after the rollback is the answer at the savepoint.
    appended log (rollback q.length (pushAll es q)) = appended log q := by
  -- The queue is the one the savepoint saw.
  rw [rollback_restores]

/-- The answer is the log's share of the queue in the order the commit numbers
it: entry `i` of the answer takes the `i`-th of this transaction's positions. -/
theorem appended_is_commit_order (log : Nat) (q : Queue) :
    -- The statement: the answer is the commit's numbering of this log.
    appended log q = numbered log q := by
  -- Filtering and mapping commute with reversal.
  simp [appended, numbered, commitOrder, List.filter_reverse, List.map_reverse]

/-- RED: with no reversal the answer is not in commit order. Two appends to
one log, `7` then `8`, give `[8, 7]` where the commit numbers `[7, 8]`. -/
theorem newest_first_breaks_order :
    -- The statement: the unreversed answer differs from the numbering.
    appendedNewestFirst 1 (push 1 8 (push 1 7 [])) ≠ numbered 1 (push 1 8 (push 1 7 [])) := by
  -- Evaluate both sides: `[8, 7]` against `[7, 8]`.
  decide

/-- `appended` is `with_appended`'s answer reversed: the code collects what
`with_appended` visits and reverses it. -/
theorem appended_is_reversed_with_appended (log : Nat) (q : Queue) :
    -- The statement: reversing the newest-first answer gives `appended`.
    appended log q = (appendedNewestFirst log q).reverse := by
  -- Both sides are the same filter and map, reversed.
  rfl

/-- `with_appended` visits the entries `appended` returns, newest first: the
same entries, none more and none fewer, in the reverse order. -/
theorem with_appended_is_reversed_appended (log : Nat) (q : Queue) :
    -- The statement: the newest-first answer is `appended` read backwards.
    appendedNewestFirst log q = (appended log q).reverse := by
  -- Unfold `appended`; reversing twice gives the list back.
  simp [appended, appendedNewestFirst]

/-- One thing on the append queue. Mirrors `Queued` in
src/transaction/withdraw.rs. -/
inductive Item where
  -- An `append` call: the log it names and its entry (`Queued::Append`).
  | app (log entry : Nat)
  -- A withdrawal's note: the places it takes back (`Queued::Withdrawal`).
  | note (places : List Nat)

/-- The append queue as the transaction holds it, newest first, notes
included. The place of a thing is the number of things older than it. -/
abbrev Raw := List Item

/-- The walk over the queue, newest first, carrying the places the notes met
so far have named: an append at a named place is left out, any other is
kept, and a note adds its places. Mirrors `walk_pending` and `Owed`. -/
def resolve (taken : List Nat) : Raw → Queue
  -- The oldest end: nothing is left.
  | [] => []
  -- An append: its place is the number of things behind it.
  | Item.app log entry :: older =>
    -- A named place is skipped; any other append is pending.
    if older.length ∈ taken then resolve taken older else (log, entry) :: resolve taken older
  -- A note: its places are named from here on.
  | Item.note places :: older => resolve (places ++ taken) older

/-- The appends still pending: the walk begun with no place named. This is
what the commit numbers and what `appended` reads. -/
def live (r : Raw) : Queue :=
  -- No note has been met yet.
  resolve [] r

/-- An append made now is pending, and what was pending before it still is:
an earlier note neither takes the new append back nor lets go of one it
took. -/
theorem live_push_append (log entry : Nat) (r : Raw) :
    -- The statement: the new append in front of what was pending.
    live (Item.app log entry :: r) = (log, entry) :: live r := by
  -- No place is named when the walk starts, so the newest append is kept.
  simp [live, resolve]

/-- After an append, `appended` for its log gives what it gave before with
the new entry last, notes or no notes. -/
theorem appended_live_push_same (log entry : Nat) (r : Raw) :
    -- The statement: the old answer with the new entry at the end.
    appended log (live (Item.app log entry :: r)) = appended log (live r) ++ [entry] := by
  -- The new append is in front of the pending ones.
  rw [live_push_append]
  -- That is the law for a queue without notes.
  exact appended_push_same log entry (live r)

/-- Naming more places never brings an append in: the walk with more places
named gives a part of what the walk with fewer gives, in the same order. -/
theorem resolve_mono {fewer more : List Nat} (r : Raw)
    -- Every place named in the smaller list is named in the larger.
    (h : ∀ p, p ∈ fewer → p ∈ more) :
    -- The statement: the larger list leaves a sublist.
    (resolve more r).Sublist (resolve fewer r) := by
  -- Go through the queue from the newest, for any two such lists.
  induction r generalizing fewer more with
  -- An empty queue leaves nothing either way.
  | nil => simp [resolve]
  -- One more thing in front: an append or a note.
  | cons item older ih =>
    -- Look at which it is.
    cases item with
    -- An append: is its place named in the smaller list?
    | app log entry =>
      -- Split on that.
      by_cases hf : older.length ∈ fewer
      -- Named in the smaller list, so named in the larger: skipped by both.
      · simp [resolve, hf, h _ hf, ih h]
      -- Not named in the smaller list: is it named in the larger?
      · by_cases hm : older.length ∈ more
        -- Only the larger list skips it: a sublist, one element short.
        · simp [resolve, hf, hm, List.Sublist.cons, ih h]
        -- Neither skips it: it is kept on both sides.
        · simp [resolve, hf, hm, ih h]
    -- A note adds the same places to both lists, which keeps one inside the other.
    | note places =>
      -- Unfold the walk at the note.
      simp only [resolve]
      -- The induction hypothesis applies to the two grown lists.
      apply ih
      -- A place in the grown smaller list is in the note or in the smaller list.
      intro p hp
      -- Split the membership in the appended list.
      rcases List.mem_append.mp hp with hn | ho
      -- In the note: it is in the grown larger list too.
      · exact List.mem_append.mpr (Or.inl hn)
      -- In the smaller list: it is in the larger, so in the grown larger.
      · exact List.mem_append.mpr (Or.inr (h p ho))

/-- A withdrawal only removes: what is pending after a note is a part of what
was pending before it, in the same order. -/
theorem withdraw_only_removes (places : List Nat) (r : Raw) :
    -- The statement: the pending appends after the note are a sublist.
    (live (Item.note places :: r)).Sublist (live r) := by
  -- After the note the walk names its places; before, it named none.
  simp only [live, resolve]
  -- Naming more places leaves a sublist, and no place is in the empty list.
  exact resolve_mono r (by simp)

/-- An append whose place is named counts for nothing: the walk gives what it
would give with a blank (a note naming nothing) in the append's place,
whatever is queued in front of it. -/
theorem resolve_named_is_blank (taken : List Nat) (newer older : Raw) (log entry : Nat)
    -- The append's place, the number of things behind it, is named.
    (h : older.length ∈ taken) :
    -- The statement: the append could as well be a blank.
    resolve taken (newer ++ Item.app log entry :: older)
      = resolve taken (newer ++ Item.note [] :: older) := by
  -- Go through the things in front of the append, for any named places.
  induction newer generalizing taken with
  -- Nothing in front: the append is skipped, and so is the blank.
  | nil => simp [resolve, h]
  -- One more thing in front: an append or a note.
  | cons item rest ih =>
    -- Look at which it is.
    cases item with
    -- An append in front: its place is the same on both sides, since the blank is one thing too.
    | app l e => simp [resolve, ih taken h]
    -- A note in front: the append's place stays named.
    | note ps => simp [resolve, ih (ps ++ taken) (List.mem_append.mpr (Or.inr h))]

/-- A note takes back the appends it names: an append at a named place is as
if a blank sat there, so it is not pending and the commit never sees it. -/
theorem withdraw_takes_named (places : List Nat) (newer older : Raw) (log entry : Nat)
    -- The note names the append's place.
    (h : older.length ∈ places) :
    -- The statement: after the note, the append counts as a blank.
    live (Item.note places :: (newer ++ Item.app log entry :: older))
      = live (Item.note places :: (newer ++ Item.note [] :: older)) := by
  -- After the note the walk names its places.
  simp only [live, resolve, List.append_nil]
  -- An append at a named place is a blank.
  exact resolve_named_is_blank places newer older log entry h

/-- An append no note names is pending: with its place not named at the
start, and named by no note in front of it, the walk hands it out. -/
theorem resolve_keeps_unnamed (taken : List Nat) (newer older : Raw) (log entry : Nat)
    -- Its place is not named when the walk starts.
    (h : older.length ∉ taken)
    -- No note in front of it names its place.
    (hn : ∀ ps, Item.note ps ∈ newer → older.length ∉ ps) :
    -- The statement: the append is among the pending ones.
    (log, entry) ∈ resolve taken (newer ++ Item.app log entry :: older) := by
  -- Go through the things in front of the append, for any named places.
  induction newer generalizing taken with
  -- Nothing in front: its place is not named, so it is kept, first.
  | nil => simp [resolve, h]
  -- One more thing in front: an append or a note.
  | cons item rest ih =>
    -- The notes behind this thing do not name the place either.
    have hrest : ∀ ps, Item.note ps ∈ rest → older.length ∉ ps :=
      -- A note of the rest is a note of the whole front.
      fun ps hps => hn ps (List.mem_cons_of_mem _ hps)
    -- Look at which thing is in front.
    cases item with
    -- An append in front: kept or skipped, ours is still found behind it.
    | app l e =>
      -- Ours is among what the walk gives from the rest.
      have hin := ih taken h hrest
      -- Unfold the walk at the append in front.
      simp only [List.cons_append, resolve]
      -- Whether that append is skipped or kept, ours is in the result.
      split
      -- Skipped: the result is the walk of the rest.
      · exact hin
      -- Kept: the result is that append in front of the walk of the rest.
      · exact List.mem_cons_of_mem _ hin
    -- A note in front: it does not name our place, so the place stays unnamed.
    | note ps =>
      -- The place is in neither the note nor the places named so far.
      have hnot : older.length ∉ ps ++ taken := by
        -- Being in the appended list means being in one of the two.
        intro hmem
        -- Split the two cases.
        rcases List.mem_append.mp hmem with h1 | h2
        -- In the note: the note is in front of the append, which is excluded.
        · exact hn ps (List.mem_cons_self) h1
        -- In the places named so far: excluded too.
        · exact h h2
      -- Unfold the walk at the note and use the induction hypothesis.
      simpa [resolve] using ih (ps ++ taken) hnot hrest

/-- A withdrawal leaves alone what it does not name: an append whose place is
named by no note is pending. -/
theorem withdraw_keeps_unnamed (newer older : Raw) (log entry : Nat)
    -- No note in front of the append names its place.
    (hn : ∀ ps, Item.note ps ∈ newer → older.length ∉ ps) :
    -- The statement: the append is pending.
    (log, entry) ∈ live (newer ++ Item.app log entry :: older) := by
  -- The walk starts with no place named.
  exact resolve_keeps_unnamed [] newer older log entry (by simp) hn

/-- A rollback to a savepoint on the queue with its notes: the mark is the
number of things queued, appends and notes alike. Mirrors
`truncate_appends`. -/
def rawRollback (mark : Nat) (r : Raw) : Raw :=
  -- The things queued since are the newest, which are at the front.
  r.drop (r.length - mark)

/-- A rollback to a savepoint gives the queue back exactly as the savepoint
saw it, whatever appends and notes were queued after. -/
theorem raw_rollback_restores (r later : Raw) :
    -- The statement: the rollback gives back the savepoint's queue.
    rawRollback r.length (later ++ r) = r := by
  -- The number to drop is the number of things queued since the savepoint.
  have hlen : (later ++ r).length - r.length = later.length := by
    -- Lengths add, and the extra one cancels.
    simp
  -- Unfold the rollback.
  unfold rawRollback
  -- Replace the number to drop by that count.
  rw [hlen]
  -- Dropping exactly the front part leaves the rest.
  exact List.drop_left' rfl

/-- After a rollback to a savepoint, what is pending is what was pending at
the savepoint: the appends made since are gone, and the appends a note made
since took back are pending again. -/
theorem live_after_rollback (r later : Raw) :
    -- The statement: the pending appends are the savepoint's.
    live (rawRollback r.length (later ++ r)) = live r := by
  -- The queue is the one the savepoint saw.
  rw [raw_rollback_restores]

/-- The commit numbers exactly the pending entries `appended` lists, in that
order: a withdrawn append gets no position. -/
theorem appended_live_is_commit_order (log : Nat) (r : Raw) :
    -- The statement: the answer is the commit's numbering of what is pending.
    appended log (live r) = numbered log (live r) := by
  -- That is the law for a queue without notes.
  exact appended_is_commit_order log (live r)

/-- RED: a rollback that kept the notes made after the savepoint. The
savepoint saw one append, `7` to log 1, at place 0; a note then named place
0. With the note kept, nothing is pending, where the savepoint saw `7`. -/
theorem note_outliving_rollback_hides :
    -- The statement: the kept note leaves a different pending queue.
    live [Item.note [0], Item.app 1 7] ≠ live [Item.app 1 7] := by
  -- Evaluate both sides: the empty queue against `[(1, 7)]`.
  decide

-- Close the namespace.
end Regolith.Appended
