/-!
# BoundedCount: a count many transactions change, never past its bound

This file backs `proofs/tla/BoundedCount.tla`, invariants `INV_Bound`,
`INV_CountIsPile`, `INV_RollbackRestores` and `INV_RefusedOnlyAfterARace`
(configurations `MC_BoundedCount_Green*`), and the REDs
`MC_BoundedCount_Red_EarlyOnly`, `MC_BoundedCount_Red_FromSnapshot`,
`MC_BoundedCount_Red_ElidesCounted` and `MC_BoundedCount_Red_ExemptsCounted`.

## The story, for a reader who has never seen the code

A program keeps a pile of things that must never hold more than a bound, and
regolith keeps the size of the pile as a number under one key: the count.
`Transaction::bounded_add` and `Transaction::bounded_sub`
(src/transaction/bounded.rs) do not write the count. They queue a change, and
when the transaction commits, the commit reads the count the commits before
it left, adds the transaction's net change, and either writes the new count
or refuses the whole commit (`settle_count` in src/engine/commit/bounded.rs).

Each call also answers early, from the count the transaction began with plus
the changes it has queued itself.

Tiny example. The bound is 2 and the count is 1. Two transactions each queue
`+1`, and each is told there is room. The first commit reads 1 and writes 2.
The second reads 2; `2 + 1` passes the bound, so it is refused and the count
stays 2.

What could go wrong, and what the theorems here show cannot happen, for any
numbers:

1. `settle_is_the_sum`: an accepted decision writes exactly the old count
   plus the change, never a clamped or bent number.
2. `settle_within_bound`: a count within its bound stays within it.
3. `decrease_is_never_refused_for_the_bound`: a decrease that does not pass
   zero is accepted whatever the bound.
4. `commit_keeps_count_equal_pile` and `commits_keep_count_equal_pile`: the
   count is the size of the pile after any series of commits, accepted or
   refused.
5. `commits_stay_within_bound`: and it is within the bound after any series.
6. `rollback_restores_net`: a rollback to a savepoint gives back the queued
   net the savepoint saw.
7. `checked_add_keeps_range`, `checked_sub_keeps_range` and
   `alone_commit_passes`: a transaction whose calls all passed their early
   check commits when no other commit changed the count meanwhile.
8. `repeat_conflicts_keeps_count_equal_pile`: a commit whose counted writes
   another commit already made conflicts, and so leaves the count equal to
   the pile.
9. `early_only_passes_the_bound`, `from_snapshot_loses_a_commit` and
   `elided_repeat_counts_twice`: REDs as concrete counterexamples.

How to read the Lean: `def` defines a function, `theorem` states a fact and
its proof follows `:= by`. Lines starting with `--` are comments. `Nat` is a
whole number from 0 up, `Int` may be negative.
-/

-- Everything below is named Regolith.BoundedCount.<name>.
namespace Regolith.BoundedCount

/-- One decision of the ordered step: the count `held`, the commit's net
change `delta` and the `bound` give the new count, or `none` when the commit
is refused. Mirrors `settle_count` in src/engine/commit/bounded.rs. -/
def settle (held : Nat) (delta : Int) (bound : Nat) : Option Nat :=
  -- An increase that would pass the bound is refused.
  if 0 < delta ∧ (bound : Int) < held + delta then none
  -- A change that would pass zero is refused.
  else if (held : Int) + delta < 0 then none
  -- Otherwise the new count is the old one plus the change.
  else some (held + delta).toNat

/-- An accepted decision writes exactly the old count plus the change. -/
theorem settle_is_the_sum {held bound next : Nat} {delta : Int}
    -- The decision was accepted with `next`.
    (h : settle held delta bound = some next) :
    -- The statement: the new count is the sum, as a number that may not be negative.
    (next : Int) = held + delta := by
  -- Open the definition in the hypothesis.
  unfold settle at h
  -- Go through the three branches.
  split at h
  -- Refused for the bound: the hypothesis says `none = some`, impossible.
  · exact absurd h (by simp)
  -- Not refused for the bound: look at the second test.
  · split at h
    -- Refused for passing zero: impossible in the same way.
    · exact absurd h (by simp)
    -- Accepted: the written count is the sum, which is not negative.
    · have hn : (held + delta).toNat = next := by
        -- The two `some` values are equal.
        simpa using h
      -- Arithmetic on the sum, which is at least 0 here.
      omega

/-- A count within its bound stays within it: an increase is checked against
the bound, and a decrease only lowers the count. -/
theorem settle_within_bound {held bound next : Nat} {delta : Int}
    -- The decision was accepted with `next`.
    (h : settle held delta bound = some next)
    -- The count was within the bound before.
    (hb : held ≤ bound) :
    -- The statement: it is within the bound after.
    next ≤ bound := by
  -- The new count is the sum.
  have hs := settle_is_the_sum h
  -- Open the definition in the hypothesis.
  unfold settle at h
  -- Go through the branches.
  split at h
  -- Refused for the bound: impossible, the decision was accepted.
  · exact absurd h (by simp)
  -- Not refused for the bound: either no increase, or the sum is within it.
  · omega

/-- A decrease that does not pass zero is accepted whatever the bound, even a
bound below the count. -/
theorem decrease_is_never_refused_for_the_bound (held bound : Nat) (delta : Int)
    -- The change is no increase.
    (hd : delta ≤ 0)
    -- The count does not pass zero.
    (hz : 0 ≤ (held : Int) + delta) :
    -- The statement: the decision is accepted with the sum.
    settle held delta bound = some (held + delta).toNat := by
  -- The first test fails: the change is not positive.
  have h1 : ¬(0 < delta ∧ (bound : Int) < held + delta) := by omega
  -- The second test fails: the sum is not negative.
  have h2 : ¬((held : Int) + delta < 0) := by omega
  -- Open the definition and take the last branch.
  simp only [settle, h1, h2, ite_false]

/-- The committed state: the count, and the size of the pile the committed
writes hold. The pile is an `Int` so that a wrong model could drive it below
zero and be caught. -/
abbrev State := Nat × Int

/-- One commit with net change `delta`: accepted, it changes the count and
the pile together; refused, it changes nothing. Mirrors a commit whose count
put rides in the record of its other writes. -/
def commit (bound : Nat) (s : State) (delta : Int) : State :=
  -- Decide from the committed count.
  match settle s.1 delta bound with
  -- Accepted: the new count, and the pile moved by the same change.
  | some next => (next, s.2 + delta)
  -- Refused: nothing is applied.
  | none => s

/-- One commit keeps the count equal to the pile. -/
theorem commit_keeps_count_equal_pile (bound : Nat) (s : State) (delta : Int)
    -- The count is the pile before.
    (h : (s.1 : Int) = s.2) :
    -- The statement: the count is the pile after.
    ((commit bound s delta).1 : Int) = (commit bound s delta).2 := by
  -- Open the commit and look at the decision.
  unfold commit
  -- Accepted or refused.
  cases hd : settle s.1 delta bound with
  -- Refused: the state is unchanged.
  | none => simpa using h
  -- Accepted: the new count is the old plus the change, as the pile is.
  | some next =>
    -- The written count is the sum.
    have hs := settle_is_the_sum hd
    -- Both sides moved by the same change.
    simp only
    -- Arithmetic.
    omega

/-- One commit keeps the count within the bound. -/
theorem commit_stays_within_bound (bound : Nat) (s : State) (delta : Int)
    -- The count is within the bound before.
    (h : s.1 ≤ bound) :
    -- The statement: it is within the bound after.
    (commit bound s delta).1 ≤ bound := by
  -- Open the commit and look at the decision.
  unfold commit
  -- Accepted or refused.
  cases hd : settle s.1 delta bound with
  -- Refused: the state is unchanged.
  | none => simpa using h
  -- Accepted: the decision keeps the bound.
  | some next => exact settle_within_bound hd h

/-- Any series of commits, each decided from the state the one before left,
keeps the count equal to the pile. -/
theorem commits_keep_count_equal_pile (bound : Nat) (deltas : List Int) (s : State)
    -- The count is the pile at the start.
    (h : (s.1 : Int) = s.2) :
    -- The statement: it is at the end.
    ((deltas.foldl (commit bound) s).1 : Int) = (deltas.foldl (commit bound) s).2 := by
  -- Go through the commits in order, for any starting state.
  induction deltas generalizing s with
  -- No commit: the start is the end.
  | nil => simpa using h
  -- One commit, then the rest from the state it left.
  | cons d ds ih => exact ih (commit bound s d) (commit_keeps_count_equal_pile bound s d h)

/-- Any series of commits keeps the count within the bound. -/
theorem commits_stay_within_bound (bound : Nat) (deltas : List Int) (s : State)
    -- The count is within the bound at the start.
    (h : s.1 ≤ bound) :
    -- The statement: it is at the end.
    (deltas.foldl (commit bound) s).1 ≤ bound := by
  -- Go through the commits in order, for any starting state.
  induction deltas generalizing s with
  -- No commit: the start is the end.
  | nil => simpa using h
  -- One commit, then the rest from the state it left.
  | cons d ds ih => exact ih (commit bound s d) (commit_stays_within_bound bound s d h)

/-- The net of a transaction's queued changes, oldest first. Mirrors
`queued_change` in src/transaction/bounded.rs. -/
def net : List Int → Int
  -- Nothing queued: no change.
  | [] => 0
  -- One change plus the net of the rest.
  | d :: ds => d + net ds

/-- The net of two queues one after the other is the sum of their nets. -/
theorem net_append (a b : List Int) :
    -- The statement: nets add.
    net (a ++ b) = net a + net b := by
  -- Go through the first queue.
  induction a with
  -- Empty: the net of the second alone.
  | nil => simp [net]
  -- One change in front: use the induction hypothesis and reorder the sum.
  | cons d ds ih => simp [net, ih, Int.add_assoc]

/-- A rollback to a savepoint that marked `mark` queued changes keeps the
first `mark`. Mirrors `truncate_counts`. -/
def rollback (mark : Nat) (q : List Int) : List Int :=
  -- The changes queued before the savepoint are the first ones.
  q.take mark

/-- A rollback to a savepoint gives back the queued net the savepoint saw,
whatever was queued after. -/
theorem rollback_restores_net (q later : List Int) :
    -- The statement: the net after the rollback is the net at the savepoint.
    net (rollback q.length (q ++ later)) = net q := by
  -- Taking as many as the first queue holds gives the first queue.
  simp [rollback]

/-- A `bounded_add` that passes its early check keeps the count the
transaction reads between zero and the bound. -/
theorem checked_add_keeps_range (snap bound : Nat) (q : List Int) (n : Nat)
    -- The count the transaction reads is not negative.
    (hz : 0 ≤ (snap : Int) + net q)
    -- The early check passed: the count read plus `n` is within the bound.
    (hc : (snap : Int) + net q + n ≤ bound) :
    -- The statement: with the change queued, the count read is in range.
    0 ≤ (snap : Int) + net (q ++ [(n : Int)]) ∧ (snap : Int) + net (q ++ [(n : Int)]) ≤ bound := by
  -- The new net is the old one plus `n`.
  rw [net_append]
  -- Evaluate the net of the one new change.
  simp only [net]
  -- Arithmetic.
  omega

/-- A `bounded_sub` that passes its early check keeps the count the
transaction reads between zero and the bound. -/
theorem checked_sub_keeps_range (snap bound : Nat) (q : List Int) (n : Nat)
    -- The count the transaction reads is within the bound.
    (hb : (snap : Int) + net q ≤ bound)
    -- The early check passed: the count read holds at least `n`.
    (hc : 0 ≤ (snap : Int) + net q - n) :
    -- The statement: with the change queued, the count read is in range.
    0 ≤ (snap : Int) + net (q ++ [-(n : Int)]) ∧ (snap : Int) + net (q ++ [-(n : Int)]) ≤ bound := by
  -- The new net is the old one less `n`.
  rw [net_append]
  -- Evaluate the net of the one new change.
  simp only [net]
  -- Arithmetic.
  omega

/-- A transaction whose queued net keeps the count it reads in range, which
its checked calls ensure, commits when the count is still the one it began
with: without a race, an answer of "there is room" at each call is kept at
the commit. -/
theorem alone_commit_passes (snap bound : Nat) (q : List Int)
    -- The count the transaction reads is not negative.
    (hz : 0 ≤ (snap : Int) + net q)
    -- And it is within the bound.
    (hb : (snap : Int) + net q ≤ bound) :
    -- The statement: decided from the unchanged count, the commit is accepted.
    settle snap (net q) bound = some ((snap : Int) + net q).toNat := by
  -- The first test fails: the sum is within the bound.
  have h1 : ¬(0 < net q ∧ (bound : Int) < snap + net q) := by omega
  -- The second test fails: the sum is not negative.
  have h2 : ¬((snap : Int) + net q < 0) := by omega
  -- Open the definition and take the last branch.
  simp only [settle, h1, h2, ite_false]

/-- A commit whose counted writes repeat what another commit already wrote:
they store what their keys hold, so the pile does not change. With `elide`
false, the real code, the commit conflicts and applies nothing. With `elide`
true, the bug, the writes are let through as for a commit that changes no
count, and the count is decided as for any commit. The writes are let
through for one of two reasons, and the arithmetic is the same for both: the
bytes are the ones the key holds, or the caller declared the key
content-addressed. Mirrors `validate` with `counted` in
src/engine/commit/txn.rs and `exempt_content_addressed` with `counted` in
src/transaction/policy.rs. -/
def commitRepeat (elide : Bool) (bound : Nat) (s : State) (delta : Int) : State :=
  -- The real code: a conflict, nothing applied.
  if elide = false then s
  -- The bug: decide the count from the committed one.
  else match settle s.1 delta bound with
    -- Accepted: the count moves, and the pile stays as the other commit left it.
    | some next => (next, s.2)
    -- Refused: nothing is applied.
    | none => s

/-- A commit that repeats another commit's writes conflicts, and so keeps the
count equal to the pile. -/
theorem repeat_conflicts_keeps_count_equal_pile (bound : Nat) (s : State) (delta : Int)
    -- The count is the pile before.
    (h : (s.1 : Int) = s.2) :
    -- The statement: the count is the pile after.
    ((commitRepeat false bound s delta).1 : Int) = (commitRepeat false bound s delta).2 := by
  -- The real code applies nothing, so the state is the one before.
  simpa [commitRepeat] using h

/-- RED: a commit that changes a count is let through when its writes store
what their keys already hold, or are exempt as content-addressed. With a
bound of 5, two transactions put the same entry and each queue `+1`. The first commit leaves a count of 1 and a
pile of 1. The second's put changes nothing; let through, its change takes
the count to 2 while the pile holds 1. -/
theorem elided_repeat_counts_twice :
    -- The statement: after the first commit and the repeat, the count is 2 and the pile 1.
    commitRepeat true 5 (commit 5 (0, 0) 1) 1 = (2, 1) := by
  -- Evaluate both commits.
  decide

/-- RED: a commit that trusts the early answers. With a bound of 2 and a
count of 0, two transactions are each told `+2` fits. The real second commit
is refused; applying both gives 4. -/
theorem early_only_passes_the_bound :
    -- The statement: the real decision refuses, and the unchecked sum passes the bound.
    settle 2 2 2 = none ∧ (2 : Nat) < 0 + 2 + 2 := by
  -- Evaluate both parts.
  decide

/-- RED: a commit that adds to the count its transaction began with. Two
transactions begin at 0 and each queue `+1`. Decided in turn the count is 2;
decided from the snapshot both write 1, and one thing in the pile is not
counted. -/
theorem from_snapshot_loses_a_commit :
    -- The statement: the real series ends at 2, the snapshot decision at 1.
    ([1, 1].foldl (commit 5) (0, 0)).1 = 2 ∧ settle 0 1 5 = some 1 := by
  -- Evaluate both parts.
  decide

-- Close the namespace.
end Regolith.BoundedCount
