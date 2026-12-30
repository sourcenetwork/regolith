/-!
# LevelOrder: a level gives as much as it takes, so none grows without end

This file backs the TLA+ model `proofs/tla/LevelOrder.tla`, invariants
`LevelsBounded`, `NeverStuck`, `TopWaitBounded` and `OldExcessShrinks`
(configurations `MC_LevelOrder_*`). The model checks a few small sizes and every order of
the workers; this file proves the laws for every size.

## The story, with a tiny example

regolith keeps its files ("tables") in levels. New tables land in level 0,
and a background "pass" merges the tables of one level into the next. Each
level below level 0 has a "target": how much it should hold.

A pass on level 0 rewrites most of level 1, so it takes as long as level 1 is
big, and once level 0 is full writes wait for it. The engine used to run the
pass on level 0 whenever it was due. Under steady writes it always is, so
nothing ever left level 1, and writes waited longer with every pass.

The rule now is "give as much as you take". A level that holds more than
twice its target owes: a pass that brings it 6 units leaves it owing 6, and
each unit it hands on to the next level pays one off. While it owes, no pass
may bring it more. A level that is still over twice its target when it owes
nothing opened that big; a pass that brings such a level 6 leaves it owing 12,
so that it gets smaller each time round.

Example, with a target of 1 for level 1, so "twice its target" is 2:

* level 1 holds 0; a pass brings 3. It holds 3 and owes 3.
* It is over 2 and owes, so the next pass on level 0 waits.
* It hands on 1. It holds 2, no longer over 2, so a pass may come: it holds 5
  and owes 3.
* It hands on 3 before the next pass: 2 again. It never holds more than 5,
  which is twice its target plus one pass.

What could go wrong. With no rule level 1 grows for ever
(`top_first_grows`). With the simpler rule "drain to twice the target first",
a database that opens with a level 1 far too big takes no write until all of
it is drained (`drain_first_waits_for_all`). With a debt that counts whatever
the level holds, a level that owes but has nothing to do blocks the one above
for good (`debt_alone_sticks`).

## What is proved, in plain words

1. `level_bounded`: whatever comes in and goes out, in any order, a level
   never holds more than twice its target (or what it opened with), plus one
   pass, plus what other passes had on their way when one started. For level 1
   that last part is nothing: passes on level 0 run one at a time.
2. `excess_shrinks`: a level that opened too big holds less when the next pass
   into it may start than when the last one started, by what that one brought.
3. `wait_bounded`: a pass held back waits only until the level below has
   handed on twice what the last pass brought it, whatever else it holds.
   `wait_ends_with_debt` is the same for a debt of any size: the wait ends once
   the level has handed on what it owes.
4. `some_level_runs`: when some level has something to do, some level that
   has may take a pass: the rule never blocks all of them. For any number of
   levels.
5. The three REDs above, `late_debt_overfills` and `even_trade_keeps_excess`,
   as counterexamples.

## The engine

* `Lv.size` is `Version::level_size` (`src/engine/manifest.rs`).
* `Lv.debt` is the level's counter in `Debts`
  (`src/engine/compaction/debt.rs`).
* `Lv.coming` is what the running passes into the level will bring: their
  inputs, claimed (`src/engine/compaction/claims.rs`).
* `start` is `Debts::try_charge`, called once a pass holds its claims.
* `hand` is a pass out of the level: `Charge::settle`, then the publication
  of its install. That the two are not one step is the model's to check
  (`Pay`, `Finish`).
* `L` is twice the level's target, `Debts::holds_back`'s threshold.

Two ways a level's debt can grow in the engine have no event here. Both can
bring a level past `level_bounded`'s bound, and its debt past the two passes
that `debt_le` and `wait_bounded` count on:

* A pass that is never refused. A deletion pass (`run_level_deletion_pass`,
  `src/engine/compaction.rs`) calls `Debts::charge`, which adds twice what it
  moves to what an overfull level already owes. Size passes go before it up to
  a fixed count, and it discards more than it copies.
* A merge that writes more than it moved. `Charge::settle` adds the growth to
  the debt, twice for a level that was overfull. `land` only brings what was
  announced.

In both cases what came in is owed, so `wait_ends_with_debt` still holds: the
wait is then as long as that larger debt, and never as long as all the level
holds.

One configuration does not run this rule at all: a database with no worker
whose stopped writes run the passes themselves (`writers_relieve`,
`src/engine/compaction.rs`). No pass takes a debt on there, no level is held
back, and the walk ends at the first level that is due, since such a write runs
a bounded number of passes and needs the one on level 0. So nothing here bounds
its level 1, and `some_level_runs` does not speak of its walk. What holds there
is in `proofs/tla/OwedStep.tla` and `Regolith/OwedStep.lean`.

`proofs/tla/LevelOrder.tla` lists all three under "WHAT THE MODEL LEAVES OUT".

How to read the Lean: `def` defines a function or a property, `theorem`
states a fact and its proof follows `:= by`. Lines starting with `--` are
comments. `{ s with a := x }` is the state `s` with its field `a` set to `x`.
Subtraction of natural numbers stops at 0.
-/

-- Everything below is named Regolith.LevelOrder.<name>.
namespace Regolith.LevelOrder

/-! ## One level -/

/-- What the argument knows of one level. -/
structure Lv where
  /-- How much it holds. -/
  size : Nat
  /-- What it still has to hand on before a pass may bring it more. -/
  debt : Nat
  /-- What the passes that run now will bring it. -/
  coming : Nat
  -- Lean may decide whether two states are equal, so the examples at the end can be computed.
  deriving DecidableEq

/-- What can happen to a level. -/
inductive Ev where
  /-- A pass that will bring `n` wants to start. -/
  | start (n : Nat)
  /-- A pass that was to bring `n` ends: what it brought is there. -/
  | land (n : Nat)
  /-- A pass out of the level ends: `m` is handed on to the next one. -/
  | hand (m : Nat)

/-- **The rule.** A level is closed while it holds more than `L`, twice its
target, and owes (`Debts::holds_back`). -/
def closed (L : Nat) (s : Lv) : Prop :=
  -- Over the limit, and owing.
  L < s.size ∧ 0 < s.debt

/-- Whether a level is closed can be computed. -/
instance (L : Nat) (s : Lv) : Decidable (closed L s) :=
  -- Two comparisons of numbers.
  inferInstanceAs (Decidable (L < s.size ∧ 0 < s.debt))

/-- What a level owes once a pass that brings `n` started: twice that on top of
what it owes when it is over `L`, a fresh start when it is not
(`Debts::take_on`). -/
def owes (L : Nat) (s : Lv) (n : Nat) : Nat :=
  -- Over the limit: twice, on top of the old debt. Not over it: the old debt no longer matters.
  if L < s.size then s.debt + 2 * n else n

/-- One event on a level with limit `L`, where a pass brings at most `B` and
starts with at most `C` on its way from others. A pass that may not start
leaves the level as it is. -/
def step (L B C : Nat) : Ev → Lv → Lv
  -- A pass starts when the level is not closed; `B` and `C` say what passes there are.
  | .start n, s =>
    -- Closed, or no such pass: nothing happens.
    if closed L s ∨ B < n ∨ C < s.coming then s
    -- Otherwise it is on its way, and owed.
    else { s with debt := owes L s n, coming := s.coming + n }
  -- A pass ends: what was on its way is there. Never more than was on its way.
  | .land n, s => { s with size := s.size + min n s.coming, coming := s.coming - n }
  -- The level hands on `m`, never more than it holds, and pays that off.
  | .hand m, s => { s with size := s.size - min m s.size, debt := s.debt - min m s.size }

/-- Any events, one after another. -/
def run (L B C : Nat) : List Ev → Lv → Lv
  -- No event: the level as it is.
  | [], s => s
  -- One event, then the rest.
  | e :: es, s => run L B C es (step L B C e s)

/-- What holds after every event: what the level holds and will get is at
most a base `M` plus what it owes, and plus one pass; and it never owes more
than two passes. -/
structure Inv (M B : Nat) (s : Lv) : Prop where
  /-- Everything there and on its way, against the base and the debt. -/
  total_le : s.size + s.coming ≤ M + s.debt
  /-- The same against the base and one pass. -/
  cap_le : s.size + s.coming ≤ M + B
  /-- The debt is at most two passes. -/
  debt_le : s.debt ≤ 2 * B

/-- **Every event keeps the invariant**, when the base covers the limit and
what others may have on their way. -/
theorem step_inv {L B C M : Nat}
    -- The base is at least the limit plus what others have on their way.
    (hM : L + C ≤ M)
    -- Any event.
    (e : Ev) {s : Lv}
    -- The invariant holds before it.
    (hs : Inv M B s) :
    -- The statement: it holds after it.
    Inv M B (step L B C e s) := by
  -- Take the invariant apart into its three facts.
  obtain ⟨htot, hcap, hdebt⟩ := hs
  -- Which event?
  cases e with
  -- A pass wants to start.
  | start n =>
    -- Unfold the event.
    simp only [step]
    -- Does it start?
    split
    -- No: nothing changed.
    · exact ⟨htot, hcap, hdebt⟩
    -- Yes: name what that means.
    · rename_i h
      -- The level is not closed, the pass brings at most `B`, and at most `C` is on its way.
      simp only [closed, not_or, Nat.not_lt] at h
      -- Take the three apart.
      obtain ⟨hopen, hn, hcoming⟩ := h
      -- Unfold the new debt.
      simp only [owes]
      -- Is the level over the limit?
      split
      -- Over it: then it owes nothing, or it would be closed.
      · rename_i hover
        -- So the old debt is 0.
        have hzero : s.debt = 0 := by omega
        -- The total was within the base; it grows by `n`, one pass, and the debt by twice that.
        exact ⟨show s.size + (s.coming + n) ≤ M + (s.debt + 2 * n) by omega,
          show s.size + (s.coming + n) ≤ M + B by omega,
          show s.debt + 2 * n ≤ 2 * B by omega⟩
      -- Not over it: it holds at most the limit, others bring at most `C`, this one `n`.
      · rename_i hunder
        -- Arithmetic, with the base at least the limit plus `C`.
        exact ⟨show s.size + (s.coming + n) ≤ M + n by omega,
          show s.size + (s.coming + n) ≤ M + B by omega, show n ≤ 2 * B by omega⟩
  -- A pass ends: what was coming is there; the total and the debt stay.
  | land n =>
    -- Arithmetic on the smaller of the two numbers.
    exact ⟨show s.size + min n s.coming + (s.coming - n) ≤ M + s.debt by omega,
      show s.size + min n s.coming + (s.coming - n) ≤ M + B by omega, hdebt⟩
  -- The level hands on: the total falls by at least what the debt falls by.
  | hand m =>
    -- Arithmetic on the smaller of the two numbers.
    exact ⟨show s.size - min m s.size + s.coming ≤ M + (s.debt - min m s.size) by omega,
      show s.size - min m s.size + s.coming ≤ M + B by omega,
      show s.debt - min m s.size ≤ 2 * B by omega⟩

/-- Any number of events keep the invariant. -/
theorem run_inv {L B C M : Nat}
    -- The base is at least the limit plus what others have on their way.
    (hM : L + C ≤ M)
    -- The events.
    (es : List Ev) {s : Lv}
    -- The invariant holds before them.
    (hs : Inv M B s) :
    -- The statement: it holds after them.
    Inv M B (run L B C es s) := by
  -- Go through the events one at a time, from any starting state.
  induction es generalizing s with
  -- No event: nothing changed.
  | nil => exact hs
  -- One event keeps the invariant, and the rest follow from the state it leaves.
  | cons e es ih => exact ih (step_inv hM e hs)

/-- **`level_bounded`.** From a level that opened with `opened`, after any
passes in and out, in any order, it holds at most twice its target or what it
opened with, whichever is more, plus one pass, plus what others had on their
way. TLA+: `LevelsBounded`. For level 1 `C` is 0. Example ruled out: a level 1
at forty times its target because every pass was one into it. -/
theorem level_bounded (L B C opened : Nat) (es : List Ev) :
    -- The statement: size at most max(L, opened) + C + B.
    (run L B C es ⟨opened, 0, 0⟩).size ≤ max L opened + C + B := by
  -- The start satisfies the invariant with that base: it owes nothing and nothing is coming.
  have h0 : Inv (max L opened + C) B ⟨opened, 0, 0⟩ :=
    -- What it opened with is within the base, and no debt is within two passes.
    ⟨show opened + 0 ≤ max L opened + C + 0 by omega,
      show opened + 0 ≤ max L opened + C + B by omega, Nat.zero_le _⟩
  -- So it holds after the events.
  have h := run_inv (L := L) (C := C) (by omega) es h0
  -- The size is at most the total, and the total at most the base plus a pass.
  have := h.cap_le
  -- Arithmetic.
  omega

/-! ## A level that is far too big shrinks, and is not waited for -/

/-- An event that is not the start of a pass into the level. -/
def notStart : Ev → Prop
  -- A start is not.
  | .start _ => False
  -- The other two are.
  | _ => True

/-- Without a new pass into the level, what it holds and will get, and any `k`
more, stays within a base plus its debt. -/
theorem between_starts {L B C M k : Nat} (es : List Ev) {s : Lv}
    -- No event starts a pass into the level.
    (hes : ∀ e ∈ es, notStart e)
    -- Before them, the total is within the base plus the debt.
    (hs : s.size + s.coming + k ≤ M + s.debt) :
    -- The statement: so it is after them.
    (run L B C es s).size + (run L B C es s).coming + k ≤ M + (run L B C es s).debt := by
  -- Go through the events one at a time, from any starting state.
  induction es generalizing s with
  -- No event: nothing changed.
  | nil => exact hs
  -- One event, then the rest.
  | cons e es ih =>
    -- The rest are not starts either.
    refine ih (fun x hx => hes x (List.mem_cons_of_mem _ hx)) ?_
    -- Nor is this one.
    have he := hes e (List.mem_cons_self ..)
    -- Which event?
    cases e with
    -- A start: ruled out.
    | start n => exact absurd he (by simp [notStart])
    -- A pass ends: the total stays.
    | land n =>
      -- Arithmetic on the smaller of the two numbers.
      show s.size + min n s.coming + (s.coming - n) + k ≤ M + s.debt
      -- Settled by arithmetic.
      omega
    -- The level hands on: the total falls by at least what the debt falls by.
    | hand m =>
      -- State the goal for that state.
      show s.size - min m s.size + s.coming + k ≤ M + (s.debt - min m s.size)
      -- Settled by arithmetic.
      omega

/-- **`excess_shrinks`.** A level over its limit that owes nothing takes a pass
that brings `n`, and then hands on until it owes nothing again and the next
pass may start: it holds at least `n` less than when the first one started. So
a level 1 that an older release left far too big is worked off, one pass each
time round, even when writes never pause. TLA+: `OldExcessShrinks`. Example
ruled out: a level 1 of 3 gigabytes that is still 3 gigabytes a day later. -/
theorem excess_shrinks {L B C n : Nat} {s : Lv} (es : List Ev)
    -- The level is over its limit, owes nothing, and the pass is one that can start.
    (hover : L < s.size) (hpaid : s.debt = 0) (hn : n ≤ B) (hc : s.coming ≤ C)
    -- After it no other pass into the level starts,
    (hes : ∀ e ∈ es, notStart e)
    -- and at the end nothing is owed: the next pass may start.
    (hdone : (run L B C es (step L B C (.start n) s)).debt = 0) :
    -- The statement: what it holds and will get is less than it was by what the pass brought.
    (run L B C es (step L B C (.start n) s)).size
      + (run L B C es (step L B C (.start n) s)).coming + n ≤ s.size + s.coming := by
  -- The state just after the pass started: owing twice what it will bring.
  have hstart : step L B C (.start n) s = { s with debt := 2 * n, coming := s.coming + n } := by
    -- The pass is not refused: the level owes nothing, and the pass is one that can start.
    have hgo : ¬ (closed L s ∨ B < n ∨ C < s.coming) := by
      -- Unfold what closed means.
      simp only [closed]
      -- Arithmetic.
      omega
    -- Compute the event.
    simp [step, hgo, owes, hover, hpaid]
  -- The total and `n` are then within the old total plus the debt, and stay so until the next
  -- start.
  have h := between_starts (L := L) (B := B) (C := C) (M := s.size + s.coming) (k := n) es
    -- The events after it start no pass,
    (s := step L B C (.start n) s) hes
    -- and the total just after the start, with `n`, is the old one plus the debt.
    (by rw [hstart]; show s.size + (s.coming + n) + n ≤ s.size + s.coming + 2 * n; omega)
  -- The debt is paid off by the end.
  omega

/-- **`wait_bounded`.** A pass held back may start once the level has handed on
what it owes, which is at most two passes, whatever else the level holds. TLA+:
`TopWaitBounded`. Example ruled out: writes that stop until a level 1 of 50
gigabytes is drained, when the last pass brought it half a gigabyte. -/
theorem wait_bounded {L M B : Nat} {s : Lv} {m : Nat}
    -- The level owes at most two passes, as it always does,
    (hs : Inv M B s)
    -- and hands on two passes' worth, or all it holds if that is less.
    (hm : 2 * B ≤ m) :
    -- The statement: it is not closed any more.
    ¬ closed L (step L B 0 (.hand m) s) := by
  -- Suppose it were still closed: over its limit, and owing.
  intro ⟨hover, howes⟩
  -- What it holds then is what it held less what it handed on.
  have hover : L < s.size - min m s.size := hover
  -- And what it owes is what it owed less that.
  have howes : 0 < s.debt - min m s.size := howes
  -- But it owed at most two passes, and handed on at least that or everything.
  have := hs.debt_le
  -- Arithmetic: either nothing is owed or nothing is left.
  omega

/-- **`wait_ends_with_debt`.** The same for a debt of any size: a pass held back
may start once the level has handed on what it owes, or all it holds if that is
less. It asks nothing of how the debt came about, so it covers a debt that a
deletion pass or a merge that grew took past two passes. Example ruled out: a
level that has paid all it owed and still takes nothing. -/
theorem wait_ends_with_debt {L B C m : Nat} {s : Lv}
    -- The level hands on what it owes, or all it holds if that is less.
    (hm : s.debt ≤ m) :
    -- The statement: it is not closed any more.
    ¬ closed L (step L B C (.hand m) s) := by
  -- Suppose it were still closed: over its limit, and owing.
  intro ⟨hover, howes⟩
  -- What it holds then is what it held less what it handed on.
  have hover : L < s.size - min m s.size := hover
  -- And what it owes is what it owed less that.
  have howes : 0 < s.debt - min m s.size := howes
  -- Arithmetic: either nothing is owed or nothing is left.
  omega

/-! ## The rule never blocks every level -/

/-- The levels of a database, for the question "may some pass run?". Level 0
is due by its count of tables, so what it holds is not compared here. -/
structure Tree where
  /-- The last level that has a target. -/
  last : Nat
  /-- Whether level 0 is due (`l0_compaction_trigger`). -/
  topDue : Bool
  /-- What each level below level 0 holds. -/
  size : Nat → Nat
  /-- Each level's target (`level_target_size`). -/
  target : Nat → Nat
  /-- What each level owes. -/
  debt : Nat → Nat

/-- Level `i` has something to do: level 0 when it is due, a deeper level when
it is over its target. -/
def due (t : Tree) (i : Nat) : Prop :=
  -- Level 0 asks its trigger, a deeper level its target.
  if i = 0 then t.topDue = true else i ≤ t.last ∧ t.target i < t.size i

/-- A pass on level `i` is held back: the level it would fill has a target, is
over twice that, and owes. -/
def heldBack (t : Tree) (i : Nat) : Prop :=
  -- The next level is closed.
  i + 1 ≤ t.last ∧ 2 * t.target (i + 1) < t.size (i + 1) ∧ 0 < t.debt (i + 1)

/-- A level that holds the one above back has something to do itself: it is over
twice its target, so it is over its target. -/
theorem held_back_by_due {t : Tree} {i : Nat} (h : heldBack t i) :
    -- The statement: the next level is due.
    due t (i + 1) := by
  -- Take the three facts apart.
  obtain ⟨hlast, hover, _⟩ := h
  -- The next level is not level 0.
  simp only [due, Nat.succ_ne_zero, ite_false]
  -- It has a target, and more than twice it is more than it.
  exact ⟨hlast, by omega⟩

/-- **`some_level_runs`.** When some level is due, some level is due and not
held back, for any number of levels. TLA+: `NeverStuck`. The walk from the top
finds it. Example ruled out: level 0 waits for level 1, level 1 has nothing to
do, and writes stop for good. -/
theorem some_level_runs (t : Tree) (i : Nat)
    -- Level `i` is due, and is one of the levels.
    (hdue : due t i) (hi : i ≤ t.last) :
    -- The statement: some level at or below it is due and may take a pass.
    ∃ j, i ≤ j ∧ due t j ∧ ¬ heldBack t j := by
  -- Count down the levels left below `i`.
  induction hk : t.last - i generalizing i with
  -- None left: nothing can hold the last level back.
  | zero =>
    -- It is the last one itself.
    refine ⟨i, Nat.le_refl i, hdue, ?_⟩
    -- Suppose it were held back.
    intro h
    -- There would be a level with a target below it.
    have := h.1
    -- There is none.
    omega
  -- Some left.
  | succ k ih =>
    -- Is this one held back?
    by_cases h : heldBack t i
    -- It is: then the next one is due, and the search goes on from there.
    · obtain ⟨j, hj, hjd, hjh⟩ := ih (i + 1) (held_back_by_due h) h.1 (by omega)
      -- What it finds is below `i` too.
      exact ⟨j, by omega, hjd, hjh⟩
    -- It is not: it is the one.
    · exact ⟨i, Nat.le_refl i, hdue, h⟩

/-! ## The RED cases, as counterexamples -/

/-- Level 1 with no rule: each pass on level 0 brings it `n`, and nothing is
handed on, because level 0 is always due again. -/
def topFirst (n : Nat) : Nat → Nat
  -- No pass yet: empty.
  | 0 => 0
  -- One pass more.
  | k + 1 => topFirst n k + n

/-- **`top_first_grows`.** With no rule there is no bound: whatever bound you
name, enough passes pass it. TLA+: `MC_LevelOrder_Red_TopFirst` breaks
`LevelsBounded`. -/
theorem top_first_grows {n : Nat} (hn : 1 ≤ n) (bound : Nat) :
    -- The statement: some number of passes brings level 1 past the bound.
    ∃ passes, bound < topFirst n passes := by
  -- After `k` passes it holds at least `k`.
  have hk : ∀ k, k ≤ topFirst n k := by
    -- Take the number of passes.
    intro k
    -- Go through them one at a time.
    induction k with
    -- No pass: at least nothing.
    | zero => exact Nat.zero_le _
    -- One more pass brings at least one.
    | succ k ih =>
      -- Unfold the last pass.
      show k + 1 ≤ topFirst n k + n
      -- Arithmetic.
      omega
  -- So one pass more than the bound is enough.
  exact ⟨bound + 1, hk (bound + 1)⟩

/-- **`drain_first_waits_for_all`.** With the rule "nothing comes in while the
level is over its limit", a level that opened with `excess` over the limit
still refuses a pass after handing on anything less than all of it: the wait is
as long as the excess is big. TLA+: `MC_LevelOrder_Red_DrainFirst` breaks
`TopWaitBounded`. -/
theorem drain_first_waits_for_all {L B excess m : Nat}
    -- Less than the whole excess was handed on.
    (hm : m < excess) :
    -- The statement: the level is still over its limit.
    L < (step L B 0 (.hand m) ⟨L + excess, 0, 0⟩).size := by
  -- State it for that state.
  show L < L + excess - min m (L + excess)
  -- Arithmetic.
  omega

/-- **`debt_alone_sticks`.** With the rule "nothing comes in while the level
owes", whatever it holds, level 0 can be held back by a level 1 with nothing to
do: nobody runs. Level 1 is at its target of 4 and owes 4. TLA+:
`MC_LevelOrder_Red_DebtAlone` breaks `NeverStuck`. -/
theorem debt_alone_sticks :
    -- The statement: there is a tree where
    ∃ t : Tree,
      -- level 0 is due, level 1 is its last level with a target,
      due t 0 ∧ t.last = 1
      -- level 1 owes, so this rule holds level 0 back,
      ∧ 0 < t.debt 1
      -- and level 1 is not due, so nobody pays the debt.
      ∧ ¬ due t 1 := by
  -- The tree: level 0 due, level 1 at a target of 4, owing 4.
  refine ⟨⟨1, true, fun _ => 4, fun _ => 4, fun _ => 4⟩, ?_, rfl, ?_, ?_⟩
  -- Level 0 is due.
  · simp [due]
  -- Level 1 owes 4.
  · show 0 < 4
    -- Settled by computing.
    decide
  -- Level 1 is not over its target.
  · simp [due]

/-- **`late_debt_overfills`.** The debt written down only after a pass let go of
its tables. Level 1 has a limit of 4; a pass brings 6 and lands before anything
is owed, so a second pass may start and lands too: 12, past the limit plus one
pass. TLA+: `MC_LevelOrder_Red_LateDebt` breaks `LevelsBounded`. -/
theorem late_debt_overfills :
    -- The statement: with 6 there and no debt yet the level is open,
    ¬ closed 4 ⟨6, 0, 0⟩
    -- and one more pass brings it past its bound of 4 + 6.
    ∧ 4 + 6 < (run 4 6 0 [.start 6, .land 6] ⟨6, 0, 0⟩).size := by
  -- Settled by computing.
  decide

/-- **`even_trade_keeps_excess`.** Were a level that opened too big to owe only
once what a pass brings, it would hand on exactly that before the next one: 6
in, 6 out, and a level 1 of 20 is 20 again, for as long as writes last. TLA+:
`MC_LevelOrder_Red_EvenTrade` breaks `OldExcessShrinks`. -/
theorem even_trade_keeps_excess (n size : Nat) :
    -- The statement: `n` in and `n` out leaves the level as big as it was.
    size + n - n = size := by
  -- Arithmetic.
  omega

-- End of the namespace opened at the top.
end Regolith.LevelOrder
