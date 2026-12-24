/-!
# MemTableFold: a folded merge run reads as the unfolded operands

This file backs the memtable fold index (#323), the TLA+ model
`proofs/tla/MemTableFold.tla` (`INV_Reads` and the `low` rule named by the
`Tombstone` and `LowTooHigh` configurations), and the budget guard whose
loom model lives in `src/engine/loom_model/folds.rs`.

## The story, for a reader who has never seen the code

A hot key can carry many merge operands in one memtable. A read that walks
at least a fold's worth of them computes one folded buffer and keeps it in
the memtable's fold index. A later read at or above the fold's sequence
serves that buffer instead of walking the operands again. This is only a
cost bound: a folded read must give the same answer as reading the operands
one at a time, whether the fold was built over a base value, over a
deletion, over the bottom of the memtable (an operand fold applied onto an
older source's value), or by chaining a new fold over an older fold.

A range delete hides every entry at or below its sequence. A fold records
`low`, the lowest sequence whose entry its bytes hold. It may be served only
when the newest visible tombstone is below `low` (`hidden < low`, the
`Fold::survives` check); otherwise the tombstone hides an entry the fold's
bytes carry.

## What is proved

1. `foldRun_reads`: a fold built from a run of operands over a base reads
   exactly the unfolded run does, from every older source value. This
   covers a base value, a deletion, the bottom of the memtable, and
   chaining over a previous fold (`chained_fold_keeps_read`).
2. `prev_fold_keeps_low`, `prev_value_fold_stays_value` and
   `prev_operand_fold_stays_operand`: chaining over a previous fold keeps
   its `low`, and a value fold stays a value fold and an operand fold stays
   an operand fold (`chained_fold_keeps_low`).
3. `foldLow_is_lowest`, `foldRun_tombstone_rule` and
   `foldRun_above_tombstone_survives`: `low` is at or below every sequence
   the fold covers, so a visible tombstone below `low` hides none of the
   entries the fold's bytes carry. Conversely, a fold built over a run
   whose covered entries all sit above a tombstone has `low` above it and
   survives the read-side check. The code relies on that law by folding
   only the operands strictly above a covering tombstone.
4. `inexact_pm_breaks_read`, `low_too_high_serves_a_hidden_base` and
   `fold_across_tombstone_is_not_served`: the RED cases. A `partial_merge`
   that is not exact reads differently from the operands, a fold whose
   `low` claims not to hold the base it actually carries is served past a
   tombstone that hides that base, and a fold carrying entries under a
   tombstone does not pass the `low` check when its `low` is honest.

How to read the Lean: `def` defines a function or a property, `inductive`
lists the shapes a value can take, `theorem` states a fact and its proof
follows `:= by`. Lines starting with `--` are comments; each proof step is
commented.
-/

-- Everything below is named Regolith.MemTableFold.<name>.
namespace Regolith.MemTableFold

/-! ## The merge operator and folding operands -/

/-- A merge operator over natural numbers. `step base x` applies operand `x`
to the value beneath it (`none` is a deletion or an absent older source);
`pm` is the exact `partial_merge`, when the operator has one. -/
structure MergeOp where
  /-- Apply one operand to the optional base beneath it. -/
  step : Option Nat → Nat → Nat
  /-- Combine two operands, older then newer, into one operand. -/
  pm : Option (Nat → Nat → Nat)

/-- Fold the operands `xs`, oldest first, onto the optional base `b`. -/
def foldList (m : MergeOp) : Option Nat → List Nat → Option Nat
  -- No operands: the base stands as it is.
  | b, [] => b
  -- Apply the operand to the base and fold the rest.
  | b, x :: rest => foldList m (some (m.step b x)) rest

/-- Left-fold `os` from the accumulated operand `acc` with a `partial_merge`
`p` (older operand first, newer second). -/
def pmFold (p : Nat → Nat → Nat) : Nat → List Nat → Nat
  -- Nothing left to combine: the accumulator.
  | acc, [] => acc
  -- Combine the accumulator with the next operand, then continue.
  | acc, x :: rest => pmFold p (p acc x) rest

/-- When `partial_merge` is exact, applying its combined operand and more
operands one at a time equals applying the combined result once. -/
theorem foldList_pmFold (m : MergeOp) {p : Nat → Nat → Nat}
    -- Exactness: applying `x` then `y` equals applying their combination.
    (hx : ∀ (b : Option Nat) (x y : Nat),
      m.step b (p x y) = m.step (some (m.step b x)) y) :
    -- For every newer operand list, base `b` and starting operand `acc`,
    -- applying `acc` and then the operands equals applying the combined operand.
    ∀ (os : List Nat) (b : Option Nat) (acc : Nat),
      foldList m (some (m.step b acc)) os = some (m.step b (pmFold p acc os)) := by
  -- Induct on the newer operands.
  intro os
  -- Prove the claim for the remaining operands from any base and accumulator.
  induction os with
  -- No newer operands: both sides are the single applied accumulator.
  | nil =>
    -- Introduce the base and accumulator.
    intro b acc
    -- Both unfold to `some (m.step b acc)`.
    rfl
  -- A first newer operand `x` followed by `rest`.
  | cons x rest ih =>
    -- Introduce the base and accumulator.
    intro b acc
    -- Unfold the operand fold and the partial-merge fold one step.
    simp only [foldList, pmFold]
    -- Exactness rewrites "apply acc, then x" to "apply the combination".
    rw [← hx b acc x]
    -- Apply the claim to the rest from the combined operand.
    exact ih b (p acc x)

/-! ## Folds, runs and reads -/

/-- The kind of a fold: the key's whole state, or operands alone that build
on an older source's base. Mirrors `VALUE_TYPE_VALUE` and
`VALUE_TYPE_MERGE` in `Fold::kind`. -/
inductive FoldKind where
  -- The fold holds the key's whole state at its sequence.
  | value
  -- The fold holds operands alone, applied onto an older base.
  | operand

/-- One recorded fold: its sequence, the lowest sequence its bytes cover,
its kind and its bytes. Mirrors `memtable::fold::Fold`. -/
structure Fold where
  -- The run's newest operand's sequence: where the fold sits.
  seq : Nat
  -- The lowest sequence an entry folded into these bytes has.
  low : Nat
  -- Whether the bytes are a whole value or operands alone.
  kind : FoldKind
  -- The folded value or combined operand.
  body : Nat

/-- What a run builds on: a base value, a deletion, a previous fold, or the
bottom of the memtable. Mirrors `fold::RunBase`. -/
inductive RunBase where
  -- A put value at `seq`.
  | value (seq : Nat) (v : Nat)
  -- A deletion at `seq`.
  | deleted (seq : Nat)
  -- A fold the run continues.
  | prev (fold : Fold)
  -- No base in this memtable: an older source supplies it.
  | bottom

/-- The lowest sequence a base covers, or `none` for the bottom of a
memtable. Mirrors `RunBase::low`. -/
def baseLow : RunBase → Option Nat
  -- A value base covers its own entry.
  | .value seq _ => some seq
  -- A deletion base covers its own entry.
  | .deleted seq => some seq
  -- A previous fold keeps the lowest sequence it covers.
  | .prev f => some f.low
  -- The bottom of the memtable covers no entry here.
  | .bottom => none

/-- The operand values of a run, oldest first. -/
def runVals (ops : List (Nat × Nat)) : List Nat := ops.map Prod.snd

/-- The sequences of a run's operands, oldest first. -/
def runSeqs (ops : List (Nat × Nat)) : List Nat := ops.map Prod.fst

/-- The newest operand's sequence, or zero for an empty run (which never
folds). -/
def lastSeq : List (Nat × Nat) → Nat
  -- An empty run has no sequence; callers never fold it.
  | [] => 0
  -- One operand left: its sequence is the newest.
  | [(s, _)] => s
  -- Otherwise look at the tail, which is newer.
  | _ :: rest => lastSeq rest

/-- The `low` a fold over `ops` on `base` records: the base's lowest
sequence, or the oldest operand's sequence when the run reaches the bottom
of the memtable. Mirrors the `low` in `MemTable::fold_long_run`. -/
def foldLow (ops : List (Nat × Nat)) (base : RunBase) : Nat :=
  -- Split on whether the base contributes a sequence.
  match baseLow base with
  -- The base value, deletion or previous fold supplies `low`.
  | some s => s
  -- The bottom of the memtable: the oldest operand's sequence.
  | none =>
    -- Split on the operand list.
    match ops with
    -- An empty run never folds; zero is a placeholder.
    | [] => 0
    -- The oldest operand is at the head.
    | (s, _) :: _ => s

/-- Build the fold over `ops` (oldest first) on top of `base`. This is what
`fold::Run::fold` computes, with `none` standing for a declined fold (empty
run, refused `partial_merge`, or an operator that declined `full_merge`). -/
def foldRun (m : MergeOp) (ops : List (Nat × Nat)) (base : RunBase) : Option Fold :=
  -- Split on the operand list.
  match ops with
  -- An empty run folds nothing.
  | [] => none
  -- A nonempty run: build according to the base.
  | (firstSeq, firstO) :: rest =>
    -- The sequence the fold sits at.
    let seq := lastSeq ((firstSeq, firstO) :: rest)
    -- The lowest sequence the fold's bytes cover.
    let low := foldLow ((firstSeq, firstO) :: rest) base
    -- Split on what the run builds on.
    match base with
    -- Case: a base value.
    | .value _ v =>
      -- Full-merge the operands onto the base value.
      match foldList m (some v) (runVals ((firstSeq, firstO) :: rest)) with
      -- The value merge: a value fold.
      | some v' => some { seq := seq, low := low, kind := .value, body := v' }
      -- The operator declined: no fold.
      | none => none
    -- Case: a deletion base.
    | .deleted _ =>
      -- Full-merge the operands onto no base.
      match foldList m none (runVals ((firstSeq, firstO) :: rest)) with
      -- The value merge: a value fold.
      | some v' => some { seq := seq, low := low, kind := .value, body := v' }
      -- The operator declined: no fold.
      | none => none
    -- Case: a previous fold.
    | .prev f0 =>
      -- Split on the previous fold's kind.
      match f0.kind with
      -- A previous value fold stays a value fold.
      | .value =>
        -- Full-merge the new operands onto the previous value.
        match foldList m (some f0.body) (runVals ((firstSeq, firstO) :: rest)) with
        -- The value merge: a value fold with the previous `low` kept.
        | some v' => some { seq := seq, low := low, kind := .value, body := v' }
        -- The operator declined: no fold.
        | none => none
      -- A previous operand fold stays an operand fold.
      | .operand =>
        -- Split on whether the operator has a partial merge.
        match m.pm with
        -- The operator has no exact `partial_merge`.
        | none => none
        -- Combine with the exact partial merge.
        | some p =>
          -- The combined operand over the previous operand and the new ones.
          some { seq := seq, low := low, kind := .operand,
                 body := pmFold p f0.body (runVals ((firstSeq, firstO) :: rest)) }
    -- Case: the bottom of the memtable.
    | .bottom =>
      -- Split on whether the operator has a partial merge.
      match m.pm with
      -- The operator has no exact `partial_merge`.
      | none => none
      -- Combine the first operand with the rest into one operand.
      | some p =>
        -- The combined operand ready to build on the older source's base.
        some { seq := seq, low := low, kind := .operand,
               body := pmFold p firstO (runVals rest) }

/-- Read a fold's bytes on top of the older source's base `b`: a value fold
is its own answer, an operand fold applies its combined operand to `b`. -/
def readFold (m : MergeOp) (b : Option Nat) (f : Fold) : Option Nat :=
  -- Split on the fold's kind.
  match f.kind with
  -- A value fold already holds the key's whole state.
  | .value => some f.body
  -- An operand fold applies its operand to the older base.
  | .operand => some (m.step b f.body)

/-- The unfolded read of a run: the operands applied one at a time onto the
base and the older source's value `b`. This is what a folded read must
match. -/
def readRun (m : MergeOp) (b : Option Nat) (ops : List (Nat × Nat)) (base : RunBase) : Option Nat :=
  -- Split on what the run builds on.
  match base with
  -- A base value starts the fold from that value.
  | .value _ v => foldList m (some v) (runVals ops)
  -- A deletion starts it from absent.
  | .deleted _ => foldList m none (runVals ops)
  -- A previous fold supplies its value or applies its operand to `b`.
  | .prev f0 =>
    -- Split on the previous fold's kind.
    match f0.kind with
    -- A previous value fold starts from its value.
    | .value => foldList m (some f0.body) (runVals ops)
    -- A previous operand fold applies its operand to `b` first.
    | .operand => foldList m (some (m.step b f0.body)) (runVals ops)
  -- The bottom of the memtable starts from the older source's value `b`.
  | .bottom => foldList m b (runVals ops)

/-! ## The fold law -/

/-- **The fold law.** A fold built over a run of operands reads exactly what
the unfolded run reads, from every older source value: a base value, a
deletion, a chained fold, or the bottom of the memtable. Exactness is used
only for the operand-fold cases. -/
theorem foldRun_reads (m : MergeOp)
    -- Exactness of `pm`, for the operand-fold cases.
    (hx : ∀ (p : Nat → Nat → Nat), m.pm = some p →
      ∀ (b : Option Nat) (x y : Nat),
        m.step b (p x y) = m.step (some (m.step b x)) y) :
    -- For every run, base and produced fold:
    ∀ (ops : List (Nat × Nat)) (base : RunBase) (f : Fold),
      -- The fold was built from this run and base.
      foldRun m ops base = some f →
      -- For every older source value, folded read equals unfolded read.
      ∀ b : Option Nat, readFold m b f = readRun m b ops base := by
  -- Take an arbitrary run, base and produced fold.
  intro ops base f hf
  -- Split on whether the run has operands.
  cases ops with
  -- An empty run never produces a fold; the hypothesis is impossible.
  | nil =>
    -- Unfold `foldRun`.
    simp [foldRun] at hf
  -- A nonempty run begins with a first operand pair and continues with `rest`.
  | cons first rest =>
    -- Expose the first pair.
    obtain ⟨firstSeq, firstO⟩ := first
    -- Prove the claim for every older source base.
    intro b
    -- Split on what the run builds on.
    cases base with
    -- Case: a base value `v` at `bseq`.
    | value bseq v =>
      -- Unfold `foldRun` to its branch on the full merge.
      simp only [foldRun] at hf
      -- Split on the full-merge result.
      cases hf' : foldList m (some v) (runVals ((firstSeq, firstO) :: rest)) with
      -- Declined: no fold exists, contradicting `hf`.
      | none =>
        -- `hf` is `none = some f`.
        simp [hf'] at hf
      -- Produced `v'`: the fold is that value fold.
      | some v' =>
        -- Substitute the built fold into `hf`.
        simp only [hf', Option.some.injEq] at hf
        -- Rewrite the fold's identity and unfold both reads.
        subst f
        -- Both reads are the value fold's body `v'`.
        simp [readFold, readRun, hf']
    -- Case: a deletion at `bseq`.
    | deleted bseq =>
      -- Unfold `foldRun` to its branch on the full merge over no base.
      simp only [foldRun] at hf
      -- Split on the full-merge result.
      cases hf' : foldList m none (runVals ((firstSeq, firstO) :: rest)) with
      -- Declined: no fold exists, contradicting `hf`.
      | none =>
        -- `hf` is `none = some f`.
        simp [hf'] at hf
      -- Produced `v'`: the fold is that value fold.
      | some v' =>
        -- Substitute the built fold into `hf`.
        simp only [hf', Option.some.injEq] at hf
        -- Rewrite the fold's identity and unfold both reads.
        subst f
        -- Both reads are the value fold's body `v'`.
        simp [readFold, readRun, hf']
    -- Case: chaining over a previous fold `f0`.
    | prev f0 =>
      -- Split on the previous fold's kind.
      cases hk : f0.kind with
      -- Case: the previous fold was a value fold.
      | value =>
        -- Unfold `foldRun` at this kind and split the full-merge result.
        simp only [foldRun, hk] at hf
        -- Split on the full-merge result.
        cases hf' : foldList m (some f0.body) (runVals ((firstSeq, firstO) :: rest)) with
        -- Declined: no fold exists, contradicting `hf`.
        | none =>
          -- `hf` is `none = some f`.
          simp [hf'] at hf
        -- Produced `v'`: the fold is that value fold.
        | some v' =>
          -- Substitute the built fold into `hf`.
          simp only [hf', Option.some.injEq] at hf
          -- Rewrite the fold's identity and unfold both reads.
          subst f
          -- Both reads are the value fold's body `v'`.
          simp [readFold, readRun, hk, hf']
      -- Case: the previous fold was an operand fold.
      | operand =>
        -- Unfold `foldRun` at this kind.
        simp only [foldRun, hk] at hf
        -- Split on whether the operator has a partial merge.
        cases hp : m.pm with
        -- No partial merge: no fold exists, contradicting `hf`.
        | none =>
          -- `hf` is `none = some f`.
          simp [hp] at hf
        -- Has a partial merge `p`.
        | some p =>
          -- Substitute the built operand fold into `hf`.
          simp only [hp, Option.some.injEq] at hf
          -- Rewrite the fold's identity.
          subst f
          -- Unfold both reads.
          simp only [readFold, readRun, hk]
          -- Exactness plus the fold lemma relates the combined operand to the
          -- operands applied one at a time to `m.step b f0.body`.
          exact (foldList_pmFold m (hx p hp) (runVals ((firstSeq, firstO) :: rest)) b f0.body).symm
    -- Case: the bottom of the memtable.
    | bottom =>
      -- Unfold `foldRun` at the bottom branch.
      simp only [foldRun] at hf
      -- Split on whether the operator has a partial merge.
      cases hp : m.pm with
      -- No partial merge: no fold exists, contradicting `hf`.
      | none =>
        -- `hf` is `none = some f`.
        simp [hp] at hf
      -- Has a partial merge `p`.
      | some p =>
        -- Substitute the built operand fold into `hf`.
        simp only [hp, Option.some.injEq] at hf
        -- Rewrite the fold's identity.
        subst f
        -- Unfold the folded read and the unfolded read.
        simp only [readFold, readRun, runVals, List.map_cons]
        -- The first operand applies to `b`, then the rest fold from there.
        -- Apply the fold lemma to the rest, starting from the first operand.
        exact (foldList_pmFold m (hx p hp) (runVals rest) b firstO).symm

/-- A fold's `low` is the `foldLow` of its run and base, whichever branch
built it. -/
theorem foldRun_low (m : MergeOp)
    -- For every run, base and fold the run built:
    (ops : List (Nat × Nat)) (base : RunBase) (f : Fold)
    -- The fold was built from this run and base.
    (h : foldRun m ops base = some f) :
    -- The fold's `low` is `foldLow ops base`.
    f.low = foldLow ops base := by
  -- Split on whether the run has operands.
  cases ops with
  -- An empty run produces no fold, contradicting `h`.
  | nil =>
    -- Unfold `foldRun` at the empty run.
    simp [foldRun] at h
  -- Expose the first operand pair.
  | cons first rest =>
    -- Expose the pair's components.
    obtain ⟨firstSeq, firstO⟩ := first
    -- Split on the base.
    cases base with
    -- Base value: unfold and split on the full-merge result.
    | value bseq v =>
      -- Split on the full-merge result.
      cases h' : foldList m (some v) (runVals ((firstSeq, firstO) :: rest)) with
      -- Declined: no fold exists, contradicting `h`.
      | none =>
        -- Unfold `foldRun` at this result.
        simp [foldRun, h'] at h
      -- Produced `val`: the fold records `foldLow`.
      | some val =>
        -- Unfold `foldRun` and identify the fold.
        simp only [foldRun, h', Option.some.injEq] at h
        -- Substitute the fold into the goal.
        subst f
        -- The recorded `low` is `foldLow`.
        rfl
    -- Deletion: unfold and split on the full-merge result.
    | deleted bseq =>
      -- Split on the full-merge result.
      cases h' : foldList m none (runVals ((firstSeq, firstO) :: rest)) with
      -- Declined: no fold exists, contradicting `h`.
      | none =>
        -- Unfold `foldRun` at this result.
        simp [foldRun, h'] at h
      -- Produced `val`: the fold records `foldLow`.
      | some val =>
        -- Unfold `foldRun` and identify the fold.
        simp only [foldRun, h', Option.some.injEq] at h
        -- Substitute the fold into the goal.
        subst f
        -- The recorded `low` is `foldLow`.
        rfl
    -- Previous fold: split on kind, partial merge and result.
    | prev f0 =>
      -- Split on the previous fold's kind.
      cases hk : f0.kind with
      -- A previous value fold: split the full-merge result.
      | value =>
        -- Split on the full-merge result.
        cases h' : foldList m (some f0.body) (runVals ((firstSeq, firstO) :: rest)) with
        -- Declined: no fold exists, contradicting `h`.
        | none =>
          -- Unfold `foldRun` at this kind and result.
          simp [foldRun, hk, h'] at h
        -- Produced `val`: the fold records `foldLow`.
        | some val =>
          -- Unfold `foldRun` and identify the fold.
          simp only [foldRun, hk, h', Option.some.injEq] at h
          -- Substitute the fold into the goal.
          subst f
          -- The recorded `low` is `foldLow`.
          rfl
      -- A previous operand fold: split the partial merge.
      | operand =>
        -- Split on the operator's partial merge.
        cases hp : m.pm with
        -- No partial merge: no fold exists, contradicting `h`.
        | none =>
          -- Unfold `foldRun` at this kind and partial merge.
          simp [foldRun, hk, hp] at h
        -- Has `p`: the fold records `foldLow`.
        | some pp =>
          -- Unfold `foldRun` and identify the fold.
          simp only [foldRun, hk, hp, Option.some.injEq] at h
          -- Substitute the fold into the goal.
          subst f
          -- The recorded `low` is `foldLow`.
          rfl
    -- Bottom: split on partial merge and result.
    | bottom =>
      -- Split on the operator's partial merge.
      cases hp : m.pm with
      -- No partial merge: no fold exists, contradicting `h`.
      | none =>
        -- Unfold `foldRun` at the bottom and partial merge.
        simp [foldRun, hp] at h
      -- Has `p`: the fold records `foldLow`.
      | some pp =>
        -- Unfold `foldRun` and identify the fold.
        simp only [foldRun, hp, Option.some.injEq] at h
        -- Substitute the fold into the goal.
        subst f
        -- The recorded `low` is `foldLow`.
        rfl

/-- Chaining over a previous fold keeps the previous fold's `low`. -/
theorem prev_fold_keeps_low (m : MergeOp)
    -- For every run, previous fold and produced fold:
    (ops : List (Nat × Nat)) (f0 f : Fold)
    -- The new fold was built over the previous one.
    (h : foldRun m ops (.prev f0) = some f) :
    -- The new fold's `low` is the old fold's `low`.
    f.low = f0.low := by
  -- The new fold records `foldLow ops (.prev f0)`, which is the old `low`.
  rw [foldRun_low m ops (.prev f0) f h]
  -- `foldLow` of a previous fold reads `f0.low`.
  simp [foldLow, baseLow]

/-- Chaining over a previous value fold produces a value fold. -/
theorem prev_value_fold_stays_value (m : MergeOp)
    -- For every run, previous value fold and produced fold:
    (ops : List (Nat × Nat)) (f0 f : Fold)
    -- The previous fold is a value fold.
    (hk : f0.kind = .value)
    -- It built a new fold.
    (h : foldRun m ops (.prev f0) = some f) :
    -- The new fold is a value fold too.
    f.kind = .value := by
  -- Split on whether the run has operands.
  cases ops with
  -- An empty run produces no fold, contradicting `h`.
  | nil =>
    -- Unfold `foldRun`.
    simp [foldRun] at h
  -- Expose the first operand pair.
  | cons first rest =>
    -- Expose the first pair's components.
    obtain ⟨firstSeq, firstO⟩ := first
    -- Split on the full-merge result.
    cases h' : foldList m (some f0.body) (runVals ((firstSeq, firstO) :: rest)) with
    -- Declined: no fold exists, contradicting `h`.
    | none =>
      -- Unfold `foldRun` at this kind and result.
      simp [foldRun, hk, h'] at h
    -- Produced `v'`: the built fold's kind is value.
    | some v' =>
      -- Unfold `foldRun` and identify the fold.
      simp only [foldRun, hk, h', Option.some.injEq] at h
      -- Substitute the fold into the goal.
      subst f
      -- Its kind is value.
      rfl

/-- Chaining over a previous operand fold produces an operand fold. -/
theorem prev_operand_fold_stays_operand (m : MergeOp)
    -- For every run, previous operand fold and produced fold:
    (ops : List (Nat × Nat)) (f0 f : Fold)
    -- The previous fold is an operand fold.
    (hk : f0.kind = .operand)
    -- It built a new fold.
    (h : foldRun m ops (.prev f0) = some f) :
    -- The new fold is an operand fold too.
    f.kind = .operand := by
  -- Split on whether the run has operands.
  cases ops with
  -- An empty run produces no fold, contradicting `h`.
  | nil =>
    -- Unfold `foldRun`.
    simp [foldRun] at h
  -- Expose the first operand pair.
  | cons first rest =>
    -- Split on the operator's partial merge.
    cases hp : m.pm with
    -- No partial merge: no fold exists, contradicting `h`.
    | none =>
      -- Unfold `foldRun` at this kind and partial merge.
      simp [foldRun, hk, hp] at h
    -- Has `p`: the built fold's kind is operand.
    | some p =>
      -- Unfold `foldRun` and identify the fold.
      simp only [foldRun, hk, hp, Option.some.injEq] at h
      -- Substitute the fold into the goal.
      subst f
      -- Its kind is operand.
      rfl

/-- Chaining over a previous fold keeps its `low`, and preserves its kind:
a value fold stays a value fold and an operand fold stays an operand fold. -/
theorem chained_fold_keeps_low (m : MergeOp)
    -- For every run, previous fold and produced fold:
    (ops : List (Nat × Nat)) (f0 f : Fold)
    -- The new fold was built over the previous one.
    (h : foldRun m ops (.prev f0) = some f) :
    -- `low` is kept; a value fold stays a value fold; an operand fold stays
    -- an operand fold.
    f.low = f0.low ∧ (f0.kind = .value → f.kind = .value) ∧
      (f0.kind = .operand → f.kind = .operand) := by
  -- Build the three conjuncts.
  refine ⟨prev_fold_keeps_low m ops f0 f h, ?_, ?_⟩
  -- A previous value fold stays a value fold.
  · intro hk
    -- Apply the kind-preservation lemma.
    exact prev_value_fold_stays_value m ops f0 f hk h
  -- A previous operand fold stays an operand fold.
  · intro hk
    -- Apply the kind-preservation lemma.
    exact prev_operand_fold_stays_operand m ops f0 f hk h

/-- Chaining over a previous fold keeps the read of the unfolded run. -/
theorem chained_fold_keeps_read (m : MergeOp)
    -- Exactness of `pm`, needed for operand folds.
    (hx : ∀ (p : Nat → Nat → Nat), m.pm = some p →
      ∀ (b : Option Nat) (x y : Nat),
        m.step b (p x y) = m.step (some (m.step b x)) y)
    -- For every run, previous fold and produced fold:
    (ops : List (Nat × Nat)) (f0 f : Fold)
    -- The new fold was built over the previous one.
    (h : foldRun m ops (.prev f0) = some f) :
    -- For every older source value, the chained fold reads as the unfolded run.
    ∀ b : Option Nat, readFold m b f = readRun m b ops (.prev f0) := by
  -- Apply the general fold law to the chained run.
  intro b
  -- The base is the previous fold.
  exact foldRun_reads m hx ops (.prev f0) f h b

/-! ## The `low` and tombstone rule -/

/-- Every sequence a fold's bytes cover: the run's operand sequences and, when
there is one, the base's lowest sequence. -/
def coveredSeqs (ops : List (Nat × Nat)) (base : RunBase) : List Nat :=
  -- The operands' sequences plus the base's lowest sequence, if any.
  runSeqs ops ++ (baseLow base).toList

/-- Whether a fold may be served under a visible tombstone at `hidden`:
mirrors `Fold::survives`, `hidden < low`. -/
def survives (f : Fold) (hidden : Nat) : Prop :=
  -- The tombstone must sit strictly below the lowest covered entry.
  hidden < f.low

/-- **`low` is a lower bound.** Given the run's operand sequences are oldest
first and sit at or above the base's lowest sequence, the fold's `low` is at
or below every sequence its bytes cover. -/
theorem foldLow_is_lowest (m : MergeOp)
    -- The run, base and produced fold.
    (ops : List (Nat × Nat)) (base : RunBase) (f : Fold)
    -- The fold was built from the run.
    (h : foldRun m ops base = some f)
    -- The operand sequences are oldest first.
    (hsorted : (runSeqs ops).Pairwise (· ≤ ·))
    -- Every operand sits at or above the base's lowest sequence, when the
    -- base has one.
    (horder : ∀ s ∈ runSeqs ops, ∀ b0 ∈ (baseLow base).toList, b0 ≤ s) :
    -- The fold's `low` is at or below every covered sequence.
    ∀ s ∈ coveredSeqs ops base, f.low ≤ s := by
  -- Split on whether the base contributes a sequence.
  cases hb : baseLow base with
  -- Case: the base has a lowest sequence `b0`.
  | some b0 =>
    -- `foldLow` is that base sequence.
    have hlow : f.low = b0 := by
      -- Rewrite with `foldRun_low` and unfold `foldLow` at this base.
      rw [foldRun_low m ops base f h]
      -- `foldLow` reads the base's lowest sequence.
      simp [foldLow, hb]
    -- The base sequence belongs to the base's lowest-sequence list.
    have hb_mem : b0 ∈ (baseLow base).toList := by
      -- `baseLow base = some b0`.
      simp [hb]
    -- Prove the bound for every covered sequence.
    intro s hs
    -- Unfold the covered sequences.
    simp only [coveredSeqs, List.mem_append, hb, Option.toList_some,
      List.mem_singleton] at hs
    -- Split on whether `s` is an operand sequence or the base sequence.
    rcases hs with hs | hs
    -- Operand sequence: at or above the base's sequence by `horder`.
    · -- Apply `horder` to this operand.
      -- The operand sits at or above the base's lowest sequence.
      have hle := horder s hs b0 hb_mem
      -- Combine with `f.low = b0`.
      rw [hlow]
      -- The bound is `b0 ≤ s`.
      exact hle
    -- Base sequence: `s = b0`.
    · -- Rewrite `s` and use reflexivity.
      -- Both sequences are `b0`.
      rw [hs, hlow]
      -- `b0 ≤ b0` holds reflexively.
      exact Nat.le_refl _
  -- Case: the base has no sequence (the bottom of the memtable).
  | none =>
    -- Split on whether the run has operands.
    cases ops with
    -- An empty run produces no fold, contradicting `h`.
    | nil =>
      -- Unfold `foldRun`.
      simp [foldRun] at h
    -- A nonempty run has oldest operand `(firstSeq, firstO)`.
    | cons first rest =>
      -- Expose the first pair.
      obtain ⟨firstSeq, firstO⟩ := first
      -- `foldLow` is the oldest operand's sequence.
      have hlow : f.low = firstSeq := by
        -- Rewrite with `foldRun_low` and unfold `foldLow` with no base.
        rw [foldRun_low m ((firstSeq, firstO) :: rest) base f h]
        -- `foldLow` takes the head operand's sequence.
        simp [foldLow, hb]
      -- Prove the bound for every covered sequence.
      intro s hs
      -- The covered sequences are just the operand sequences.
      simp only [coveredSeqs, hb, runSeqs, List.map_cons, Option.toList_none,
        List.append_nil] at hs hsorted
      -- Split the sortedness at the head.
      have hpair := List.pairwise_cons.mp hsorted
      -- The head of a sorted list is at or below every element.
      have hhead : firstSeq ≤ s := by
        -- `s` is the head or in the tail.
        rcases List.mem_cons.mp hs with rfl | htail
        -- Head: equal.
        · -- Reflexivity.
          -- The head is at or below itself.
          exact Nat.le_refl _
        -- Tail: the pairwise relation connects the head to it.
        · -- Apply the head-to-tail relation.
          -- The sorted list relates the head to every tail element.
          exact hpair.1 s htail
      -- Combine `f.low = firstSeq` with `firstSeq ≤ s`.
      rw [hlow]
      -- The bound is `firstSeq ≤ s`.
      exact hhead

/-- **The tombstone rule.** If the fold was built over a well-ordered run and
a visible tombstone's sequence is below the fold's `low`, the tombstone hides
none of the entries the fold's bytes carry, and the folded read equals the
unfolded read. -/
theorem foldRun_tombstone_rule (m : MergeOp)
    -- Exactness of `pm`, needed for operand folds.
    (hx : ∀ (p : Nat → Nat → Nat), m.pm = some p →
      ∀ (b : Option Nat) (x y : Nat),
        m.step b (p x y) = m.step (some (m.step b x)) y)
    -- The run, base and produced fold.
    (ops : List (Nat × Nat)) (base : RunBase) (f : Fold)
    -- The fold was built from the run.
    (h : foldRun m ops base = some f)
    -- The run is well ordered around its base.
    (hsorted : (runSeqs ops).Pairwise (· ≤ ·))
    -- Operands sit at or above the base's lowest sequence.
    (horder : ∀ s ∈ runSeqs ops, ∀ b0 ∈ (baseLow base).toList, b0 ≤ s)
    -- A visible tombstone at `hidden` that the fold survives.
    {hidden : Nat} (hlt : survives f hidden) :
    -- Every sequence the fold covers is above the tombstone, and the folded
    -- read equals the unfolded read.
    (∀ s ∈ coveredSeqs ops base, hidden < s) ∧
    (∀ b : Option Nat, readFold m b f = readRun m b ops base) := by
  -- `low` is a lower bound of the covered sequences.
  have hlowest := foldLow_is_lowest m ops base f h hsorted horder
  -- Build both halves of the theorem.
  constructor
  -- Every covered sequence exceeds `hidden` because `hidden < low ≤ s`.
  · -- Take a covered sequence `s`.
    -- The sequence `s` is a covered sequence of the run.
    intro s hs
    -- `hidden < f.low` and `f.low ≤ s`.
    exact Nat.lt_of_lt_of_le hlt (hlowest s hs)
  -- The folded read equals the unfolded read by the fold law.
  · -- Take an older source value.
    -- The older source's base value is `b`.
    intro b
    -- Apply the fold law.
    exact foldRun_reads m hx ops base f h b

/-- **A fold over a run above a tombstone survives it.** If every entry a
fold's bytes cover sits strictly above a visible tombstone at `hidden`, then
the fold's `low` sits above `hidden` too, so the read-side check
`Fold::survives` passes. This is the law the recording path relies on when it
stops a run at the covering tombstone and folds only the operands above it. -/
theorem foldRun_above_tombstone_survives (m : MergeOp)
    -- The run, base and produced fold.
    (ops : List (Nat × Nat)) (base : RunBase) (f : Fold)
    -- The fold was built from the run.
    (h : foldRun m ops base = some f)
    -- A visible tombstone at `hidden`.
    {hidden : Nat}
    -- Every entry the fold covers sits above that tombstone.
    (habove : ∀ s ∈ coveredSeqs ops base, hidden < s) :
    -- The fold passes the read-side tombstone check.
    survives f hidden := by
  -- `survives` is the strict comparison `hidden < f.low`.
  unfold survives
  -- `f.low` is the `foldLow` of this run and base.
  rw [foldRun_low m ops base f h]
  -- Split on whether the base contributes a sequence.
  cases hb : baseLow base with
  -- Case: the base has a lowest sequence `b0`.
  | some b0 =>
    -- The base's sequence is among the fold's covered sequences.
    have hmem : b0 ∈ coveredSeqs ops base := by
      -- Unfold the covered sequences and use the base's sequence.
      simp [coveredSeqs, hb]
    -- The fold's `low` is that base sequence.
    have hlow : foldLow ops base = b0 := by
      -- Unfold `foldLow` at this base.
      simp [foldLow, hb]
    -- Rewrite the goal to `hidden < b0` and apply the premise.
    rw [hlow]
    -- `habove` gives `hidden < b0` for the covered base sequence.
    exact habove b0 hmem
  -- Case: the base has no sequence (the bottom of the memtable).
  | none =>
    -- Split on whether the run has operands.
    cases ops with
    -- An empty run produces no fold, contradicting `h`.
    | nil =>
      -- Unfold `foldRun` to the impossible branch.
      simp [foldRun] at h
    -- A nonempty run has oldest operand `(firstSeq, firstO)`.
    | cons first rest =>
      -- Expose the oldest operand's sequence.
      obtain ⟨firstSeq, firstO⟩ := first
      -- The oldest operand's sequence is among the covered sequences.
      have hmem : firstSeq ∈ coveredSeqs ((firstSeq, firstO) :: rest) base := by
        -- Unfold the covered sequences; the first operand sequence is listed.
        simp [coveredSeqs, runSeqs, hb]
      -- With no base, `foldLow` is the oldest operand's sequence.
      have hlow : foldLow ((firstSeq, firstO) :: rest) base = firstSeq := by
        -- Unfold `foldLow` at the bottom of the memtable.
        simp [foldLow, hb]
      -- Rewrite the goal to `hidden < firstSeq` and apply the premise.
      rw [hlow]
      -- `habove` gives `hidden < firstSeq` for the covered operand.
      exact habove firstSeq hmem

/-! ## The RED cases -/

/-- A rounding operator: a step halves the sum of the base and operand, and
`partial_merge` halves the sum of two operands. It is not exact: rounding
twice differs from rounding once. -/
def Rounding : MergeOp where
  -- Half the sum of the base (zero when absent) and the operand.
  step := fun b x => (b.getD 0 + x) / 2
  -- Half the sum of the two operands.
  pm := some (fun a c => (a + c) / 2)

/-- `Rounding`'s `partial_merge` is not exact: presenting two operands `3`
onto a base `0` reads `2` directly but `1` through their combined operand. -/
theorem inexact_pm_breaks_read :
    -- There is a fold over two operands whose read differs from the unfolded
    -- read for an older source holding `0`.
    ∃ f : Fold,
      -- The run at the bottom builds this fold.
      foldRun Rounding [(1, 3), (2, 3)] .bottom = some f ∧
      -- Reading the fold on base `0` differs from reading the operands.
      readFold Rounding (some 0) f ≠
        readRun Rounding (some 0) [(1, 3), (2, 3)] .bottom := by
  -- Exhibit the fold the run builds.
  refine ⟨{ seq := 2, low := 1, kind := .operand, body := 3 }, ?_, ?_⟩
  -- The fold is exactly what `foldRun` builds.
  · -- Evaluate the definition.
    -- Both sides reduce to the same fold.
    rfl
  -- The folded read applies the combined operand `3` to base `0` and gets `1`;
  -- the unfolded read applies `3` then `3` and gets `2`.
  · -- Compute both sides.
    -- The two reads compute different numbers.
    decide

/-- An additive operator: a step adds the operand, and `partial_merge` adds
the two operands. It is exact. -/
def Additive : MergeOp where
  -- Add the operand to the base (zero when absent).
  step := fun b x => b.getD 0 + x
  -- Add the two operands.
  pm := some fun a c => a + c

/-- The RED `low` case: a run with a base value at sequence 1 and an operand
at sequence 3 truly covers sequence 1, so its fold has `low = 1` and refuses
a tombstone at sequence 1. A fold claiming `low = 3` passes the tombstone
check yet still carries the base at sequence 1, which the tombstone hides. -/
theorem low_too_high_serves_a_hidden_base :
    -- There is a true fold of the run and a lying fold with too high a `low`.
    ∃ (trueFold lying : Fold),
      -- The run with base value `100` at sequence 1 and operand `3` at
      -- sequence 3 builds `trueFold`.
      foldRun Additive [(3, 3)] (.value 1 100) = some trueFold ∧
      -- The true fold covers sequence 1.
      trueFold.low = 1 ∧
      -- The true fold refuses the tombstone at sequence 1.
      ¬ survives trueFold 1 ∧
      -- The lying fold claims `low = 3`.
      lying.low = 3 ∧
      -- The lying fold is served past the tombstone at sequence 1.
      survives lying 1 ∧
      -- Yet the base entry at sequence 1 is among the sequences the run covers.
      1 ∈ coveredSeqs [(3, 3)] (.value 1 100) := by
  -- Exhibit the true fold and the lying fold.
  refine ⟨{ seq := 3, low := 1, kind := .value, body := 103 },
    { seq := 3, low := 3, kind := .value, body := 103 }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- The run builds the true fold.
  · -- Evaluate the definition.
    -- Both sides reduce to the same fold.
    rfl
  -- The true fold's `low` is the base sequence 1.
  · -- Reflexivity.
    -- `low = 1` reduces to equality with 1.
    rfl
  -- The tombstone at 1 is not below `low` 1.
  · -- Unfold the survival check; `1 < 1` is false.
    -- Expose the strict comparison.
    unfold survives
    -- The strict order is irreflexive.
    simp
  -- The lying fold's `low` is 3.
  · -- Reflexivity.
    -- `low = 3` reduces to equality with 3.
    rfl
  -- The tombstone at 1 is below the lying fold's `low` 3.
  · -- Unfold the survival check; `1 < 3` holds.
    -- Expose the strict comparison.
    unfold survives
    -- Evaluate the comparison.
    simp
  -- The base's sequence 1 is covered by the run.
  · -- Unfold the covered sequences.
    -- The base sequence 1 is in the covered list.
    decide

/-- The RED tombstone-under-run case: a run with a base at sequence 1 and
operands at 3 and 4, under a tombstone at 2, truly folds with `low = 1`.
It does not survive the tombstone check, which is why the recording path
starts the fold above the tombstone and folds only the operands at 3 and 4. -/
theorem fold_across_tombstone_is_not_served :
    -- There is a true fold of the run across the tombstone, and a fold of
    -- the operands strictly above the tombstone that survives.
    ∃ (across above : Fold),
      -- The run with base at 1 and operands at 3 and 4 builds `across`.
      foldRun Additive [(3, 3), (4, 4)] (.value 1 100) = some across ∧
      -- The honest `low` of `across` is 1, so it refuses the tombstone at 2.
      ¬ survives across 2 ∧
      -- The operands above the tombstone fold with `low = 3`, so the fold
      -- survives the tombstone at 2.
      foldRun Additive [(3, 3), (4, 4)] .bottom = some above ∧
      -- The above-tombstone fold passes the tombstone check.
      survives above 2 := by
  -- Exhibit both folds: the one across the tombstone and the one above it.
  refine ⟨{ seq := 4, low := 1, kind := .value, body := 107 },
    { seq := 4, low := 3, kind := .operand, body := 7 }, ?_, ?_, ?_, ?_⟩
  -- The across-tombstone run builds the honest fold.
  · -- Evaluate the definition.
    -- Both sides reduce to the same fold.
    rfl
  -- The across-tombstone fold refuses a tombstone at sequence 2.
  · -- Unfold the survival check.
    -- Expose the strict comparison.
    unfold survives
    -- `2 < 1` is false.
    simp
  -- The above-tombstone run builds its fold over the operands alone.
  · -- Evaluate the definition.
    -- Both sides reduce to the same fold.
    rfl
  -- The above-tombstone fold passes the tombstone check.
  · -- Unfold the survival check.
    -- Expose the strict comparison.
    unfold survives
    -- `2 < 3` holds.
    simp

-- End the memtable-fold namespace.
end Regolith.MemTableFold
