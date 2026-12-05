/-!
# TxnBufferRangeIndex: geometric runs, range slices, and full-prefix coverage

This file backs the TLA+ model `proofs/tla/TxnBufferRangeIndex.tla`
(configurations `MC_TxnBufferRangeIndex_*`) and the Rust implementation in
`src/txn_buffer/range_index.rs` and `src/txn_buffer.rs`.

## The story

`TxnBuffer::chains_in_range` publishes an immutable `RangeIndex` through
`kovan::AtomOption` once a buffer outgrows `spill_at`. The index holds a stack
of strictly sorted, deduplicated key runs whose lengths grow faster than 2x
from newest to oldest (`runs[i].len > 2 * runs[i + 1].len` in largest-first
storage; modelled here smallest-first as the stack popped during merging).

On each rebuild, `RangeIndex::with_merged` pops trailing runs whose length is
at most twice the merged batch and combines them with `merge_sorted_dedup`.
On each scan, `RangeIndex::collect_matching_keys` binary-searches every run
with `partition_point` for the query bounds, unions the resulting keys with the
unindexed tail past `covered`, and caps every per-key chain walk at the
sampled head order (`cutoff_order`).

Tiny example: a transaction buffers keys `10` (order 0), `30` (order 1), and
`20` (order 2). A rebuild publishes `⟨covered := 3, runs := [[10, 20, 30]]⟩`.
The transaction then buffers `25` (order 3) in the unindexed tail. A scan over
`[15, 30]` slices the run via `partition_point` to `[20, 30]`, unions `[25]`
from the tail `order >= 3`, and caps every per-key chain walk at `order <= 3`
so a racing write at order 4 cannot leak into the scan.

## What is proved, for every size

1. `mergeSortedDedup_mem` and `mergeSortedDedup_strictlySorted`: two-way
   merging preserves exact key union and strict ordering (hence sortedness
   and deduplication, `strictlySorted_nodup`).
2. `withMerged_preserves_inv` and `withMerged_mem`: collapsing runs whenever
   `r.length <= 2 * merged.length` preserves strict ordering on every run,
   the 2x geometric size bound between adjacent runs (`RunsInv`), and exact
   union membership across all runs.
3. `collectMatchingKeys_mem`: slicing every run with `partition_point` over
   `(lo, hi)` returns exactly the keys present in the union of runs that fall
   within `(lo, hi)`.
4. `inv_init`, `inv_step`, and `inv_reachable`: starting from the empty state
   `⟨[], ⟨0, []⟩⟩`, every sequence of `push`, `rebuild` (using `withMerged`),
   and `rollback` (`truncate_into`) steps preserves `CoversPrefix` (including
   `RunsInv`) at every size.
5. `completed_writes_seen` and `reachable_completed_writes_seen`: in every
   reachable state, for any in-bounds write at `pos < log.length`, its key is
   returned either from `collectMatchingKeys` or from the unindexed tail past
   `covered` (candidate-key coverage backing `CompletedWritesSeen`).
6. `cappedWalk_mem` and `no_writes_past_cutoff`: filtering a per-key chain to
   `order <= cutoffOrder` (matching Rust `if order > cutoff_order`) keeps
   every entry at or below `cutoffOrder` and excludes every entry pushed
   strictly past `cutoffOrder` (`NoWritesPastCutoff`).
7. Counterexamples for the planted bugs: skipping the tail misses a write
   past `covered` (`no_tail_scan_breaks`), and dropping the cutoff admits a
   post-cutoff write at `order = cutoffOrder + 1` (`no_cutoff_breaks`).
-/

-- Everything below lives in `Regolith.TxnBufferRangeIndex`.
namespace Regolith.TxnBufferRangeIndex

-- Strictly increasing lists: every element is smaller than every element after it.
/-- Strictly increasing list of keys (both sorted and deduplicated). -/
def StrictlySorted : List Nat → Prop
  -- Empty list is strictly sorted.
  | [] => True
  -- Head is strictly smaller than every tail element, and the tail is strictly sorted.
  | x :: xs => (∀ y ∈ xs, x < y) ∧ StrictlySorted xs

-- A strictly sorted list has no duplicate keys.
/-- Strictly sorted lists contain no duplicate elements. -/
theorem strictlySorted_nodup : ∀ {xs : List Nat}, StrictlySorted xs → xs.Nodup
  -- Empty list has no duplicates.
  | [], _ => List.nodup_nil
  -- Head cannot appear in the tail because every tail element is strictly larger.
  | x :: xs, ⟨hlt, htail⟩ => by
    -- Unfold `Nodup` on a cons cell.
    rw [List.nodup_cons]
    -- Show `x ∉ xs` and `xs.Nodup`.
    constructor
    -- Assume `x ∈ xs` for contradiction.
    · intro hmem
      -- Then `x < x`, which is impossible.
      have hxx : x < x := hlt x hmem
      -- Arithmetic contradiction.
      omega
    -- Tail is deduplicated by induction.
    · exact strictlySorted_nodup htail

-- Two-way merge of two strictly sorted lists without duplicates (`merge_sorted_dedup`).
/-- Two-way merge of strictly sorted key lists, deduplicating equal keys. -/
def mergeSortedDedup : List Nat → List Nat → List Nat
  -- Left exhausted: take right.
  | [], ys => ys
  -- Right exhausted: take left.
  | xs, [] => xs
  -- Compare heads and emit the smaller (or one copy when equal).
  | x :: xs, y :: ys =>
    -- When `x < y`, emit `x` and advance the left list.
    if x < y then x :: mergeSortedDedup xs (y :: ys)
    -- When `y < x`, emit `y` and advance the right list.
    else if y < x then y :: mergeSortedDedup (x :: xs) ys
    -- When `x = y`, emit one copy and advance both lists.
    else x :: mergeSortedDedup xs ys

-- Membership in `mergeSortedDedup` is the exact union of both inputs.
/-- `mergeSortedDedup` contains exactly the keys of `xs` and `ys`. -/
theorem mergeSortedDedup_mem :
    -- Holds for all lists `xs`, `ys` and every key `k`.
    ∀ (xs ys : List Nat) (k : Nat), k ∈ mergeSortedDedup xs ys ↔ k ∈ xs ∨ k ∈ ys
  -- Left empty.
  | [], ys, k => by
    -- Unfold and simplify membership in empty list.
    simp [mergeSortedDedup]
  -- Right empty.
  | x :: xs, [], k => by
    -- Unfold and simplify membership in empty list.
    simp [mergeSortedDedup]
  -- Both non-empty.
  | x :: xs, y :: ys, k => by
    -- Unfold the definition on two cons cells.
    unfold mergeSortedDedup
    -- Split on `x < y`.
    by_cases hxy : x < y
    -- Case `x < y`.
    · simp only [hxy, ↓reduceIte, List.mem_cons]
      -- Apply the induction hypothesis to the recursive call.
      rw [mergeSortedDedup_mem xs (y :: ys) k]
      -- Simplify list membership and close both directions.
      simp only [List.mem_cons]
      -- Prove the biconditional directly.
      constructor
      -- Forward direction.
      · rintro (rfl | hxs | rfl | hys)
        -- `k = x`.
        · exact Or.inl (Or.inl rfl)
        -- `k ∈ xs`.
        · exact Or.inl (Or.inr hxs)
        -- `k = y`.
        · exact Or.inr (Or.inl rfl)
        -- `k ∈ ys`.
        · exact Or.inr (Or.inr hys)
      -- Backward direction.
      · rintro ((rfl | hxs) | (rfl | hys))
        -- `k = x`.
        · exact Or.inl rfl
        -- `k ∈ xs`.
        · exact Or.inr (Or.inl hxs)
        -- `k = y`.
        · exact Or.inr (Or.inr (Or.inl rfl))
        -- `k ∈ ys`.
        · exact Or.inr (Or.inr (Or.inr hys))
    -- Case `¬ (x < y)`: split on `y < x`.
    · by_cases hyx : y < x
      -- Case `y < x`.
      · simp only [hxy, hyx, ↓reduceIte, List.mem_cons]
        -- Apply the induction hypothesis to the recursive call.
        rw [mergeSortedDedup_mem (x :: xs) ys k]
        -- Simplify list membership and close both directions.
        simp only [List.mem_cons]
        -- Prove the biconditional directly.
        constructor
        -- Forward direction.
        · rintro (rfl | (rfl | hxs) | hys)
          -- `k = y`.
          · exact Or.inr (Or.inl rfl)
          -- `k = x`.
          · exact Or.inl (Or.inl rfl)
          -- `k ∈ xs`.
          · exact Or.inl (Or.inr hxs)
          -- `k ∈ ys`.
          · exact Or.inr (Or.inr hys)
        -- Backward direction.
        · rintro ((rfl | hxs) | (rfl | hys))
          -- `k = x`.
          · exact Or.inr (Or.inl (Or.inl rfl))
          -- `k ∈ xs`.
          · exact Or.inr (Or.inl (Or.inr hxs))
          -- `k = y`.
          · exact Or.inl rfl
          -- `k ∈ ys`.
          · exact Or.inr (Or.inr hys)
      -- Case `x = y`.
      · have heq : x = y := by
          -- Neither `x < y` nor `y < x`, so `x = y`.
          omega
        -- Simplify the `else` branch.
        simp only [hxy, hyx, ↓reduceIte, List.mem_cons]
        -- Apply the induction hypothesis to the recursive call.
        rw [mergeSortedDedup_mem xs ys k]
        -- Substitute `y = x`.
        subst heq
        -- Prove the biconditional directly.
        constructor
        -- Forward direction.
        · rintro (rfl | hxs | hys)
          -- `k = x`.
          · exact Or.inl (Or.inl rfl)
          -- `k ∈ xs`.
          · exact Or.inl (Or.inr hxs)
          -- `k ∈ ys`.
          · exact Or.inr (Or.inr hys)
        -- Backward direction.
        · rintro ((rfl | hxs) | (rfl | hys))
          -- `k = x`.
          · exact Or.inl rfl
          -- `k ∈ xs`.
          · exact Or.inr (Or.inl hxs)
          -- `k = x` from `y :: ys`.
          · exact Or.inl rfl
          -- `k ∈ ys`.
          · exact Or.inr (Or.inr hys)

-- Two-way merge preserves strict ordering (sorted + deduplicated).
/-- `mergeSortedDedup` of two strictly sorted lists is strictly sorted. -/
theorem mergeSortedDedup_strictlySorted :
    -- Holds for all strictly sorted lists `xs` and `ys`.
    ∀ {xs ys : List Nat}, StrictlySorted xs → StrictlySorted ys → StrictlySorted (mergeSortedDedup xs ys)
  -- Left empty: result is `ys`.
  | [], ys, _, hy => by
    -- Directly `hy`.
    simpa [mergeSortedDedup] using hy
  -- Right empty: result is `x :: xs`.
  | x :: xs, [], hx, _ => by
    -- Directly `hx`.
    simpa [mergeSortedDedup] using hx
  -- Both non-empty.
  | x :: xs, y :: ys, ⟨hxlt, hxt⟩, ⟨hylt, hyt⟩ => by
    -- Unfold the definition.
    unfold mergeSortedDedup
    -- Split on `x < y`.
    by_cases hxy : x < y
    -- Case `x < y`: `x` goes first.
    · simp only [hxy, ↓reduceIte, StrictlySorted]
      -- Prove every remaining element exceeds `x` and the tail is strictly sorted.
      constructor
      -- Bound every element in the recursive merge above `x`.
      · intro z hz
        -- Decompose membership via `mergeSortedDedup_mem`.
        rw [mergeSortedDedup_mem] at hz
        -- Split on whether `z` came from `xs` or `y :: ys`.
        rcases hz with hzx | hzy
        -- From `xs`: directly above `x`.
        · exact hxlt z hzx
        -- From `y :: ys`: split on `z = y` vs `z ∈ ys`.
        · rw [List.mem_cons] at hzy
          -- Check both subcases.
          rcases hzy with rfl | hz'
          -- `z = y` exceeds `x` by `hxy`.
          · exact hxy
          -- `z ∈ ys` exceeds `y`, hence exceeds `x`.
          · have := hylt z hz'
            -- Combine `x < y` and `y < z`.
            omega
      -- Recursive call is strictly sorted by induction.
      · exact mergeSortedDedup_strictlySorted hxt ⟨hylt, hyt⟩
    -- Case `¬ (x < y)`: split on `y < x`.
    · by_cases hyx : y < x
      -- Case `y < x`: `y` goes first.
      · simp only [hxy, hyx, ↓reduceIte, StrictlySorted]
        -- Prove every remaining element exceeds `y` and the tail is strictly sorted.
        constructor
        -- Bound every element in the recursive merge above `y`.
        · intro z hz
          -- Decompose membership via `mergeSortedDedup_mem`.
          rw [mergeSortedDedup_mem] at hz
          -- Split on whether `z` came from `x :: xs` or `ys`.
          rcases hz with hzx | hzy
          -- From `x :: xs`: split on `z = x` vs `z ∈ xs`.
          · rw [List.mem_cons] at hzx
            -- Check both subcases.
            rcases hzx with rfl | hz'
            -- `z = x` exceeds `y` by `hyx`.
            · exact hyx
            -- `z ∈ xs` exceeds `x`, hence exceeds `y`.
            · have := hxlt z hz'
              -- Combine `y < x` and `x < z`.
              omega
          -- From `ys`: directly above `y`.
          · exact hylt z hzy
        -- Recursive call is strictly sorted by induction.
        · exact mergeSortedDedup_strictlySorted ⟨hxlt, hxt⟩ hyt
      -- Case `x = y`: emit one copy of `x` and merge tails.
      · have heq : x = y := by
          -- Neither strict inequality holds.
          omega
        -- Simplify the `else` branch.
        simp only [hxy, hyx, ↓reduceIte, StrictlySorted]
        -- Prove every remaining element exceeds `x` and the tail is strictly sorted.
        constructor
        -- Bound every element in the recursive merge above `x`.
        · intro z hz
          -- Decompose membership via `mergeSortedDedup_mem`.
          rw [mergeSortedDedup_mem] at hz
          -- Split on whether `z` came from `xs` or `ys`.
          rcases hz with hzx | hzy
          -- From `xs`: directly above `x`.
          · exact hxlt z hzx
          -- From `ys`: exceeds `y = x`.
          · have := hylt z hzy
            -- Combine `x = y` and `y < z`.
            omega
        -- Recursive call is strictly sorted by induction.
        · exact mergeSortedDedup_strictlySorted hxt hyt

-- Geometric run stack invariant: stored smallest-first (top of stack = newest run),
-- matching Rust's largest-first slice read from the right (`runs[i].len > 2 * runs[i+1].len`).
/-- Invariant on a stack of runs (smallest-first): every run is strictly sorted
and each deeper run is strictly more than twice as long as the run above it. -/
def RunsInv : List (List Nat) → Prop
  -- Empty stack is valid.
  | [] => True
  -- Top run is strictly sorted, strictly less than half the next run, and rest is valid.
  | r :: rs =>
    -- Every element of `r` is strictly increasing.
    StrictlySorted r ∧
    -- If there is a deeper run `next`, `next.length > 2 * r.length`.
    (match rs with
      -- No deeper run: constraint holds trivially.
      | [] => True
      -- Deeper run must be strictly longer than `2 * r.length`.
      | next :: _ => 2 * r.length < next.length) ∧
    -- The remaining stack satisfies the invariant.
    RunsInv rs

-- Geometric collapse (`RangeIndex::with_merged`, smallest-first stack view).
/-- Collapse trailing runs with `r.length <= 2 * merged.length`, then push `merged`. -/
def withMerged : List (List Nat) → List Nat → List (List Nat)
  -- No deeper runs remain: push `merged` as the single run.
  | [], merged => [merged]
  -- Compare top run against `2 * merged.length`.
  | r :: rs, merged =>
    -- If `r.length <= 2 * merged.length`, pop `r`, merge, and continue collapsing.
    if r.length ≤ 2 * merged.length then
      -- Recurse on the remaining stack with the merged run.
      withMerged rs (mergeSortedDedup r merged)
    -- Otherwise `r.length > 2 * merged.length`, so pushing `merged` preserves the 2x bound.
    else
      -- Push `merged` on top of `r :: rs`.
      merged :: r :: rs

-- `withMerged` preserves `RunsInv` at every size.
/-- `withMerged` keeps every run strictly sorted and maintains the 2x geometric bound. -/
theorem withMerged_preserves_inv :
    -- Holds for any valid stack `prev` and any strictly sorted `fresh` batch.
    ∀ {prev : List (List Nat)} {fresh : List Nat},
      RunsInv prev → StrictlySorted fresh → RunsInv (withMerged prev fresh)
  -- Base case: empty stack becomes `[fresh]`.
  | [], fresh, _, hf => by
    -- Unfold `withMerged` and `RunsInv` on a singleton stack.
    simp [withMerged, RunsInv, hf]
  -- Step case: top run `r` above stack `rs`.
  | r :: rs, fresh, ⟨hr, hgeom, hrs⟩, hf => by
    -- Unfold `withMerged`.
    unfold withMerged
    -- Split on whether `r` collapses into `fresh`.
    by_cases hle : r.length ≤ 2 * fresh.length
    -- Case collapse: merge `r` and `fresh` and apply induction on `rs`.
    · simp only [hle, ↓reduceIte]
      -- Merged run is strictly sorted by `mergeSortedDedup_strictlySorted`.
      have hm : StrictlySorted (mergeSortedDedup r fresh) :=
        -- Apply two-way merge strict sorting.
        mergeSortedDedup_strictlySorted hr hf
      -- Induction on the shorter stack `rs`.
      exact withMerged_preserves_inv hrs hm
    -- Case stop: `2 * fresh.length < r.length`, so `fresh :: r :: rs` satisfies `RunsInv`.
    · simp only [hle, ↓reduceIte, RunsInv]
      -- Assemble all three parts of `RunsInv`.
      refine ⟨hf, ?_, hr, hgeom, hrs⟩
      -- Negation of `r.length <= 2 * fresh.length` is `2 * fresh.length < r.length`.
      omega

-- `withMerged` preserves exact key union across all runs.
/-- A key appears in some run of `withMerged prev fresh` iff it was in `prev` or `fresh`. -/
theorem withMerged_mem :
    -- Holds for all stacks `prev`, all batches `fresh`, and every key `k`.
    ∀ (prev : List (List Nat)) (fresh : List Nat) (k : Nat),
      (∃ r ∈ withMerged prev fresh, k ∈ r) ↔ (∃ r ∈ prev, k ∈ r) ∨ k ∈ fresh
  -- Base case: empty stack.
  | [], fresh, k => by
    -- Only `[fresh]` exists.
    simp [withMerged]
  -- Step case: `r :: rs`.
  | r :: rs, fresh, k => by
    -- Unfold `withMerged`.
    unfold withMerged
    -- Split on whether `r` collapses.
    by_cases hle : r.length ≤ 2 * fresh.length
    -- Case collapse.
    · simp only [hle, ↓reduceIte]
      -- Apply the induction hypothesis on `rs` and `mergeSortedDedup r fresh`.
      rw [withMerged_mem rs (mergeSortedDedup r fresh) k]
      -- Expand membership in `mergeSortedDedup r fresh`.
      rw [mergeSortedDedup_mem r fresh k]
      -- Show both sides assert `k ∈ r ∨ (∃ s ∈ rs, k ∈ s) ∨ k ∈ fresh`.
      constructor
      -- Forward direction.
      · rintro (⟨s, hs, hks⟩ | hkr | hkf)
        -- Key came from `rs`.
        · exact Or.inl ⟨s, List.mem_cons_of_mem r hs, hks⟩
        -- Key came from `r`.
        · exact Or.inl ⟨r, List.mem_cons_self, hkr⟩
        -- Key came from `fresh`.
        · exact Or.inr hkf
      -- Backward direction.
      · rintro (⟨s, hs, hks⟩ | hkf)
        -- Key came from `r :: rs`: split on `s = r` vs `s ∈ rs`.
        · rw [List.mem_cons] at hs
          -- Check both subcases.
          rcases hs with rfl | hs'
          -- Came from `r`.
          · exact Or.inr (Or.inl hks)
          -- Came from `rs`.
          · exact Or.inl ⟨s, hs', hks⟩
        -- Key came from `fresh`.
        · exact Or.inr (Or.inr hkf)
    -- Case stop: `fresh :: r :: rs`.
    · simp only [hle, ↓reduceIte]
      -- Show membership in `fresh :: r :: rs` equals membership in `r :: rs` or `fresh`.
      constructor
      -- Forward direction.
      · rintro ⟨s, hs, hks⟩
        -- Split on `s = fresh` vs `s ∈ r :: rs`.
        rw [List.mem_cons] at hs
        -- Check both subcases.
        rcases hs with rfl | hs'
        -- Came from `fresh`.
        · exact Or.inr hks
        -- Came from `r :: rs`.
        · exact Or.inl ⟨s, hs', hks⟩
      -- Backward direction.
      · rintro (⟨s, hs, hks⟩ | hkf)
        -- Came from `r :: rs`.
        · exact ⟨s, List.mem_cons_of_mem fresh hs, hks⟩
        -- Came from `fresh`.
        · exact ⟨fresh, List.mem_cons_self, hkf⟩

-- Query range bounds (`std::ops::Bound`).
/-- One endpoint of a range query. -/
inductive Bound where
  -- No bound on this side.
  | unbounded
  -- Closed endpoint (key may equal the bound).
  | included (b : Nat)
  -- Open endpoint (key must be strictly past the bound).
  | excluded (b : Nat)

-- Predicate matching `range_index.rs` `lo` binary search (`belowLo`).
/-- True for keys strictly below the lower bound `lo`. -/
def belowLo (lo : Bound) (k : Nat) : Bool :=
  -- Dispatch on the lower bound kind.
  match lo with
  -- Unbounded below: no key is below `lo`.
  | .unbounded => false
  -- Included `b`: keys `< b` are skipped.
  | .included b => decide (k < b)
  -- Excluded `b`: keys `<= b` are skipped.
  | .excluded b => decide (k ≤ b)

-- Predicate matching `range_index.rs` `hi` binary search (`withinHi`).
/-- True for keys at or below the upper bound `hi`. -/
def withinHi (hi : Bound) (k : Nat) : Bool :=
  -- Dispatch on the upper bound kind.
  match hi with
  -- Unbounded above: every key satisfies `hi`.
  | .unbounded => true
  -- Included `b`: keys `<= b` are kept.
  | .included b => decide (k ≤ b)
  -- Excluded `b`: keys `< b` are kept.
  | .excluded b => decide (k < b)

-- Range membership (`range_index::in_bounds`).
/-- Whether `k` lies inside `(lo, hi)`. -/
def inBounds (lo hi : Bound) (k : Nat) : Bool :=
  -- Not below `lo`, and within `hi`.
  (!belowLo lo k) && withinHi hi k

-- Specification of `slice::partition_point` on a monotone predicate.
/-- Index of the first element where `p` becomes `false` (length of the `true` prefix). -/
def partitionPoint (p : Nat → Bool) : List Nat → Nat
  -- Empty list has partition point 0.
  | [] => 0
  -- While `p x` is `true`, advance by one; otherwise stop at 0.
  | x :: xs => if p x then 1 + partitionPoint p xs else 0

-- A predicate is antitone on `Nat` when `p y = true` and `x < y` imply `p x = true`.
/-- Antitone boolean predicate: once `false`, it stays `false` for all larger keys. -/
def Antitone (p : Nat → Bool) : Prop :=
  -- Smaller keys keep `p` true.
  ∀ {x y : Nat}, x < y → p y = true → p x = true

-- `belowLo lo` is antitone for every lower bound.
/-- `belowLo lo` is antitone on `Nat`. -/
theorem belowLo_antitone (lo : Bound) : Antitone (belowLo lo) := by
  -- Unpack `x < y` and `belowLo lo y = true`.
  intro x y hxy hy
  -- Case split on `lo`.
  cases lo with
  -- Unbounded: `false = true` is impossible.
  | unbounded => simp [belowLo] at hy
  -- Included `b`: `y < b` and `x < y` imply `x < b`.
  | included b =>
    -- Translate `decide` to arithmetic.
    simp only [belowLo, decide_eq_true_eq] at hy ⊢
    -- Conclude `x < b`.
    omega
  -- Excluded `b`: `y <= b` and `x < y` imply `x <= b`.
  | excluded b =>
    -- Translate `decide` to arithmetic.
    simp only [belowLo, decide_eq_true_eq] at hy ⊢
    -- Conclude `x <= b`.
    omega

-- `withinHi hi` is antitone for every upper bound.
/-- `withinHi hi` is antitone on `Nat`. -/
theorem withinHi_antitone (hi : Bound) : Antitone (withinHi hi) := by
  -- Unpack `x < y` and `withinHi hi y = true`.
  intro x y hxy hy
  -- Case split on `hi`.
  cases hi with
  -- Unbounded: always `true`.
  | unbounded => simp [withinHi]
  -- Included `b`: `y <= b` and `x < y` imply `x <= b`.
  | included b =>
    -- Translate `decide` to arithmetic.
    simp only [withinHi, decide_eq_true_eq] at hy ⊢
    -- Conclude `x <= b`.
    omega
  -- Excluded `b`: `y < b` and `x < y` imply `x < b`.
  | excluded b =>
    -- Translate `decide` to arithmetic.
    simp only [withinHi, decide_eq_true_eq] at hy ⊢
    -- Conclude `x < b`.
    omega

-- Dropping the `partitionPoint` prefix leaves a strictly sorted suffix.
/-- Dropping `partitionPoint p xs` elements preserves strict sorting. -/
theorem drop_partitionPoint_strictlySorted (p : Nat → Bool) :
    -- Holds for every strictly sorted list `xs`.
    ∀ {xs : List Nat}, StrictlySorted xs → StrictlySorted (xs.drop (partitionPoint p xs))
  -- Empty list.
  | [], _ => by
    -- Trivially true.
    simp [partitionPoint, StrictlySorted]
  -- Cons cell.
  | x :: xs, ⟨hlt, htail⟩ => by
    -- Unfold `partitionPoint`.
    unfold partitionPoint
    -- Split on the boolean value of `p x`.
    cases hpx : p x with
    -- If `p x = true`, drop one more element and recurse on `xs`.
    | true =>
      -- Simplify `if true` and `List.drop` on cons.
      simp only [↓reduceIte, Nat.add_comm 1, List.drop_succ_cons]
      -- Induction on `xs`.
      exact drop_partitionPoint_strictlySorted p htail
    -- If `p x = false`, drop 0 elements, keeping `x :: xs`.
    | false =>
      -- Simplify `if false` and `List.drop 0`.
      simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero]
      -- Original list is strictly sorted.
      exact ⟨hlt, htail⟩

-- Dropping the `partitionPoint` prefix keeps exactly elements where `p k = false`.
/-- On a strictly sorted list and antitone `p`, `xs.drop (partitionPoint p xs)`
contains exactly the elements of `xs` where `p` is `false`. -/
theorem mem_drop_partitionPoint {p : Nat → Bool} (hant : Antitone p) :
    -- Holds for every strictly sorted list `xs` and key `k`.
    ∀ {xs : List Nat}, StrictlySorted xs →
      ∀ k, k ∈ xs.drop (partitionPoint p xs) ↔ k ∈ xs ∧ p k = false
  -- Empty list.
  | [], _, k => by
    -- Both sides are `False`.
    simp [partitionPoint]
  -- Cons cell `x :: xs`.
  | x :: xs, ⟨hlt, htail⟩, k => by
    -- Unfold `partitionPoint`.
    unfold partitionPoint
    -- Split on the boolean value of `p x`.
    cases hpx : p x with
    -- Case `p x = true`: `x` is dropped.
    | true =>
      -- Simplify `if true` and `List.drop` on cons.
      simp only [↓reduceIte, Nat.add_comm 1, List.drop_succ_cons]
      -- Use the induction hypothesis on `xs`.
      rw [mem_drop_partitionPoint hant htail k]
      -- Relate `k ∈ xs ∧ p k = false` to `k ∈ x :: xs ∧ p k = false`.
      constructor
      -- Forward: `k ∈ xs` implies `k ∈ x :: xs`.
      · rintro ⟨hkxs, hpk⟩
        -- Keep `p k = false`.
        exact ⟨List.mem_cons_of_mem x hkxs, hpk⟩
      -- Backward: `k = x` is ruled out because `p x = true` contradicts `p k = false`.
      · rintro ⟨hk, hpk⟩
        -- Split on `k = x` vs `k ∈ xs`.
        rw [List.mem_cons] at hk
        -- Check both cases.
        rcases hk with rfl | hkxs
        -- `p x = true` vs `p x = false` is absurd.
        · simp [hpx] at hpk
        -- Otherwise `k ∈ xs`.
        · exact ⟨hkxs, hpk⟩
    -- Case `p x = false`: nothing is dropped, and every element has `p k = false`.
    | false =>
      -- Simplify `if false` and `drop 0`.
      simp only [Bool.false_eq_true, ↓reduceIte, List.drop_zero]
      -- Show `k ∈ x :: xs` already implies `p k = false`.
      constructor
      -- Forward direction.
      · intro hk
        -- Keep `hk` and show `p k = false`.
        refine ⟨hk, ?_⟩
        -- Split on `k = x` vs `k ∈ xs`.
        rw [List.mem_cons] at hk
        -- Check both subcases.
        rcases hk with rfl | hkxs
        -- `k = x`: directly `hpx`.
        · exact hpx
        -- `k ∈ xs`: `x < k`, so `p k = true` would imply `p x = true` by antitonicity.
        · cases hpk : p k with
          -- Already `false`.
          | false => rfl
          -- Contradicts `p x = false`.
          | true =>
            -- Apply antitonicity to `x < k`.
            have := hant (hlt k hkxs) hpk
            -- `true = false` contradiction.
            simp [hpx] at this
      -- Backward direction: drop `p k = false`.
      · exact And.left

-- Taking the `partitionPoint` prefix keeps exactly elements where `p k = true`.
/-- On a strictly sorted list and antitone `p`, `xs.take (partitionPoint p xs)`
contains exactly the elements of `xs` where `p` is `true`. -/
theorem mem_take_partitionPoint {p : Nat → Bool} (hant : Antitone p) :
    -- Holds for every strictly sorted list `xs` and key `k`.
    ∀ {xs : List Nat}, StrictlySorted xs →
      ∀ k, k ∈ xs.take (partitionPoint p xs) ↔ k ∈ xs ∧ p k = true
  -- Empty list.
  | [], _, k => by
    -- Both sides are `False`.
    simp [partitionPoint]
  -- Cons cell `x :: xs`.
  | x :: xs, ⟨hlt, htail⟩, k => by
    -- Unfold `partitionPoint`.
    unfold partitionPoint
    -- Split on the boolean value of `p x`.
    cases hpx : p x with
    -- Case `p x = true`: `x` is kept and we recurse on `xs`.
    | true =>
      -- Simplify `if true` and `take` on cons.
      simp only [↓reduceIte, Nat.add_comm 1, List.take_succ_cons, List.mem_cons]
      -- Use the induction hypothesis on `xs`.
      rw [mem_take_partitionPoint hant htail k]
      -- Both sides match on `k = x` and `k ∈ xs`.
      constructor
      -- Forward direction.
      · rintro (rfl | ⟨hkxs, hpk⟩)
        -- `k = x`: `p x = true`.
        · exact ⟨Or.inl rfl, hpx⟩
        -- `k ∈ xs`.
        · exact ⟨Or.inr hkxs, hpk⟩
      -- Backward direction.
      · rintro ⟨rfl | hkxs, hpk⟩
        -- `k = x`.
        · exact Or.inl rfl
        -- `k ∈ xs`.
        · exact Or.inr ⟨hkxs, hpk⟩
    -- Case `p x = false`: take 0 elements; no element in `x :: xs` can satisfy `p`.
    | false =>
      -- Simplify `if false` and `take 0`.
      simp only [Bool.false_eq_true, ↓reduceIte, List.take_zero, List.not_mem_nil, false_iff]
      -- Show `k ∈ x :: xs ∧ p k = true` is impossible.
      rintro ⟨hk, hpk⟩
      -- Split on `k = x` vs `k ∈ xs`.
      rw [List.mem_cons] at hk
      -- Check both subcases.
      rcases hk with rfl | hkxs
      -- `p x = true` contradicts `p x = false`.
      · simp [hpx] at hpk
      -- `x < k` and `p k = true` imply `p x = true`, contradiction.
      · have := hant (hlt k hkxs) hpk
        -- Contradiction with `hpx`.
        simp [hpx] at this

-- Slicing one run (`RangeIndex::collect_matching_keys` inner loop).
/-- Slice a single sorted run to keys inside `(lo, hi)` using two `partitionPoint` calls. -/
def rangeSlice (lo hi : Bound) (run : List Nat) : List Nat :=
  -- Skip keys strictly below `lo`.
  let rest := run.drop (partitionPoint (belowLo lo) run)
  -- Keep keys within `hi`.
  rest.take (partitionPoint (withinHi hi) rest)

-- Exact membership characterization for one run.
/-- `rangeSlice lo hi run` contains exactly the keys of `run` within `(lo, hi)`. -/
theorem rangeSlice_mem {run : List Nat} (hs : StrictlySorted run) (lo hi : Bound) (k : Nat) :
    -- Exact equivalence with membership in `run` and `inBounds`.
    k ∈ rangeSlice lo hi run ↔ k ∈ run ∧ inBounds lo hi k = true := by
  -- Unfold `rangeSlice`.
  unfold rangeSlice
  -- The dropped suffix is strictly sorted.
  have hrest : StrictlySorted (run.drop (partitionPoint (belowLo lo) run)) :=
    -- Dropping a `partitionPoint` prefix preserves strict sorting.
    drop_partitionPoint_strictlySorted (belowLo lo) hs
  -- Rewrite membership in `take` using `mem_take_partitionPoint`.
  rw [mem_take_partitionPoint (withinHi_antitone hi) hrest k]
  -- Rewrite membership in `drop` using `mem_drop_partitionPoint`.
  rw [mem_drop_partitionPoint (belowLo_antitone lo) hs k]
  -- Unfold `inBounds` and match boolean conjunctions.
  simp [inBounds, and_assoc]

-- Querying all runs (`RangeIndex::collect_matching_keys`).
/-- Collect matching keys across all runs in a `RangeIndex`. -/
def collectMatchingKeys (runs : List (List Nat)) (lo hi : Bound) : List Nat :=
  -- Flat-map `rangeSlice` over every run.
  runs.flatMap (rangeSlice lo hi)

-- Helper: every run in a `RunsInv` stack is strictly sorted.
/-- Every run in a valid geometric stack is strictly sorted. -/
theorem runsInv_all_strictlySorted :
    -- Holds for every run `r` in a stack satisfying `RunsInv`.
    ∀ {runs : List (List Nat)}, RunsInv runs → ∀ r ∈ runs, StrictlySorted r
  -- Empty stack has no runs.
  | [], _, _, hr => by
    -- Contradiction: `r ∈ []`.
    cases hr
  -- Cons stack `hd :: tl`.
  | hd :: tl, ⟨hhd, _, htl⟩, r, hr => by
    -- Split on `r = hd` vs `r ∈ tl`.
    rw [List.mem_cons] at hr
    -- Check both cases.
    rcases hr with rfl | hr'
    -- `r = hd`.
    · exact hhd
    -- `r ∈ tl`.
    · exact runsInv_all_strictlySorted htl r hr'

-- Main query theorem: `collectMatchingKeys` matches the exact in-bounds union of runs.
/-- `collectMatchingKeys` returns exactly the in-bounds keys of the union of runs. -/
theorem collectMatchingKeys_mem {runs : List (List Nat)} (h : RunsInv runs) (lo hi : Bound) (k : Nat) :
    -- Exact equivalence with membership in some run and `inBounds`.
    k ∈ collectMatchingKeys runs lo hi ↔ (∃ r ∈ runs, k ∈ r) ∧ inBounds lo hi k = true := by
  -- Unfold `collectMatchingKeys` and `List.mem_flatMap`.
  simp only [collectMatchingKeys, List.mem_flatMap]
  -- Prove both directions using `rangeSlice_mem`.
  constructor
  -- Forward: key came from some sliced run.
  · rintro ⟨r, hr, hkr⟩
    -- Run `r` is strictly sorted.
    have hsr : StrictlySorted r := runsInv_all_strictlySorted h r hr
    -- Apply `rangeSlice_mem` to extract `k ∈ r` and `inBounds`.
    rw [rangeSlice_mem hsr lo hi k] at hkr
    -- Assemble the existential and `inBounds`.
    exact ⟨⟨r, hr, hkr.1⟩, hkr.2⟩
  -- Backward: key is in some run `r` and in bounds.
  · rintro ⟨⟨r, hr, hkr⟩, hb⟩
    -- Run `r` is strictly sorted.
    have hsr : StrictlySorted r := runsInv_all_strictlySorted h r hr
    -- Witness `r` and apply `rangeSlice_mem`.
    exact ⟨r, hr, (rangeSlice_mem hsr lo hi k).mpr ⟨hkr, hb⟩⟩

-- A published snapshot covering `covered` entries of the log.
/-- Published `RangeIndex` snapshot covering orders `0 .. covered - 1`. -/
structure Snapshot where
  /-- Number of list entries absorbed into `runs`. -/
  covered : Nat
  /-- Geometric stack of strictly sorted key runs. -/
  runs : List (List Nat)

-- A snapshot validly covers the prefix `0 .. snap.covered - 1` of `log`.
/-- Snapshot invariant against a log of arbitrary length. -/
structure CoversPrefix (log : List Nat) (snap : Snapshot) : Prop where
  /-- Geometric and strict-sorting invariant on all runs. -/
  runs_inv : RunsInv snap.runs
  /-- Snapshot never claims to cover past the end of the log. -/
  covered_le : snap.covered ≤ log.length
  /-- Every entry below `covered` has its key in some run. -/
  prefix_present : ∀ i (hi : i < snap.covered), ∃ r ∈ snap.runs, log[i]'(Nat.lt_of_lt_of_le hi covered_le) ∈ r

-- Unindexed tail keys past `covered` that fall inside `(lo, hi)`.
/-- Keys from entries with `order >= covered` falling inside `(lo, hi)`. -/
def tailKeys (log : List Nat) (covered : Nat) (lo hi : Bound) : List Nat :=
  -- Drop the covered prefix and filter by `inBounds`.
  (log.drop covered).filter (inBounds lo hi)

-- **`CompletedWritesSeen` at every size.**
/-- Every in-bounds write at any position `i < log.length` is returned either
by `collectMatchingKeys snap.runs lo hi` or by `tailKeys log snap.covered lo hi`. -/
theorem completed_writes_seen
    -- The write log and published snapshot covering its prefix.
    (log : List Nat) (snap : Snapshot) (hcov : CoversPrefix log snap)
    -- Range query bounds and any valid log position `i`.
    (lo hi : Bound) (i : Nat) (hi_lt : i < log.length)
    -- The key at `i` lies inside `(lo, hi)`.
    (hb : inBounds lo hi (log[i]'hi_lt) = true) :
    -- Either the indexed runs return the key or the unindexed tail does.
    log[i]'hi_lt ∈ collectMatchingKeys snap.runs lo hi ∨
    log[i]'hi_lt ∈ tailKeys log snap.covered lo hi := by
  -- Split on whether `i` lies in the covered prefix or the unindexed tail.
  by_cases hpre : i < snap.covered
  -- Case 1: `i < snap.covered` -> key is in `snap.runs`, hence returned by `collectMatchingKeys`.
  · left
    -- Snapshot guarantees the key appears in some run.
    have hmem : ∃ r ∈ snap.runs, log[i]'hi_lt ∈ r := hcov.prefix_present i hpre
    -- Apply `collectMatchingKeys_mem`.
    exact (collectMatchingKeys_mem hcov.runs_inv lo hi (log[i]'hi_lt)).mpr ⟨hmem, hb⟩
  -- Case 2: `i >= snap.covered` -> key lies in `log.drop snap.covered`, hence in `tailKeys`.
  · right
    -- Unfold `tailKeys` and `List.mem_filter`.
    simp only [tailKeys, List.mem_filter]
    -- Show `log[i] ∈ log.drop snap.covered` and `inBounds`.
    refine ⟨?_, hb⟩
    -- Witness index `i - snap.covered` in `log.drop snap.covered`.
    have hidx : i - snap.covered < (log.drop snap.covered).length := by
      -- Length of `log.drop c` is `log.length - c`.
      rw [List.length_drop]
      -- Follows from `snap.covered <= i < log.length`.
      omega
    -- Rewrite `log[i]` as `(log.drop snap.covered)[i - snap.covered]`.
    have heq : (log.drop snap.covered)[i - snap.covered]'hidx = log[i]'hi_lt := by
      -- `getElem_drop` gives `log[snap.covered + (i - snap.covered)]`.
      rw [List.getElem_drop]
      -- Show indices agree.
      congr 1
      -- `snap.covered + (i - snap.covered) = i`.
      omega
    -- Conclude membership in `log.drop snap.covered`.
    rw [← heq]
    -- An element at a valid index is a member of the list.
    exact List.getElem_mem hidx

-- Combined buffer and snapshot state for inductive reachability (`TombstoneLog` pattern).
/-- Buffer log paired with the currently published `RangeIndex` snapshot. -/
structure State where
  /-- Buffered write keys, oldest first (`log[order]` is the key at `Node::order`). -/
  log : List Nat
  /-- Published snapshot (`⟨0, []⟩` represents `AtomOption::none()`). -/
  snap : Snapshot

-- Empty initial state: empty log and `AtomOption::none()`.
/-- Initial buffer state before any write or rebuild. -/
def initState : State := ⟨[], ⟨0, []⟩⟩

-- Invariant maintained across every transition.
/-- Every reachable state has a valid geometric snapshot covering a prefix of `log`. -/
def StateInv (s : State) : Prop :=
  -- `CoversPrefix` bundles `RunsInv s.snap.runs`, `s.snap.covered <= s.log.length`, and prefix coverage.
  CoversPrefix s.log s.snap

-- The three state transitions of `TxnBuffer` (`insert`, `maybe_rebuild_range_index`, `truncate_into`).
/-- Transitions that mutate the write log or the published `RangeIndex` snapshot. -/
inductive Step : State → State → Prop where
  /-- `TxnBuffer::insert`: append a write key; `snap` is untouched. -/
  | push (s : State) (k : Nat) :
      -- New key goes at the end of `log` (next higher `order`).
      Step s { s with log := s.log ++ [k] }
  /-- `maybe_rebuild_range_index`: merge a strictly sorted batch `fresh`
  covering `log[s.snap.covered .. headCovered)` via `withMerged` and advance
  `covered` to `headCovered`. -/
  | rebuild (s : State) (headCovered : Nat) (fresh : List Nat)
      -- Rebuild advances `covered` monotonically without exceeding `log.length`.
      (hlo : s.snap.covered ≤ headCovered) (hhi : headCovered ≤ s.log.length)
      -- `fresh` is strictly sorted and deduplicated (`fresh.sort(); fresh.dedup()`).
      (hsorted : StrictlySorted fresh)
      -- Every entry in the unindexed slice `s.snap.covered .. headCovered - 1` appears in `fresh`.
      (hfresh : ∀ i (hi : i < headCovered), s.snap.covered ≤ i → s.log[i]'(Nat.lt_of_lt_of_le hi hhi) ∈ fresh) :
      -- Install `⟨headCovered, withMerged s.snap.runs fresh⟩`.
      Step s { s with snap := ⟨headCovered, withMerged s.snap.runs fresh⟩ }
  /-- `truncate_into`: keep `log.take newLen`; preserve `snap` when
  `newLen >= s.snap.covered` and reset to `⟨0, []⟩` when rollback crosses below it. -/
  | rollback (s : State) (newLen : Nat) (hle : newLen ≤ s.log.length) :
      -- Truncate `log` and clear `snap` iff `newLen < s.snap.covered`.
      Step s { log := s.log.take newLen, snap := if newLen < s.snap.covered then ⟨0, []⟩ else s.snap }

-- States reachable from `initState` by any finite sequence of steps.
/-- Reflexive-transitive closure of `Step` starting from `initState`. -/
inductive Reachable : State → Prop where
  /-- The initial empty state is reachable. -/
  | start : Reachable initState
  /-- Taking one `Step` from a reachable state reaches another. -/
  | step {s t : State} : Reachable s → Step s t → Reachable t

-- Base case: `initState` satisfies `StateInv`.
/-- The empty initial state satisfies `StateInv`. -/
theorem inv_init : StateInv initState := by
  -- Construct all three fields of `CoversPrefix [] ⟨0, []⟩`.
  refine ⟨?_, ?_, ?_⟩
  -- Empty run stack satisfies `RunsInv`.
  · simp [initState, RunsInv]
  -- `0 <= 0`.
  · simp [initState]
  -- No index `i < 0` exists.
  · intro i hi
    -- `i < 0` is impossible.
    simp [initState] at hi

-- Inductive step: every `Step` (`push`, `rebuild`, `rollback`) preserves `StateInv`.
/-- Every transition (`push`, `rebuild`, `rollback`) preserves `StateInv`. -/
theorem inv_step {s t : State} (hi : StateInv s) (hs : Step s t) : StateInv t := by
  -- Split on which transition occurred.
  cases hs with
  -- Case 1: `push` appends one key and leaves `snap` untouched.
  | push k =>
    -- Construct `CoversPrefix (s.log ++ [k]) s.snap`.
    refine ⟨hi.runs_inv, ?_, ?_⟩
    -- `s.snap.covered <= s.log.length <= (s.log ++ [k]).length`.
    · simp only [List.length_append, List.length_cons, List.length_nil]
      -- Follows from `hi.covered_le`.
      have := hi.covered_le
      -- Arithmetic bound.
      omega
    -- Every index `i < s.snap.covered` still reads `s.log[i]`.
    · intro i hlt
      -- `i < s.log.length` because `i < s.snap.covered <= s.log.length`.
      have hlt_old : i < s.log.length := Nat.lt_of_lt_of_le hlt hi.covered_le
      -- Rewrite `(s.log ++ [k])[i]` to `s.log[i]`.
      rw [List.getElem_append_left hlt_old]
      -- The old snapshot already holds `s.log[i]`.
      exact hi.prefix_present i hlt
  -- Case 2: `rebuild` collapses `fresh` into `s.snap.runs` via `withMerged`.
  | rebuild headCovered fresh hlo hhi hsorted hfresh =>
    -- Construct `CoversPrefix s.log ⟨headCovered, withMerged s.snap.runs fresh⟩`.
    refine ⟨withMerged_preserves_inv hi.runs_inv hsorted, hhi, ?_⟩
    -- Show every entry at `i < headCovered` is present in some run of `withMerged`.
    · intro i hlt
      -- Use `withMerged_mem` to reduce membership to `s.snap.runs` or `fresh`.
      rw [withMerged_mem]
      -- Split on whether `i` was already covered or belongs to the fresh tail.
      by_cases hpre : i < s.snap.covered
      -- Already covered: present in `s.snap.runs`.
      · exact Or.inl (hi.prefix_present i hpre)
      -- Newly covered: present in `fresh`.
      · exact Or.inr (hfresh i hlt (Nat.le_of_not_lt hpre))
  -- Case 3: `rollback` truncates `log` and clears `snap` when crossing below `covered`.
  | rollback newLen hle =>
    -- Split on whether rollback crossed below `s.snap.covered`.
    by_cases hclr : newLen < s.snap.covered
    -- Subcase cleared: `snap` resets to `⟨0, []⟩`.
    · simp only [StateInv, hclr, ↓reduceIte]
      -- Construct `CoversPrefix (s.log.take newLen) ⟨0, []⟩`.
      refine ⟨?_, ?_, ?_⟩
      -- Empty run stack satisfies `RunsInv`.
      · simp [RunsInv]
      -- `0 <= (s.log.take newLen).length`.
      · exact Nat.zero_le _
      -- No `i < 0` exists.
      · intro i hlt
        -- Reduce `{ covered := 0, runs := [] }.covered` to `0`.
        dsimp only at hlt
        -- Contradiction from `i < 0`.
        omega
    -- Subcase preserved: `s.snap.covered <= newLen <= s.log.length`.
    · simp only [StateInv, hclr, ↓reduceIte]
      -- Length of `s.log.take newLen` is `newLen`.
      have hlen : (s.log.take newLen).length = newLen := by
        -- `List.length_take` gives `min newLen s.log.length`.
        rw [List.length_take]
        -- Since `newLen <= s.log.length`, the minimum is `newLen`.
        exact Nat.min_eq_left hle
      -- Construct `CoversPrefix (s.log.take newLen) s.snap`.
      refine ⟨hi.runs_inv, ?_, ?_⟩
      -- `s.snap.covered <= (s.log.take newLen).length`.
      · rw [hlen]
        -- Negation of `newLen < s.snap.covered`.
        omega
      -- Every `i < s.snap.covered` keeps its entry in `s.log.take newLen`.
      · intro i hlt
        -- `(s.log.take newLen)[i] = s.log[i]` by `List.getElem_take`.
        rw [List.getElem_take]
        -- The preserved snapshot already holds `s.log[i]`.
        exact hi.prefix_present i hlt

-- **Inductive invariant for every reachable state.**
/-- Every state reachable from `initState` satisfies `StateInv` (`CoversPrefix` and `RunsInv`). -/
theorem inv_reachable {s : State} (hr : Reachable s) : StateInv s := by
  -- Induction on how `s` was reached.
  induction hr with
  -- Base case: initial empty state.
  | start =>
    -- Proven by `inv_init`.
    exact inv_init
  -- Step case: apply `inv_step` to the inductive hypothesis.
  | step _ hs ih =>
    -- Proven by `inv_step`.
    exact inv_step ih hs

-- **Top-level corollary: `CompletedWritesSeen` holds in every reachable state without assuming `CoversPrefix`.**
/-- In every state reachable through any sequence of `push`, `rebuild`, and
`rollback` transitions, every in-bounds write at any `i < s.log.length` has its
key returned by `collectMatchingKeys s.snap.runs lo hi` or `tailKeys s.log s.snap.covered lo hi`. -/
theorem reachable_completed_writes_seen {s : State} (hr : Reachable s)
    -- Query bounds and any valid log position `i`.
    (lo hi : Bound) (i : Nat) (hi_lt : i < s.log.length)
    -- The key at `i` lies inside `(lo, hi)`.
    (hb : inBounds lo hi (s.log[i]'hi_lt) = true) :
    -- Candidate key is returned either by the indexed runs or by the unindexed tail.
    s.log[i]'hi_lt ∈ collectMatchingKeys s.snap.runs lo hi ∨
    s.log[i]'hi_lt ∈ tailKeys s.log s.snap.covered lo hi := by
  -- Combine `inv_reachable` with `completed_writes_seen`.
  exact completed_writes_seen s.log s.snap (inv_reachable hr) lo hi i hi_lt hb

-- **`NoWritesPastCutoff` and cutoff retention at every size.**
/-- Filtering a per-key chain `(order, value)` to `order <= cutoffOrder`
(matching Rust's `if order > cutoff_order` skip) keeps every entry at or below
the sampled head order and excludes every entry pushed after it. -/
def cappedWalk (chain : List (Nat × Nat)) (cutoffOrder : Nat) : List (Nat × Nat) :=
  -- Keep only entries whose order is at or below `cutoffOrder`.
  chain.filter (fun entry => decide (entry.1 ≤ cutoffOrder))

-- Full biconditional: `cappedWalk` keeps an entry iff it is in `chain` and `order <= cutoffOrder`.
/-- An entry appears in `cappedWalk chain cutoffOrder` iff it is in `chain`
with `entry.1 <= cutoffOrder` (both safety and completeness of the cutoff). -/
theorem cappedWalk_mem (chain : List (Nat × Nat)) (cutoffOrder : Nat)
    -- Any `(order, value)` entry.
    (entry : Nat × Nat) :
    -- Exact equivalence with membership in `chain` and `order <= cutoffOrder`.
    entry ∈ cappedWalk chain cutoffOrder ↔ entry ∈ chain ∧ entry.1 ≤ cutoffOrder := by
  -- Unfold `cappedWalk` and simplify `List.mem_filter` and `decide`.
  simp only [cappedWalk, List.mem_filter, decide_eq_true_eq]

-- No entry in `cappedWalk chain cutoffOrder` has `order > cutoffOrder`.
/-- Every entry yielded by `cappedWalk` has `order <= cutoffOrder`. -/
theorem no_writes_past_cutoff (chain : List (Nat × Nat)) (cutoffOrder : Nat)
    -- Any entry yielded by `cappedWalk chain cutoffOrder`.
    (entry : Nat × Nat) (hmem : entry ∈ cappedWalk chain cutoffOrder) :
    -- Its order lies at or below `cutoffOrder`.
    entry.1 ≤ cutoffOrder := by
  -- Extract the order bound from `cappedWalk_mem`.
  exact ((cappedWalk_mem chain cutoffOrder entry).mp hmem).2

-- Counterexample 1 (`MC_TxnBufferRangeIndex_Red_NoTailScan`): skipping the tail
-- misses an in-bounds write at `order = covered`.
/-- Without scanning the unindexed tail, a snapshot covering 1 entry misses key 2 at order 1. -/
theorem no_tail_scan_breaks :
    -- Snapshot covering only the first entry (`key = 1`).
    let snap : Snapshot := ⟨1, [[1]]⟩
    -- Two-entry log with key 2 in the unindexed tail.
    let log : List Nat := [1, 2]
    -- Snapshot is valid, key 2 is in `[1, 2]`, yet `collectMatchingKeys` alone misses key 2.
    CoversPrefix log snap ∧
    inBounds (.included 1) (.included 2) 2 = true ∧
    2 ∉ collectMatchingKeys snap.runs (.included 1) (.included 2) := by
  -- Construct all three parts explicitly.
  refine ⟨?_, ?_, ?_⟩
  -- Prove `CoversPrefix [1, 2] ⟨1, [[1]]⟩`.
  · refine ⟨?_, ?_, ?_⟩
    -- `[[1]]` satisfies `RunsInv`.
    · simp [RunsInv, StrictlySorted]
    -- `1 <= 2`.
    · decide
    -- Index `0 < 1` has key `1 ∈ [1]`.
    · intro i hi
      -- Reduce `snap.covered` to `1` in `hi`.
      dsimp only at hi
      -- Only `i = 0` satisfies `i < 1`.
      have : i = 0 := by
        -- Arithmetic on `i < 1`.
        omega
      -- Substitute `i = 0` and witness run `[1]`.
      subst this
      -- `1` is in `[1]`.
      exact ⟨[1], List.mem_cons_self, List.mem_cons_self⟩
  -- `2` is inside `[1, 2]`.
  · decide
  -- `2` is not in `collectMatchingKeys [[1]] [1, 2]`.
  · decide

-- Counterexample 2 (`MC_TxnBufferRangeIndex_Red_NoCutoff`): without the cutoff
-- filter, an entry pushed at `order = cutoffOrder + 1` leaks into the scan,
-- while the sampled head entry at `order = cutoffOrder` survives the cap.
/-- With `cutoffOrder = 7`, head `(7, 5)` survives `cappedWalk`, while post-cutoff
`(8, 500)` leaks in the uncapped chain and is excluded by `cappedWalk`. -/
theorem no_cutoff_breaks :
    -- Per-key chain holding a post-cutoff write at order 8 and the sampled head at order 7.
    let chain : List (Nat × Nat) := [(8, 500), (7, 5)]
    -- Uncapped chain leaks `(8, 500)`, while `cappedWalk chain 7` keeps `(7, 5)` and drops `(8, 500)`.
    (8, 500) ∈ chain ∧ (7, 5) ∈ cappedWalk chain 7 ∧ (8, 500) ∉ cappedWalk chain 7 := by
  -- All three facts follow by computation.
  decide

-- Close the namespace.
end Regolith.TxnBufferRangeIndex
