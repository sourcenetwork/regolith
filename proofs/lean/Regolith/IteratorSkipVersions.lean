/-!
# IteratorSkipVersions: a forward scan skips a rewritten key without visiting every version

THE STORY. A forward iterator merges the memtables and SSTables in internal-key
order. A user key that has been rewritten many times has one entry per version,
and a forward scan only needs the newest visible one; the older versions are
work the scan can avoid. The forward walk keeps two ways to move past a
rewritten key: it can step one version at a time, or it can ask
`MergingIter::skip_user_key` to move every level past the whole group at once.
`skip_user_key` (src/engine/iterator.rs:1166) does two things depending on the
source: a memtable level seeks to the probe `user_key ++ [0xff; 9]`
(`above_all_versions_into`, src/engine/iterator.rs:124), while a table level
steps forward until its head leaves the user key (src/engine/iterator.rs:1188).

Tiny example. User key `a` has versions 9, 7, 5 and user key `b` has version 8.
A memtable level sorted by internal key holds `[a/9, a/7, a/5, b/8]`. The probe
for `a` sits between `a/5` and `b/8`; seeking the memtable to it leaves
`[b/8]`. A table level holding the same entries has to step off `a/5` to reach
`b/8`. Both outcomes equal taking two advances past the versions of `a`.

What must never happen: the probe must never sort below any version of the key
it is meant to skip or above any version of a greater user key; and the seek or
step must never land on a different user key than repeated advances would reach,
so no version is dropped silently and no later key is skipped.

WHAT IS PROVED, for every stack of sorted levels and every user key `u`:

1. `probe_ordering` and `probe_below_greater`: under the internal-key order, the
   probe `u ++ [255, ..., 255]` is above every well-formed version of `u` and
   below every entry whose user key is greater than `u`.
2. `skip_lands_where_advances` and `skip_lands_after_repeated_advances`: seeking
   memtable levels and stepping table levels past `u` lands on exactly the same
   stack as any completed run of advances past the versions of `u`. The endpoint
   is unique (`skip_unique_after_advances`) and contains no head on `u`.
3. `WellFormed`: the real internal-key encoding always has this shape: nine
   trailer bytes, each at most 255, with a value type in `{0, 1, 2}`
   (`VALUE_TYPE_DELETION`, `VALUE_TYPE_VALUE`, `VALUE_TYPE_MERGE` in
   src/engine/internal_key.rs:27-36). This is what makes the all-255 probe above
   every real version: the first eight bytes are `!seq`, and the last byte is a
   value type no larger than 2.

NO TLA+ MODEL: the mechanism is a local, non-concurrent forward walk over
already-sorted levels. There is no shared state or interleaving to model: the
probe law and the skip-versus-advance law are statements about finite sorted
lists and hold for every size, so Lean is the right model.

CORRESPONDENCE TO THE CODE. `UKey` is a full CF-prefixed user key as a byte
list; `IKey` is its internal key, and `IKey.lt` is the order of
`compare_internal_split` and `compare_internal_keys`
(src/engine/internal_key.rs:75-114). `WellFormed` is the nine-byte
`(seq, value_type)` trailer written by `encode_internal_key`
(src/engine/internal_key.rs:48-54). `probe` is `above_all_versions_into`
(src/engine/iterator.rs:124-129). `Sorted` and `SortedAll` are the per-level
ordering promised by the iterators' key order. `dropKey` is what the advance
loops consume when they see `uk == user_key` (src/engine/iterator.rs:2001-2042
and 2340-2363). `seekMem` is the memtable branch of `skip_user_key`
(src/engine/iterator.rs:1175-1187); `stepTable` is its table branch
(src/engine/iterator.rs:1188-1195); `skipAll` is the whole loop over levels in
`skip_user_key` (src/engine/iterator.rs:1166-1199), with `current_is_memtable`
(src/engine/iterator.rs:1128-1131) selecting the branch per level. `StepU` is
one `advance` of the level whose head is a version of `u`, and `Steps` is the
caller's repeated advance loop. `NoUHead` is the caller's stop condition
`uk != user_key` (src/engine/iterator.rs:2022-2024, 2345-2347). The caller's
`MemberGEAll` precondition follows from the merged head being the smallest key
across levels at the moment it is on `u`.

How to read the Lean: `def` defines a function or a property, `structure`
groups named fields, `inductive` lists the shapes a value can take, `theorem`
states a fact and its proof follows `:= by`. Lines starting with `--` are
comments; each proof step is commented.
-/

-- Everything below is in the IteratorSkipVersions namespace.
namespace Regolith.IteratorSkipVersions

-- A user key is a list of byte values, compared left to right.
abbrev UKey := List Nat

-- An internal key pairs the user key with its nine-byte trailer.
structure IKey where
-- The user-key part that the comparator compares first.
  user : UKey
-- The nine trailer bytes: inverted sequence and value type.
  trailer : List Nat
-- Give internal keys decidable equality for case analysis.
  deriving DecidableEq

-- Internal-key order compares the user key first and the trailer only on a tie.
def IKey.lt (a b : IKey) : Prop :=
-- Compare user keys first, then compare trailers on a tie.
  a.user < b.user ∨ (a.user = b.user ∧ a.trailer < b.trailer)

-- Make internal-key order decidable for list membership and sorting.
instance instDecidableIKeyLt (a b : IKey) : Decidable (IKey.lt a b) := by
-- Expand the definition IKey.lt in the goal.
  unfold IKey.lt
-- Let Lean find the decidable instance from the user-key and trailer orders.
  infer_instance

-- User-key less-than-or-equal is equality or strict list order.
def UKey.le (a b : UKey) : Prop := a = b ∨ a < b

-- Any two user keys are ordered, equal, or ordered the other way.
theorem ukey_trichotomy (a b : UKey) : a < b ∨ a = b ∨ b < a := by
-- Induct on the first list, leaving the second list arbitrary.
  induction a generalizing b with
-- Case: the empty list; proceed with the base case.
  | nil =>
-- Split into cases on b with.
    cases b with
-- Case: both lists are empty; they are equal.
    | nil => exact Or.inr (Or.inl rfl)
-- Case: b is nonempty and a is empty; a is strictly less than b.
    | cons y ys => exact Or.inl (List.nil_lt_cons y ys)
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
  | cons x xs ih =>
-- Split into cases on b with.
    cases b with
-- Case: b is empty while a has a head; a is strictly greater than b.
    | nil => exact Or.inr (Or.inr (List.nil_lt_cons x xs))
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
    | cons y ys =>
-- Destructure Nat.lt_trichotomy x y with hxy | hxy | hxy into its possible forms.
      rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
-- Close this branch with Or.inl (List.Lex.rel hxy).
      · exact Or.inl (List.Lex.rel hxy)
-- Substitute hxy.
      · subst hxy
-- Destructure ih ys with h | h | h into its possible forms.
        rcases ih ys with h | h | h
-- Close this branch with Or.inl (List.Lex.cons h).
        · exact Or.inl (List.Lex.cons h)
-- Close this branch with Or.inr (Or.inl (by rw [h])).
        · exact Or.inr (Or.inl (by rw [h]))
-- Close this branch with Or.inr (Or.inr (List.Lex.cons h)).
        · exact Or.inr (Or.inr (List.Lex.cons h))
-- Close this branch with Or.inr (Or.inr (List.Lex.rel hxy)).
      · exact Or.inr (Or.inr (List.Lex.rel hxy))

-- A user key is less than or equal to itself.
theorem UKey.le_refl (a : UKey) : UKey.le a a := Or.inl rfl
-- Strict user-key order cannot hold in both directions.
theorem UKey.lt_asymm {a b : UKey} (h : a < b) : ¬ b < a := List.lt_asymm h

-- Strict internal-key order cannot hold in both directions.
theorem IKey.lt_asymm {a b : IKey} (h : a.lt b) : ¬ b.lt a := by
-- Expand the definition IKey.lt at * in the goal.
  unfold IKey.lt at *
-- Introduce the assumption as (hu | ⟨hu, ht⟩) and destructure it.
  rintro (hu | ⟨hu, ht⟩)
-- Split this branch by h with hv | ⟨hv, _⟩.
  · rcases h with hv | ⟨hv, _⟩
-- Close this branch with List.lt_asymm hv hu.
    · exact List.lt_asymm hv hu
-- Rewrite this branch with [← hv] at hu.
    · rw [← hv] at hu
-- Close the goal with List.lt_irrefl _ hu.
      exact List.lt_irrefl _ hu
-- Split this branch by h with hv | ⟨hv, ht2⟩.
  · rcases h with hv | ⟨hv, ht2⟩
-- Rewrite this branch with [hu] at hv.
    · rw [hu] at hv
-- Close the goal with List.lt_irrefl _ hv.
      exact List.lt_irrefl _ hv
-- Close this branch with List.lt_asymm ht2 ht.
    · exact List.lt_asymm ht2 ht

/-! ## The probe sits above a user key's versions -/
-- A real internal key has a nine-byte trailer of bytes at most 255 and a value type at most 2.
def WellFormed (k : IKey) : Prop :=
-- The trailer is nine bytes long and every byte is at most 255.
  k.trailer.length = 9 ∧ (∀ b ∈ k.trailer, b ≤ 255) ∧
-- The last trailer byte is a value type at most 2.
    ∃ vt, k.trailer.getLast? = some vt ∧ vt ≤ 2

-- The skip probe is the user key followed by nine 255 bytes, matching above_all_versions_into.
def probe (u : UKey) : IKey := ⟨u, List.replicate 9 255⟩

-- A bounded prefix ending in a byte below 255 sorts below the same number of 255 bytes.
theorem pre_lt_replicate :
-- State the quantified goal: ∀ (pre : List Nat) (b : Nat), (∀ x ∈ pre, x ≤ 255) → b < 255 →.
    ∀ (pre : List Nat) (b : Nat), (∀ x ∈ pre, x ≤ 255) → b < 255 →
-- Continue the statement: pre ++ [b] < List.replicate (pre.length + 1) 255.
      pre ++ [b] < List.replicate (pre.length + 1) 255
-- Case: empty prefix; compare the last byte against 255.
  | [], b, _, hb => by
-- Simplify the goal with only [List.nil_append, List.length_nil, Nat.zero_add].
      simp only [List.nil_append, List.length_nil, Nat.zero_add]
-- Rewrite the goal with [List.replicate_succ].
      rw [List.replicate_succ]
-- Simplify the goal with only [List.replicate_zero].
      simp only [List.replicate_zero]
-- Close the goal with List.Lex.rel hb.
      exact List.Lex.rel hb
-- Case: nonempty prefix; compare the first byte, then recurse on the tail.
  | x :: xs, b, hle, hb => by
-- Every tail byte is at most 255 because every prefix byte is.
      have hxs : ∀ y ∈ xs, y ≤ 255 := fun y hy => hle y (by simp [hy])
-- Apply the induction hypothesis to the tail prefix.
      have ih := pre_lt_replicate xs b hxs hb
-- Rewrite the prefix length to expose one more replicate step.
      have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
-- Rewrite the goal with [hlen, List.replicate_succ].
      rw [hlen, List.replicate_succ]
-- Split on whether hlt : x < 255 holds.
      by_cases hlt : x < 255
-- Close this branch with List.Lex.rel hlt.
      · exact List.Lex.rel hlt
-- In the equal case, x must be 255.
      · have heq : x = 255 := by
-- Every prefix byte is at most 255.
          have hxle : x ≤ 255 := hle x (by simp)
-- Close the arithmetic goal with omega.
          omega
-- Substitute heq throughout the goal.
        subst heq
-- Simplify the goal with only [List.cons_append].
        simp only [List.cons_append]
-- Close the goal with List.Lex.cons ih.
        exact List.Lex.cons ih

-- Every well-formed trailer sorts below nine 255 bytes.
theorem trailer_lt_probe {t : List Nat} {vt : Nat}
-- Continue the statement: (hlen : t.length = 9) (hle : ∀ b ∈ t, b ≤ 255).
    (hlen : t.length = 9) (hle : ∀ b ∈ t, b ≤ 255)
-- Continue the theorem statement with the last-value and value-type hypotheses.
    (hlast : t.getLast? = some vt) (hvt : vt ≤ 2) :
-- Continue the statement: t < List.replicate 9 255 := by.
    t < List.replicate 9 255 := by
-- Split the trailer into its prefix pre and last value type vt.
  obtain ⟨pre, ht⟩ := List.getLast?_eq_some_iff.mp hlast
-- Every byte before the last is at most 255.
  have hpre : ∀ x ∈ pre, x ≤ 255 := fun x hx => hle x (by rw [ht]; simp [hx])
-- Appending one byte increases the prefix length by one.
  have hlen2 : (pre ++ [vt]).length = pre.length + 1 := by simp
-- The prefix before the last byte has length eight.
  have hprelen : pre.length + 1 = 9 := by
-- Rewrite the goal with [← hlen2, ← ht, hlen].
    rw [← hlen2, ← ht, hlen]
-- Compare the prefix against the replicate bound.
  have hlt := pre_lt_replicate pre vt hpre (by omega)
-- Rewrite the goal with [hprelen] at hlt.
  rw [hprelen] at hlt
-- Rewrite the goal with [ht].
  rw [ht]
-- Close the goal with hlt.
  exact hlt

-- A well-formed key sorts below the probe of its own user key.
theorem key_lt_own_probe {u : UKey} {k : IKey} (hk : WellFormed k)
-- Continue the statement: (heq : k.user = u) : k.lt (probe u) := by.
    (heq : k.user = u) : k.lt (probe u) := by
-- Unpack ⟨hlen, hle, vt, hlast, hvt⟩ := hk into named witnesses.
  obtain ⟨hlen, hle, vt, hlast, hvt⟩ := hk
-- Rewrite the goal with [← heq].
  rw [← heq]
-- Close the goal with Or.inr ⟨rfl, trailer_lt_probe hlen hle hlast hvt⟩.
  exact Or.inr ⟨rfl, trailer_lt_probe hlen hle hlast hvt⟩

-- The probe of u sorts below any key whose user key is greater than u.
theorem probe_lt_key_of_user_lt {u : UKey} {k : IKey} (h : u < k.user) :
-- Continue the statement: (probe u).lt k := Or.inl h.
    (probe u).lt k := Or.inl h

-- A key with a greater user key cannot sort below the smaller user key probe.
theorem key_not_lt_probe_of_user_lt {u : UKey} {k : IKey} (h : u < k.user) :
-- Continue the statement: ¬ k.lt (probe u) := by.
    ¬ k.lt (probe u) := by
-- Introduce hkprobe as assumptions for the rest of the proof.
  intro hkprobe
-- Close the goal with IKey.lt_asymm (probe_lt_key_of_user_lt h) hkprobe.
  exact IKey.lt_asymm (probe_lt_key_of_user_lt h) hkprobe

/-! ## Sorted levels, dropping one user key, and counting its versions -/
-- A level is sorted when its entries are pairwise increasing in internal-key order.
def Sorted (l : List IKey) : Prop := l.Pairwise IKey.lt

-- Remove every leading version whose user key is u.
def dropKey (u : UKey) (l : List IKey) : List IKey :=
-- Continue the statement: l.dropWhile (fun k => decide (k.user = u)).
  l.dropWhile (fun k => decide (k.user = u))

-- Dropping a matching head keeps dropping the tail.
theorem dropKey_cons_eq {u : UKey} {k : IKey} {l : List IKey}
-- Continue the statement: (hk : k.user = u) : dropKey u (k :: l) = dropKey u l := by.
    (hk : k.user = u) : dropKey u (k :: l) = dropKey u l := by
-- Expand the definition dropKey in the goal.
  unfold dropKey
-- Reduce the goal to the conclusion of List.dropWhile_cons_of_pos.
  apply List.dropWhile_cons_of_pos
-- Simplify the goal with [hk].
  simp [hk]

-- A non-matching head stops the drop and stays first.
theorem dropKey_cons_ne {u : UKey} {k : IKey} {l : List IKey}
-- Continue the statement: (hk : k.user ≠ u) : dropKey u (k :: l) = k :: l := by.
    (hk : k.user ≠ u) : dropKey u (k :: l) = k :: l := by
-- Expand the definition dropKey in the goal.
  unfold dropKey
-- Reduce the goal to the conclusion of List.dropWhile_cons_of_neg.
  apply List.dropWhile_cons_of_neg
-- Simplify the goal with [hk].
  simp [hk]

-- Dropping while a predicate matches equals dropKey when the predicate marks exactly u.
theorem dropKey_congr {u : UKey} {l : List IKey} {p : IKey → Bool}
-- Continue the statement: (h : ∀ k ∈ l, p k = decide (k.user = u)) :.
    (h : ∀ k ∈ l, p k = decide (k.user = u)) :
-- Continue the statement: l.dropWhile p = dropKey u l := by.
    l.dropWhile p = dropKey u l := by
-- Induct on the list; handle the empty and nonempty cases below.
  induction l with
-- Case: empty list; both sides are empty.
  | nil => rfl
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
  | cons a as ih =>
-- The predicate on the head matches the user-key test.
    have ha : p a = decide (a.user = u) := h a (by simp)
-- The predicate matches the user-key test on every tail entry.
    have htail : ∀ k ∈ as, p k = decide (k.user = u) := fun k hk => h k (by simp [hk])
-- Split on whether heq : a.user = u holds.
    by_cases heq : a.user = u
-- The head predicate is true when the head user key is u.
    · have hpa : p a = true := by rw [ha]; simp [heq]
-- Rewrite the goal with [List.dropWhile_cons_of_pos hpa, ih htail, dropKey_cons_eq heq].
      rw [List.dropWhile_cons_of_pos hpa, ih htail, dropKey_cons_eq heq]
-- The head predicate is false when the head user key is not u.
    · have hpa : ¬ p a = true := by
-- Rewrite the goal with [ha].
        rw [ha]
-- Simplify the goal with [heq].
        simp [heq]
-- Rewrite the goal with [List.dropWhile_cons_of_neg hpa, dropKey_cons_ne heq].
      rw [List.dropWhile_cons_of_neg hpa, dropKey_cons_ne heq]

-- In a sorted level the head sorts below every later entry.
theorem sorted_head_lt_of_mem {k : IKey} {rest : List IKey}
-- Continue the statement: (hs : Sorted (k :: rest)) {y : IKey} (hy : y ∈ rest) : k.lt y := by.
    (hs : Sorted (k :: rest)) {y : IKey} (hy : y ∈ rest) : k.lt y := by
-- Close the goal with (List.pairwise_cons.mp hs).1 y hy.
  exact (List.pairwise_cons.mp hs).1 y hy

-- In a sorted level the head user key is at most every later user key.
theorem sorted_head_user_le_of_mem {k : IKey} {rest : List IKey}
-- Continue the statement: (hs : Sorted (k :: rest)) {y : IKey} (hy : y ∈ rest) : UKey.le k.user y.user := by.
    (hs : Sorted (k :: rest)) {y : IKey} (hy : y ∈ rest) : UKey.le k.user y.user := by
-- Every later entry sorts after the head.
  have h := sorted_head_lt_of_mem hs hy
-- Destructure h with hu | ⟨hu, _⟩ into its possible forms.
  rcases h with hu | ⟨hu, _⟩
-- Close this branch with Or.inr hu.
  · exact Or.inr hu
-- Close this branch with Or.inl hu.
  · exact Or.inl hu

-- Count the entries in one level that carry user key u.
def countU (u : UKey) (l : List IKey) : Nat :=
-- Continue the statement: l.countP (fun k => decide (k.user = u)).
  l.countP (fun k => decide (k.user = u))

-- A matching head adds one to the count.
theorem countU_cons_eq {u : UKey} {k : IKey} {l : List IKey}
-- Continue the statement: (hk : k.user = u) : countU u (k :: l) = countU u l + 1 := by.
    (hk : k.user = u) : countU u (k :: l) = countU u l + 1 := by
-- Expand the definition countU in the goal.
  unfold countU
-- Rewrite the goal with [List.countP_cons].
  rw [List.countP_cons]
-- Simplify the goal with [hk].
  simp [hk]

-- A positive count means some entry carries user key u.
theorem countU_pos_mem {u : UKey} {l : List IKey} (h : 0 < countU u l) :
-- State the quantified goal: ∃ k ∈ l, k.user = u := by.
    ∃ k ∈ l, k.user = u := by
-- Expand the definition countU at h in the goal.
  unfold countU at h
-- Rewrite the goal with [List.countP_pos_iff] at h.
  rw [List.countP_pos_iff] at h
-- Unpack the positive-count witness into k, membership, and predicate.
  obtain ⟨k, hk, hpred⟩ := h
-- Close the goal with ⟨k, hk, by simpa using hpred⟩.
  exact ⟨k, hk, by simpa using hpred⟩

-- A zero count means no entry carries user key u.
theorem countU_eq_zero_no_mem {u : UKey} {l : List IKey} (h : countU u l = 0) :
-- State the quantified goal: ∀ k ∈ l, k.user ≠ u := by.
    ∀ k ∈ l, k.user ≠ u := by
-- Introduce k hk heq as assumptions for the rest of the proof.
  intro k hk heq
-- Expand the definition countU at h in the goal.
  unfold countU at h
-- Rewrite the goal with [List.countP_eq_zero] at h.
  rw [List.countP_eq_zero] at h
-- Close the goal with h k hk (by simp [heq]).
  exact h k hk (by simp [heq])

-- dropKey leaves a level unchanged when no entry has user key u.
theorem dropKey_eq_self_of_no_mem {u : UKey} {l : List IKey}
-- Continue the statement: (h : ∀ k ∈ l, k.user ≠ u) : dropKey u l = l := by.
    (h : ∀ k ∈ l, k.user ≠ u) : dropKey u l = l := by
-- Split into cases on l with.
  cases l with
-- Case: empty list; both sides are empty.
  | nil => rfl
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
  | cons a as =>
-- Close the goal with dropKey_cons_ne (h a (by simp)).
    exact dropKey_cons_ne (h a (by simp))

-- Every entry in a level has a user key at least u.
def MemberGE (u : UKey) (l : List IKey) : Prop :=
-- State the quantified goal: ∀ k ∈ l, UKey.le u k.user.
  ∀ k ∈ l, UKey.le u k.user

-- Dropping the head keeps the lower bound on user keys.
theorem memberGE_tail {u : UKey} {k : IKey} {l : List IKey}
-- Continue the statement: (h : MemberGE u (k :: l)) : MemberGE u l := by.
    (h : MemberGE u (k :: l)) : MemberGE u l := by
-- Introduce y hy as assumptions for the rest of the proof.
  intro y hy
-- Close the goal with h y (by simp [hy]).
  exact h y (by simp [hy])

-- If a sorted level starts above u, no later entry can return to user key u.
theorem head_user_ne_implies_no_mem {u : UKey} {k : IKey} {rest : List IKey}
-- Continue the statement: (hs : Sorted (k :: rest)) (hm : MemberGE u (k :: rest)) (hne : k.user ≠ u) :.
    (hs : Sorted (k :: rest)) (hm : MemberGE u (k :: rest)) (hne : k.user ≠ u) :
-- State the quantified goal: ∀ y ∈ k :: rest, y.user ≠ u := by.
    ∀ y ∈ k :: rest, y.user ≠ u := by
-- Introduce y hy as assumptions for the rest of the proof.
  intro y hy
-- The lower bound applies to the head user key.
  have hkge : UKey.le u k.user := hm k (by simp)
-- Since the head is not u, its user key is strictly above u.
  have hklt : u < k.user := by
-- Destructure hkge with h | h into its possible forms.
    rcases hkge with h | h
-- Close this branch with False.elim (hne h.symm).
    · exact False.elim (hne h.symm)
-- Close this branch with h.
    · exact h
-- Rewrite the goal with [List.mem_cons] at hy.
  rw [List.mem_cons] at hy
-- Destructure hy with rfl | hy into its possible forms.
  rcases hy with rfl | hy
-- Close this branch with hne.
  · exact hne
-- The sorted head user key is at most the later entry user key.
  · have hle : UKey.le k.user y.user := sorted_head_user_le_of_mem hs hy
-- Introduce heq as assumptions for the rest of the proof.
    intro heq
-- Rewrite the goal with [heq] at hle.
    rw [heq] at hle
-- Destructure hle with h | h into its possible forms.
    rcases hle with h | h
-- Close this branch with hne h.
    · exact hne h
-- Close this branch with UKey.lt_asymm hklt h.
    · exact UKey.lt_asymm hklt h

-- Dropping entries below the probe removes exactly all versions of u from a level above u.
theorem drop_probe_eq_dropKey {u : UKey} {l : List IKey}
-- Continue the statement: (hwell : ∀ k ∈ l, WellFormed k) (hmem : MemberGE u l) :.
    (hwell : ∀ k ∈ l, WellFormed k) (hmem : MemberGE u l) :
-- Continue the statement: l.dropWhile (fun k => decide (k.lt (probe u))) = dropKey u l := by.
    l.dropWhile (fun k => decide (k.lt (probe u))) = dropKey u l := by
-- Reduce the goal to the conclusion of dropKey_congr.
  apply dropKey_congr
-- Introduce k hk as assumptions for the rest of the proof.
  intro k hk
-- Every entry of the level is well formed.
  have hkwell : WellFormed k := hwell k hk
-- Every entry has user key at least u.
  have hge : UKey.le u k.user := hmem k hk
-- Split on whether heq : k.user = u holds.
  by_cases heq : k.user = u
-- A version of u sits below the probe.
  · have hlt : k.lt (probe u) := key_lt_own_probe hkwell heq
-- Simplify the goal with [heq, hlt].
    simp [heq, hlt]
-- Since the head is not u and is at least u, it is strictly above u.
  · have hlt : u < k.user := by
-- Destructure hge with h | h into its possible forms.
      rcases hge with h | h
-- Close this branch with False.elim (heq h.symm).
      · exact False.elim (heq h.symm)
-- Close this branch with h.
      · exact h
-- A key above u is not below the probe of u.
    have hnlt : ¬ k.lt (probe u) := key_not_lt_probe_of_user_lt hlt
-- Simplify the goal with [heq, hnlt].
    simp [heq, hnlt]

-- A memtable skip seeks to the probe when its head is on u, otherwise it keeps its position.
def seekMem (u : UKey) (l : List IKey) : List IKey :=
-- Inspect the level by its cases.
  match l with
-- Case: the empty level or stack stays empty.
  | [] => []
-- Case: a nonempty level; inspect its head entry.
  | k :: _ =>
-- If the head is on u, drop every key below the probe; otherwise keep l.
    if k.user = u then l.dropWhile (fun x => decide (x.lt (probe u))) else l

-- A table skip steps off a head on u, otherwise it keeps its position.
def stepTable (u : UKey) (l : List IKey) : List IKey :=
-- Inspect the level by its cases.
  match l with
-- Case: the empty level or stack stays empty.
  | [] => []
-- Case: a nonempty level; inspect its head entry.
  | k :: _ =>
-- If the head is on u, drop every version of u; otherwise keep l.
    if k.user = u then dropKey u l else l

-- A memtable seek produces the same level as removing every version of u.
theorem seekMem_eq_dropKey {u : UKey} {l : List IKey}
-- Continue the statement: (hs : Sorted l) (hw : ∀ k ∈ l, WellFormed k) (hm : MemberGE u l) :.
    (hs : Sorted l) (hw : ∀ k ∈ l, WellFormed k) (hm : MemberGE u l) :
-- Continue the statement: seekMem u l = dropKey u l := by.
    seekMem u l = dropKey u l := by
-- Split into cases on l with.
  cases l with
-- Case: empty list; both sides are empty.
  | nil => rfl
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
  | cons k rest =>
-- Split on whether hk : k.user = u holds.
    by_cases hk : k.user = u
-- Simplify this branch with only [seekMem, hk, ite_true].
    · simp only [seekMem, hk, ite_true]
-- Close the goal with drop_probe_eq_dropKey hw hm.
      exact drop_probe_eq_dropKey hw hm
-- Simplify this branch with only [seekMem, hk, ite_false].
    · simp only [seekMem, hk, ite_false]
-- The sorted level has no later entry on u once its head is above u.
      have hno : ∀ y ∈ k :: rest, y.user ≠ u :=
-- Continue the statement: head_user_ne_implies_no_mem hs hm hk.
        head_user_ne_implies_no_mem hs hm hk
-- Close the goal with (dropKey_eq_self_of_no_mem hno).symm.
      exact (dropKey_eq_self_of_no_mem hno).symm

-- Stepping a table level past u produces the same level as removing every version of u.
theorem stepTable_eq_dropKey {u : UKey} {l : List IKey}
-- Continue the statement: (hs : Sorted l) (hw : ∀ k ∈ l, WellFormed k) (hm : MemberGE u l) :.
    (hs : Sorted l) (hw : ∀ k ∈ l, WellFormed k) (hm : MemberGE u l) :
-- Continue the statement: stepTable u l = dropKey u l := by.
    stepTable u l = dropKey u l := by
-- Split into cases on l with.
  cases l with
-- Case: empty list; both sides are empty.
  | nil => rfl
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
  | cons k rest =>
-- Split on whether hk : k.user = u holds.
    by_cases hk : k.user = u
-- Simplify this branch with only [stepTable, hk, ite_true].
    · simp only [stepTable, hk, ite_true]
-- Simplify this branch with only [stepTable, hk, ite_false].
    · simp only [stepTable, hk, ite_false]
-- The sorted level has no later entry on u once its head is above u.
      have hno : ∀ y ∈ k :: rest, y.user ≠ u :=
-- Continue the statement: head_user_ne_implies_no_mem hs hm hk.
        head_user_ne_implies_no_mem hs hm hk
-- Close the goal with (dropKey_eq_self_of_no_mem hno).symm.
      exact (dropKey_eq_self_of_no_mem hno).symm

/-! ## A stack of levels: one advance and the whole-stack skip -/
-- A stack of levels is a list of levels, each level a list of internal keys.
abbrev Levels := List (List IKey)

-- Every level in the stack is sorted.
def SortedAll (ls : Levels) : Prop := ∀ l ∈ ls, Sorted l
-- Every entry in every level is a well-formed internal key.
def WellFormedAll (ls : Levels) : Prop := ∀ l ∈ ls, ∀ k ∈ l, WellFormed k
-- Every entry in every level has a user key at least u.
def MemberGEAll (u : UKey) (ls : Levels) : Prop := ∀ l ∈ ls, MemberGE u l

-- Count all remaining versions of u across the stack, giving a termination measure.
def totalU (u : UKey) : Levels → Nat
-- Case: the empty level or stack stays empty.
  | [] => 0
-- Add the first level count to the rest of the stack.
  | l :: ls => countU u l + totalU u ls

-- Prepending a level adds its u-count to the total.
theorem totalU_cons (u : UKey) (l : List IKey) (ls : Levels) :
-- Continue the statement: totalU u (l :: ls) = countU u l + totalU u ls := rfl.
    totalU u (l :: ls) = countU u l + totalU u ls := rfl

-- Concatenating stacks adds their u-counts.
theorem totalU_append (u : UKey) (a b : Levels) :
-- Continue the statement: totalU u (a ++ b) = totalU u a + totalU u b := by.
    totalU u (a ++ b) = totalU u a + totalU u b := by
-- Induct on the stack; handle the empty and nonempty cases below.
  induction a with
-- Case: empty stack makes both sides zero.
  | nil => simp [totalU]
-- Case: a nonempty stack processes l and recurses on ls.
  | cons l ls ih =>
-- Simplify the goal with only [List.cons_append, totalU_cons, ih].
    simp only [List.cons_append, totalU_cons, ih]
-- Close the arithmetic goal with omega.
    omega

-- If any version of u remains, some level starts with u because the merged head is minimal.
theorem exists_u_head_of_pos {u : UKey} : ∀ {ls : Levels},
-- Continue the statement: SortedAll ls → MemberGEAll u ls → 0 < totalU u ls →.
    SortedAll ls → MemberGEAll u ls → 0 < totalU u ls →
-- State the quantified goal: ∃ l ∈ ls, ∃ k rest, l = k :: rest ∧ k.user = u := by.
      ∃ l ∈ ls, ∃ k rest, l = k :: rest ∧ k.user = u := by
-- Introduce ls as assumptions for the rest of the proof.
  intro ls
-- Induct on the stack; handle the empty and nonempty cases below.
  induction ls with
-- Case: the empty list; proceed with the base case.
  | nil =>
-- Introduce _ _ hpos as assumptions for the rest of the proof.
    intro _ _ hpos
-- Simplify the goal with [totalU] at hpos.
    simp [totalU] at hpos
-- Case: a nonempty stack processes l and recurses on ls.
  | cons l ls ih =>
-- Introduce hsort hmem hpos as assumptions for the rest of the proof.
    intro hsort hmem hpos
-- Rewrite the goal with [totalU_cons] at hpos.
    rw [totalU_cons] at hpos
-- Split on whether hc : 0 < countU u l holds.
    by_cases hc : 0 < countU u l
-- Unpack ⟨y, hy, hyu⟩ := countU_pos_mem hc.
    · obtain ⟨y, hy, hyu⟩ := countU_pos_mem hc
-- Split into cases on hl : l with.
      cases hl : l with
-- Case: l is empty, contradicting the counted member y.
      | nil => simp [hl] at hy
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
      | cons k rest =>
-- The lower bound applies to every member of the head level.
        have hmeml : MemberGE u (k :: rest) := by
-- Introduce z hz as assumptions for the rest of the proof.
          intro z hz
-- Close the goal with hmem l (by simp) z (by rw [hl]; exact hz).
          exact hmem l (by simp) z (by rw [hl]; exact hz)
-- The lower bound applies to the head user key.
        have hkge : UKey.le u k.user := hmeml k (by simp)
-- Split on whether hkeq : k.user = u holds.
        by_cases hkeq : k.user = u
-- Rewrite l as k :: rest to show membership in the stack.
        · have hlin : l ∈ (k :: rest) :: ls := by
-- Rewrite the goal with [hl].
            rw [hl]
-- Close the goal with List.mem_cons_self.
            exact List.mem_cons_self
-- Close the goal with ⟨l, hlin, k, rest, hl, hkeq⟩.
          exact ⟨l, hlin, k, rest, hl, hkeq⟩
-- Change the goal to False.
        · exfalso
-- The head user key is strictly above u when it is not u.
          have hku : u < k.user := by
-- Destructure hkge with h | h into its possible forms.
            rcases hkge with h | h
-- Close this branch with False.elim (hkeq h.symm).
            · exact False.elim (hkeq h.symm)
-- Close this branch with h.
            · exact h
-- The first level is sorted.
          have hsortl : Sorted l := hsort l (by simp)
-- Rewrite the decomposition to obtain sortedness of k :: rest.
          have hsortk : Sorted (k :: rest) := by rw [← hl]; exact hsortl
-- y is in the tail because the head user key differs from u.
          have hyrest : y ∈ rest := by
-- Rewrite the goal with [hl, List.mem_cons] at hy.
            rw [hl, List.mem_cons] at hy
-- Close the goal with hy.resolve_left (fun h => hkeq (h ▸ hyu)).
            exact hy.resolve_left (fun h => hkeq (h ▸ hyu))
-- The head k sorts below y.
          have hklty : k.lt y := sorted_head_lt_of_mem hsortk hyrest
-- y has user key strictly above k because user keys differ.
          have hku2 : k.user < y.user := by
-- Destructure hklty with h | ⟨e, _⟩ into its possible forms.
            rcases hklty with h | ⟨e, _⟩
-- Close this branch with h.
            · exact h
-- Close this branch with False.elim (hkeq (e.trans hyu)).
            · exact False.elim (hkeq (e.trans hyu))
-- Rewrite y.user = u into k.user < y.user.
          have huk : k.user < u := by rw [hyu] at hku2; exact hku2
          -- k.user < u contradicts u < k.user
-- Close the goal with UKey.lt_asymm huk hku.
          exact UKey.lt_asymm huk hku
-- With no u-count on the first level, the first count is zero.
    · have hzero : countU u l = 0 := by omega
-- The remaining stack must still contain a version of u.
      have hpos' : 0 < totalU u ls := by omega
-- Unpack the induction hypothesis result into the found level, its head, tail, and equalities.
      obtain ⟨l', hl', k, rest, he, hk⟩ :=
-- Continue the statement: ih (fun x hx => hsort x (by simp [hx])).
        ih (fun x hx => hsort x (by simp [hx]))
-- Supply this term: (fun x hx => hmem x (by simp [hx])) hpos'.
           (fun x hx => hmem x (by simp [hx])) hpos'
-- Close the goal with ⟨l', List.mem_cons_of_mem _ hl', k, rest, he, hk⟩.
      exact ⟨l', List.mem_cons_of_mem _ hl', k, rest, he, hk⟩

-- Every level's skip operation: a memtable seeks to the probe, a table
-- level steps off the user key.
-- Apply the skip to one level: a memtable seeks, a table level steps.
def skipLevelWith (u : UKey) (memtable : Bool) (l : List IKey) : List IKey :=
-- A memtable level seeks; a table level steps.
  if memtable then seekMem u l else stepTable u l

-- Either skip branch removes exactly the versions of u from one level.
theorem skipLevelWith_dropKey {u : UKey} {l : List IKey}
-- Continue the statement: (hs : Sorted l) (hw : ∀ k ∈ l, WellFormed k) (hm : MemberGE u l).
    (hs : Sorted l) (hw : ∀ k ∈ l, WellFormed k) (hm : MemberGE u l)
-- Continue the theorem statement with the memtable flag and the result equality.
    (memtable : Bool) : skipLevelWith u memtable l = dropKey u l := by
-- Expand the definition skipLevelWith in the goal.
  unfold skipLevelWith
-- Split into cases on memtable.
  cases memtable
-- Close this branch with stepTable_eq_dropKey hs hw hm.
  · exact stepTable_eq_dropKey hs hw hm
-- Close this branch with seekMem_eq_dropKey hs hw hm.
  · exact seekMem_eq_dropKey hs hw hm

-- Apply the memtable-or-table skip to every level in order.
def skipAll (u : UKey) : List Bool → Levels → Levels
-- With no kinds left, the stack stays empty.
  | [], _ => []
-- With no levels, the result is the empty stack.
  | _ :: _, [] => []
-- Apply skipLevelWith to the first level and recurse on the rest.
  | memtable :: restKind, l :: rest =>
-- Supply this term: skipLevelWith u memtable l :: skipAll u restKind rest.
      skipLevelWith u memtable l :: skipAll u restKind rest

-- Skipping every level removes exactly all versions of u from the stack.
theorem skipAll_dropKey {u : UKey} (kinds : List Bool) {ls : Levels}
-- Continue the statement: (hlen : kinds.length = ls.length).
    (hlen : kinds.length = ls.length)
-- Continue the theorem statement with the sorted, well-formed, and lower-bound hypotheses.
    (hs : SortedAll ls) (hw : WellFormedAll ls) (hm : MemberGEAll u ls) :
-- Continue the statement: skipAll u kinds ls = ls.map (dropKey u) := by.
    skipAll u kinds ls = ls.map (dropKey u) := by
-- Induct on the kinds list, leaving the stack arbitrary.
  induction kinds generalizing ls with
-- Case: the empty list; proceed with the base case.
  | nil =>
-- Split into cases on ls with.
    cases ls with
-- Case: both are empty; reflexivity closes the goal.
    | nil => rfl
-- Case: nonempty list against an empty stack; simplify the length contradiction.
    | cons _ _ => simp at hlen
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
  | cons memtable restKind ih =>
-- Split into cases on ls with.
    cases ls with
-- Case: a nonempty kinds list cannot match an empty stack by length.
    | nil => simp at hlen
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
    | cons l rest =>
-- Simplify the goal with only [List.length_cons] at hlen.
      simp only [List.length_cons] at hlen
-- A length equality on cons lists yields one on the tails.
      have hlen' : restKind.length = rest.length := Nat.succ.inj hlen
-- The first level is sorted.
      have hsortl : Sorted l := hs l (by simp)
-- The lower bound holds on the first level.
      have hmeml : MemberGE u l := hm l (by simp)
-- The first level is well formed.
      have hwelll : ∀ k ∈ l, WellFormed k := hw l (by simp)
-- The tail stack is sorted.
      have htailSort : SortedAll rest := fun x hx => hs x (by simp [hx])
-- The tail stack obeys the lower bound.
      have htailMem : MemberGEAll u rest := fun x hx => hm x (by simp [hx])
-- Every entry of the tail stack is well formed.
      have htailWell : WellFormedAll rest := fun x hx => hw x (by simp [hx])
-- Simplify the goal with only [skipAll, List.map_cons].
      simp only [skipAll, List.map_cons]
-- Rewrite both sides using the per-level result and the induction hypothesis.
      rw [skipLevelWith_dropKey hsortl hwelll hmeml memtable,
-- Close the recursion with the induction hypothesis on the tail stack.
          ih hlen' htailSort htailWell htailMem]

-- No level starts with user key u, so repeated advances past u have finished.
def NoUHead (u : UKey) (ls : Levels) : Prop :=
-- No level has a nonempty head whose user key is u.
  ∀ l ∈ ls, ∀ k rest, l = k :: rest → k.user ≠ u

-- Once no level starts with u, mapping dropKey changes nothing.
theorem noUHead_dropKey_self {u : UKey} {ls : Levels}
-- Continue the statement: (hs : SortedAll ls) (hm : MemberGEAll u ls) (hn : NoUHead u ls) :.
    (hs : SortedAll ls) (hm : MemberGEAll u ls) (hn : NoUHead u ls) :
-- Continue the statement: ls.map (dropKey u) = ls := by.
    ls.map (dropKey u) = ls := by
-- Induct on the stack; handle the empty and nonempty cases below.
  induction ls with
-- Case: empty list; both sides are empty.
  | nil => rfl
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
  | cons l rest ih =>
-- No entry in the level has user key u.
    have hno_all : ∀ k ∈ l, k.user ≠ u := by
-- Introduce k hk as assumptions for the rest of the proof.
      intro k hk
-- Split into cases on hl : l with.
      cases hl : l with
-- Case: l is empty, contradicting the member k.
      | nil => simp [hl] at hk
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
      | cons a as =>
-- The level head is not u.
        have hne : a.user ≠ u := hn l (by simp) a as hl
-- The sorted property holds for this level.
        have hsort : Sorted (a :: as) := by rw [← hl]; exact hs l (by simp)
-- The lower bound holds for this level.
        have hmem : MemberGE u (a :: as) := by rw [← hl]; exact hm l (by simp)
-- Rewrite the decomposition to place k in the level.
        have hk_mem : k ∈ a :: as := by rw [← hl]; exact hk
-- The head user key is at most k.user by sortedness.
        have hk_ge : UKey.le a.user k.user := by
-- Destructure List.mem_cons.mp hk_mem with rfl | hrest' into its possible forms.
          rcases List.mem_cons.mp hk_mem with rfl | hrest'
-- Close this branch with UKey.le_refl _.
          · exact UKey.le_refl _
-- Close this branch with sorted_head_user_le_of_mem hsort hrest'.
          · exact sorted_head_user_le_of_mem hsort hrest'
-- u is at most the head user key.
        have ha_ge : UKey.le u a.user := hmem a (by simp)
-- Introduce hku as assumptions for the rest of the proof.
        intro hku
-- Rewrite the goal with [hku] at hk_ge.
        rw [hku] at hk_ge
-- Destructure hk_ge with heq | hlt into its possible forms.
        rcases hk_ge with heq | hlt
-- Close this branch with hne heq.
        · exact hne heq
-- Split this branch by ha_ge with hge | hgt.
        · rcases ha_ge with hge | hgt
-- Close this branch with hne hge.symm.
          · exact hne hge.symm
-- Close this branch with UKey.lt_asymm hlt hgt.
          · exact UKey.lt_asymm hlt hgt
-- Dropping u leaves the level unchanged.
    have hdrop : dropKey u l = l := dropKey_eq_self_of_no_mem hno_all
-- Apply the induction hypothesis to the tail stack.
    have hrest : rest.map (dropKey u) = rest :=
-- Continue the statement: ih (fun x hx => hs x (by simp [hx])).
      ih (fun x hx => hs x (by simp [hx]))
-- Supply this term: (fun x hx => hm x (by simp [hx])).
         (fun x hx => hm x (by simp [hx]))
-- Supply this term: (fun x hx a as he => hn x (by simp [hx]) a as he).
         (fun x hx a as he => hn x (by simp [hx]) a as he)
-- Rewrite the goal with [List.map_cons, hdrop, hrest].
    rw [List.map_cons, hdrop, hrest]

-- One advance of one level whose head is a version of u.
inductive StepU (u : UKey) : Levels → Levels → Prop
-- Case: the step removed the selected level head; inspect the remaining levels.
  | mk (pre post : Levels) (k : IKey) (rest : List IKey) (hkey : k.user = u) :
-- The selected level loses only its head; every other level is unchanged.
      StepU u (pre ++ (k :: rest) :: post) (pre ++ rest :: post)

-- An advance past a head version keeps every level sorted.
theorem stepU_sorted {u : UKey} {l l' : Levels} (h : StepU u l l') (hs : SortedAll l) :
-- Continue the statement: SortedAll l' := by.
    SortedAll l' := by
-- Split into the cases of h.
  cases h with
-- Case: the step removed the selected level head; inspect the remaining levels.
  | mk pre post k rest hkey =>
-- Introduce x hx as assumptions for the rest of the proof.
    intro x hx
-- Split x membership across the two concatenated stacks.
    have hx' := List.mem_append.mp hx
-- Destructure hx' with hpre | hrest into its possible forms.
    rcases hx' with hpre | hrest
-- Close this branch with hs x (List.mem_append.mpr (Or.inl hpre)).
    · exact hs x (List.mem_append.mpr (Or.inl hpre))
-- Split this branch by List.mem_cons.mp hrest with hxeq | hpost.
    · rcases List.mem_cons.mp hrest with hxeq | hpost
-- Rewrite this branch with [hxeq].
      · rw [hxeq]
-- Close the goal with (List.pairwise_cons.mp (hs (k :: rest) (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))).2.
        exact (List.pairwise_cons.mp (hs (k :: rest) (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))).2
-- Close this branch with hs x (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hpost)))).
      · exact hs x (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hpost))))

-- An advance past a version of u keeps every remaining entry at least u.
theorem stepU_memberGE {u : UKey} {l l' : Levels} (h : StepU u l l')
-- Continue the statement: (hm : MemberGEAll u l) : MemberGEAll u l' := by.
    (hm : MemberGEAll u l) : MemberGEAll u l' := by
-- Split into the cases of h.
  cases h with
-- Case: the step removed the selected level head; inspect the remaining levels.
  | mk pre post k rest hkey =>
-- Introduce x hx as assumptions for the rest of the proof.
    intro x hx
-- Split x membership across the two concatenated stacks.
    have hx' := List.mem_append.mp hx
-- Destructure hx' with hpre | hrest into its possible forms.
    rcases hx' with hpre | hrest
-- Close this branch with hm x (List.mem_append.mpr (Or.inl hpre)).
    · exact hm x (List.mem_append.mpr (Or.inl hpre))
-- Split this branch by List.mem_cons.mp hrest with hxeq | hpost.
    · rcases List.mem_cons.mp hrest with hxeq | hpost
-- Rewrite this branch with [hxeq].
      · rw [hxeq]
-- Close the goal with memberGE_tail (hm (k :: rest).
        exact memberGE_tail (hm (k :: rest)
-- Supply this term: (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl))))).
          (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
-- Close this branch with hm x (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hpost)))).
      · exact hm x (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hpost))))

-- An advance past a version of u leaves the map dropKey unchanged.
theorem stepU_dropKey {u : UKey} {l l' : Levels} (h : StepU u l l') :
-- Continue the statement: l.map (dropKey u) = l'.map (dropKey u) := by.
    l.map (dropKey u) = l'.map (dropKey u) := by
-- Split into the cases of h.
  cases h with
-- Case: the step removed the selected level head; inspect the remaining levels.
  | mk pre post k rest hkey =>
-- Simplify the goal with only [List.map_append, List.map_cons].
    simp only [List.map_append, List.map_cons]
-- Rewrite the goal with [dropKey_cons_eq hkey].
    rw [dropKey_cons_eq hkey]

-- An advance past a version of u lowers the u-count by exactly one.
theorem stepU_total {u : UKey} {l l' : Levels} (h : StepU u l l') :
-- Continue the statement: totalU u l = totalU u l' + 1 := by.
    totalU u l = totalU u l' + 1 := by
-- Split into the cases of h.
  cases h with
-- Case: the step removed the selected level head; inspect the remaining levels.
  | mk pre post k rest hkey =>
-- Prove the equality through the chain of equalities below.
    calc
-- Supply this term: totalU u (pre ++ (k :: rest) :: post).
      totalU u (pre ++ (k :: rest) :: post)
-- Give the next equality in the chain: = totalU u pre + (countU u (k :: rest) + totalU u post) := by.
          = totalU u pre + (countU u (k :: rest) + totalU u post) := by
-- Rewrite the goal with [totalU_append, totalU_cons].
              rw [totalU_append, totalU_cons]
-- Give the next equality in the chain: _ = totalU u pre + ((countU u rest + 1) + totalU u post) := by.
      _ = totalU u pre + ((countU u rest + 1) + totalU u post) := by
-- Rewrite the goal with [countU_cons_eq hkey].
              rw [countU_cons_eq hkey]
-- Give the next equality in the chain: _ = (totalU u pre + (countU u rest + totalU u post)) + 1 := by omega.
      _ = (totalU u pre + (countU u rest + totalU u post)) + 1 := by omega
-- Give the next equality in the chain: _ = totalU u (pre ++ rest :: post) + 1 := by.
      _ = totalU u (pre ++ rest :: post) + 1 := by
-- Rewrite the goal with [totalU_append, totalU_cons].
              rw [totalU_append, totalU_cons]

-- If versions of u remain, some advance on a u-headed level is possible.
theorem exists_stepU_of_pos {u : UKey} {ls : Levels}
-- Continue the statement: (hs : SortedAll ls) (hm : MemberGEAll u ls) (hpos : 0 < totalU u ls) :.
    (hs : SortedAll ls) (hm : MemberGEAll u ls) (hpos : 0 < totalU u ls) :
-- State the quantified goal: ∃ ls', StepU u ls ls' := by.
    ∃ ls', StepU u ls ls' := by
-- Unpack ⟨l, hl, k, rest, he, hk⟩ := exists_u_head_of_pos hs hm hpos into named witnesses.
  obtain ⟨l, hl, k, rest, he, hk⟩ := exists_u_head_of_pos hs hm hpos
-- Unpack ⟨pre, post, hdecomp⟩ := List.mem_iff_append.mp hl into named witnesses.
  obtain ⟨pre, post, hdecomp⟩ := List.mem_iff_append.mp hl
-- Rewrite the goal with [he] at hdecomp.
  rw [he] at hdecomp
-- Rewrite the goal with [hdecomp].
  rw [hdecomp]
-- Close the goal with ⟨pre ++ rest :: post, StepU.mk pre post k rest hk⟩.
  exact ⟨pre ++ rest :: post, StepU.mk pre post k rest hk⟩

-- A run of zero or more StepU advances.
inductive Steps (u : UKey) : Levels → Levels → Prop
-- An empty run leaves the stack unchanged.
  | refl {ls : Levels} : Steps u ls ls
-- One step followed by another run of steps.
  | head {a b c : Levels} : StepU u a b → Steps u b c → Steps u a c

-- Every advance in a run preserves sortedness.
theorem steps_sorted {u : UKey} {a b : Levels} (h : Steps u a b)
-- Continue the statement: (hs : SortedAll a) : SortedAll b := by.
    (hs : SortedAll a) : SortedAll b := by
-- Induct on  h with; handle each case below.
  induction h with
-- Case: zero steps; the stack is unchanged so the property holds immediately.
  | refl => exact hs
-- Case: one step followed by a run; preserve the property through the step and apply the induction hypothesis.
  | head hstep _ ih => exact ih (stepU_sorted hstep hs)

-- Every advance in a run preserves the lower bound on user keys.
theorem steps_memberGE {u : UKey} {a b : Levels} (h : Steps u a b)
-- Continue the statement: (hm : MemberGEAll u a) : MemberGEAll u b := by.
    (hm : MemberGEAll u a) : MemberGEAll u b := by
-- Induct on  h with; handle each case below.
  induction h with
-- Case: zero steps; the stack is unchanged so the property holds immediately.
  | refl => exact hm
-- Case: one step followed by a run; preserve the property through the step and apply the induction hypothesis.
  | head hstep _ ih => exact ih (stepU_memberGE hstep hm)

-- Every advance in a run leaves the map dropKey unchanged.
theorem steps_dropKey {u : UKey} {a b : Levels} (h : Steps u a b) :
-- Continue the statement: a.map (dropKey u) = b.map (dropKey u) := by.
    a.map (dropKey u) = b.map (dropKey u) := by
-- Induct on  h with; handle each case below.
  induction h with
-- Case: zero steps; the stack is unchanged so the property holds immediately.
  | refl => rfl
-- Case: one step followed by a run; preserve the property through the step and apply the induction hypothesis.
  | head hstep _ ih => exact (stepU_dropKey hstep).trans ih

-- From any sorted stack above u, repeated advances end with no u head.
theorem exists_steps_noUHead {u : UKey} :
-- State the quantified goal: ∀ (n : Nat) {ls : Levels}, totalU u ls = n →.
    ∀ (n : Nat) {ls : Levels}, totalU u ls = n →
-- Continue the statement: SortedAll ls → MemberGEAll u ls →.
      SortedAll ls → MemberGEAll u ls →
-- State the quantified goal: ∃ ls', Steps u ls ls' ∧ NoUHead u ls' := by.
      ∃ ls', Steps u ls ls' ∧ NoUHead u ls' := by
-- Introduce n as assumptions for the rest of the proof.
  intro n
-- Induct on  n using Nat.strongRecOn with; handle each case below.
  induction n using Nat.strongRecOn with
-- Case: strong-induction step for measure n; use the induction hypothesis on the smaller measure.
  | ind n ih =>
-- Introduce ls hn hs hm as assumptions for the rest of the proof.
    intro ls hn hs hm
-- Split on whether hpos : 0 < totalU u ls holds.
    by_cases hpos : 0 < totalU u ls
-- Unpack ⟨ls', hstep⟩ := exists_stepU_of_pos hs hm hpos.
    · obtain ⟨ls', hstep⟩ := exists_stepU_of_pos hs hm hpos
-- Sortedness propagates through the advance run.
      have hs' : SortedAll ls' := stepU_sorted hstep hs
-- The lower bound propagates through the advance run.
      have hm' : MemberGEAll u ls' := stepU_memberGE hstep hm
-- Since the head is not u and is at least u, it is strictly above u.
      have hlt : totalU u ls' < n := by
-- Reuse the count step for this advance.
        have htot := stepU_total hstep
-- Close the arithmetic goal with omega.
        omega
-- The measure is definitionally the same total.
      have htot' : totalU u ls' = totalU u ls' := rfl
-- Unpack ⟨ls'', hsteps, hno⟩ := ih (totalU u ls') hlt htot' hs' hm' into named witnesses.
      obtain ⟨ls'', hsteps, hno⟩ := ih (totalU u ls') hlt htot' hs' hm'
-- Close the goal with ⟨ls'', Steps.head hstep hsteps, hno⟩.
      exact ⟨ls'', Steps.head hstep hsteps, hno⟩
-- No versions of u remain; take the empty run and show no head is on u.
    · refine ⟨ls, Steps.refl, ?_⟩
-- Assume a level l with head k and tail rest; unpack the equalities.
      intro l hl k rest he hk
-- No positive u-count remains, so the total is zero.
      have hzero : totalU u ls = 0 := by omega
-- A zero total makes every level count zero.
      have hcounts_aux : ∀ (ts : Levels), totalU u ts = 0 → ∀ x ∈ ts, countU u x = 0 := by
-- Introduce ts as assumptions for the rest of the proof.
        intro ts
-- Induct on  ts with; handle each case below.
        induction ts with
-- Case: an empty stack has no member, closing the goal.
        | nil => intro _ _ hx; exact False.elim (List.not_mem_nil hx)
-- Case: a nonempty list or stack; handle its head and recurse on the tail.
        | cons y ys ihy =>
-- Introduce hz x hx as assumptions for the rest of the proof.
          intro hz x hx
-- Simplify the goal with only [List.mem_cons] at hx.
          simp only [List.mem_cons] at hx
-- Rewrite the goal with [totalU_cons] at hz.
          rw [totalU_cons] at hz
-- Destructure hx with rfl | hx into its possible forms.
          rcases hx with rfl | hx
-- Close the arithmetic goal with omega.
          · omega
-- With zero count on the head level, the tail total is zero.
          · have hyz : totalU u ys = 0 := by omega
-- Close the goal with ihy hyz x hx.
            exact ihy hyz x hx
-- Apply the zero-count argument to the whole stack.
      have hcounts := hcounts_aux ls hzero
-- The level containing l has count zero.
      have hcountl : countU u l = 0 := hcounts l hl
-- Close the goal with countU_eq_zero_no_mem hcountl k (by rw [he]; simp) hk.
      exact countU_eq_zero_no_mem hcountl k (by rw [he]; simp) hk

-- The two candidate outcomes: skipping all levels, or taking N advances
-- past the user key. Both reach exactly the levels with every version of
-- `u` removed.
/-! ## The two skip laws -/
-- The skip result equals every completed run of advances.
theorem skip_lands_where_advances {u : UKey} (kinds : List Bool) {ls ls' : Levels}
-- Continue the statement: (hlen : kinds.length = ls.length).
    (hlen : kinds.length = ls.length)
-- Continue the theorem statement with the sorted, well-formed, and lower-bound hypotheses.
    (hs : SortedAll ls) (hw : WellFormedAll ls) (hm : MemberGEAll u ls)
-- Supply this term: (hsteps : Steps u ls ls') (hn : NoUHead u ls') :.
    (hsteps : Steps u ls ls') (hn : NoUHead u ls') :
-- Continue the statement: skipAll u kinds ls = ls' := by.
    skipAll u kinds ls = ls' := by
-- Sortedness propagates through the advance run.
  have hs' : SortedAll ls' := steps_sorted hsteps hs
-- The lower bound propagates through the advance run.
  have hm' : MemberGEAll u ls' := steps_memberGE hsteps hm
-- The dropKey image is preserved by the advance run.
  have hmap : ls.map (dropKey u) = ls'.map (dropKey u) := steps_dropKey hsteps
-- Once no head is on u, dropKey changes nothing.
  have hself : ls'.map (dropKey u) = ls' := noUHead_dropKey_self hs' hm' hn
-- Expand the skip into a map over the stack.
  have hskip : skipAll u kinds ls = ls.map (dropKey u) :=
-- Continue the statement: skipAll_dropKey kinds hlen hs hw hm.
    skipAll_dropKey kinds hlen hs hw hm
-- Rewrite the goal with [hskip, hmap, hself].
  rw [hskip, hmap, hself]

-- The collapse of all levels to their state past `u` is unique, whichever
-- minimal head is advanced at each step.
-- All completed runs of advances from one stack share one endpoint.
theorem skip_unique_after_advances {u : UKey} (kinds : List Bool) {ls a b : Levels}
-- Continue the statement: (hlen : kinds.length = ls.length).
    (hlen : kinds.length = ls.length)
-- Continue the theorem statement with the sorted, well-formed, and lower-bound hypotheses.
    (hs : SortedAll ls) (hw : WellFormedAll ls) (hm : MemberGEAll u ls)
-- Supply this term: (ha : Steps u ls a) (hna : NoUHead u a).
    (ha : Steps u ls a) (hna : NoUHead u a)
-- Supply this term: (hb : Steps u ls b) (hnb : NoUHead u b) :.
    (hb : Steps u ls b) (hnb : NoUHead u b) :
-- Continue the statement: a = b := by.
    a = b := by
-- Both endpoints equal the skip result.
  have h1 := skip_lands_where_advances kinds hlen hs hw hm ha hna
-- The other endpoint also equals the skip result.
  have h2 := skip_lands_where_advances kinds hlen hs hw hm hb hnb
-- Close the goal with h1.symm.trans h2.
  exact h1.symm.trans h2

-- The two pieces the skip rests on, named for the correspondence table:
-- the probe order and the merged cursor position.
-- The probe is above keys with user key u and below keys with a greater user key.
theorem probe_ordering {u : UKey} {k : IKey} (hk : WellFormed k) :
-- Continue the statement: k.lt (probe u) ↔ k.user = u ∨ k.user < u := by.
    k.lt (probe u) ↔ k.user = u ∨ k.user < u := by
-- Split the iff goal into its forward and backward directions.
  constructor
-- Introduce h into this branch.
  · intro h
-- Destructure ukey_trichotomy k.user u with hlt | heq | hgt into its possible forms.
    rcases ukey_trichotomy k.user u with hlt | heq | hgt
-- Close this branch with Or.inr hlt.
    · exact Or.inr hlt
-- Close this branch with Or.inl heq.
    · exact Or.inl heq
-- Change the goal to False.
    · exfalso
-- Close the goal with IKey.lt_asymm h (probe_lt_key_of_user_lt hgt).
      exact IKey.lt_asymm h (probe_lt_key_of_user_lt hgt)
-- In the backward direction, introduce the disjunction of the two alternatives.
  · rintro (heq | hlt)
-- Close this branch with key_lt_own_probe hk heq.
    · exact key_lt_own_probe hk heq
-- Close this branch with Or.inl hlt.
    · exact Or.inl hlt

-- The probe sits below every key with a strictly greater user key.
theorem probe_below_greater {u : UKey} {k : IKey} (h : u < k.user) :
-- Continue the statement: (probe u).lt k := probe_lt_key_of_user_lt h.
    (probe u).lt k := probe_lt_key_of_user_lt h

-- Both laws together: some run of advances past `u` exists, and the skip
-- lands exactly where that run lands.
-- The skip lands where some completed run of repeated advances lands.
theorem skip_lands_after_repeated_advances {u : UKey} (kinds : List Bool)
-- Continue the statement: {ls : Levels} (hlen : kinds.length = ls.length).
    {ls : Levels} (hlen : kinds.length = ls.length)
-- Continue the theorem statement with the sorted, well-formed, and lower-bound hypotheses.
    (hs : SortedAll ls) (hw : WellFormedAll ls) (hm : MemberGEAll u ls) :
-- State the quantified goal: ∃ ls', Steps u ls ls' ∧ NoUHead u ls' ∧ skipAll u kinds ls = ls' := by.
    ∃ ls', Steps u ls ls' ∧ NoUHead u ls' ∧ skipAll u kinds ls = ls' := by
  -- Repeated advances always end with no `u` head.
  obtain ⟨ls', hsteps, hno⟩ := exists_steps_noUHead (totalU u ls) rfl hs hm
  -- The skip result equals that endpoint.
  have hskip := skip_lands_where_advances kinds hlen hs hw hm hsteps hno
  -- Package the endpoint and the equality.
  exact ⟨ls', hsteps, hno, hskip⟩

-- Close the IteratorSkipVersions namespace.
end Regolith.IteratorSkipVersions
