/-!
# IteratorSkipVersions: a forward scan skips a rewritten key without visiting every version

THE STORY. A forward iterator merges the memtables and SSTables in internal-key
order. A user key that has been rewritten many times has one entry per version,
and a forward scan only needs the newest visible one; the older versions are
work the scan can avoid. The forward walk keeps two ways to move past a
rewritten key: it can step one version at a time, or it can ask
`MergingIter::skip_user_key` to move every level past the whole group at once.
`skip_user_key` (src/engine/iterator.rs:1479) does two things depending on the
source: a memtable level seeks to the probe `user_key ++ [0xff; 9]`
(`above_all_versions_into`, src/engine/iterator.rs:127), while a table level
steps forward until its head leaves the user key (src/engine/iterator.rs:1502).

Tiny example. User key `a` has versions 9, 7, 5 and user key `b` has version 8.
A memtable level sorted by internal key holds `[a/9, a/7, a/5, b/8]`. The probe
for `a` sits between `a/5` and `b/8`; seeking the memtable to it leaves
`[b/8]`. A table level holding the same entries has to step off `a/9`, `a/7`,
and `a/5` to reach `b/8`. Both outcomes equal taking three advances past the
versions of `a`.

What must never happen: the probe must never sort below any version of the key
it is meant to skip or above any version of a greater user key; and the seek or
step must never land on a different user key than repeated advances would reach,
so no version is dropped silently and no later key is skipped.

ASSUMPTIONS:
- `WellFormed`: the real internal-key encoding always has this shape: nine
  trailer bytes, each at most 255, with a value type in `{0, 1, 2}`
  (`VALUE_TYPE_DELETION`, `VALUE_TYPE_VALUE`, `VALUE_TYPE_MERGE` in
  src/engine/internal_key.rs:27-33). This is what makes the all-255 probe above
  every real version: the first eight bytes are `!seq`, and the last byte is a
  value type no larger than 2.
- `Sorted` / `SortedAll` and `MemberGE` / `MemberGEAll`: every level yields keys
  in internal-key order, and no level holds a key below `u` when the merged head
  is on `u`.

WHAT IS PROVED, for every stack of sorted levels and every user key `u`:

1. `probe_ordering` and `probe_below_greater`: under the internal-key order, the
   probe `u ++ [255, ..., 255]` is above every well-formed version of `u` and
   below every entry whose user key is greater than `u`.
2. `skip_lands_where_advances` and `skip_lands_after_repeated_advances`: seeking
   memtable levels and stepping table levels past `u` lands on exactly the same
   stack as any completed run of advances past the versions of `u`. The endpoint
   is unique (`skip_unique_after_advances`) and contains no head on `u`.

WHY THERE IS A TLA+ MODEL TOO. The skip runs while writers insert into the
active memtable, and `TailingIter` reads at `u64::MAX` (src/tailing.rs:89, 215),
so versions written during the skip are visible to the scan. The commit
pipeline applies sequence numbers in ring order as the last act of deciding
(src/engine/commit/pipeline.rs:17-22). A new version of `u` then has a higher
sequence number than the one under the cursor, and a newer sequence number
sorts BEFORE an older one of the same user key, so the new version goes in
behind the cursor. Only a version of `u` can sort between the cursor and the
probe `u ++ [0xff; 9]`, because the probe sorts below every greater user key.
Lean proves the two strategies agree on any fixed sorted list.
`proofs/tla/IteratorSkipVersions.tla` checks them on a memtable that changes,
for three user keys and four sequence numbers: a stepping walk and a seeking
walk each record what they land on in the step in which they land, and `Insert`
lets a version of any key go in anywhere, which over-approximates what the
pipeline produces. Each landing is the smallest user key greater than `u` that
the memtable holds at that moment, or nothing when it holds none; two walks
that land with different greater keys present may differ. Its three RED
configurations plant a probe whose position sorts at or above the next user
key, a stepping walk that does not stop at a different user key, and a stepping
walk that stops only at the key that was next when the skip began, which goes
wrong only when a writer inserts; each breaks the named invariant
`LandsOnNextKey`.

CORRESPONDENCE TO THE CODE (src/engine/iterator.rs unless noted):

| Lean | Rust |
| --- | --- |
| `UKey` | a full CF-prefixed user key as a byte list (`user_key_of`, src/engine/internal_key.rs:66) |
| `IKey` | a `(user_key, 9-byte trailer)` pair; `encode_internal_key` writes it (src/engine/internal_key.rs:48-54) |
| `IKey.lt` | the order of `compare_internal_keys` (src/engine/internal_key.rs:75-84) and `compare_internal_split` (src/engine/internal_key.rs:94-115) |
| `WellFormed` | the nine-byte `(seq, value_type)` trailer with value type in `{0, 1, 2}` (src/engine/internal_key.rs:27-33, 48-54) |
| `probe` | `above_all_versions_into` (127-131), also reused by `seek_above_all_versions` (1420-1427) and `seek_for_prev_above_all_versions` (1431-1438) |
| `Sorted`, `SortedAll` | the per-level ordering promised by the iterators' key order (`compare_internal_keys`) |
| `dropKey` | what the advance loops consume when they see a version of `u`: `consume_curr_user_key_forward` (2305-2345) and `consume_user_key_forward` (2648-2672) |
| `seekMem` | the memtable branch of `skip_user_key`, `matches!(lvl, LevelIter::Memtable(_))` (1489-1500) |
| `stepTable` | the table branch of `skip_user_key`: `else` at 1501, step loop 1502-1508 |
| `skipAll` | the whole loop over levels in `skip_user_key` (1485-1511); `current_is_memtable` (1441-1444) is the caller's gate on the level holding the current entry, at 2333 and 2660, and `matches!(lvl, LevelIter::Memtable(_))` at 1489 selects the branch inside `skip_user_key` |
| `StepU` | one `advance` of the level whose head is a version of `u` (2340, 2667) |
| `Steps` | the callers' repeated advance loop (2317-2344 and 2649-2671) |
| `NoUHead` | the callers' stop condition `uk != user_key` (2326 and 2653) |
| `MemberGEAll` | follows from the merged head being the smallest key across levels at the moment it is on `u` |

How to read the Lean: `def` defines a function or a property, `structure`
groups named fields, `inductive` lists the shapes a value can take, `theorem`
states a fact and its proof follows `:= by`. Lines starting with `--` are
comments; each proof step is commented.
-/

-- Everything below lives in the IteratorSkipVersions namespace.
namespace Regolith.IteratorSkipVersions

-- A user key is a list of bytes, compared left to right like ordinary strings.
abbrev UKey := List Nat

-- An internal key is a user key with a nine-byte trailer appended.
structure IKey where
-- The user key half: the bytes the comparator looks at first (mirrors `user_key_of`, src/engine/internal_key.rs:66-68).
  user : UKey
-- The nine trailer bytes: `!seq` then the value type (mirrors the trailer `encode_internal_key` writes, src/engine/internal_key.rs:51-52).
  trailer : List Nat
-- Let Lean decide equality of two internal keys so proofs can split on whether two are equal.
  deriving DecidableEq

-- Internal-key order: compare user keys first; if they are equal, compare trailers.
def IKey.lt (a b : IKey) : Prop :=
-- The same rule in symbols: a smaller user key wins, otherwise a smaller trailer wins on a tie.
  a.user < b.user ∨ (a.user = b.user ∧ a.trailer < b.trailer)

-- Make the internal-key order decidable, so membership and sorting can use it.
instance instDecidableIKeyLt (a b : IKey) : Decidable (IKey.lt a b) := by
-- Unfold the definition of internal-key order in the goal.
  unfold IKey.lt
-- Ask Lean's standard library to find the decision procedure for the two list orders.
  infer_instance

-- A user key is at most another when it is equal or strictly smaller.
def UKey.le (a b : UKey) : Prop := a = b ∨ a < b

-- For any two user keys, one is smaller, they are equal, or the other is smaller.
theorem ukey_trichotomy (a b : UKey) : a < b ∨ a = b ∨ b < a := by
-- Prove the claim by induction on the first key, keeping the second key arbitrary.
  induction a generalizing b with
-- Base case: the first key is empty.
  | nil =>
-- Look at the second key: it is either empty or has a head and tail.
    cases b with
-- Both keys are empty, so they are equal; take the middle option.
    | nil => exact Or.inr (Or.inl rfl)
-- The first key is empty and the second is not, so the first is smaller; take the left option.
    | cons y ys => exact Or.inl (List.nil_lt_cons y ys)
-- Recursive case: the first key has head `x` and tail `xs`; assume the claim for `xs`.
  | cons x xs ih =>
-- Look at the second key `y :: ys` or empty.
    cases b with
-- The second key is empty while the first is not, so the second is smaller; take the right option.
    | nil => exact Or.inr (Or.inr (List.nil_lt_cons x xs))
-- Both keys have heads; compare the two head bytes `x` and `y`.
    | cons y ys =>
-- Split on the three ways the head bytes can be ordered.
      rcases Nat.lt_trichotomy x y with hxy | hxy | hxy
-- The first head byte is smaller, so the first key is smaller; take the left option.
      · exact Or.inl (List.Lex.rel hxy)
-- The heads are equal; rewrite with that equality.
      · subst hxy
-- Split on the three ways the tails are ordered, using the induction hypothesis.
        rcases ih ys with h | h | h
-- The first tail is smaller, so the first key is smaller; take the left option.
        · exact Or.inl (List.Lex.cons h)
-- The tails are equal, so the whole keys are equal; take the middle option.
        · exact Or.inr (Or.inl (by rw [h]))
-- The second tail is smaller, so the second key is smaller; take the right option.
        · exact Or.inr (Or.inr (List.Lex.cons h))
-- The first head byte is larger, so the second key is smaller; take the right option.
      · exact Or.inr (Or.inr (List.Lex.rel hxy))

-- A user key is less than or equal to itself.
theorem UKey.le_refl (a : UKey) : UKey.le a a := Or.inl rfl
-- Strict user-key order cannot hold in both directions.
theorem UKey.lt_asymm {a b : UKey} (h : a < b) : ¬ b < a := List.lt_asymm h

-- Strict internal-key order cannot hold in both directions.
theorem IKey.lt_asymm {a b : IKey} (h : a.lt b) : ¬ b.lt a := by
-- Unfold the definition of internal-key order in the assumptions and the goal.
  unfold IKey.lt at *
-- Suppose the reverse order `b < a` holds, and split it: `b` has the smaller user key, or the user keys are equal and `b` has the smaller trailer.
  rintro (hu | ⟨hu, ht⟩)
-- First case, `b.user < a.user`: split `a < b` the same two ways, a smaller `a.user` or equal user keys.
  · rcases h with hv | ⟨hv, _⟩
-- If the two user-key comparisons are both strict less-than, they contradict each other.
    · exact List.lt_asymm hv hu
-- If the two user keys are equal, rewrite the comparison against `a.user` as `a.user < a.user`.
    · rw [← hv] at hu
-- A list cannot be strictly smaller than itself, so this user-key comparison is impossible.
      exact List.lt_irrefl _ hu
-- Second case, equal user keys and a smaller trailer in `b`: split `a < b` the same two ways.
  · rcases h with hv | ⟨hv, ht2⟩
-- If the first comparison is a user-key order, the equality of user keys rewrites it to `a.user < a.user`.
    · rw [hu] at hv
-- A list cannot be strictly smaller than itself, so this user-key comparison is impossible.
      exact List.lt_irrefl _ hv
-- Otherwise the two trailer comparisons contradict each other.
    · exact List.lt_asymm ht2 ht

/-! ## The probe sits above a user key's versions -/
-- A real internal key has a nine-byte trailer of bytes at most 255, ending in a value type at most 2.
def WellFormed (k : IKey) : Prop :=
-- The trailer is nine bytes long and every byte fits in a byte (at most 255).
  k.trailer.length = 9 ∧ (∀ b ∈ k.trailer, b ≤ 255) ∧
-- The last trailer byte is a value type no larger than 2 (the largest is a merge operand).
    ∃ vt, k.trailer.getLast? = some vt ∧ vt ≤ 2

-- The skip probe is the user key followed by nine 255 bytes, exactly what `above_all_versions_into` builds (src/engine/iterator.rs:127).
def probe (u : UKey) : IKey := ⟨u, List.replicate 9 255⟩

-- A prefix of byte values ending in a byte below 255 sorts below the same number of 255 bytes.
theorem pre_lt_replicate :
-- The claim is for any prefix whose bytes are at most 255 and any final byte below 255.
    ∀ (pre : List Nat) (b : Nat), (∀ x ∈ pre, x ≤ 255) → b < 255 →
-- It says the prefix with that final byte is smaller than that many 255 bytes.
      pre ++ [b] < List.replicate (pre.length + 1) 255
-- Base case: the prefix is empty, so compare the final byte with 255.
  | [], b, _, hb => by
-- Drop the empty prefix, its length, and adding zero; these simplify the goal.
      simp only [List.nil_append, List.length_nil, Nat.zero_add]
-- Write the run of 255 bytes of length one as one 255 followed by nothing.
      rw [List.replicate_succ]
-- The empty run of 255 bytes is the empty list.
      simp only [List.replicate_zero]
-- Since the final byte is below 255, the one-element list is smaller.
      exact List.Lex.rel hb
-- Recursive case: the prefix has head `x` and tail `xs`; compare the first byte then recurse.
  | x :: xs, b, hle, hb => by
-- Every byte of the tail is at most 255 because the same held for the whole prefix.
      have hxs : ∀ y ∈ xs, y ≤ 255 := fun y hy => hle y (by simp [hy])
-- Use the claim for the tail: the shorter prefix with `b` is below the remaining 255s.
      have ih := pre_lt_replicate xs b hxs hb
-- Rewrite the new length as one more than the tail's length, so one 255 byte can be peeled off.
      have hlen : (x :: xs).length + 1 = (xs.length + 1) + 1 := by simp
-- Rewrite the length and split one 255 byte off the front of the target list.
      rw [hlen, List.replicate_succ]
-- Split on whether the head byte `x` is below 255.
      by_cases hlt : x < 255
-- If `x` is below 255, the head decides it: the list is smaller.
      · exact List.Lex.rel hlt
-- Otherwise `x` is at least 255; since it is also at most 255, it equals 255.
      · have heq : x = 255 := by
-- The head byte is at most 255 by the prefix bound.
          have hxle : x ≤ 255 := hle x (by simp)
-- Arithmetic: a number at most 255 and not below 255 is 255.
          omega
-- Replace `x` by 255 throughout the goal.
        subst heq
-- Move the head byte out in front of the appended `b`, so that both lists visibly start with 255.
        simp only [List.cons_append]
-- The tails compare by the inductive claim, so the whole list is smaller.
        exact List.Lex.cons ih

-- Every well-formed trailer sorts below nine 255 bytes.
theorem trailer_lt_probe {t : List Nat} {vt : Nat}
-- The theorem takes a nine-byte trailer whose bytes are all at most 255.
    (hlen : t.length = 9) (hle : ∀ b ∈ t, b ≤ 255)
-- It also takes the last byte, a value type at most 2.
    (hlast : t.getLast? = some vt) (hvt : vt ≤ 2) :
-- The conclusion is that the trailer is smaller than nine 255 bytes.
    t < List.replicate 9 255 := by
-- Write the trailer as a prefix `pre` followed by its last byte `vt`.
  obtain ⟨pre, ht⟩ := List.getLast?_eq_some_iff.mp hlast
-- Every byte of the prefix is at most 255, because every byte of the trailer is.
  have hpre : ∀ x ∈ pre, x ≤ 255 := fun x hx => hle x (by rw [ht]; simp [hx])
-- The length of `pre ++ [vt]` is one more than the length of `pre`.
  have hlen2 : (pre ++ [vt]).length = pre.length + 1 := by simp
-- Since the whole trailer has length nine, the prefix has length eight.
  have hprelen : pre.length + 1 = 9 := by
-- Read `pre.length + 1` back as the length of `pre ++ [vt]`, which is the trailer, whose length is nine.
    rw [← hlen2, ← ht, hlen]
-- Apply the bounded-prefix claim to the eight-byte prefix ending in `vt`, which is below 255.
  have hlt := pre_lt_replicate pre vt hpre (by omega)
-- In the claim, rewrite the number of 255 bytes, `pre.length + 1`, to nine.
  rw [hprelen] at hlt
-- In the goal, write the trailer as its prefix followed by its final byte.
  rw [ht]
-- The claim says exactly that the trailer is smaller than nine 255 bytes.
  exact hlt

-- A well-formed key sorts below the probe of its own user key.
theorem key_lt_own_probe {u : UKey} {k : IKey} (hk : WellFormed k)
-- Assume the key's user key is `u`; then the key sorts below `probe u`.
    (heq : k.user = u) : k.lt (probe u) := by
-- Unpack the well-formedness assumptions into the length, byte bound, last byte, and value-type bound.
  obtain ⟨hlen, hle, vt, hlast, hvt⟩ := hk
-- Rewrite `u` in the goal as the key's own user key.
  rw [← heq]
-- The user keys agree and the trailer is below the probe trailer, so the key is smaller.
  exact Or.inr ⟨rfl, trailer_lt_probe hlen hle hlast hvt⟩

-- The probe of `u` sorts below any key whose user key is greater than `u`.
theorem probe_lt_key_of_user_lt {u : UKey} {k : IKey} (h : u < k.user) :
-- The first component of internal-key order is the user-key comparison itself.
    (probe u).lt k := Or.inl h

-- A key with a greater user key cannot sort below the smaller user key's probe.
theorem key_not_lt_probe_of_user_lt {u : UKey} {k : IKey} (h : u < k.user) :
-- The goal is to show the key is not smaller than the probe.
    ¬ k.lt (probe u) := by
-- Assume for contradiction that the key sorts below the probe.
  intro hkprobe
-- That contradicts the previous fact that the probe sorts below this key.
  exact IKey.lt_asymm (probe_lt_key_of_user_lt h) hkprobe

/-! ## Sorted levels, dropping one user key, and counting its versions -/
-- A level is sorted when its entries are pairwise increasing in internal-key order.
def Sorted (l : List IKey) : Prop := l.Pairwise IKey.lt

-- Remove the leading entries of a level whose user key is `u`.
def dropKey (u : UKey) (l : List IKey) : List IKey :=
-- Repeatedly drop the head while it carries user key `u`.
  l.dropWhile (fun k => decide (k.user = u))

-- When the head carries user key `u`, dropping it leaves the same tail removed.
theorem dropKey_cons_eq {u : UKey} {k : IKey} {l : List IKey}
-- Assume the head carries user key `u`.
    (hk : k.user = u) : dropKey u (k :: l) = dropKey u l := by
-- Unfold the definition of `dropKey` in the goal.
  unfold dropKey
-- Match the goal with the library lemma for dropping a matching head.
  apply List.dropWhile_cons_of_pos
-- Use the assumption that the head matches to discharge the test.
  simp [hk]

-- When the head does not carry user key `u`, nothing is dropped.
theorem dropKey_cons_ne {u : UKey} {k : IKey} {l : List IKey}
-- Assume the head's user key is not `u`.
    (hk : k.user ≠ u) : dropKey u (k :: l) = k :: l := by
-- Unfold the definition of `dropKey` in the goal.
  unfold dropKey
-- Match the goal with the library lemma for stopping at a non-matching head.
  apply List.dropWhile_cons_of_neg
-- Use the assumption that the head does not match to discharge the test.
  simp [hk]

-- Dropping with a predicate equals `dropKey` when the predicate marks exactly `u`.
theorem dropKey_congr {u : UKey} {l : List IKey} {p : IKey → Bool}
-- Assume the predicate on every member agrees with the test 'user key is `u`'.
    (h : ∀ k ∈ l, p k = decide (k.user = u)) :
-- The two removal functions give the same list.
    l.dropWhile p = dropKey u l := by
-- Induct on the list; handle the empty and non-empty lists.
  induction l with
-- Empty list: nothing to drop on either side.
  | nil => rfl
-- Non-empty list `a :: as`: if `a` is on `u`, both sides drop it; otherwise both keep it.
  | cons a as ih =>
-- The predicate on the head equals the user-key test.
    have ha : p a = decide (a.user = u) := h a (by simp)
-- The predicate agrees with the user-key test on every tail entry too.
    have htail : ∀ k ∈ as, p k = decide (k.user = u) := fun k hk => h k (by simp [hk])
-- Split on whether the head user key equals `u`.
    by_cases heq : a.user = u
-- If the head is on `u`, the predicate is true for it.
    · have hpa : p a = true := by rw [ha]; simp [heq]
-- Drop the head on both sides and apply the induction hypothesis to the tail.
      rw [List.dropWhile_cons_of_pos hpa, ih htail, dropKey_cons_eq heq]
-- If the head is not on `u`, the predicate is false for it.
    · have hpa : ¬ p a = true := by
-- The head predicate is false because it equals the user-key test.
        rw [ha]
-- The user-key test is false because the head is not `u`.
        simp [heq]
-- Both sides keep the head and leave the tail unchanged.
      rw [List.dropWhile_cons_of_neg hpa, dropKey_cons_ne heq]

-- In a sorted level the head precedes every later entry.
theorem sorted_head_lt_of_mem {k : IKey} {rest : List IKey}
-- Assume the level with head `k` is sorted and `y` is in its tail.
    (hs : Sorted (k :: rest)) {y : IKey} (hy : y ∈ rest) : k.lt y := by
-- Sortedness says the head is below every member of the tail, including `y`.
  exact (List.pairwise_cons.mp hs).1 y hy

-- In a sorted level the head's user key is at most every later user key.
theorem sorted_head_user_le_of_mem {k : IKey} {rest : List IKey}
-- Assume the level with head `k` is sorted and `y` is in its tail.
    (hs : Sorted (k :: rest)) {y : IKey} (hy : y ∈ rest) : UKey.le k.user y.user := by
-- The head sorts below `y`, as the previous lemma showed.
  have h := sorted_head_lt_of_mem hs hy
-- Split on whether the head's user key is smaller than `y`'s or equal to it.
  rcases h with hu | ⟨hu, _⟩
-- If the head's user key is strictly smaller, it is at most `y`'s.
  · exact Or.inr hu
-- If the user keys are equal, the head's user key is at most `y`'s.
  · exact Or.inl hu

-- Count how many entries in one level carry user key `u`.
def countU (u : UKey) (l : List IKey) : Nat :=
-- Count the entries whose user key equals `u`.
  l.countP (fun k => decide (k.user = u))

-- A head on `u` adds one to the count.
theorem countU_cons_eq {u : UKey} {k : IKey} {l : List IKey}
-- Assume the head carries user key `u`.
    (hk : k.user = u) : countU u (k :: l) = countU u l + 1 := by
-- Unfold the definition of the count in the goal.
  unfold countU
-- Split the count over the head and the tail.
  rw [List.countP_cons]
-- The head contributes one because its user key is `u`.
  simp [hk]

-- A positive count means some entry carries user key `u`.
theorem countU_pos_mem {u : UKey} {l : List IKey} (h : 0 < countU u l) :
-- The goal is to find an entry in the list whose user key is `u`.
    ∃ k ∈ l, k.user = u := by
-- Unfold the count in the hypothesis.
  unfold countU at h
-- A positive count of matching entries means at least one entry matches.
  rw [List.countP_pos_iff] at h
-- Unpack that witness: an entry `k`, its membership, and its matching test.
  obtain ⟨k, hk, hpred⟩ := h
-- Give `k`, its membership, and the decoded matching proof.
  exact ⟨k, hk, by simpa using hpred⟩

-- A zero count means no entry carries user key `u`.
theorem countU_eq_zero_no_mem {u : UKey} {l : List IKey} (h : countU u l = 0) :
-- The goal is to show every entry has a user key other than `u`.
    ∀ k ∈ l, k.user ≠ u := by
-- Take an arbitrary entry `k` in the list and assume its user key is `u`.
  intro k hk heq
-- Unfold the count in the hypothesis.
  unfold countU at h
-- A zero count of matching entries means no entry matches.
  rw [List.countP_eq_zero] at h
-- The hypothesis applied to `k` contradicts `k` carrying `u`.
  exact h k hk (by simp [heq])

-- `dropKey` leaves a level unchanged when no entry has user key `u`.
theorem dropKey_eq_self_of_no_mem {u : UKey} {l : List IKey}
-- Assume no entry in the list has user key `u`.
    (h : ∀ k ∈ l, k.user ≠ u) : dropKey u l = l := by
-- Split into the empty list and a non-empty list.
  cases l with
-- Empty list: both sides are empty.
  | nil => rfl
-- Non-empty list `a :: as`: the head is not on `u`, so nothing is dropped.
  | cons a as =>
-- The head's user key is not `u`, so dropping keeps the head and the list.
    exact dropKey_cons_ne (h a (by simp))

-- Every entry in a level has a user key at least `u`.
def MemberGE (u : UKey) (l : List IKey) : Prop :=
-- The goal says every entry's user key is at least `u`.
  ∀ k ∈ l, UKey.le u k.user

-- Dropping the head keeps the lower bound on user keys.
theorem memberGE_tail {u : UKey} {k : IKey} {l : List IKey}
-- Assume every entry of `k :: l` has user key at least `u`.
    (h : MemberGE u (k :: l)) : MemberGE u l := by
-- Take any `y` in the tail.
  intro y hy
-- Since `y` is also in the whole list, the bound applies to it.
  exact h y (by simp [hy])

-- If a sorted level starts above `u`, no later entry can return to user key `u`.
theorem head_user_ne_implies_no_mem {u : UKey} {k : IKey} {rest : List IKey}
-- Assume the level is sorted, every entry is at least `u`, and the head is not `u`.
    (hs : Sorted (k :: rest)) (hm : MemberGE u (k :: rest)) (hne : k.user ≠ u) :
-- The goal is that every entry of the level has user key other than `u`.
    ∀ y ∈ k :: rest, y.user ≠ u := by
-- Take any entry `y` in the level.
  intro y hy
-- The lower bound applied to the head says `u` is at most the head's user key.
  have hkge : UKey.le u k.user := hm k (by simp)
-- Because the head is not `u`, the head's user key is strictly above `u`.
  have hklt : u < k.user := by
-- Split 'at most' into 'equal' or 'strictly smaller'.
    rcases hkge with h | h
-- The head cannot equal `u`, so this case is impossible.
    · exact False.elim (hne h.symm)
-- The strict case is the fact we need.
    · exact h
-- Inspect the two ways `y` can be in the level: the head or the tail.
  rw [List.mem_cons] at hy
-- Split on whether `y` is the head or lies in the tail.
  rcases hy with rfl | hy
-- If `y` is the head, it is not `u` by assumption.
  · exact hne
-- Otherwise `y` is in the tail, so sortedness gives its user key at most `y`'s.
  · have hle : UKey.le k.user y.user := sorted_head_user_le_of_mem hs hy
-- Assume for contradiction that `y`'s user key is `u`.
    intro heq
-- Rewrite `y`'s user key to `u` in the comparison with the head.
    rw [heq] at hle
-- Split the comparison into equality or strict order.
    rcases hle with h | h
-- Equality of user keys contradicts the head not being `u`.
    · exact hne h
-- Strict order contradicts `u` being below the head's user key.
    · exact UKey.lt_asymm hklt h

-- Dropping entries below the probe removes exactly all versions of `u` from a level at or above `u`.
theorem drop_probe_eq_dropKey {u : UKey} {l : List IKey}
-- Assume every key is well formed and every entry is at least `u`.
    (hwell : ∀ k ∈ l, WellFormed k) (hmem : MemberGE u l) :
-- The goal is that dropping entries below the probe equals `dropKey u l`.
    l.dropWhile (fun k => decide (k.lt (probe u))) = dropKey u l := by
-- Use the predicate-congruence lemma: it suffices to show the two tests agree on every entry.
  apply dropKey_congr
-- Take an arbitrary entry `k` of the level.
  intro k hk
-- Every entry is well formed, so `k` has a nine-byte trailer with bytes at most 255 and a small value type.
  have hkwell : WellFormed k := hwell k hk
-- Every entry is at least `u`, so `u` is at most `k`'s user key.
  have hge : UKey.le u k.user := hmem k hk
-- Split on whether `k`'s user key equals `u`.
  by_cases heq : k.user = u
-- If it equals `u`, the well-formedness lemma puts `k` below the probe.
  · have hlt : k.lt (probe u) := key_lt_own_probe hkwell heq
-- One test is true and the other true, so they agree.
    simp [heq, hlt]
-- If it is not `u`, then it is strictly above `u`.
  · have hlt : u < k.user := by
-- Split 'at most' into 'equal' or 'strictly smaller'.
      rcases hge with h | h
-- The equal case contradicts `k` not being on `u`.
      · exact False.elim (heq h.symm)
-- The strict case is what we want.
      · exact h
-- A key above `u` is not below the probe of `u`.
    have hnlt : ¬ k.lt (probe u) := key_not_lt_probe_of_user_lt hlt
-- One test is false and the other false, so they agree.
    simp [heq, hnlt]

-- A memtable skip seeks to the probe when its head is on `u`; otherwise it stays put.
def seekMem (u : UKey) (l : List IKey) : List IKey :=
-- Look at the level's list: empty or with a head.
  match l with
-- An empty level stays empty.
  | [] => []
-- A non-empty level: inspect its head entry.
  | k :: _ =>
-- If the head is on `u`, drop every key below the probe; otherwise keep the level.
    if k.user = u then l.dropWhile (fun x => decide (x.lt (probe u))) else l

-- A table skip steps off a head on `u`; otherwise it stays put.
def stepTable (u : UKey) (l : List IKey) : List IKey :=
-- Look at the level's list: empty or with a head.
  match l with
-- An empty level stays empty.
  | [] => []
-- A non-empty level: inspect its head entry.
  | k :: _ =>
-- If the head is on `u`, remove every version of `u`; otherwise keep the level.
    if k.user = u then dropKey u l else l

-- A memtable seek produces the same level as removing every version of `u`.
theorem seekMem_eq_dropKey {u : UKey} {l : List IKey}
-- Assume the level is sorted, well formed, and every entry is at least `u`.
    (hs : Sorted l) (hw : ∀ k ∈ l, WellFormed k) (hm : MemberGE u l) :
-- The goal is that the memtable skip equals `dropKey u l`.
    seekMem u l = dropKey u l := by
-- Split into the empty list and a non-empty list.
  cases l with
-- Empty list: both sides are empty.
  | nil => rfl
-- Non-empty list `k :: rest`: if the head is on `u`, the previous lemma applies; otherwise nothing is removed.
  | cons k rest =>
-- Split on whether the head's user key equals `u`.
    by_cases hk : k.user = u
-- If the head is on `u`, the skip reduces to dropping everything below the probe.
    · simp only [seekMem, hk, ite_true]
-- The lemma about dropping below the probe gives the result.
      exact drop_probe_eq_dropKey hw hm
-- If the head is not on `u`, the skip leaves the level unchanged.
    · simp only [seekMem, hk, ite_false]
-- Sortedness and the lower bound show no later entry can be on `u`.
      have hno : ∀ y ∈ k :: rest, y.user ≠ u :=
-- So dropping every version of `u` also leaves the level unchanged.
        head_user_ne_implies_no_mem hs hm hk
-- Both sides equal the unchanged level, so the goal is done.
      exact (dropKey_eq_self_of_no_mem hno).symm

-- Stepping a table level past `u` produces the same level as removing every version of `u`.
theorem stepTable_eq_dropKey {u : UKey} {l : List IKey}
-- Assume the level is sorted, well formed, and every entry is at least `u`.
    (hs : Sorted l) (hw : ∀ k ∈ l, WellFormed k) (hm : MemberGE u l) :
-- The goal is that the table skip equals `dropKey u l`.
    stepTable u l = dropKey u l := by
-- Split into the empty list and a non-empty list.
  cases l with
-- Empty list: both sides are empty.
  | nil => rfl
-- Non-empty list `k :: rest`: if the head is on `u`, it drops the versions; otherwise nothing is removed.
  | cons k rest =>
-- Split on whether the head's user key equals `u`.
    by_cases hk : k.user = u
-- If the head is on `u`, the skip removes every version of `u` by definition.
    · simp only [stepTable, hk, ite_true]
-- If the head is not on `u`, the skip leaves the level unchanged.
    · simp only [stepTable, hk, ite_false]
-- Sortedness and the lower bound show no later entry can be on `u`.
      have hno : ∀ y ∈ k :: rest, y.user ≠ u :=
-- So dropping every version of `u` also leaves the level unchanged.
        head_user_ne_implies_no_mem hs hm hk
-- Both sides equal the unchanged level, so the goal is done.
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
-- An empty stack has zero versions of `u`.
  | [] => 0
-- A stack with head level `l` and tail `ls` sums the head's count and the tail's.
  | l :: ls => countU u l + totalU u ls

-- Prepending a level adds its `u`-count to the total.
theorem totalU_cons (u : UKey) (l : List IKey) (ls : Levels) :
-- Both sides are the same sum by definition.
    totalU u (l :: ls) = countU u l + totalU u ls := rfl

-- Concatenating two stacks adds their `u`-counts.
theorem totalU_append (u : UKey) (a b : Levels) :
-- The goal is that the total over `a ++ b` is the sum of the totals over `a` and `b`.
    totalU u (a ++ b) = totalU u a + totalU u b := by
-- Prove it by induction on the first stack.
  induction a with
-- An empty first stack adds nothing on either side.
  | nil => simp [totalU]
-- A non-empty first stack: its head level `l` contributes to both sides, and the tail recurses.
  | cons l ls ih =>
-- Push the head level's count out of both sums using the definition and the induction hypothesis.
    simp only [List.cons_append, totalU_cons, ih]
-- Then both sides are the same sum regrouped, which the arithmetic solver confirms.
    omega

-- If any version of `u` remains across the stack, some level starts with `u` (the merged head is minimal).
theorem exists_u_head_of_pos {u : UKey} : ∀ {ls : Levels},
-- The theorem assumes every level is sorted and every entry is at least `u`,
    SortedAll ls → MemberGEAll u ls → 0 < totalU u ls →
-- and that the total count of `u` versions is positive; it asks for a level with a `u` head.
      ∃ l ∈ ls, ∃ k rest, l = k :: rest ∧ k.user = u := by
-- Name the stack `ls`.
  intro ls
-- Prove it by induction on the stack.
  induction ls with
-- The empty stack has zero total, which contradicts the positive count.
  | nil =>
-- Take the three assumptions; only the positive total is needed, so only it is named.
    intro _ _ hpos
-- The empty stack's total is zero, contradicting positivity.
    simp [totalU] at hpos
-- A non-empty stack: head level `l`, tail `ls`, with the induction hypothesis for `ls`.
  | cons l ls ih =>
-- Name the sortedness, lower-bound, and positivity hypotheses.
    intro hsort hmem hpos
-- Rewrite the total as the head level's count plus the tail's.
    rw [totalU_cons] at hpos
-- Split on whether the first level's count of `u` is positive.
    by_cases hc : 0 < countU u l
-- If it is, get a member `y` of the level whose user key is `u`.
    · obtain ⟨y, hy, hyu⟩ := countU_pos_mem hc
-- Look at the shape of the first level.
      cases hl : l with
-- It cannot be empty, since `y` is a member.
      | nil => simp [hl] at hy
-- It has a head `k` and a tail; the level was `k :: rest`.
      | cons k rest =>
-- Every entry of this level has user key at least `u`.
        have hmeml : MemberGE u (k :: rest) := by
-- Take an arbitrary entry `z` of the level.
          intro z hz
-- It has user key at least `u` because the whole level does.
          exact hmem l (by simp) z (by rw [hl]; exact hz)
-- In particular the head `k` has user key at least `u`.
        have hkge : UKey.le u k.user := hmeml k (by simp)
-- Split on whether the head's user key equals `u`.
        by_cases hkeq : k.user = u
-- If it equals `u`, the level `l` is the stack's head and so is a member.
        · have hlin : l ∈ (k :: rest) :: ls := by
-- Rewrite `l` as `k :: rest` to expose its membership.
            rw [hl]
-- `l` is the first member of the stack by construction.
            exact List.mem_cons_self
-- Return this level, its membership, its head `k`, tail `rest`, and the equalities.
          exact ⟨l, hlin, k, rest, hl, hkeq⟩
-- If the head's user key is not `u`, we reach a contradiction.
        · exfalso
-- Since `u` is at most the head's user key and they differ, `u` is strictly below it.
          have hku : u < k.user := by
-- Split 'at most' into 'equal' or 'strictly smaller'.
            rcases hkge with h | h
-- The equal case contradicts the head not being on `u`.
            · exact False.elim (hkeq h.symm)
-- The strict case is what we wanted.
            · exact h
-- The first level is sorted because every level in the stack is.
          have hsortl : Sorted l := hsort l (by simp)
-- Rewrite the level as `k :: rest` to apply sortedness to the head.
          have hsortk : Sorted (k :: rest) := by rw [← hl]; exact hsortl
-- `y` lies in the tail, since its user key `u` differs from the head's.
          have hyrest : y ∈ rest := by
-- Split `y`'s membership in the level into the head or the tail.
            rw [hl, List.mem_cons] at hy
-- The head cannot have user key `u`, so `y` must be in the tail.
            exact hy.resolve_left (fun h => hkeq (h ▸ hyu))
-- Sortedness puts the head `k` below `y`.
          have hklty : k.lt y := sorted_head_lt_of_mem hsortk hyrest
-- Since `k`'s user key differs from `u`, it is below `y`'s user key `u`.
          have hku2 : k.user < y.user := by
-- Split the comparison of `k` and `y` into user-key or trailer order.
            rcases hklty with h | ⟨e, _⟩
-- The user-key order case is the one we want.
            · exact h
-- Trailer order would mean `k` and `y` share a user key, which contradicts `y`'s being `u` and `k`'s not.
            · exact False.elim (hkeq (e.trans hyu))
-- Rewrite `y`'s user key to `u` in the comparison `k.user < y.user`.
          have huk : k.user < u := by rw [hyu] at hku2; exact hku2
-- But `k.user < u` and `u < k.user` cannot both hold.
-- Here is the contradiction: the strict order and its reverse cannot both hold.
          exact UKey.lt_asymm huk hku
-- With no positive count on the first level, the level's count is zero.
    · have hzero : countU u l = 0 := by omega
-- So the positive total must come from the tail stack.
      have hpos' : 0 < totalU u ls := by omega
-- Apply the induction hypothesis to the tail stack, passing down sortedness, the lower bound, and positivity.
      obtain ⟨l', hl', k, rest, he, hk⟩ :=
-- Pass sortedness of the tail levels to the induction hypothesis.
        ih (fun x hx => hsort x (by simp [hx]))
-- Pass the lower bound of the tail levels.
           (fun x hx => hmem x (by simp [hx])) hpos'
-- The found level is in the tail, hence in the whole stack.
      exact ⟨l', List.mem_cons_of_mem _ hl', k, rest, he, hk⟩

-- The skip for one level: a memtable seeks, a table level steps.
-- It takes the user key `u` and whether the level is a memtable.
def skipLevelWith (u : UKey) (memtable : Bool) (l : List IKey) : List IKey :=
-- If the level is a memtable, seek to the probe; otherwise step.
  if memtable then seekMem u l else stepTable u l

-- Either skip branch removes exactly the versions of `u` from one level.
theorem skipLevelWith_dropKey {u : UKey} {l : List IKey}
-- Assume the level is sorted, well formed, and every entry is at least `u`.
    (hs : Sorted l) (hw : ∀ k ∈ l, WellFormed k) (hm : MemberGE u l)
-- and take the memtable flag; the skip equals `dropKey u l`.
    (memtable : Bool) : skipLevelWith u memtable l = dropKey u l := by
-- Unfold the definition of the skip.
  unfold skipLevelWith
-- Split on whether the level is a memtable.
  cases memtable
-- A table level steps, so the table lemma applies.
  · exact stepTable_eq_dropKey hs hw hm
-- A memtable level seeks, so the memtable lemma applies.
  · exact seekMem_eq_dropKey hs hw hm

-- Apply the skip to every level of the stack, in order.
def skipAll (u : UKey) : List Bool → Levels → Levels
-- No kinds left: the result is the empty stack.
  | [], _ => []
-- No levels left with kinds remaining: the result is the empty stack.
  | _ :: _, [] => []
-- Both have a head: skip the first level and recurse on the rest.
  | memtable :: restKind, l :: rest =>
-- The first level is skipped and the rest of the stack is skipped.
      skipLevelWith u memtable l :: skipAll u restKind rest

-- Skipping every level removes exactly all versions of `u` from the stack.
theorem skipAll_dropKey {u : UKey} (kinds : List Bool) {ls : Levels}
-- Assume the number of level kinds equals the number of levels.
    (hlen : kinds.length = ls.length)
-- Assume the levels are sorted, well formed, and every entry is at least `u`.
    (hs : SortedAll ls) (hw : WellFormedAll ls) (hm : MemberGEAll u ls) :
-- The goal is that the skip equals mapping `dropKey u` over the levels.
    skipAll u kinds ls = ls.map (dropKey u) := by
-- Induct on the list of kinds, leaving the stack arbitrary.
  induction kinds generalizing ls with
-- No kinds left: the stack must also be empty by the length assumption.
  | nil =>
-- Look at the stack: it is empty or has a head and tail.
    cases ls with
-- Both empty: nothing to do.
    | nil => rfl
-- No kinds but a non-empty stack: the length equality is impossible.
    | cons _ _ => simp at hlen
-- A kind `memtable` and a rest of kinds; the stack has head `l` and tail `rest`.
  | cons memtable restKind ih =>
-- Look at the stack: it is empty or has a head.
    cases ls with
-- A non-empty kinds list against an empty stack: the length equality is impossible.
    | nil => simp at hlen
-- Both non-empty: skip the first level and recurse on the tail.
    | cons l rest =>
-- Write both list lengths as the tail's length plus one.
      simp only [List.length_cons] at hlen
-- The tails have equal lengths.
      have hlen' : restKind.length = rest.length := Nat.succ.inj hlen
-- The head level is sorted.
      have hsortl : Sorted l := hs l (by simp)
-- The head level obeys the lower bound.
      have hmeml : MemberGE u l := hm l (by simp)
-- Every entry of the head level is well formed.
      have hwelll : ∀ k ∈ l, WellFormed k := hw l (by simp)
-- Every tail level is sorted.
      have htailSort : SortedAll rest := fun x hx => hs x (by simp [hx])
-- Every tail level obeys the lower bound.
      have htailMem : MemberGEAll u rest := fun x hx => hm x (by simp [hx])
-- Every entry of every tail level is well formed.
      have htailWell : WellFormedAll rest := fun x hx => hw x (by simp [hx])
-- Expand the definitions of the skip on both sides.
      simp only [skipAll, List.map_cons]
-- Use the per-level lemma for the head and the induction hypothesis for the tail.
      rw [skipLevelWith_dropKey hsortl hwelll hmeml memtable,
-- The induction hypothesis applies because the tail lengths match and it keeps the properties.
          ih hlen' htailSort htailWell htailMem]

-- No level starts with user key `u`, so repeated advances past `u` have finished.
def NoUHead (u : UKey) (ls : Levels) : Prop :=
-- No level in the stack has a non-empty head on `u`.
  ∀ l ∈ ls, ∀ k rest, l = k :: rest → k.user ≠ u

-- Once no level starts with `u`, mapping `dropKey` changes nothing.
theorem noUHead_dropKey_self {u : UKey} {ls : Levels}
-- Assume the stack is sorted, every entry is at least `u`, and no head is on `u`.
    (hs : SortedAll ls) (hm : MemberGEAll u ls) (hn : NoUHead u ls) :
-- The goal is that mapping `dropKey u` over the stack leaves it unchanged.
    ls.map (dropKey u) = ls := by
-- Induct on the stack.
  induction ls with
-- Empty stack: both sides are empty.
  | nil => rfl
-- Stack with head level `l` and tail `rest`.
  | cons l rest ih =>
-- First show no entry of the head level has user key `u`.
    have hno_all : ∀ k ∈ l, k.user ≠ u := by
-- Take an arbitrary entry `k` of the level.
      intro k hk
-- Look at the level's shape: empty or with a head.
      cases hl : l with
-- It cannot be empty, since `k` is a member.
      | nil => simp [hl] at hk
-- It has a head `a` and a tail `as`.
      | cons a as =>
-- The head is not on `u`, since no level head is on `u`.
        have hne : a.user ≠ u := hn l (by simp) a as hl
-- The head level is sorted because the whole stack is.
        have hsort : Sorted (a :: as) := by rw [← hl]; exact hs l (by simp)
-- The head level obeys the lower bound because the whole stack does.
        have hmem : MemberGE u (a :: as) := by rw [← hl]; exact hm l (by simp)
-- `k` is a member of the level in its head-and-tail form.
        have hk_mem : k ∈ a :: as := by rw [← hl]; exact hk
-- The head's user key is at most `k`'s because the level is sorted.
        have hk_ge : UKey.le a.user k.user := by
-- Split `k`'s membership into `k` being the head or lying in the tail.
          rcases List.mem_cons.mp hk_mem with rfl | hrest'
-- If `k` is the head, the head's user key is at most itself.
          · exact UKey.le_refl _
-- Otherwise sortedness gives the head's user key at most `k`'s.
          · exact sorted_head_user_le_of_mem hsort hrest'
-- `u` is at most the head's user key, by the lower bound on the level.
        have ha_ge : UKey.le u a.user := hmem a (by simp)
-- Assume for contradiction that `k`'s user key is `u`.
        intro hku
-- Rewrite `k`'s user key as `u` in the comparison with the head.
        rw [hku] at hk_ge
-- Split the comparison into equality or strict order.
        rcases hk_ge with heq | hlt
-- Equality contradicts the head not being on `u`.
        · exact hne heq
-- The head's user key is below `k`'s, which is `u`; split the lower bound on the head, `u` equal to its user key or below it.
        · rcases ha_ge with hge | hgt
-- If `u` equals the head's user key, that contradicts the head not being on `u`.
          · exact hne hge.symm
-- If `u` is below the head's user key, it cannot also be above it.
          · exact UKey.lt_asymm hlt hgt
-- So dropping `u` leaves the level unchanged.
    have hdrop : dropKey u l = l := dropKey_eq_self_of_no_mem hno_all
-- Apply the induction hypothesis to the tail stack.
    have hrest : rest.map (dropKey u) = rest :=
-- Pass sortedness of the tail levels.
      ih (fun x hx => hs x (by simp [hx]))
-- Pass the lower bound of the tail levels.
         (fun x hx => hm x (by simp [hx]))
-- Pass the property that no tail head is on `u`.
         (fun x hx a as he => hn x (by simp [hx]) a as he)
-- Unfold the map over the head and tail; both stay unchanged.
    rw [List.map_cons, hdrop, hrest]

-- One advance of one level whose head is a version of `u`.
inductive StepU (u : UKey) : Levels → Levels → Prop
-- The step picks a level with head `k` (on `u`) and tail `rest`, splits the stack into `pre` and `post`, and removes the head from that level.
  | mk (pre post : Levels) (k : IKey) (rest : List IKey) (hkey : k.user = u) :
-- The stack changes only by dropping the head `k` from the chosen level.
      StepU u (pre ++ (k :: rest) :: post) (pre ++ rest :: post)

-- An advance past a head version keeps every level sorted.
theorem stepU_sorted {u : UKey} {l l' : Levels} (h : StepU u l l') (hs : SortedAll l) :
-- The goal is that the stack after the advance is still sorted.
    SortedAll l' := by
-- Look at how the advance happened.
  cases h with
-- The advance removed the head `k` from one level `k :: rest`.
  | mk pre post k rest hkey =>
-- Take an arbitrary level `x` of the resulting stack.
    intro x hx
-- Split `x`'s membership between the levels before and after the changed level.
    have hx' := List.mem_append.mp hx
-- `x` is either in the `pre` part or in the changed level or the `post` part.
    rcases hx' with hpre | hrest
-- If `x` is in `pre`, it was sorted in the old stack too.
    · exact hs x (List.mem_append.mpr (Or.inl hpre))
-- Otherwise `x` is either the changed level or in `post`.
    · rcases List.mem_cons.mp hrest with hxeq | hpost
-- If `x` is the changed level `rest`, it is a suffix of the old sorted level `k :: rest`.
      · rw [hxeq]
-- A suffix of a sorted list is sorted, since sortedness is inherited by the tail.
        exact (List.pairwise_cons.mp (hs (k :: rest) (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))).2
-- If `x` is in `post`, it was sorted in the old stack too.
      · exact hs x (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hpost))))

-- An advance past a version of `u` keeps every remaining entry at least `u`.
theorem stepU_memberGE {u : UKey} {l l' : Levels} (h : StepU u l l')
-- Assume every entry of the stack was at least `u`; the goal is the same after the advance.
    (hm : MemberGEAll u l) : MemberGEAll u l' := by
-- Look at how the advance happened.
  cases h with
-- The advance removed the head `k` from one level `k :: rest`.
  | mk pre post k rest hkey =>
-- Take an arbitrary level `x` of the resulting stack.
    intro x hx
-- Split `x`'s membership between the levels before and after the changed level.
    have hx' := List.mem_append.mp hx
-- `x` is either in the `pre` part or in the changed level or the `post` part.
    rcases hx' with hpre | hrest
-- If `x` is in `pre`, the lower bound held for it before.
    · exact hm x (List.mem_append.mpr (Or.inl hpre))
-- Otherwise `x` is either the changed level or in `post`.
    · rcases List.mem_cons.mp hrest with hxeq | hpost
-- If `x` is the changed level `rest`, the lower bound holds because it did for `k :: rest`.
      · rw [hxeq]
-- Dropping the head keeps the lower bound on the remaining entries.
        exact memberGE_tail (hm (k :: rest)
-- The head `k :: rest` is a level of the old stack, so the bound applies to it.
          (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))))
-- If `x` is in `post`, the lower bound held for it before.
      · exact hm x (List.mem_append.mpr (Or.inr (List.mem_cons.mpr (Or.inr hpost))))

-- An advance past a version of `u` leaves the map `dropKey` unchanged.
theorem stepU_dropKey {u : UKey} {l l' : Levels} (h : StepU u l l') :
-- The goal is that mapping `dropKey u` over the stack gives the same result before and after the advance.
    l.map (dropKey u) = l'.map (dropKey u) := by
-- Look at how the advance happened.
  cases h with
-- The advance removed the head `k` from one level `k :: rest`.
  | mk pre post k rest hkey =>
-- Expand the maps over the parts of the stack.
    simp only [List.map_append, List.map_cons]
-- On the changed level, dropping `u` after removing the head `k` equals dropping after keeping it, since `k` is on `u`.
    rw [dropKey_cons_eq hkey]

-- An advance past a version of `u` lowers the count of `u` by exactly one.
theorem stepU_total {u : UKey} {l l' : Levels} (h : StepU u l l') :
-- The goal is that the total before the advance is one more than after.
    totalU u l = totalU u l' + 1 := by
-- Look at how the advance happened.
  cases h with
-- The advance removed the head `k` from one level `k :: rest`.
  | mk pre post k rest hkey =>
-- Prove the equality by a chain of equalities.
    calc
-- Start from the total of the stack before the advance.
      totalU u (pre ++ (k :: rest) :: post)
-- Split the total into the prefix, the changed level, and the suffix.
          = totalU u pre + (countU u (k :: rest) + totalU u post) := by
-- Split the sums using the append and cons facts for the total.
              rw [totalU_append, totalU_cons]
-- The head `k` contributes one to the changed level's count.
      _ = totalU u pre + ((countU u rest + 1) + totalU u post) := by
-- Count the head as one plus the tail's count.
              rw [countU_cons_eq hkey]
-- Regroup the arithmetic: the one is pulled out to the right.
      _ = (totalU u pre + (countU u rest + totalU u post)) + 1 := by omega
-- Put the total back over the stack after the advance.
      _ = totalU u (pre ++ rest :: post) + 1 := by
-- Split the new stack's total into the same three parts, so that both sides are the same sum.
              rw [totalU_append, totalU_cons]

-- If versions of `u` remain, some advance on a `u`-headed level is possible.
theorem exists_stepU_of_pos {u : UKey} {ls : Levels}
-- Assume the stack is sorted, every entry is at least `u`, and the total count of `u` is positive.
    (hs : SortedAll ls) (hm : MemberGEAll u ls) (hpos : 0 < totalU u ls) :
-- The goal is to find a next stack reachable by one advance.
    ∃ ls', StepU u ls ls' := by
-- Get a level `l` in the stack whose head `k` has user key `u`.
  obtain ⟨l, hl, k, rest, he, hk⟩ := exists_u_head_of_pos hs hm hpos
-- Split the stack around `l`: the levels `pre` before it, then `l`, then the levels `post` after it.
  obtain ⟨pre, post, hdecomp⟩ := List.mem_iff_append.mp hl
-- Rewrite with the fact that the level is `k :: rest`.
  rw [he] at hdecomp
-- Rewrite the stack in its split form.
  rw [hdecomp]
-- Take the stack with the head `k` removed from that level as the next stack.
  exact ⟨pre ++ rest :: post, StepU.mk pre post k rest hk⟩

-- A run of zero or more `StepU` advances.
inductive Steps (u : UKey) : Levels → Levels → Prop
-- An empty run leaves the stack unchanged.
  | refl {ls : Levels} : Steps u ls ls
-- A step followed by a shorter run advances through the whole run.
  | head {a b c : Levels} : StepU u a b → Steps u b c → Steps u a c

-- Every advance in a run preserves sortedness.
theorem steps_sorted {u : UKey} {a b : Levels} (h : Steps u a b)
-- Assume the starting stack is sorted; the goal is the ending stack sorted.
    (hs : SortedAll a) : SortedAll b := by
-- Induct on the run.
  induction h with
-- Zero steps: the stack is unchanged.
  | refl => exact hs
-- One step plus a rest: the step keeps sortedness, then the induction hypothesis handles the rest.
  | head hstep _ ih => exact ih (stepU_sorted hstep hs)

-- Every advance in a run preserves the lower bound on user keys.
theorem steps_memberGE {u : UKey} {a b : Levels} (h : Steps u a b)
-- Assume every entry starts at least `u`; the goal is the same after the run.
    (hm : MemberGEAll u a) : MemberGEAll u b := by
-- Induct on the run.
  induction h with
-- Zero steps: nothing changes.
  | refl => exact hm
-- One step plus a rest: the step keeps the bound, then the induction hypothesis handles the rest.
  | head hstep _ ih => exact ih (stepU_memberGE hstep hm)

-- Every advance in a run leaves the map `dropKey` unchanged.
theorem steps_dropKey {u : UKey} {a b : Levels} (h : Steps u a b) :
-- The goal is that the mapped stacks before and after the run are equal.
    a.map (dropKey u) = b.map (dropKey u) := by
-- Induct on the run.
  induction h with
-- Zero steps: both sides are the same stack.
  | refl => rfl
-- One step plus a rest: the step leaves the map unchanged, then the induction hypothesis finishes.
  | head hstep _ ih => exact (stepU_dropKey hstep).trans ih

-- From any sorted stack above `u`, repeated advances end with no `u` head.
theorem exists_steps_noUHead {u : UKey} :
-- The proof is by strong induction on the number of `u` versions remaining.
    ∀ (n : Nat) {ls : Levels}, totalU u ls = n →
-- Assume the stack is sorted and every entry is at least `u`.
      SortedAll ls → MemberGEAll u ls →
-- The goal is that some run of advances ends with no head on `u`.
      ∃ ls', Steps u ls ls' ∧ NoUHead u ls' := by
-- Name the count `n` for the strong induction.
  intro n
-- Induct strongly on `n`.
  induction n using Nat.strongRecOn with
-- The induction step for a measure `n`: the hypothesis is available for smaller measures.
  | ind n ih =>
-- Name the stack and the hypotheses.
    intro ls hn hs hm
-- Split on whether any version of `u` remains in the stack.
    by_cases hpos : 0 < totalU u ls
-- If one does, a single advance is possible.
    · obtain ⟨ls', hstep⟩ := exists_stepU_of_pos hs hm hpos
-- Sortedness survives that advance.
      have hs' : SortedAll ls' := stepU_sorted hstep hs
-- The lower bound survives that advance.
      have hm' : MemberGEAll u ls' := stepU_memberGE hstep hm
-- That advance lowers the total by one, so it is smaller than `n`.
      have hlt : totalU u ls' < n := by
-- The count lemma says the total drops by exactly one.
        have htot := stepU_total hstep
-- Arithmetic: subtracting one leaves a strictly smaller number.
        omega
-- The induction hypothesis asks for the new stack's total as a number: it is `totalU u ls'` itself, so `rfl` proves it.
      have htot' : totalU u ls' = totalU u ls' := rfl
-- Apply the induction hypothesis to the new, smaller stack.
      obtain ⟨ls'', hsteps, hno⟩ := ih (totalU u ls') hlt htot' hs' hm'
-- Prepend the first advance to the run the induction hypothesis gives.
      exact ⟨ls'', Steps.head hstep hsteps, hno⟩
-- If no version remains, take the empty run and check no head is on `u`.
    · refine ⟨ls, Steps.refl, ?_⟩
-- Take any level `l` of the stack with head `k` and tail `rest`, and suppose `k` is on `u`, to refute it.
      intro l hl k rest he hk
-- In this branch the total is not positive (`¬ 0 < totalU u ls`), so as a natural number it is zero.
      have hzero : totalU u ls = 0 := by omega
-- Prove for any stack that, if its total is zero, each of its levels holds no version of `u`.
      have hcounts_aux : ∀ (ts : Levels), totalU u ts = 0 → ∀ x ∈ ts, countU u x = 0 := by
-- Name the stack `ts`.
        intro ts
-- Prove it by induction on the stack.
        induction ts with
-- Empty stack: no member exists, so the claim is vacuous.
        | nil => intro _ _ hx; exact False.elim (List.not_mem_nil hx)
-- A non-empty stack with head `y` and tail `ys`.
        | cons y ys ihy =>
-- Name the zero total, the stack member, and its membership.
          intro hz x hx
-- Split the membership into the head or the tail.
          simp only [List.mem_cons] at hx
-- Rewrite the zero total as a sum with the head level's count.
          rw [totalU_cons] at hz
-- Split the membership of `x` into the head level or the tail stack.
          rcases hx with rfl | hx
-- If `x` is the head level, its count must be zero by arithmetic.
          · omega
-- If `x` is in the tail, the tail's total is zero too by arithmetic.
          · have hyz : totalU u ys = 0 := by omega
-- The induction hypothesis on the tail then gives zero for `x`.
            exact ihy hyz x hx
-- Apply this zero-count fact to the stack.
      have hcounts := hcounts_aux ls hzero
-- The level `l` holding the member has count zero.
      have hcountl : countU u l = 0 := hcounts l hl
-- A zero count means no member, so `k` cannot have user key `u`.
      exact countU_eq_zero_no_mem hcountl k (by rw [he]; simp) hk

-- Both outcomes (skipping all levels, or taking repeated advances) reach the same stack.
-- Both reach exactly the levels with every version of `u` removed.
-- That is the content of the skip laws below.
/-! ## The two skip laws -/
-- The skip result equals every completed run of advances.
theorem skip_lands_where_advances {u : UKey} (kinds : List Bool) {ls ls' : Levels}
-- Assume the level kinds and the stack have the same length.
    (hlen : kinds.length = ls.length)
-- Assume the stack is sorted, well formed, and every entry is at least `u`.
    (hs : SortedAll ls) (hw : WellFormedAll ls) (hm : MemberGEAll u ls)
-- Assume the stack reaches `ls'` by a run of advances ending with no head on `u`.
    (hsteps : Steps u ls ls') (hn : NoUHead u ls') :
-- The goal is that skipping and the run's endpoint are equal.
    skipAll u kinds ls = ls' := by
-- Sortedness survives the advance run.
  have hs' : SortedAll ls' := steps_sorted hsteps hs
-- The lower bound survives the advance run.
  have hm' : MemberGEAll u ls' := steps_memberGE hsteps hm
-- The `dropKey` image is unchanged by the advance run.
  have hmap : ls.map (dropKey u) = ls'.map (dropKey u) := steps_dropKey hsteps
-- Once no head is on `u`, `dropKey` changes nothing.
  have hself : ls'.map (dropKey u) = ls' := noUHead_dropKey_self hs' hm' hn
-- The skip is exactly mapping `dropKey` over the stack, by the earlier lemma.
  have hskip : skipAll u kinds ls = ls.map (dropKey u) :=
-- So use the lemma that skipping equals the mapped stack.
    skipAll_dropKey kinds hlen hs hw hm
-- All three facts combine to show the skip equals the endpoint.
  rw [hskip, hmap, hself]

-- The endpoint of skipping past `u` is unique, whichever minimal head is advanced.
-- Any two completed runs of advances from one stack end at the same stack.
-- That endpoint is unique.
theorem skip_unique_after_advances {u : UKey} (kinds : List Bool) {ls a b : Levels}
-- Assume the level kinds and the stack have the same length.
    (hlen : kinds.length = ls.length)
-- Assume the stack is sorted, well formed, and every entry is at least `u`.
    (hs : SortedAll ls) (hw : WellFormedAll ls) (hm : MemberGEAll u ls)
-- Assume `a` is an endpoint of a run of advances ending with no head on `u`.
    (ha : Steps u ls a) (hna : NoUHead u a)
-- And `b` is another such endpoint.
    (hb : Steps u ls b) (hnb : NoUHead u b) :
-- The goal is that `a` and `b` are equal.
    a = b := by
-- The skip result equals `a` by the previous theorem.
  have h1 := skip_lands_where_advances kinds hlen hs hw hm ha hna
-- The skip result also equals `b`.
  have h2 := skip_lands_where_advances kinds hlen hs hw hm hb hnb
-- So `a` equals `b` through the skip result.
  exact h1.symm.trans h2

-- The probe ordering: the probe is above keys on `u` and below keys with a greater user key.
-- This is the first of the two laws the skip rests on.
-- The probe sits above keys with user key at most `u`.
theorem probe_ordering {u : UKey} {k : IKey} (hk : WellFormed k) :
-- The goal is the equivalence: `k` is below the probe iff its user key is `u` or smaller than `u`.
    k.lt (probe u) ↔ k.user = u ∨ k.user < u := by
-- Prove the two directions of the equivalence.
  constructor
-- Forward direction: assume `k` is below the probe.
  · intro h
-- Compare `k`'s user key with `u` in the three possible ways.
    rcases ukey_trichotomy k.user u with hlt | heq | hgt
-- If `k`'s user key is smaller, the right side holds.
    · exact Or.inr hlt
-- If they are equal, the right side holds.
    · exact Or.inl heq
-- If `k`'s user key is greater, reach a contradiction.
    · exfalso
-- But a greater user key sorts above the probe, contradicting `k` below the probe.
      exact IKey.lt_asymm h (probe_lt_key_of_user_lt hgt)
-- Backward direction: split the right side into equality or smaller.
  · rintro (heq | hlt)
-- If equal, the well-formedness lemma puts `k` below its own probe.
    · exact key_lt_own_probe hk heq
-- If smaller, `k`'s user key puts it below the probe directly.
    · exact Or.inl hlt

-- The probe sits below every key with a strictly greater user key.
theorem probe_below_greater {u : UKey} {k : IKey} (h : u < k.user) :
-- A greater user key already makes the internal-key comparison hold.
    (probe u).lt k := probe_lt_key_of_user_lt h

-- Promise: some run of advances gets past every version of `u`, and skipping lands on the stack where it ends.
theorem skip_lands_after_repeated_advances {u : UKey} (kinds : List Bool)
-- Assume the level kinds and the stack have the same length.
    {ls : Levels} (hlen : kinds.length = ls.length)
-- Assume the stack is sorted, well formed, and every entry is at least `u`.
    (hs : SortedAll ls) (hw : WellFormedAll ls) (hm : MemberGEAll u ls) :
-- The goal is to find a stack reachable by advances, with no head on `u`, equal to the skip result.
    ∃ ls', Steps u ls ls' ∧ NoUHead u ls' ∧ skipAll u kinds ls = ls' := by
-- Repeated advances always end with no `u` head.
  obtain ⟨ls', hsteps, hno⟩ := exists_steps_noUHead (totalU u ls) rfl hs hm
-- The skip result equals that endpoint, by the skip law.
  have hskip := skip_lands_where_advances kinds hlen hs hw hm hsteps hno
-- Return the endpoint, the run, the no-head condition, and the equality.
  exact ⟨ls', hsteps, hno, hskip⟩

-- Leave the IteratorSkipVersions namespace.
end Regolith.IteratorSkipVersions
