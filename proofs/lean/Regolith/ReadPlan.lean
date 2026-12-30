/-!
# A level's read plan

The story, in plain words.

A level of the engine is a row of tables in key order. A table can hold
values, range deletes ("everything from a up to e is gone"), or both. A scan
does not want to look at every table of the row each time it opens. So the
engine keeps two short lists per level, the read plan (`LevelPlan` in
`src/engine/manifest.rs`): the tables that hold values, and the tables that
hold range deletes.

What must never happen: a scan over the two short lists answers something else
than a scan over the whole row. There is one trap. A table that holds range
deletes alone may end on the very key the next table begins with. A walk that
looks for "the last key at or before k" would stop at that table, find no
value in it, and miss the key next door. The plan keeps such tables out of the
list the walk searches.

What is proved here:

1. `points_strict`: in the list of tables with values, every table ends below
   where the next one begins, although the whole row may touch at a key.
2. `points_hold_every_value`: that list holds every value of the row.
3. `tombstones_eq`: asking only the tables with range deletes whose range holds
   the key gives the same newest range delete as asking every table
   (`ScanTombstones::max_covering_seq` in `src/engine/scan_tombstones.rs`).
4. `seek_for_prev_eq`: the backward seek over the list finds the greatest key at
   or before the target in the whole row (`LevelConcatIter::seek_for_prev` in
   `src/engine/iterator.rs`).
-/

-- Everything below lives in `Regolith.ReadPlan`.
namespace Regolith.ReadPlan

/-- A range delete: it removes the keys from `start` up to, not including,
`stop`, as of sequence `seq`. -/
structure Delete where
  /-- The first key it removes. -/
  start : Nat
  /-- The first key after the ones it removes. -/
  stop : Nat
  /-- The sequence it was written at. -/
  seq : Nat

/-- A table of a level: its recorded key range, its keys, its range deletes. -/
structure Table where
  /-- The least key of its range. -/
  lo : Nat
  /-- The greatest key of its range. -/
  hi : Nat
  /-- The keys it holds a value for. -/
  keys : List Nat
  /-- The range deletes it holds. -/
  dels : List Delete

/-- The table holds a value: its entry count is above zero. -/
def hasPoints (t : Table) : Bool := decide (0 < t.keys.length)

/-- The table holds a range delete. -/
def hasDeletes (t : Table) : Bool := !t.dels.isEmpty

/-- Whether `k` is inside the table's recorded range. -/
def holds (k : Nat) (t : Table) : Bool := decide (t.lo ≤ k ∧ k ≤ t.hi)

/-- A level is a sorted run. Every key and every range delete of a table lies in
the table's range. A table ends at or before the next one's begin, and strictly
before it when both hold values: a table with values ends on its last key, and
one key's values are never split over two tables. -/
def Run (T : List Table) : Prop :=
  -- What a table holds lies in its range,
  (∀ t ∈ T, (∀ k ∈ t.keys, t.lo ≤ k ∧ k ≤ t.hi) ∧
    -- and so does every key one of its deletes removes.
    ∀ d ∈ t.dels, ∀ k, d.start ≤ k → k < d.stop → t.lo ≤ k ∧ k ≤ t.hi) ∧
  -- Of two tables the earlier ends at or before the later one's begin,
  T.Pairwise (fun t u => t.hi ≤ u.lo ∧
    -- and strictly before it when both hold values.
    (hasPoints t = true → hasPoints u = true → t.hi < u.lo))

/-- The plan's list of tables with values. -/
def points (T : List Table) : List Table := T.filter hasPoints

/-- The plan's list of tables with range deletes. -/
def deletes (T : List Table) : List Table := T.filter hasDeletes

/-- **`points_strict`.** In the plan's list of tables with values, every table
ends below where each later one begins. -/
theorem points_strict {T : List Table} (hT : Run T) :
    -- The statement: strictly ordered, pair by pair.
    (points T).Pairwise (fun t u => t.hi < u.lo) := by
  -- The list keeps the order of the row, and both tables of a pair passed the
  -- filter, so both hold values and the strict half of `Run` applies.
  refine List.Pairwise.imp_of_mem ?_ (hT.2.filter hasPoints)
  -- Take such a pair and what `Run` says of it.
  intro t u ht hu h
  -- Use that both hold values.
  exact h.2 (List.mem_filter.mp ht).2 (List.mem_filter.mp hu).2

/-- **`points_hold_every_value`.** Leaving out the tables without values leaves
out no value: read in order, the keys are the same. -/
theorem points_hold_every_value (T : List Table) :
    -- The statement: the keys of the plan's list are the keys of the row.
    (points T).flatMap Table.keys = T.flatMap Table.keys := by
  -- Induction on the row.
  induction T with
  -- No tables, no keys.
  | nil => rfl
  -- A first table `t`, then `rest`.
  | cons t rest ih =>
    -- Look at the keys of `t`.
    cases hk : t.keys with
    -- None: the filter drops `t`, which adds nothing.
    | nil => simpa [points, hasPoints, hk] using ih
    -- Some: the filter keeps `t`, and the rest agrees by induction.
    | cons a as => simpa [points, hasPoints, hk] using ih

/-- The newest of the range deletes `ds` that covers `k` and that a reader at
snapshot `snap` may see, 0 when there is none. -/
def newest (ds : List Delete) (k snap : Nat) : Nat :=
  -- Take the largest sequence among those that apply.
  ds.foldr (fun d best => if d.start ≤ k ∧ k < d.stop ∧ d.seq ≤ snap then max d.seq best else best) 0

/-- The newest covering range delete of a list of tables: each table answers for
itself and the largest answer wins. -/
def newestOf (T : List Table) (k snap : Nat) : Nat :=
  -- Fold the tables' answers with `max`.
  T.foldr (fun t best => max (newest t.dels k snap) best) 0

/-- No delete of `ds` covers `k`: the answer is 0. -/
theorem newest_zero {ds : List Delete} {k snap : Nat}
    -- (when none of them covers `k`)
    (h : ∀ d ∈ ds, ¬(d.start ≤ k ∧ k < d.stop)) :
    -- The statement: the answer is 0.
    newest ds k snap = 0 := by
  -- Induction on the deletes.
  induction ds with
  -- None: 0 by definition.
  | nil => rfl
  -- A first delete `d`, then `rest`.
  | cons d rest ih =>
    -- `d` does not cover `k`,
    have hd := h d (List.mem_cons_self ..)
    -- and neither does any of the rest.
    have hr := ih (fun e he => h e (List.mem_cons_of_mem _ he))
    -- So `d` is passed over and the rest answers 0.
    have hn : ¬(d.start ≤ k ∧ k < d.stop ∧ d.seq ≤ snap) := fun c => hd ⟨c.1, c.2.1⟩
    -- Unfold one step.
    simpa [newest, hn] using hr

/-- Leaving out tables that answer 0 changes no answer. -/
theorem newestOf_filter (keep : Table → Bool) (k snap : Nat) (T : List Table)
    -- (when every table left out answers 0)
    (h : ∀ t ∈ T, keep t = false → newest t.dels k snap = 0) :
    -- The statement: the kept tables answer what all of them answer.
    newestOf (T.filter keep) k snap = newestOf T k snap := by
  -- Induction on the tables.
  induction T with
  -- No tables: both are 0.
  | nil => rfl
  -- A first table `t`, then `rest`.
  | cons t rest ih =>
    -- The rest agrees by induction.
    have hr := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    -- Is `t` kept?
    cases hk : keep t with
    -- Yes: it answers on both sides.
    | true => simp only [List.filter_cons, hk, ite_true, newestOf, List.foldr_cons] at hr ⊢; rw [hr]
    -- No: it answers 0, which `max` ignores.
    | false =>
      -- its answer,
      have h0 := h t (List.mem_cons_self ..) hk
      -- and so the fold is the rest's fold.
      simp only [List.filter_cons, hk, newestOf, List.foldr_cons, h0, Nat.zero_max] at hr ⊢
      -- which is what induction gave.
      simpa using hr

/-- **`tombstones_eq`.** Asking only the plan's tables with range deletes, and of
those only the ones whose range holds `k`, finds the same newest covering range
delete as asking every table of the row. -/
theorem tombstones_eq {T : List Table} (hT : Run T) (k snap : Nat) :
    -- The statement: both answers are the same.
    newestOf ((deletes T).filter (holds k)) k snap = newestOf T k snap := by
  -- First: leaving out tables whose range does not hold `k` changes nothing,
  have h1 : newestOf ((deletes T).filter (holds k)) k snap = newestOf (deletes T) k snap := by
    -- because a delete only removes keys inside its table's range.
    refine newestOf_filter (holds k) k snap _ (fun t ht hk => newest_zero (fun d hd hc => ?_))
    -- The table is one of the row,
    have hr := (hT.1 t (List.mem_filter.mp ht).1).2 d hd k hc.1 hc.2
    -- so its range would hold `k`, which it does not.
    simp [holds, hr.1, hr.2] at hk
  -- Second: leaving out tables with no delete changes nothing,
  have h2 : newestOf (deletes T) k snap = newestOf T k snap := by
    -- because such a table answers 0.
    refine newestOf_filter hasDeletes k snap _ (fun t _ hk => ?_)
    -- Its list of deletes is empty.
    have he : t.dels = [] := by simpa [hasDeletes] using hk
    -- An empty list answers 0.
    simp [he, newest]
  -- Together.
  exact h1.trans h2

/-- The larger of two answers, where `none` means "found nothing". -/
def later : Option Nat → Option Nat → Option Nat
  -- Nothing on the left: the right one.
  | none, b => b
  -- Nothing on the right: the left one.
  | some a, none => some a
  -- Both: the larger.
  | some a, some b => some (max a b)

/-- The greatest key of `ks` at or before `k`. -/
def prevIn : List Nat → Nat → Option Nat
  -- No keys: nothing.
  | [], _ => none
  -- A first key counts when it is at or before `k`.
  | a :: rest, k => later (if a ≤ k then some a else none) (prevIn rest k)

/-- What `prevIn` finds is one of the keys. -/
theorem prevIn_mem {ks : List Nat} {k x : Nat} (h : prevIn ks k = some x) : x ∈ ks := by
  -- Induction on the keys, for any found `x`.
  induction ks generalizing x with
  -- No keys: nothing is found.
  | nil => simp [prevIn] at h
  -- A first key `a`, then `rest`.
  | cons a rest ih =>
    -- Look at whether `a` counts and at what the rest finds.
    by_cases ha : a ≤ k <;> cases hr : prevIn rest k with
    -- The rest finds nothing: then `x` is `a`, or nothing is found at all.
    | none => simp [prevIn, ha, hr, later] at h <;> simp [h]
    -- The rest finds `y`: `x` is `y`, or the larger of `a` and `y`.
    | some y =>
      -- `y` is one of the rest,
      have hy := ih hr
      -- unfold what was found,
      simp [prevIn, ha, hr, later] at h
      -- and look at which of the two is larger.
      first
        -- `a` counts: the larger of `a` and `y` is one of the two.
        | (rcases Nat.le_total a y with c | c
           · rw [Nat.max_eq_right c] at h; subst h; exact List.mem_cons_of_mem _ hy
           · rw [Nat.max_eq_left c] at h; subst h; exact List.mem_cons_self ..)
        -- `a` does not count: `x` is `y`.
        | (subst h; exact List.mem_cons_of_mem _ hy)

/-- When every key is after `k`, nothing is found. -/
theorem prevIn_none {ks : List Nat} {k : Nat} (h : ∀ a ∈ ks, k < a) : prevIn ks k = none := by
  -- Suppose something was found: it is one of the keys, and at or before `k`.
  induction ks with
  -- No keys: nothing.
  | nil => rfl
  -- A first key `a`, then `rest`.
  | cons a rest ih =>
    -- `a` is after `k`,
    have ha : ¬a ≤ k := Nat.not_le.mpr (h a (List.mem_cons_self ..))
    -- and so are the others.
    simp [prevIn, ha, later, ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- `later` does not care how three answers are grouped. -/
theorem later_assoc (a b c : Option Nat) : later (later a b) c = later a (later b c) := by
  -- Every answer is there or not; the only real case is `max`.
  cases a <;> cases b <;> cases c <;> simp [later, Nat.max_assoc]

/-- Over two lists in a row the answer is the larger of the two answers. -/
theorem prevIn_append (as bs : List Nat) (k : Nat) :
    -- The statement: search each part, keep the larger find.
    prevIn (as ++ bs) k = later (prevIn as k) (prevIn bs k) := by
  -- Induction on the first list.
  induction as with
  -- Empty: only the second list is searched.
  | nil => simp [prevIn, later]
  -- A first key, then the rest: regroup.
  | cons a rest ih => simp [prevIn, ih, later_assoc]

/-- The backward seek over a list of tables. It starts at the first table that
ends at or after `k`, or at the last table, and walks back until a table holds a
key at or before `k`. -/
def walk : List Table → Nat → Option Nat
  -- No tables: nothing.
  | [], _ => none
  -- A first table `t`, then `rest`.
  | t :: rest, k =>
    -- Does `t` end before `k`?
    if t.hi < k then
      -- Yes: the walk starts further on, and comes back to `t` when it finds nothing.
      match walk rest k with
      -- Found further on.
      | some x => some x
      -- Not found: `t` is asked.
      | none => prevIn t.keys k
    -- No: the walk starts at `t`, the first table ending at or after `k`.
    else prevIn t.keys k

/-- Over tables that end strictly before the next begins, the walk finds the
greatest key at or before `k`. -/
theorem walk_eq {P : List Table} {k : Nat}
    -- (every key lies in its table's range, and there is a key at or before the end)
    (hin : ∀ t ∈ P, ∀ a ∈ t.keys, t.lo ≤ a ∧ a ≤ t.hi)
    -- (and the tables are strictly ordered)
    (hlt : P.Pairwise (fun t u => t.hi < u.lo)) :
    -- The statement: the walk finds what a search of every key finds.
    walk P k = prevIn (P.flatMap Table.keys) k := by
  -- Induction on the tables.
  induction P with
  -- No tables: both find nothing.
  | nil => rfl
  -- A first table `t`, then `rest`.
  | cons t rest ih =>
    -- `t` ends before every later table begins, and the rest is ordered too.
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hlt
    -- The rest agrees by induction.
    have hr := ih (fun u hu => hin u (List.mem_cons_of_mem _ hu)) htail
    -- Every key of the rest is after the end of `t`.
    have hafter : ∀ a ∈ rest.flatMap Table.keys, t.hi < a := by
      -- Take such a key and its table,
      intro a ha
      -- by the definition of the joined list,
      obtain ⟨u, hu, hau⟩ := List.mem_flatMap.mp ha
      -- and chain the two bounds.
      exact Nat.lt_of_lt_of_le (hhead u hu) (hin u (List.mem_cons_of_mem _ hu) a hau).1
    -- Split the search of every key into `t` and the rest.
    rw [List.flatMap_cons, prevIn_append]
    -- Does `t` end before `k`?
    by_cases hk : t.hi < k
    -- Yes: the walk looks further on first.
    · -- What does the rest find?
      -- Split on the answer.
      cases hf : prevIn (rest.flatMap Table.keys) k with
      -- Nothing: both answer what `t` holds.
      | none => cases hp : prevIn t.keys k <;> simp [walk, hk, hr, hf, hp, later]
      -- A key `x`: it is after every key of `t`, so it is the larger one.
      | some x =>
        -- `x` is after the end of `t`.
        have hx := hafter x (prevIn_mem hf)
        -- What does `t` find?
        cases hp : prevIn t.keys k with
        -- Nothing: `x` stands alone.
        | none => simp [walk, hk, hr, hf, later]
        -- A key `y` of `t`, at or before the end of `t`, so before `x`.
        | some y =>
          -- the bound on `y`,
          have hy := (hin t (List.mem_cons_self ..) y (prevIn_mem hp)).2
          -- so `x` is the larger of the two.
          have hm : max y x = x := Nat.max_eq_right (by omega)
          -- Both sides answer `x`.
          simp [walk, hk, hr, hf, later, hm]
    -- No: every key of the rest is after `k`, so only `t` can answer.
    · -- The rest finds nothing,
      -- `none`, by the lemma for keys that are all after `k`.
      have hn : prevIn (rest.flatMap Table.keys) k = none :=
        -- because its keys are after the end of `t`, which is at or after `k`.
        prevIn_none (fun a ha => by have := hafter a ha; omega)
      -- and both sides answer what `t` holds.
      cases hp : prevIn t.keys k <;> simp [walk, hk, hn, hp, later]

/-- **`seek_for_prev_eq`.** The backward seek over the plan's list of tables with
values finds the greatest key at or before `k` of the whole row, also when a
table of range deletes alone ends on that very key. -/
theorem seek_for_prev_eq {T : List Table} (hT : Run T) (k : Nat) :
    -- The statement: the walk over the plan is a search of the whole row.
    walk (points T) k = prevIn (T.flatMap Table.keys) k := by
  -- The plan's list holds every value of the row,
  rw [← points_hold_every_value T]
  -- and is strictly ordered, so the walk over it is right.
  exact walk_eq (fun t ht => (hT.1 t (List.mem_filter.mp ht).1).1) (points_strict hT)

/-- The trap is real: over the row itself the walk can miss a key. A table of
range deletes alone ends on key 5, and the next table holds 5. -/
theorem walk_over_the_row_misses :
    -- The statement: such a row exists, and the walk over it answers wrongly.
    ∃ T k, Run T ∧ walk T k ≠ prevIn (T.flatMap Table.keys) k := by
  -- The two tables, and the key 5.
  refine ⟨[⟨3, 5, [], [⟨3, 5, 9⟩]⟩, ⟨5, 7, [5, 7], []⟩], 5, ⟨?_, ?_⟩, by decide⟩
  -- What they hold lies in their ranges,
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    -- by arithmetic.
    refine ⟨⟨by simp, fun k h1 h2 => ⟨h1, Nat.le_of_lt h2⟩⟩, ⟨by simp, by simp⟩⟩
  -- and they touch at 5, which is allowed since the first holds no value.
  · simp [hasPoints]

-- The end of this file's names.
end Regolith.ReadPlan
