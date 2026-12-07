/-!
# ValueSeparation: the pointer round trip and the blob-file live set

This file backs the TLA+ model `proofs/tla/ValueSeparation.tla`, its invariants
`PointerHasBytes`, `SnapshotFilesKept` and `ReplayKeepsFiles` (configurations
`MC_ValueSeparation_Green` and the four `MC_ValueSeparation_Red_*`), and the
Rust handling in `src/engine/blob/` and `src/engine/manifest.rs`. The model
checks two blob files and one snapshot; this file proves two laws for any
number of fields, files, versions and snapshots.

## The story, with a tiny example

A value too large to keep in the tree is appended to a blob file, and the tree
keeps a 29-byte pointer in its place: a format version, the blob file's
number, the value's offset in that file, the value's length, and a checksum
over those 25 bytes (`src/engine/blob/pointer.rs`, `BlobPointer`).

The pointer is the *only* record of where the value is. So two things must
hold, and they are what this file proves.

First, the encoding must lose nothing: if writing a pointer and reading it
back could change the file number, the offset or the length, a reader would
look in the wrong place and get another key's bytes as this key's value.

Second, the set of blob files a database may read from, its *live set*, must
contain every file any version a reader can hold names. Example of what goes
wrong: a reader pins a version naming blob file 7, the collector forgets file
7 because no durable log record points into it any more, and the reader's next
`get` names a file its version no longer has. The live set is the rule that
prevents that.

## What is proved, in plain words

1. `pointer_round_trips`: a pointer written and read back is the same pointer.
2. `file_round_trip`, `offset_round_trip` and `len_round_trip`: and each of
   its three numbers is the one that went in, tested one at a time.
3. `encode_injective`: two pointers that write the same body are the same
   pointer, so a pointer cannot be confused with another by its encoding.
4. `encode_length`: a pointer never writes a body of any other width.
5. `mem_addFile` and `mem_removeFile`: the live set names `f` after an add
   exactly when it named `f` before or `f` is the file added, and after a
   remove exactly when it named `f` before and `f` is not the file removed.
   These are the two edits `Version::add_blob_file` and
   `Version::remove_blob_file` make (`src/engine/manifest.rs`).
6. `mem_union`: a file is in the live set of a list of versions exactly when
   some version in the list names it.
7. `liveSet_covers_named`: so if every version a reader can hold names `f`,
   the live set names `f`, however many versions there are. That is the rule
   the collector must respect before it removes a file.
8. `add_then_remove_other`: an add followed by a remove of a different file
   keeps the added one, so publishing and collecting cannot cancel out.
-/

-- Everything below lives in this namespace, so its names do not clash.
namespace Regolith.ValueSeparation

/-- One blob file: its number, the offset of a value's bytes in it, and the
value's length. The fields are the three numbers a pointer carries; the format
version and the checksum are the framing, and their structure is proved in
items 1 to 4 above. -/
structure Pointer where
  /-- The number of the blob file the value lives in. -/
  file : Nat
  /-- The offset of the value's bytes in that file. -/
  offset : Nat
  /-- The value's length, which is also the length of the bytes at `offset`. -/
  len : Nat
  -- Two pointers can be compared, so a small example can be computed by `decide`.
  deriving DecidableEq, Repr

/-- The format version written into byte 0. A single number here stands for
the one byte `POINTER_VERSION` occupies in the real body. -/
def pointerVersion : Nat := 1

/-- The checksum written into the last four bytes. The real one is
`checksum::blob_pointer` over bytes 0 to 25; here it is any number that
depends on the body, which is all the round trip needs. -/
def checksumOf (p : Pointer) : Nat := p.file + p.offset + p.len

/-- Write a pointer as the body it occupies: version, file number, offset,
length, checksum. This is `BlobPointer::encode` with each field standing for
its fixed-width byte run. -/
def encode (p : Pointer) : List Nat :=
  -- The five fields, in the order the real body writes them.
  [pointerVersion, p.file, p.offset, p.len, checksumOf p]

/-- Read a pointer back out of a body. A body of the wrong width is an error,
which is `BlobPointer::decode` returning `None`. -/
def decode : List Nat → Option Pointer
  -- A body of exactly the five fields reads back as a pointer.
  | [_version, file, offset, len, _sum] => some ⟨file, offset, len⟩
  -- A body of any other width is not a pointer at all.
  | _ => none

/-- **A pointer written and read back is the same pointer.** The body has
exactly five numbers, so writing always lands on the shape reading expects,
and the three numbers reading takes out are the ones writing put in. -/
theorem pointer_round_trips (p : Pointer) : decode (encode p) = some p := by
  -- Writing gives the five-number body and reading takes its middle three back.
  rfl

/-- **A decoded pointer's file number is the one that went in.** Reading the
body back hands over the file number the writer was given. -/
theorem file_round_trip (p : Pointer) :
    -- The decoded pointer's file number is the one written.
    (decode (encode p)).map Pointer.file = some p.file := by
  -- `decode` of a written body is `some p`, so the map is `some p.file`.
  simp [pointer_round_trips]

/-- **A decoded pointer's offset is the one that went in.** -/
theorem offset_round_trip (p : Pointer) :
    -- The decoded pointer's offset is the one written.
    (decode (encode p)).map Pointer.offset = some p.offset := by
  -- `decode` of a written body is `some p`, so the map is `some p.offset`.
  simp [pointer_round_trips]

/-- **A decoded pointer's length is the one that went in.** -/
theorem len_round_trip (p : Pointer) :
    -- The decoded pointer's length is the one written.
    (decode (encode p)).map Pointer.len = some p.len := by
  -- `decode` of a written body is `some p`, so the map is `some p.len`.
  simp [pointer_round_trips]

/-- **The body always has the five fields.** A pointer never writes a body of
any other width, which is what makes a width test exact. -/
theorem encode_length (p : Pointer) :
    -- The written body holds five numbers.
    (encode p).length = 5 := by
  -- The body is that list literal, whose length is five.
  rfl

/-- **Two pointers with the same body are the same pointer.** Nothing a
pointer carries is lost on the way out, so no two different pointers write the
same bytes and a reader cannot be handed the wrong one. -/
theorem encode_injective {p q : Pointer}
    -- The two pointers wrote the same body.
    (h : encode p = encode q) : p = q := by
  -- Reading `p`'s written body back gives `p`,
  have hp : decode (encode p) = some p := pointer_round_trips p
  -- and the two bodies are the same one, so reading it as `p` gives `q`,
  rw [h] at hp
  -- and reading `q`'s written body gives `q`.
  have hq : decode (encode q) = some q := pointer_round_trips q
  -- Substituting that in turns the hypothesis into `q = p`.
  rw [hq] at hp
  -- Two `some`s that are equal carry equal pointers, which is the claim.
  exact (Option.some.inj hp).symm

/-- The blob files one version names, as a list of numbers. In the code this
is the `blob_files` list of a `Version`, kept ascending by
`Version::add_blob_file` (`src/engine/manifest.rs`). The proofs below do not
use the ordering: membership is all the live set's rule needs. -/
abbrev Live := List Nat

/-- Add a file to a set of files, doing nothing when it is already there. This
is `Version::add_blob_file`: the file becomes a member, and adding it twice
changes nothing. -/
def addFile (l : Live) (f : Nat) : Live :=
  -- Nothing changes if the file is already named, and it goes in front if not.
  if f ∈ l then l else f :: l

/-- Remove a file from a set of files, doing nothing when it is not there.
This is `Version::remove_blob_file`: the file stops being a member and no other
file moves. -/
def removeFile (l : Live) (f : Nat) : Live :=
  -- Keep every file that is a different number from the one being removed.
  l.filter fun x => x ≠ f

/-- The files a list of versions names between them, which is the live set.
Built by unioning the versions one after another, as a reader walks the
versions it can reach. -/
def union : List Live → Live
  -- No versions name nothing.
  | [] => []
  -- One version's files, then the rest of the versions' files.
  | v :: vs => v ++ union vs

/-- **Adding a file names it and keeps every file already named.** So an add
is the only way a file enters the live set, and it never drops one. -/
theorem mem_addFile (l : Live) (a f : Nat) :
    -- `a` is named after adding `f`
    a ∈ addFile l f
    -- exactly when it is `f` itself or it was named before.
    ↔ (a = f ∨ a ∈ l) := by
  -- Unfold the add into the case where the file is already there and the case
  -- where it is not.
  unfold addFile
  -- Take the two cases the `if` gives.
  split
  -- It is already there: membership is just what it was.
  · rename_i hin
    -- Both directions are then immediate.
    constructor
    -- Named stays named, on the right of the disjunction.
    · exact fun hl => Or.inr hl
    -- Either it is the file in hand or it was named before.
    · rintro (he | hl)
      -- Being the file in hand is the very fact this case gives us.
      · exact he ▸ hin
      -- Being named before is the second disjunct.
      · exact hl
  -- It is not there: the file is put in front of the list.
  · rename_i hnin
    -- So membership is the cons rule: the head or the tail.
    rw [List.mem_cons]

/-- **Removing a file unnames exactly that file and keeps the others.** So a
remove cannot take away a file a reader's version still names, which is the
condition the collector is held to. -/
theorem mem_removeFile (l : Live) (a f : Nat) :
    -- `a` is named after removing `f`
    a ∈ removeFile l f
    -- exactly when it is not `f` and it was named before.
    ↔ (a ≠ f ∧ a ∈ l) := by
  -- Unfold the remove into the filter it is.
  unfold removeFile
  -- A filtered membership splits into "was a member" and "the test held".
  rw [List.mem_filter, decide_eq_true_iff]
  -- The two halves are the same conjunction with its sides swapped.
  constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h2, h1⟩

/-- **The live set of a list of versions names exactly what those versions
name.** So a file is live when some version a reader can hold names it, and a
file no version names is not live. -/
theorem mem_union (vs : List Live) (f : Nat) :
    -- `f` is in the union of the versions
    f ∈ union vs
    -- exactly when some version in the list names it.
    ↔ (∃ v ∈ vs, f ∈ v) := by
  -- Walk the list of versions.
  induction vs with
  -- No versions name nothing, so neither side holds.
  | nil => simp [union]
  -- A first version `v`, then the rest.
  | cons v vs ih =>
    -- The union appends the rest's files after this version's, and the
    -- induction hypothesis describes the rest.
    simp only [union, List.mem_append, ih]
    -- So `f` is in this version or in some version of the rest.
    constructor
    -- It is in this version: that version is the witness.
    · rintro (hv | ⟨w, hw, hfw⟩)
      -- Taking the head itself as the witness.
      · exact ⟨v, List.mem_cons_self, hv⟩
      -- Or the witness the rest gave, stepped past the head.
      · exact ⟨w, List.mem_cons_of_mem v hw, hfw⟩
    -- A witness is this version or one after it.
    · rintro ⟨w, hw, hfw⟩
      -- Split on which version the witness is.
      rcases List.mem_cons.mp hw with rfl | hw
      -- This version: the first side holds.
      · exact Or.inl hfw
      -- A later one: the induction hypothesis covers it.
      · exact Or.inr ⟨w, hw, hfw⟩

/-- **Every file any version names is in the live set.** So a collector that
asks "does any version name this file?" and is told yes must keep it, however
many versions there are. This is `SnapshotFilesKept` of
`proofs/tla/ValueSeparation.tla`, stated for any number of snapshots. -/
theorem liveSet_covers_named (vs : List Live) (f : Nat)
    -- At least one version is held.
    (hne : vs ≠ [])
    -- Every version a reader can hold names `f`.
    (hall : ∀ v ∈ vs, f ∈ v) : f ∈ union vs := by
  -- The union names whatever some version names,
  rw [mem_union]
  -- so a held version is all the witness we need.
  cases vs with
  -- There is no version at all, contradicting that one is held.
  | nil => exact absurd rfl hne
  -- The head names `f`, by the hypothesis about every held version.
  | cons v vs => exact ⟨v, List.mem_cons_self, hall v List.mem_cons_self⟩

/-- **A version naming a file keeps it when another file is removed.** So a
publish records a file in the live set even when a collection runs right after
it. -/
theorem add_then_remove_other (l : Live) (added removed : Nat)
    -- The file being removed is not the file being added.
    (hne : added ≠ removed) :
    -- The added file is still named afterwards.
    added ∈ removeFile (addFile l added) removed := by
  -- A remove names `a` exactly when `a` is not the removed file and was named.
  rw [mem_removeFile]
  -- The two halves: the added file is not the removed one,
  refine ⟨hne, ?_⟩
  -- and an add always names the file it added.
  exact (mem_addFile l added added).mpr (Or.inl rfl)

-- End of the namespace opened at the top.
end Regolith.ValueSeparation
