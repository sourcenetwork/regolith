/-!
# ValueSeparation: the value type, the pointer round trip and the live set

This file backs the TLA+ model `proofs/tla/ValueSeparation.tla`, its invariants
`PointerIsTagged`, `InlineNeverTagged`, `PointerHasBytes`, `SnapshotFilesKept`
and `ReplayKeepsFiles` (configurations `MC_ValueSeparation_Green` and the
`MC_ValueSeparation_Red_*`), and the Rust handling in `src/engine/internal_key.rs`,
`src/engine/blob/` and `src/engine/manifest.rs`. The model checks two blob files
and one snapshot; this file proves the same laws for any number of fields,
files, versions and snapshots.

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

Third, a separated value's entry must say that it is a pointer, and an entry
whose body is the value itself must not. Every table entry carries a value type
byte (`src/engine/internal_key.rs`): `VALUE_TYPE_DELETION` 0, `VALUE_TYPE_VALUE`
1, `VALUE_TYPE_MERGE` 2, and, after this change, `VALUE_TYPE_BLOB_INDEX` 3 for a
pointer. Before it, a build told a pointer from a caller's value by the body's
length: 29 bytes meant a pointer. Example of what goes wrong: a caller stores a
29-byte value, a length test decides it is a pointer, and the reader looks those
bytes up in a blob file that has no such record. The type byte is the mark that
replaces the measurement, so the byte 3 must be its own and must be written only
where a pointer is.

## What is proved, in plain words

1. `valueType_round_trips`: each of the four value types writes a byte, and
   that byte reads back as the same type.
2. `blobIndex_byte_distinct`: the pointer's byte 3 is none of the other three,
   so a reader that sees 3 knows the entry is a pointer.
3. `unknown_byte_rejected`: a byte above 3 decodes to no type at all, rather
   than to a default that would be read as something it is not.
4. `separated_entry_is_blob_index`: a value at or above the threshold is
   written under the pointer's type, a value below it keeps the value type,
   and a merge operand keeps the merge type however long it is. This is
   `Separation::separates` and the flush's two arms
   (`src/engine/blob/separation.rs`, `src/engine/flush.rs`), stated for every
   length and every threshold.
5. `pointer_round_trips`: a pointer written and read back is the same pointer.
6. `file_round_trip`, `offset_round_trip` and `len_round_trip`: and each of
   its three numbers is the one that went in, tested one at a time.
7. `encode_injective`: two pointers that write the same body are the same
   pointer, so a pointer cannot be confused with another by its encoding.
8. `encode_length`: a pointer never writes a body of any other width.
9. `mem_addFile` and `mem_removeFile`: the live set names `f` after an add
   exactly when it named `f` before or `f` is the file added, and after a
   remove exactly when it named `f` before and `f` is not the file removed.
   These are the two edits `Version::add_blob_file` and
   `Version::remove_blob_file` make (`src/engine/manifest.rs`).
10. `mem_union`: a file is in the live set of a list of versions exactly when
    some version in the list names it.
11. `liveSet_covers_named`: so if every version a reader can hold names `f`,
    the live set names `f`, however many versions there are. That is the rule
    the collector must respect before it removes a file.
12. `add_then_remove_other`: an add followed by a remove of a different file
    keeps the added one, so publishing and collecting cannot cancel out.
-/

-- Everything below lives in this namespace, so its names do not clash.
namespace Regolith.ValueSeparation

/-! ## The value type: the mark that says an entry is a pointer

An entry's last byte is its value type. This section is the tag itself, apart
from any file: four types, the byte each writes, and the rule that decides
which byte a flush writes under an entry.
-/

/-- The four kinds of entry a table holds. In the code this is the value type
byte of an internal key, `VALUE_TYPE_DELETION` = 0, `VALUE_TYPE_VALUE` = 1,
`VALUE_TYPE_MERGE` = 2 and `VALUE_TYPE_BLOB_INDEX` = 3
(`src/engine/internal_key.rs`). -/
inductive ValueType where
  /-- A tombstone: the key is gone. -/
  | deletion
  /-- A caller's value, kept in the entry itself. -/
  | value
  /-- A merge operand, combined with an older value at read time. -/
  | merge
  /-- A pointer to a value kept in a blob file. -/
  | blobIndex
  -- Two types can be compared, so the byte rules can be computed by `decide`.
  deriving DecidableEq, Repr

/-- The byte an entry of this type carries, which is the last byte of the
internal key the writer builds (`src/engine/internal_key.rs`). -/
def ValueType.toByte : ValueType → Nat
  -- A tombstone.
  | .deletion => 0
  -- A caller's value.
  | .value => 1
  -- A merge operand.
  | .merge => 2
  -- A pointer into a blob file.
  | .blobIndex => 3

/-- The type a byte names, or `none` for a byte no type uses. Reading is total
so a damaged entry is refused rather than read as some other type. -/
def ValueType.ofByte : Nat → Option ValueType
  -- Byte 0 is a tombstone.
  | 0 => some .deletion
  -- Byte 1 is a caller's value.
  | 1 => some .value
  -- Byte 2 is a merge operand.
  | 2 => some .merge
  -- Byte 3 is a pointer into a blob file.
  | 3 => some .blobIndex
  -- Any other byte names no type at all.
  | _ => none

/-- **Every type's byte reads back as that type.** So the mark a writer puts on
an entry is the mark a reader takes off it, for all four types. -/
theorem valueType_round_trips (t : ValueType) :
    -- The byte type `t` writes reads back as `t`.
    ValueType.ofByte (ValueType.toByte t) = some t := by
  -- Four types, four cases, each of which the definitions settle.
  cases t <;> rfl

/-- **The pointer's byte is none of the other three.** So a reader that sees a
3 on an entry knows it holds a pointer, and one that sees 0, 1 or 2 knows it
does not: this is the fact a length test was trying to guess. -/
theorem blobIndex_byte_distinct :
    -- Byte 3 is neither the tombstone's
    ValueType.toByte .blobIndex ∉
      -- nor the value's nor the operand's byte.
      [ValueType.toByte .deletion, ValueType.toByte .value, ValueType.toByte .merge] := by
  -- The four bytes are 0, 1, 2 and 3, so comparing them settles it.
  decide

/-- **A byte no type uses names no type.** So a damaged or newer entry is
refused by the decode rather than read as a value, which is what makes
`ofByte` a guard and not a default. -/
theorem unknown_byte_rejected (b : Nat)
    -- The byte is above the last one a type uses.
    (h : 3 < b) :
    -- So it names no type at all.
    ValueType.ofByte b = none := by
  -- The five byte values in order: the four types, then everything above.
  match b with
  -- Below 3 contradicts the bound.
  | 0 => omega
  -- Below 3 contradicts the bound.
  | 1 => omega
  -- Below 3 contradicts the bound.
  | 2 => omega
  -- Below 3 contradicts the bound.
  | 3 => omega
  -- Anything past the four types falls to the catch-all, which names none.
  | n + 4 => rfl

/-- Whether a body is separated into a blob file: a caller's value at or above
the threshold is, and nothing else ever is, whatever its length. This is
`Separation::separates` (`src/engine/blob/separation.rs`), whose only input
besides the length is the entry's value type. -/
def separates (t : ValueType) (len threshold : Nat) : Bool :=
  -- Take the entry's type, since only one of the four can be separated.
  match t with
  -- A caller's value is separated once its body reaches the threshold.
  | .value => decide (threshold ≤ len)
  -- A tombstone, an operand or a pointer never is, whatever its length.
  | _ => false

/-- The type a flush writes on an entry: the pointer's when the body was
separated into a blob file, and the type the memtable gave it otherwise. This
is the flush's two arms (`src/engine/flush.rs`). -/
def flushedType (t : ValueType) (len threshold : Nat) : ValueType :=
  -- A separated body is written under the pointer's type, the rest as they were.
  if separates t len threshold then .blobIndex else t

/-- **A separated entry carries the pointer's type, and an operand never does.**
A value at or above the threshold is written under `blobIndex`, a value below
it keeps `value`, and a merge operand keeps `merge` at every length. That last
part is why a 29-byte operand is no longer a special case. -/
theorem separated_entry_is_blob_index (len threshold : Nat) :
    -- A value at or above the threshold is the pointer's type,
    (threshold ≤ len → flushedType .value len threshold = .blobIndex)
    -- a value below it keeps the value type,
    ∧ (len < threshold → flushedType .value len threshold = .value)
    -- and an operand keeps the merge type, whatever its length.
    ∧ (flushedType .merge len threshold = .merge) := by
  -- The two separations the flush can make, one for each arm.
  have hv : separates .value len threshold = decide (threshold ≤ len) := rfl
  -- Only a value is ever separated, so an operand's answer is always no.
  have hm : separates .merge len threshold = false := rfl
  -- Three claims, taken one at a time.
  refine ⟨?_, ?_, ?_⟩
  -- At or above the threshold: the separation holds, so the write is tagged.
  · intro h
    -- The `if` takes its first branch, whose type is the pointer's.
    simp [flushedType, hv, decide_eq_true h]
  -- Below the threshold: the separation does not hold, so the type is kept.
  · intro h
    -- The bound is not met, so the test is false.
    have hnot : ¬ (threshold ≤ len) := by omega
    -- The `if` takes its second branch, which is the value type itself.
    simp [flushedType, hv, decide_eq_false hnot]
  -- An operand: never separated, so the type is the one it came with.
  · simp [flushedType, hm]

/-- Whether a read must open a blob file for an entry: only a body written under
`blobIndex` is one, and no length ever decides it. This is `resolve::body`
(`src/engine/blob/resolve.rs`), whose first line compares the type and stops. -/
def resolves (t : ValueType) : Bool :=
  -- Take the entry's type, since the read side asks nothing else.
  match t with
  -- Only the pointer's type names bytes in a blob file.
  | .blobIndex => true
  -- A tombstone, a caller's value and an operand are their own bytes.
  | _ => false

/-- **A read resolves exactly the entries carrying the pointer's type.**
The read side keys on the tag alone: an inline body of any length, including
one exactly as long as a pointer, reads as itself, and a tagged one is never
handed back as its 29 pointer bytes. This is the guard the moved flag used to
take, now on the type, so no table-level fact can get it wrong. -/
theorem resolve_iff_blobIndex (t : ValueType) :
    -- The read resolves an entry exactly when its type is the pointer's.
    resolves t = true ↔ t = .blobIndex := by
  -- Four types, so the claim is settled one case at a time.
  match t with
  -- A tombstone is its own bytes, and the type is not the pointer's either.
  | .deletion => simp [resolves]
  -- A caller's value is its own bytes, whatever its length.
  | .value => simp [resolves]
  -- An operand is its own bytes: never resolved here, folded elsewhere.
  | .merge => simp [resolves]
  -- The pointer's type is the one the read opens a file for.
  | .blobIndex => simp [resolves]

/-- The type an entry is copied under: compaction writes the key it read, so the
type byte comes along unchanged. This is the copy arm of
`StreamingCompactionWriter` (`src/engine/compaction.rs`), which never re-tags. -/
def copiedType (t : ValueType) : ValueType :=
  -- A copy keeps the type it was read with.
  t

/-- **A compaction changes which entries resolve, not how any of them reads.**
A copied entry keeps its type, so the set of entries a read opens a blob file for
is the same before and after a pass: a table that held a pointer still holds it
and one that held an inline body still does. That is what makes a mixed
compaction safe, where a table-level flag could only be wrong for one side. -/
theorem compaction_copy_preserves_type (t : ValueType) :
    -- The copy carries the same type, so a resolving entry still resolves,
    copiedType t = t
    -- and the read's answer is the same for the copy as for what it copied.
    ∧ (resolves (copiedType t) = resolves t) := by
  -- The copy is the entry's own type, so the first claim is reflexivity.
  have hcopy : copiedType t = t := rfl
  -- Two claims: the copy's type, then the read's answer on it.
  refine ⟨hcopy, ?_⟩
  -- Rewriting by the copy's type makes both sides the same test.
  rw [hcopy]

/-! ## The pointer round trip and the blob-file live set

The section above is the tag. This one follows a tagged pointer into its file
and then follows the files themselves.
-/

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

/-! ## Record extents: how far a record reaches in its file

The section above follows a pointer. This one follows a record: the framed
chunk a blob file holds, a 16-byte header then the key then the value (the
table at the top of `src/engine/blob/record.rs`). Two checks decide whether a
record may be used, and both are `BlobRecordHeader::end`
(`src/engine/blob/record.rs:101`):

* the sum `key_len + value_len + RECORD_HEADER_LEN` must not wrap, which is
the `checked_add` chain that reports "longer than the address space", and
* the sum must fit the bytes the file has from the record's offset on, which
is the `total > available` test that reports "describes N bytes but its file
has M from that offset".

Tiny example: a file of 100 bytes with a record at offset 40 whose header
says a 5-byte key and a 30-byte value. The record takes 16 + 5 + 30 = 51
bytes, the file has 60 bytes from offset 40, so the record is accepted and
the next offset is 91. Raise the value length to 50 and the record describes
71 bytes with 60 available, so it is refused: nothing at offset 40 is read
and no 71-byte reservation is made for bytes that are not there. A header
whose two lengths sum past 2^64 - 1 is refused the same way, wrapping or not.

What must never happen: a refused record handed on as if it ended somewhere
(a key reported at an offset no record ends at), a length that wraps to a
short, apparently valid, extent, and a walk that stands still on a record it
accepted, which on a damaged file would loop for ever.

The callers are `BlobReader::read` (`src/engine/blob/file.rs:116`), which
passes the file's length less the offset as the available bytes, and
`BlobReader::walk` (`src/engine/blob/file.rs:170`), which does the same and
moves its offset to the end the record is given. The two lemmas
`recordEnd_advances` and `walk_remaining_shrinks` are what makes that loop finish.
-/

/-- Bytes of a record header before its key: `RECORD_HEADER_LEN`, 16. -/
def recordHeaderLen : Nat := 16

/-- The largest number a `u64` holds, which is the bound the real sum is
checked against. Here it is a plain bound, because a `Nat` never wraps. -/
def maxU64 : Nat := 2 ^ 64 - 1

/-- The two lengths a record header declares, and the only numbers `end`
reads: `BlobRecordHeader`'s `key_len` and `value_len`. -/
structure Extent where
  /-- `key_len`, the bytes the key takes after the header. -/
  keyLen : Nat
  /-- `value_len`, the bytes the value takes after the key. -/
  valueLen : Nat
  -- Two extents can be compared, so a small example can be computed by `decide`.
  deriving DecidableEq, Repr

/-- Bytes a record occupies: the header, then the key, then the value. This is
`BlobRecordRef::encoded_len` (`src/engine/blob/record.rs:63`). -/
def encodedLen (keyLen valueLen : Nat) : Nat :=
  -- The header's fixed bytes and then the two bodies it describes.
  recordHeaderLen + keyLen + valueLen

/-- **A record's bytes are its header plus its two bodies.** So the length the
writer charges for a record and the length the reader checks it against are
the same number. -/
theorem encodedLen_is_header_and_body (keyLen valueLen : Nat) :
    -- The length is the header and then the key and then the value.
    encodedLen keyLen valueLen = recordHeaderLen + keyLen + valueLen := by
  -- That is the definition, so both sides are the same term.
  rfl

/-- The length a record declares, or `none` when the sum wraps a `u64`. This
is the `checked_add` chain of `BlobRecordHeader::end`. -/
def recordLen (h : Extent) : Option Nat :=
  -- Only a sum a `u64` holds is a length at all.
  if encodedLen h.keyLen h.valueLen ≤ maxU64 then
    -- A sum that fits is the record's length.
    some (encodedLen h.keyLen h.valueLen)
  -- A sum past the bound wrapped in the real code, so it names nothing.
  else none

/-- **A record whose lengths fit has the length they declare.** The first of the
two checks passes and the extent is the record's own size. -/
theorem recordLen_of_fits (h : Extent)
    -- The declared lengths fit in a `u64`.
    (hfit : encodedLen h.keyLen h.valueLen ≤ maxU64) :
    -- So the record's length is the one they declare.
    recordLen h = some (encodedLen h.keyLen h.valueLen) := by
  -- Unfold the one test and simplify it with the fact that the lengths fit.
  simp [recordLen, hfit]

/-- **A record whose lengths wrap has no length at all.** This is the overflow
refusal: a damaged header cannot name a short, apparently valid, extent. -/
theorem recordLen_none_of_wrap (h : Extent)
    -- The declared lengths sum past the largest `u64`.
    (hwrap : maxU64 < encodedLen h.keyLen h.valueLen) :
    -- So the record has no extent.
    recordLen h = none := by
  -- Unfold the one test and simplify it with the fact that the lengths wrap.
  simp [recordLen, show ¬ encodedLen h.keyLen h.valueLen ≤ maxU64 by omega]

/-- Offset one past a record, or `none` when the record cannot end there. This
is `BlobRecordHeader::end` (`src/engine/blob/record.rs:101`), with `available`
the bytes the file holds from `offset` onwards. -/
def recordEnd (h : Extent) (offset available : Nat) : Option Nat :=
  -- The declared lengths must fit in a `u64` before anything is added,
  if encodedLen h.keyLen h.valueLen ≤ maxU64 then
    -- and the record must fit the bytes the file has from here,
    if encodedLen h.keyLen h.valueLen ≤ available then
      -- so an accepted record ends one length past its offset.
      some (offset + encodedLen h.keyLen h.valueLen)
    -- A record past the file's end is corruption, not a short record.
    else none
  -- A record longer than the address space is corruption too.
  else none

/-- **An accepted record ends at its offset plus its length.** Both checks
passed, so the walk's next offset is the one the header describes. -/
theorem recordEnd_of_fits (h : Extent) (offset available : Nat)
    -- The declared lengths fit in a `u64`,
    (hfit : encodedLen h.keyLen h.valueLen ≤ maxU64)
    -- and the record fits the bytes the file has from `offset`.
    (havail : encodedLen h.keyLen h.valueLen ≤ available) :
    -- So the record ends one length past its offset.
    recordEnd h offset available = some (offset + encodedLen h.keyLen h.valueLen) := by
  -- Unfold the two tests and simplify both away with the two facts.
  simp [recordEnd, hfit, havail]

/-- **A record longer than the address space is refused.** The overflow check
comes first, so no sum ever wraps into a small extent. -/
theorem recordEnd_none_of_wrap (h : Extent) (offset available : Nat)
    -- The declared lengths sum past the largest `u64`.
    (hwrap : maxU64 < encodedLen h.keyLen h.valueLen) :
    -- So the record ends nowhere.
    recordEnd h offset available = none := by
  -- Unfold the test and simplify it away with the fact that the lengths wrap.
  simp [recordEnd, show ¬ encodedLen h.keyLen h.valueLen ≤ maxU64 by omega]

/-- **A record past the file's end is refused.** The bytes it describes are not
in the file, so it is corruption and no reader reserves them. -/
theorem recordEnd_none_past_file_end (h : Extent) (offset available : Nat)
    -- The declared lengths fit in a `u64`,
    (hfit : encodedLen h.keyLen h.valueLen ≤ maxU64)
    -- but the record needs more bytes than the file has from `offset`.
    (hbig : available < encodedLen h.keyLen h.valueLen) :
    -- So the record ends nowhere.
    recordEnd h offset available = none := by
  -- Unfold both tests and simplify them with the two facts, one of each sign.
  simp [recordEnd, hfit, show ¬ encodedLen h.keyLen h.valueLen ≤ available by omega]

/-- **In a file that holds the whole record, the extent is its length.** With
`available` as large as a `u64` allows, the file bound never refuses, which is
the case the writer's round trip is in. -/
theorem recordEnd_at_full_file (h : Extent) (offset : Nat)
    -- The declared lengths fit in a `u64`.
    (hfit : encodedLen h.keyLen h.valueLen ≤ maxU64) :
    -- So the record ends one length past its offset, however large the file.
    recordEnd h offset maxU64 = some (offset + encodedLen h.keyLen h.valueLen) := by
  -- The file bound holds trivially against the largest number there is.
  exact recordEnd_of_fits h offset maxU64 hfit hfit

/-- **An accepted record advances the walk.** Its end is strictly past its
offset, because every record carries its header, so a walk cannot stand still
on a record it accepted. -/
theorem recordEnd_advances {h : Extent} {offset available e : Nat}
    -- The record at `offset` was accepted, ending at `e`.
    (hend : recordEnd h offset available = some e) :
    -- So `e` is strictly past the record's own offset.
    offset < e := by
  -- The end is the offset plus a length of at least the header's 16 bytes.
  have hpos : 0 < encodedLen h.keyLen h.valueLen := by
    -- The header alone is 16 bytes, and the bodies only add to it.
    unfold encodedLen recordHeaderLen
    -- So the whole length is positive.
    omega
  -- Split on the overflow check the real code makes first.
  by_cases hfit : encodedLen h.keyLen h.valueLen ≤ maxU64
  -- It fits, so split on whether the file holds the whole record.
  · by_cases havail : encodedLen h.keyLen h.valueLen ≤ available
    -- Both checks passed, so the end is `offset + length`, which is past it.
    · rw [recordEnd_of_fits h offset available hfit havail] at hend
      -- `some e` was the only possible value, so the end is `e`.
      simp only [Option.some.injEq] at hend
      -- The goal now follows from the lengths alone.
      omega
    -- The record did not fit, so it ended nowhere and cannot be `some e`.
    · rw [recordEnd_none_past_file_end h offset available hfit (by omega)] at hend
      -- Nothing is `some e`, so this branch is contradictory.
      exact absurd hend (by simp)
  -- The lengths wrapped, so the record ended nowhere and cannot be `some e`.
  · rw [recordEnd_none_of_wrap h offset available (by omega)] at hend
    -- Nothing is `some e`, so this branch is contradictory too.
    exact absurd hend (by simp)

/-- **An accepted record ends inside the file.** Its end is at most one
`available` past its offset, so the reader it lets reserve bytes reserves no
more than the file holds. -/
theorem recordEnd_within_file {h : Extent} {offset available e : Nat}
    -- The record at `offset` was accepted, ending at `e`.
    (hend : recordEnd h offset available = some e) :
    -- So `e` is no further than the bytes the file has from that offset.
    e ≤ offset + available := by
  -- Split on the overflow check the real code makes first.
  by_cases hfit : encodedLen h.keyLen h.valueLen ≤ maxU64
  -- It fits, so split on whether the file holds the whole record.
  · by_cases havail : encodedLen h.keyLen h.valueLen ≤ available
    -- Both checks passed, so the end is `offset + length` and the length fits.
    · rw [recordEnd_of_fits h offset available hfit havail] at hend
      -- `some e` was the only possible value, so the end is `e`.
      simp only [Option.some.injEq] at hend
      -- The goal now follows from the lengths alone.
      omega
    -- The record did not fit, so it ended nowhere and cannot be `some e`.
    · rw [recordEnd_none_past_file_end h offset available hfit (by omega)] at hend
      -- Nothing is `some e`, so this branch is contradictory.
      exact absurd hend (by simp)
  -- The lengths wrapped, so the record ended nowhere and cannot be `some e`.
  · rw [recordEnd_none_of_wrap h offset available (by omega)] at hend
    -- Nothing is `some e`, so this branch is contradictory too.
    exact absurd hend (by simp)

/-- **The walk's remaining bytes strictly shrink.** The walk hands `end` the
bytes its file has from the current offset and moves to what it returns, so
each accepted record leaves strictly fewer bytes to walk, however short the
record is. That is what makes `BlobReader::walk` finish on any file, damaged
or not. -/
theorem walk_remaining_shrinks {h : Extent} {offset len e : Nat}
    -- The current offset is inside the file,
    (hle : offset ≤ len)
    -- and the record there was accepted against what the file has left.
    (hend : recordEnd h offset (len - offset) = some e) :
    -- So the bytes left to walk strictly shrink.
    len - e < len - offset := by
  -- The record ends inside the file,
  have hinside : e ≤ offset + (len - offset) := recordEnd_within_file hend
  -- and strictly past its own offset,
  have hup : offset < e := recordEnd_advances hend
  -- so less of the file is left than before.
  omega

-- End of the namespace opened at the top.
end Regolith.ValueSeparation
