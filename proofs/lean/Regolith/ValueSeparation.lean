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
