/-!
# BlobSeal: a sealed blob file opens only its own records

The story. A database with value separation writes large values into blob
files, and on an encrypted database each blob file is sealed: a header
`[magic 8][key id u32][salt 16][nonce 12][tag 16]` followed by records, each
`[plain length u64][nonce 12][ciphertext][tag 16]`. The writer is the
engine's blob writer (`BlobSeal::seal_record` in
`src/engine/blob/sealed.rs`), which seals each record under the key the
header names and with associated data `[DOMAIN_BLOB][salt][offset u64]`,
where `offset` is where the record starts in this file. The reader is a
point read (`BlobSeal::open_header` and `BlobSeal::open_frame`), which reads
the header, takes the key the header names, and opens the one record its
pointer gives an offset for.

Tiny example: blob file 7 is sealed under key 1. Its header takes 56 bytes, and
two records follow: key `a` with the value `cat`, and key `b` with `dog`. Each
is 20 plain bytes (a 16-byte record header, the key, the value) and 56 sealed
ones, so `a` starts at 56 and `b` at 112. A pointer saying 112 opens `dog`. Now
somebody copies the bytes of `a` over those of `b`. The pointer still says 112,
but the tag was made for offset 56, so the read is refused instead of answering
`cat`. Copied to offset 56 of blob file 8, whose header holds another salt, they
are refused too.

What must never happen: a record copied from another offset or another file
must not open, and a record opened under a key other than the one that
sealed it must not open. If the offset or the file's salt were not bound
into the tag, a pointer to the wrong offset would hand back another key's
value and nothing would notice; if the key were not bound, any key would
read every value. The magic also keeps a sealed header from parsing as an
unsealed record header: its bytes 4..8 read as a key length above the record
limit (`src/engine/blob/record.rs`, `MAX_RECORD_KEY_LEN`).

This file models `src/engine/blob/sealed.rs` (`encode_header`,
`open_header`, `seal_record`, `open_frame`) and the record header limit of
`src/engine/blob/record.rs`. The AEAD is abstract: a tag holds only for the
key, the associated data and the plaintext bytes it was made over.

What is proved:

1. `header_round_trip`: decoding an encoded header gives back its key id
   and salt.
2. `magic_is_not_a_record_header`: a file starting with `MAGIC` cannot
   parse as an unsealed record header.
3. `record_round_trip`: a record sealed at offset `o` under key `k` with
   salt `s` opens back to its plaintext.
4. `moved_record_fails`: a record sealed at `o` fails at `o' ≠ o`, and at
   another file's salt (`other_file_fails`).
5. `wrong_key_fails`: opened under a key other than the header's, the tag
   fails.
6. `header_opens`, `header_wrong_bytes_refused` and `header_edit_refused`:
   the header opens under the key that sealed it, and is refused under other
   bytes with the same key id or once a byte of it changed, so a restore or an
   open finds a wrong key before any value is read.
7. `header_tag_is_no_record_tag`: a header's associated data is never a
   record's, so neither tag can stand for the other.
-/

-- Everything below lives in its own namespace.
namespace Regolith.BlobSeal

/-- Header magic (`src/engine/blob/sealed.rs`, `MAGIC`): bytes 4..8 are four
`0xFF` bytes. -/
def MAGIC : List Nat := [82, 69, 71, 79, 255, 255, 255, 255]

/-- Bytes of a header its own tag covers: magic, key id, salt (`SEAL_AT`). -/
def SEAL_AT : Nat := 28

/-- Bytes of a sealed blob file's header: those, then a nonce and a tag. -/
def HEADER_LEN : Nat := SEAL_AT + 28

/-- Bytes of a header's salt. -/
def SALT_LEN : Nat := 16

/-- The blob domain byte `b'L'` (`DOMAIN_BLOB`) the associated data starts
with, so a blob record's tag binds nothing a table or log frame would. -/
def DOMAIN_BLOB : Nat := 76

/-- The longest key a record header can carry (`MAX_RECORD_KEY_LEN` in
`src/engine/blob/record.rs`): `u32::MAX - INTERNAL_KEY_SUFFIX_LEN +
CF_PREFIX_LEN`, that is `4294967295 - 9 + 4`. -/
def MAX_RECORD_KEY_LEN : Nat := 4294967290

/-- The key id and salt a sealed blob file's header names
(`BlobSeal::encode_header`). -/
structure Header where
  -- The key id at bytes 8..12; every record is sealed under it.
  keyId : Nat
  -- The file's salt, written at bytes 12..28.
  salt : List Nat
  -- Two of them can be compared, and one can be printed.
  deriving DecidableEq, Repr

/-- Little-endian bytes of a 32-bit key id. -/
def put32 (k : Nat) : List Nat :=
  -- The four bytes, lowest first.
  [k % 256, k / 256 % 256, k / 65536 % 256, k / 16777216 % 256]

/-- The 32-bit number four little-endian bytes spell. -/
def get32 : List Nat → Nat
  -- Four bytes and any tail: sum them at their places.
  | a :: b :: c :: d :: _ => a + b * 256 + c * 65536 + d * 16777216
  -- Too short: nothing a header or record can read.
  | _ => 0

/-- A 32-bit key id survives `put32` then `get32`. -/
theorem get32_put32 (k : Nat) (hk : k < 4294967296) :
    -- Reading back the four bytes gives the key id.
    get32 (put32 k) = k := by
  -- Unfold both; the match on four bytes then arithmetic.
  simp only [get32, put32]
  -- The byte places add up to the number.
  omega

/-- The header bytes `BlobSeal::encode_header` writes. -/
def encodeHeader (h : Header) : List Nat :=
  -- Magic, then the key id as four bytes, then the salt.
  MAGIC ++ put32 h.keyId ++ h.salt

/-- What `BlobSeal::open_header` reads of a header: the key id at bytes 8..12
and the salt at bytes 12..28, when the magic holds. -/
def decodeHeader (b : List Nat) : Option Header :=
  -- A header starts with the magic; anything else is refused.
  if b.take MAGIC.length = MAGIC then
    -- The key id follows the magic, the salt follows the key id.
    some ⟨get32 (b.drop 8), (b.drop 12).take SALT_LEN⟩
  -- Otherwise the header is refused.
  else
    -- Wrong magic: no header.
    none

/-- Dropping the bytes a list starts with leaves what followed. -/
theorem drop_append_len : ∀ (a b : List Nat), (a ++ b).drop a.length = b
  -- No prefix: nothing to drop.
  | [], _ => rfl
  -- One byte and the rest: drop one more, then the rest's.
  | _ :: a, b => by simp [drop_append_len a b]

/-- Taking the bytes a list starts with gives that prefix. -/
theorem take_append_len : ∀ (a b : List Nat), (a ++ b).take a.length = a
  -- No prefix: nothing to take.
  | [], _ => rfl
  -- One byte and the rest: take one more, then the rest's.
  | _ :: a, b => by simp [take_append_len a b]

/-- **1. Header round trip.** Decoding an encoded header gives back its key
id and salt. -/
theorem header_round_trip (h : Header)
    -- The key id fits the 32 bits the header carries.
    (hkey : h.keyId < 4294967296)
    -- The salt is the 16 bytes the header carries.
    (hsalt : h.salt.length = SALT_LEN) :
    -- The statement: the header reads back whole.
    decodeHeader (encodeHeader h) = some h := by
  -- Write the encoded header out; it is definitionally the encoder's bytes.
  change decodeHeader (MAGIC ++ (put32 h.keyId ++ h.salt)) = some h
  -- Unfold the decoder.
  simp only [decodeHeader]
  -- The first eight bytes are the magic.
  have hm : (MAGIC ++ (put32 h.keyId ++ h.salt)).take MAGIC.length = MAGIC := by
    -- The magic is eight concrete bytes.
    simp [MAGIC]
  -- So the decode takes its `some` branch.
  simp only [hm, ↓reduceIte, Option.some.injEq]
  -- Prove each field reads back.
  have hk : get32 ((MAGIC ++ (put32 h.keyId ++ h.salt)).drop 8) = h.keyId := by
    -- Drop the eight magic bytes, leaving the key id bytes first.
    rw [show (8 : Nat) = MAGIC.length from rfl, drop_append_len]
    -- The four key id bytes read back as the key id; the salt after is ignored.
    have hg : get32 (put32 h.keyId ++ h.salt) = get32 (put32 h.keyId) := by
      -- The match only looks at the first four bytes.
      simp [put32, get32]
    -- The key id reads back as it was written.
    rw [hg, get32_put32 h.keyId hkey]
  -- The salt reads back too: it is what follows the magic and the key id.
  have hs : List.take SALT_LEN ((MAGIC ++ (put32 h.keyId ++ h.salt)).drop 12) = h.salt := by
    -- Drop the eight magic bytes then the four key id bytes.
    rw [show (12 : Nat) = MAGIC.length + 4 from rfl, ← List.drop_drop, drop_append_len]
    -- Dropping the four bytes of the key id leaves the salt.
    have hdrop4 : (put32 h.keyId ++ h.salt).drop 4 = h.salt := by
      -- The key id is exactly four bytes.
      rw [show (4 : Nat) = (put32 h.keyId).length from rfl]
      -- That is dropping exactly the first of two joined lists.
      exact drop_append_len _ _
    -- What is left is the salt, taken at its own length.
    rw [hdrop4, ← hsalt]
    -- Taking all 16 bytes of the salt gives the salt.
    simp
  -- Both fields match what was encoded.
  simp [hk, hs]

/-- Little-endian bytes of a 64-bit record offset. -/
def put64 (o : Nat) : List Nat :=
  -- The eight bytes, lowest first.
  [o % 256, o / 256 % 256, o / 65536 % 256, o / 16777216 % 256,
   o / 4294967296 % 256, o / 1099511627776 % 256,
   o / 281474976710656 % 256, o / 72057594037927936 % 256]

/-- The 64-bit number eight little-endian bytes spell. -/
def get64 : List Nat → Nat
  -- Eight bytes and any tail: sum them at their places.
  | a :: b :: c :: d :: e :: f :: g :: k :: _ =>
      -- Each byte counts 256 times the one before it.
      a + b * 256 + c * 65536 + d * 16777216 + e * 4294967296 +
      f * 1099511627776 + g * 281474976710656 + k * 72057594037927936
  -- Too short: nothing an AAD can read.
  | _ => 0

/-- A 64-bit offset survives `put64` then `get64`. -/
theorem get64_put64 (o : Nat) (ho : o < 2 ^ 64) :
    -- Reading back the eight bytes gives the offset.
    get64 (put64 o) = o := by
  -- Unfold both; the match on eight bytes then arithmetic.
  simp only [get64, put64]
  -- The eight byte places add up to the offset itself.
  omega

/-- The associated data a record's tag binds (`BlobSeal::aad`):
`[DOMAIN_BLOB][salt 16][offset u64]`. -/
def aad (salt : List Nat) (offset : Nat) : List Nat :=
  -- Domain byte, then the salt, then the offset as eight bytes.
  DOMAIN_BLOB :: (salt ++ put64 offset)

/-- Two salts and two fits-the-width offsets with the same associated data
are the same salt and the same offset. -/
theorem aad_inj (s s' : List Nat) (o o' : Nat)
    -- The first salt is 16 bytes.
    (hs : s.length = 16)
    -- The second salt is 16 bytes.
    (hs' : s'.length = 16)
    -- The first offset fits 64 bits.
    (ho : o < 2 ^ 64)
    -- The second offset fits 64 bits.
    (ho' : o' < 2 ^ 64)
    -- The two associated data are equal.
    (heq : aad s o = aad s' o') :
    -- The statement: the salts match and the offsets match.
    s = s' ∧ o = o' := by
  -- Drop the domain byte in front.
  simp only [aad, List.cons.injEq, true_and] at heq
  -- Two things to show: the salts agree, and the offsets agree.
  constructor
  -- One of the two.
  · -- The first 16 bytes of both sides are the salts.
    -- The left side's first 16 bytes are its salt.
    have ht : (s ++ put64 o).take 16 = s := by simp [hs]
    -- And so are the right side's.
    have ht' : (s' ++ put64 o').take 16 = s' := by simp [hs']
    -- Both sides are the same bytes, so the salts are equal.
    rw [← ht, heq, ht']
  -- One of the two.
  · -- Dropping the 16 salt bytes leaves the eight offset bytes.
    -- The left side without its salt is its offset.
    have hd : (s ++ put64 o).drop 16 = put64 o := by simp [hs]
    -- And so is the right side.
    have hd' : (s' ++ put64 o').drop 16 = put64 o' := by simp [hs']
    -- Both sides are the same bytes, so the written offsets are equal.
    have hp : put64 o = put64 o' := by rw [← hd, heq, hd']
    -- Reading both back gives the offsets equal.
    rw [← get64_put64 o ho, ← get64_put64 o' ho', hp]

/-- One sealed record as the reader opens it (`BlobSeal::seal_record`). -/
structure Record where
  -- The key id the record was sealed under.
  keyId : Nat
  -- The file salt the record was sealed with.
  salt : List Nat
  -- The offset the record was sealed at.
  offset : Nat
  -- The plaintext bytes the tag covers.
  plain : List Nat
  -- Two of them can be compared, and one can be printed.
  deriving DecidableEq, Repr

/-- Open the record `r` at `offset` in the file whose header is `h`, under
the reader's key `key` (`BlobSeal::open_header` with `open_frame`). -/
def openRecord (key : Nat) (h : Header) (offset : Nat) (r : Record) : Option (List Nat) :=
  -- The tag holds only for the key it was made under, the header's key, and
  -- the associated data the header's salt and the read offset give.
  if r.keyId = key ∧ r.keyId = h.keyId ∧ aad h.salt offset = aad r.salt r.offset then
    -- Tag holds: the plaintext comes back.
    some r.plain
  -- Otherwise the header is refused.
  else
    -- Tag fails: corruption, the key is wrong or the record moved.
    none

/-- **3. Record round trip.** A record sealed at offset `o` under key `k`
with salt `s` opens back to its plaintext. -/
theorem record_round_trip (h : Header) (o : Nat) (plain : List Nat) :
    -- The statement: reading the record where it was written gives its bytes.
    openRecord h.keyId h o ⟨h.keyId, h.salt, o, plain⟩ = some plain := by
  -- Every check is equality on the record just written.
  simp [openRecord]

/-- **4. A moved record fails.** A record sealed at offset `o` fails its
tag when opened at offset `o' ≠ o`. -/
theorem moved_record_fails (key : Nat) (h : Header) (o o' : Nat) (plain : List Nat)
    -- The header's salt is 16 bytes.
    (hs : h.salt.length = 16)
    -- The sealing offset fits 64 bits.
    (ho : o < 2 ^ 64)
    -- The read offset fits 64 bits.
    (ho' : o' < 2 ^ 64)
    -- The read offset is not the one the record was sealed at.
    (hne : o' ≠ o) :
    -- The statement: opening it there fails.
    openRecord key h o' ⟨key, h.salt, o, plain⟩ = none := by
  -- The tag would make the associated data equal, hence the offsets equal.
  have hne' : aad h.salt o' ≠ aad h.salt o := fun heq =>
    -- Equal bound data would make the two records one.
    hne (aad_inj h.salt h.salt o' o hs hs ho' ho heq).2
  -- So the tag fails and the open refuses.
  simp [openRecord, hne']

/-- **4b. A record in another file fails.** A record sealed with salt `s`
fails its tag when opened in a file whose salt is another, `s' ≠ s`. -/
theorem other_file_fails (key : Nat) (h' : Header) (s : List Nat) (o : Nat) (plain : List Nat)
    -- The sealing file's salt is 16 bytes.
    (hs : s.length = 16)
    -- The opening file's salt is 16 bytes.
    (hs' : h'.salt.length = 16)
    -- The offset fits 64 bits.
    (ho : o < 2 ^ 64)
    -- The two files have different salts.
    (hne : h'.salt ≠ s) :
    -- The statement: opening the record in the other file fails.
    openRecord key h' o ⟨key, s, o, plain⟩ = none := by
  -- The tag would make the associated data equal, hence the salts equal.
  have hne' : aad h'.salt o ≠ aad s o := fun heq =>
    -- Equal bound data would make the two records one.
    hne (aad_inj h'.salt s o o hs' hs ho ho heq).1
  -- So the tag fails and the open refuses.
  simp [openRecord, hne']

/-- **5. A wrong key fails.** Opened under a key other than the one the
header names, the tag fails. -/
theorem wrong_key_fails (h : Header) (o : Nat) (plain : List Nat) (key : Nat)
    -- The reader's key is not the key the header names.
    (hne : key ≠ h.keyId) :
    -- The statement: opening the record under that key fails.
    openRecord key h o ⟨h.keyId, h.salt, o, plain⟩ = none := by
  -- The tag requires the reader's key to be the record's key id.
  have hne' : ¬ h.keyId = key := fun heq => hne heq.symm
  -- So the tag fails and the open refuses.
  simp [openRecord, hne']

/-- Whether a file parses as an unsealed record header: its bytes 4..8 read
as a key length within the record limit (`BlobRecordHeader::parse` in
`src/engine/blob/record.rs`). -/
def parsesUnsealedHeader (b : List Nat) : Bool :=
  -- The key length at bytes 4..8 must fit the largest key a record carries.
  decide (get32 (b.drop 4) ≤ MAX_RECORD_KEY_LEN)

/-- **2. The magic is not a record header.** A file starting with `MAGIC`
cannot parse as an unsealed record header: bytes 4..8 read as a key length
above the record limit. -/
theorem magic_is_not_a_record_header (rest : List Nat) :
    -- The statement: with any tail after the magic, the record parse refuses.
    parsesUnsealedHeader (MAGIC ++ rest) = false := by
  -- Bytes 4..8 of the magic are four 0xFF bytes: 4294967295, past the limit.
  simp [parsesUnsealedHeader, MAGIC, MAX_RECORD_KEY_LEN, get32]

/-- A header as it lies on disk: what its tag was made over, and the key bytes
the tag was made with. -/
structure SealedHeader where
  /-- The bytes on disk in front of the nonce and the tag. -/
  bytes : List Nat
  /-- Those bytes as they were when the tag was made. -/
  bound : List Nat
  /-- The key bytes the tag was made with, as one number. -/
  secret : Nat

/-- `BlobSeal::open_header`: the header the bytes name, once the tag holds under
the key bytes the provider gives for that key id. -/
def openHeader (given : Nat → Option Nat) (h : SealedHeader) : Option Header :=
  -- Read the key id and the salt, then ask the provider for that key.
  match decodeHeader h.bytes with
  -- Not a header at all.
  | none => none
  -- A header: the tag holds only for the key bytes and the bytes it was made
  -- over.
  | some d => if given d.keyId = some h.secret ∧ h.bytes = h.bound then some d else none

/-- **6. A header opens under the key that sealed it.** -/
theorem header_opens (h : Header) (secret : Nat) (given : Nat → Option Nat)
    -- The key id fits its four bytes.
    (hkey : h.keyId < 2 ^ 32)
    -- The salt is 16 bytes.
    (hsalt : h.salt.length = SALT_LEN)
    -- The provider gives the bytes the file was sealed with.
    (hgiven : given h.keyId = some secret) :
    -- The statement: opening it gives the header back.
    openHeader given ⟨encodeHeader h, encodeHeader h, secret⟩ = some h := by
  -- The header reads back as written, and the tag holds.
  simp [openHeader, header_round_trip h hkey hsalt, hgiven]

/-- **6. Wrong bytes are refused**, whatever key id the header names. -/
theorem header_wrong_bytes_refused (h : SealedHeader) (given : Nat → Option Nat)
    -- Under no key id does the provider give the bytes that sealed the file.
    (hne : ∀ k, given k ≠ some h.secret) :
    -- The statement: the header does not open.
    openHeader given h = none := by
  -- Either the bytes are no header, or the tag fails.
  unfold openHeader
  -- Both ways end in a refusal.
  split
  -- No header.
  · rfl
  -- A header whose key bytes are the wrong ones.
  · simp [hne]

/-- **6. An edited header is refused**, whatever key the provider gives. -/
theorem header_edit_refused (h : SealedHeader) (given : Nat → Option Nat)
    -- Some byte the tag covers is not what it was.
    (hne : h.bytes ≠ h.bound) :
    -- The statement: the header does not open.
    openHeader given h = none := by
  -- Either the bytes are no header, or the tag fails.
  unfold openHeader
  -- Both ways end in a refusal.
  split
  -- No header.
  · rfl
  -- A header that is not the one the tag was made over.
  · simp [hne]

/-- The associated data a header's tag binds (`header_aad`): the domain byte,
then the header's bytes. -/
def headerAad (h : Header) : List Nat :=
  -- The domain byte in front of the 28 bytes.
  DOMAIN_BLOB :: encodeHeader h

/-- **7. A header's tag is never a record's.** The two bind data of different
lengths, 29 bytes and 25. -/
theorem header_tag_is_no_record_tag (h : Header) (salt : List Nat) (offset : Nat)
    -- Both salts are 16 bytes.
    (hh : h.salt.length = 16) (hs : salt.length = 16) :
    -- The statement: the associated data differ.
    headerAad h ≠ aad salt offset := by
  -- Suppose they were equal: then so would their lengths be.
  intro heq
  -- Count both sides.
  have hlen := congrArg List.length heq
  -- 29 is not 25.
  simp [headerAad, encodeHeader, aad, MAGIC, put32, put64, hh, hs] at hlen

-- The end of the namespace.
end Regolith.BlobSeal
