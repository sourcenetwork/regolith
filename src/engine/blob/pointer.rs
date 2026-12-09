//! The pointer a separated value leaves in the tree, and how a reader
//! tells a pointer from an ordinary inline value.
//!
//! A value at least [`crate::Options::value_separation_threshold`] bytes
//! long is written to a blob file and what the tree stores in its place is
//! this fixed-width body:
//!
//! ```text
//! offset  len  field
//!      0    1  format version, [`POINTER_VERSION`]
//!      1    8  blob file number, little endian
//!      9    8  the value's offset in that file, little endian
//!     17    8  the value's length in bytes, little endian
//!     25    4  checksum of bytes 0..25, little endian
//! ```
//!
//! # How a pointer is told from an inline value
//!
//! By its length, and only by its length: a value body of exactly
//! [`BLOB_POINTER_LEN`] bytes is a pointer and nothing else. That is
//! exact, not a heuristic, because the write path guarantees that no
//! inline value is ever that long while separation is on: a caller's value
//! of exactly that length is separated whatever the threshold says
//! (`blob::separation::Separation::separates`). Every other length is an
//! inline value and is handed back untouched.
//!
//! The alternative, a marker byte inside the body, looks simpler and is
//! worse: recognising a pointer would then depend on a byte the checksum
//! covers, so a single flipped bit there would turn a damaged pointer into
//! a well-formed inline value of garbage and the caller would receive it
//! as data. With length as the whole test and every byte under the
//! checksum, a damaged pointer is always [`super::corrupt`] and never
//! data.
//!
//! # Why a value body and not a new value type
//!
//! The internal key already carries a value type byte (`VALUE_TYPE_VALUE`,
//! `VALUE_TYPE_DELETION`, `VALUE_TYPE_MERGE`) that every layer switches
//! on: the commit fast paths, the merge folding, recovery, the iterator,
//! the compaction stripes and the transaction conflict rules. A fourth
//! type would have to be taught to each of them, and any one that missed
//! it would read a blob pointer as a deletion or as a merge operand. A
//! value body instead flows through every one of those paths unread,
//! exactly as an ordinary value does, and is resolved at the single point
//! where a resolved value is handed to a caller.

use super::BLOB_POINTER_LEN;
use crate::engine::checksum;

/// Version of the pointer encoding. Frozen: it is part of the on-disk
/// format, and a change to the layout needs a new version byte.
pub(crate) const POINTER_VERSION: u8 = 1;
/// Bytes of a pointer before its checksum.
const POINTER_BODY_LEN: usize = 25;

/// Where a separated value lives: which blob file, and where in it.
///
/// A pointer is self-describing and carries no key: the key is whatever
/// entry the tree handed it back for, and the record it names repeats
/// that key so a reader that arrives at the wrong record says so
/// ([`super::record`]) rather than returning the wrong bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BlobPointer {
    /// Number of the blob file the value was appended to.
    pub(crate) file_number: u64,
    /// Offset of the value's bytes in that file.
    pub(crate) offset: u64,
    /// The value's length, which is also the length of the bytes at
    /// `offset`.
    pub(crate) len: u64,
}

impl BlobPointer {
    /// Whether `value` is a pointer rather than an inline value.
    ///
    /// Exact, by the write path's guarantee that an inline value is never
    /// [`BLOB_POINTER_LEN`] bytes long while separation is on. Says
    /// nothing about whether an intact pointer is inside: that is
    /// [`Self::decode`].
    pub(crate) fn is_pointer(value: &[u8]) -> bool {
        value.len() == BLOB_POINTER_LEN
    }

    /// Read a pointer out of a value body.
    ///
    /// `Ok(None)` when `value` is an ordinary inline value. An error when
    /// it is pointer-shaped but says something a pointer cannot say: an
    /// unknown version, or a checksum that does not cover its bytes. Both
    /// are corruption, and a caller must never read either as "not a
    /// pointer", or a damaged pointer would be returned as a value.
    pub(crate) fn decode(value: &[u8]) -> std::io::Result<Option<Self>> {
        if !Self::is_pointer(value) {
            return Ok(None);
        }
        if value[0] != POINTER_VERSION {
            return Err(super::corrupt(format!(
                "blob pointer names format version {}, which this build does not read; \
                 version {POINTER_VERSION} is the only one it writes",
                value[0]
            )));
        }
        let stored = u32::from_le_bytes(match value[POINTER_BODY_LEN..].try_into() {
            Ok(bytes) => bytes,
            Err(_) => return Err(super::corrupt("blob pointer is shorter than its checksum")),
        });
        if checksum::blob_pointer(&value[..POINTER_BODY_LEN]) != stored {
            return Err(super::corrupt(
                "blob pointer failed its checksum: the value's file number, offset or length \
                 was damaged, and reading it would return bytes that belong to another key",
            ));
        }
        Ok(Some(Self {
            file_number: u64::from_le_bytes(read_u64(value, 1)),
            offset: u64::from_le_bytes(read_u64(value, 9)),
            len: u64::from_le_bytes(read_u64(value, 17)),
        }))
    }

    /// Write this pointer into a fresh value body.
    pub(crate) fn encode(&self) -> [u8; BLOB_POINTER_LEN] {
        let mut out = [0u8; BLOB_POINTER_LEN];
        out[0] = POINTER_VERSION;
        out[1..9].copy_from_slice(&self.file_number.to_le_bytes());
        out[9..17].copy_from_slice(&self.offset.to_le_bytes());
        out[17..25].copy_from_slice(&self.len.to_le_bytes());
        let sum = checksum::blob_pointer(&out[..POINTER_BODY_LEN]);
        out[POINTER_BODY_LEN..].copy_from_slice(&sum.to_le_bytes());
        out
    }

    /// The value's length as a `usize`, or an error when this platform
    /// cannot address it. A pointer that survives a move from a 64-bit
    /// host to a 32-bit one still describes a value the smaller host
    /// cannot hold, and that is an error about the host, not the pointer.
    pub(crate) fn len_usize(&self) -> std::io::Result<usize> {
        usize::try_from(self.len).map_err(|_| {
            super::corrupt(format!(
                "blob value of {} bytes is larger than this platform can address",
                self.len
            ))
        })
    }
}

fn read_u64(value: &[u8], at: usize) -> [u8; 8] {
    value[at..at + 8].try_into().unwrap_or_default()
}

#[cfg(test)]
mod tests {
    use super::*;

    fn ptr() -> BlobPointer {
        BlobPointer {
            file_number: 7,
            offset: 4096,
            len: 131_072,
        }
    }

    #[test]
    fn round_trips_every_field() {
        let encoded = ptr().encode();
        assert_eq!(encoded.len(), BLOB_POINTER_LEN);
        assert_eq!(BlobPointer::decode(&encoded).unwrap(), Some(ptr()));
    }

    #[test]
    fn an_ordinary_value_is_not_a_pointer() {
        assert_eq!(BlobPointer::decode(b"hello").unwrap(), None);
        assert_eq!(BlobPointer::decode(b"").unwrap(), None);
        assert_eq!(BlobPointer::decode(&[0u8; 4]).unwrap(), None);
    }

    #[test]
    fn every_damaged_byte_is_corruption() {
        // Every byte of the body is under the checksum, so a single flip
        // anywhere is refused. The version byte reports itself first.
        let good = ptr().encode();
        for at in 0..BLOB_POINTER_LEN {
            let mut encoded = good;
            encoded[at] ^= 0x01;
            assert!(
                BlobPointer::decode(&encoded).is_err(),
                "a flip at byte {at} went unnoticed"
            );
        }
    }

    #[test]
    fn a_flipped_version_byte_says_so() {
        let mut encoded = ptr().encode();
        encoded[0] = POINTER_VERSION + 1;
        let err = BlobPointer::decode(&encoded).unwrap_err();
        assert!(err.to_string().contains("format version"), "{err}");
    }

    #[test]
    fn a_damaged_body_is_corruption_not_an_inline_value() {
        let mut encoded = ptr().encode();
        // The version byte is left intact so the checksum, not the version
        // check, is what refuses this one.
        encoded[2] ^= 0xFF;
        let err = BlobPointer::decode(&encoded).unwrap_err();
        assert!(err.to_string().contains("checksum"), "{err}");
    }

    #[test]
    fn a_damaged_checksum_is_corruption() {
        let mut encoded = ptr().encode();
        encoded[POINTER_BODY_LEN] ^= 0x01;
        assert!(BlobPointer::decode(&encoded).is_err());
    }

    #[test]
    fn a_pointer_length_value_is_never_treated_as_inline() {
        // The whole discrimination rests on this: a body of exactly this
        // length is a pointer or corruption, never data.
        let body = vec![0xFFu8; BLOB_POINTER_LEN];
        assert!(BlobPointer::decode(&body).is_err());
        assert_eq!(
            BlobPointer::decode(&body[..BLOB_POINTER_LEN - 1]).unwrap(),
            None
        );
    }
}
