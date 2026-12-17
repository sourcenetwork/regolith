//! The pointer a separated value leaves in the tree.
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
//! A pointer is the body of a `VALUE_TYPE_BLOB_INDEX` entry. Its length is
//! not a test, and an entry of any other type is not a pointer whatever it
//! holds: the type byte in the internal key is what says so.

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
    /// Read a pointer out of the body of a `VALUE_TYPE_BLOB_INDEX` entry.
    ///
    /// An error, never `Ok`, when the body is not one this build can
    /// resolve: a length that is not the pointer's, an unknown version, or a
    /// checksum that does not cover its bytes. A caller must never read
    /// either as "not a pointer", or a damaged pointer would be returned as
    /// a value.
    pub(crate) fn decode(value: &[u8]) -> std::io::Result<Self> {
        if value.len() != BLOB_POINTER_LEN {
            return Err(super::corrupt(format!(
                "a blob-index entry holds {} bytes, not the {BLOB_POINTER_LEN} a pointer is",
                value.len()
            )));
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
        Ok(Self {
            file_number: u64::from_le_bytes(read_u64(value, 1)),
            offset: u64::from_le_bytes(read_u64(value, 9)),
            len: u64::from_le_bytes(read_u64(value, 17)),
        })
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
        assert_eq!(BlobPointer::decode(&encoded).unwrap(), ptr());
    }

    #[test]
    fn a_body_of_the_wrong_length_is_corruption() {
        // A type-3 entry's body is a pointer or it is damage; a caller that
        // got anything else back would be handed pointer bytes as a value.
        for body in [b"hello".as_slice(), b"", &[0u8; 4]] {
            let err = BlobPointer::decode(body).unwrap_err();
            assert!(err.to_string().contains("blob-index entry"), "{err}");
        }
        let body = vec![0xFFu8; BLOB_POINTER_LEN];
        assert!(BlobPointer::decode(&body[..BLOB_POINTER_LEN - 1]).is_err());
        assert!(BlobPointer::decode(&body).is_err());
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
}
