//! One record in a blob file: the value, framed so that reading it back
//! checks that it is the record it was asked for.
//!
//! ```text
//! offset  len  field
//!      0    4  checksum of the key and value, little endian
//!      4    4  key length, little endian
//!      8    8  value length, little endian
//!     16    n  the key, as the tree stores it for this entry
//!   16+n    m  the value
//! ```
//!
//! # Why the key is repeated
//!
//! A pointer says where a value is, not what it is. If the key were left
//! out, a pointer that named the wrong offset would hand back a
//! well-formed value belonging to another key: the caller would receive
//! another key's bytes and nothing would notice. With the key in the
//! record, that read is a mismatch on `key.len()` or on the bytes, which
//! the reader turns into corruption.
//!
//! The key travels in its *prefixed* form, with the column family and the
//! length prefix the tree stores, so the check compares the exact bytes
//! the tree holds and a record written for one column family cannot
//! answer a read from another.
//!
//! # Why the key is also what collection needs
//!
//! A blob file is walked, not scanned by key. Repeating the key is what
//! lets the collector walk a sealed file and ask the tree, once per
//! record, whether the value is still live. Without it a collector would
//! have to scan the whole tree to find which pointers name this file.

use super::corrupt;
use crate::column_family::CF_PREFIX_LEN;
use crate::engine::internal_key::INTERNAL_KEY_SUFFIX_LEN;

/// Bytes of a record header before the key.
pub(crate) const RECORD_HEADER_LEN: usize = 16;
/// Largest key a record can carry.
///
/// The tree stores a key as a 4-byte column-family prefix in front of the
/// user's key, and [`crate::Options::max_key_size`] is itself capped at
/// `u32::MAX` minus the internal-key suffix the tree appends, so the length
/// below is exactly the longest key the tree can hold. A key the tree can
/// store is therefore always a key a record can carry; what keeps a damaged
/// length from reserving the memory it names is not this bound but
/// [`BlobRecordHeader::end`], which refuses a record that does not fit in its
/// file before anything is allocated.
const MAX_RECORD_KEY_LEN: u32 =
    (u32::MAX as usize - INTERNAL_KEY_SUFFIX_LEN + CF_PREFIX_LEN) as u32;

/// One value as it was appended, with the key it belongs to.
pub(crate) struct BlobRecordRef<'a> {
    /// The key as the tree stores it for this entry.
    pub(crate) key: &'a [u8],
    /// The value's bytes.
    pub(crate) value: &'a [u8],
}

impl BlobRecordRef<'_> {
    /// Bytes this record occupies in its file.
    #[cfg(test)]
    pub(crate) fn encoded_len(&self) -> u64 {
        (RECORD_HEADER_LEN + self.key.len() + self.value.len()) as u64
    }

    /// The record's header: checksum, key length and value length.
    pub(crate) fn header(&self) -> std::io::Result<[u8; RECORD_HEADER_LEN]> {
        let key_len = u32::try_from(self.key.len()).map_err(|_| {
            corrupt(format!(
                "a {}-byte blob record key is longer than the {MAX_RECORD_KEY_LEN}-byte limit \
                 a record can carry",
                self.key.len()
            ))
        })?;
        let value_len = u64::try_from(self.value.len()).map_err(|_| {
            corrupt(format!(
                "a {}-byte blob record value does not fit the 64-bit length a record carries",
                self.value.len()
            ))
        })?;
        let sum = crate::engine::checksum::blob_record(self.key, self.value);
        let mut out = [0u8; RECORD_HEADER_LEN];
        out[0..4].copy_from_slice(&sum.to_le_bytes());
        out[4..8].copy_from_slice(&key_len.to_le_bytes());
        out[8..16].copy_from_slice(&value_len.to_le_bytes());
        Ok(out)
    }

    /// Append this record to `out`.
    ///
    /// The lengths come off a live write rather than the disk, and the tree
    /// refuses a key or a value past their bounds long before a blob is
    /// written, so neither failure below is reachable through
    /// [`crate::Db::put`]. They are reported rather than asserted: this is
    /// the encode path of an on-disk format, and a wrong length written here
    /// would be read back as another record's bytes.
    #[cfg(test)]
    pub(crate) fn encode(&self, out: &mut Vec<u8>) -> std::io::Result<()> {
        let header = self.header()?;
        out.reserve(RECORD_HEADER_LEN + self.key.len() + self.value.len());
        out.extend_from_slice(&header);
        out.extend_from_slice(self.key);
        out.extend_from_slice(self.value);
        Ok(())
    }
}

/// The header of a record whose key and value have not been read yet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct BlobRecordHeader {
    /// Checksum over the record's key and value.
    pub(crate) checksum: u32,
    /// Length of the key that follows the header.
    pub(crate) key_len: u32,
    /// Length of the value that follows the key.
    pub(crate) value_len: u64,
}

impl BlobRecordHeader {
    /// Offset one past this record, or why the record cannot end there.
    ///
    /// Every number here comes off the disk, so every sum is checked and is
    /// reported against `available`, the bytes the file holds from `offset`
    /// onwards. A record that does not fit is corruption, and refusing it here
    /// rather than after a reservation is what keeps a damaged length from
    /// asking for the memory it names. Refusing it also means a record always
    /// advances the offset, so a walk cannot stand still.
    pub(crate) fn end(&self, offset: u64, available: u64) -> std::io::Result<u64> {
        let declared = (self.key_len as u64)
            .checked_add(self.value_len)
            .and_then(|body| body.checked_add(RECORD_HEADER_LEN as u64));
        let Some(total) = declared else {
            return Err(corrupt(format!(
                "blob record at offset {offset} declares a {}-byte key and a {}-byte value, \
                 a record longer than the address space",
                self.key_len, self.value_len
            )));
        };
        if total > available {
            return Err(corrupt(format!(
                "blob record at offset {offset} describes {total} bytes but its file has \
                 {available} from that offset"
            )));
        }
        Ok(offset + total)
    }

    /// Read the header at the start of `bytes`.
    ///
    /// `at` names the file offset the bytes came from and appears only in
    /// the error, so a caller learns which record is malformed.
    pub(crate) fn parse(bytes: &[u8], at: u64) -> std::io::Result<Self> {
        if bytes.len() < RECORD_HEADER_LEN {
            return Err(corrupt(format!(
                "blob record at offset {at} ends after {} of its {RECORD_HEADER_LEN} header bytes",
                bytes.len()
            )));
        }
        let header = Self {
            checksum: u32::from_le_bytes(match bytes[0..4].try_into() {
                Ok(bytes) => bytes,
                Err(_) => return Err(corrupt(format!("blob record at offset {at} is truncated"))),
            }),
            key_len: u32::from_le_bytes(match bytes[4..8].try_into() {
                Ok(bytes) => bytes,
                Err(_) => return Err(corrupt(format!("blob record at offset {at} is truncated"))),
            }),
            value_len: u64::from_le_bytes(match bytes[8..16].try_into() {
                Ok(bytes) => bytes,
                Err(_) => return Err(corrupt(format!("blob record at offset {at} is truncated"))),
            }),
        };
        if header.key_len > MAX_RECORD_KEY_LEN {
            return Err(corrupt(format!(
                "blob record at offset {at} claims a {}-byte key, past the {MAX_RECORD_KEY_LEN}-byte limit",
                header.key_len
            )));
        }
        Ok(header)
    }

    /// Check that the bytes after the header are the key and value this
    /// header describes, for the key the caller is holding.
    ///
    /// Both failures are corruption, and both name what went wrong: a
    /// record whose key is not the key asked for means the pointer named
    /// the wrong offset, and a record whose checksum does not cover the
    /// bytes on disk means the record was damaged.
    pub(crate) fn verify(&self, body: &[u8], key: &[u8], at: u64) -> std::io::Result<()> {
        // A length that does not fit this target cannot be a body the caller
        // holds, so it is reported rather than clamped to one it might match.
        let value_len = usize::try_from(self.value_len).map_err(|_| {
            corrupt(format!(
                "blob record at offset {at} names a {}-byte value, past what this target can hold",
                self.value_len
            ))
        })?;
        let expected = (self.key_len as usize).checked_add(value_len).ok_or_else(|| {
            corrupt(format!(
                "blob record at offset {at} names a key and value longer than this target can hold"
            ))
        })?;
        if body.len() < expected {
            return Err(corrupt(format!(
                "blob record at offset {at} holds {} bytes after its header but describes {expected}",
                body.len()
            )));
        }
        let stored_key = &body[..self.key_len as usize];
        if stored_key != key {
            return Err(corrupt(format!(
                "blob record at offset {at} holds a {}-byte key that is not the {}-byte key it was \
                 read for, so its pointer names the wrong record",
                stored_key.len(),
                key.len()
            )));
        }
        let value = &body[self.key_len as usize..expected];
        if crate::engine::checksum::blob_record(stored_key, value) != self.checksum {
            return Err(corrupt(format!(
                "blob record at offset {at} failed its checksum: the key or value bytes on disk \
                 are not the bytes that were written"
            )));
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn round_trips() {
        let key = b"\x00\x05alice";
        let value = vec![7u8; 4096];
        let record = BlobRecordRef { key, value: &value };
        let mut out = Vec::new();
        record.encode(&mut out).unwrap();
        assert_eq!(out.len() as u64, record.encoded_len());

        let header = BlobRecordHeader::parse(&out, 0).unwrap();
        assert_eq!(header.key_len, key.len() as u32);
        assert_eq!(header.value_len, value.len() as u64);
        assert_eq!(header.end(0, u64::MAX).unwrap(), record.encoded_len());
        header.verify(&out[RECORD_HEADER_LEN..], key, 0).unwrap();
    }

    #[test]
    fn a_key_past_64_kib_round_trips() {
        // A key this long is a valid write under the default 8 MiB ceiling,
        // so a record of it has to be readable: the parser's bound is the
        // tree's own, not a page or a block.
        let key = vec![b'k'; 64 * 1024 + 1];
        let value = vec![7u8; 4096];
        let record = BlobRecordRef {
            key: &key,
            value: &value,
        };
        let mut out = Vec::new();
        record.encode(&mut out).unwrap();

        let header = BlobRecordHeader::parse(&out, 0).unwrap();
        assert_eq!(header.key_len, key.len() as u32);
        header.verify(&out[RECORD_HEADER_LEN..], &key, 0).unwrap();
    }

    #[test]
    fn a_record_that_does_not_fit_its_file_is_corruption() {
        // The header is well formed; the file is 17 bytes long, so the
        // 100-byte value it declares is not there. The extent is refused
        // before a reader reserves the bytes it describes.
        let mut bytes = [0u8; RECORD_HEADER_LEN];
        bytes[4..8].copy_from_slice(&1u32.to_le_bytes());
        bytes[8..16].copy_from_slice(&100u64.to_le_bytes());
        let header = BlobRecordHeader::parse(&bytes, 0).unwrap();
        let err = header.end(0, 17).unwrap_err();
        assert!(err.to_string().contains("describes"), "{err}");
    }

    #[test]
    fn a_record_longer_than_the_address_space_is_corruption() {
        // The value length this header declares cannot be added to the
        // header and key lengths without wrapping, so it is refused rather
        // than wrapping to a short, apparently valid, extent.
        let mut bytes = [0u8; RECORD_HEADER_LEN];
        bytes[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        let header = BlobRecordHeader::parse(&bytes, 0).unwrap();
        let err = header.end(0, u64::MAX).unwrap_err();
        assert!(err.to_string().contains("address space"), "{err}");
    }

    #[test]
    fn an_empty_value_round_trips() {
        let record = BlobRecordRef {
            key: b"k",
            value: b"",
        };
        let mut out = Vec::new();
        record.encode(&mut out).unwrap();
        let header = BlobRecordHeader::parse(&out, 0).unwrap();
        header.verify(&out[RECORD_HEADER_LEN..], b"k", 0).unwrap();
    }

    #[test]
    fn the_wrong_key_is_corruption() {
        let record = BlobRecordRef {
            key: b"alice",
            value: b"payload",
        };
        let mut out = Vec::new();
        record.encode(&mut out).unwrap();
        let header = BlobRecordHeader::parse(&out, 128).unwrap();
        let err = header
            .verify(&out[RECORD_HEADER_LEN..], b"bob", 128)
            .unwrap_err();
        assert!(err.to_string().contains("wrong record"), "{err}");
    }

    #[test]
    fn a_damaged_value_is_corruption() {
        let record = BlobRecordRef {
            key: b"alice",
            value: b"payload",
        };
        let mut out = Vec::new();
        record.encode(&mut out).unwrap();
        let header = BlobRecordHeader::parse(&out, 0).unwrap();
        let last = out.len() - 1;
        out[last] ^= 0xFF;
        let err = header
            .verify(&out[RECORD_HEADER_LEN..], b"alice", 0)
            .unwrap_err();
        assert!(err.to_string().contains("checksum"), "{err}");
    }

    #[test]
    fn a_truncated_record_is_corruption() {
        let record = BlobRecordRef {
            key: b"alice",
            value: b"payload",
        };
        let mut out = Vec::new();
        record.encode(&mut out).unwrap();
        let header = BlobRecordHeader::parse(&out, 0).unwrap();
        let short = &out[RECORD_HEADER_LEN..RECORD_HEADER_LEN + 3];
        let err = header.verify(short, b"alice", 0).unwrap_err();
        assert!(err.to_string().contains("describes"), "{err}");
    }

    #[test]
    fn a_header_shorter_than_itself_is_corruption() {
        let err = BlobRecordHeader::parse(&[0u8; 8], 32).unwrap_err();
        assert!(err.to_string().contains("offset 32"), "{err}");
    }

    #[test]
    fn an_absurd_key_length_is_corruption() {
        let mut header = [0u8; RECORD_HEADER_LEN];
        header[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
        let err = BlobRecordHeader::parse(&header, 0).unwrap_err();
        assert!(err.to_string().contains("byte key"), "{err}");
    }
}
