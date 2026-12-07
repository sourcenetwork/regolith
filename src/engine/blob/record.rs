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

/// Bytes of a record header before the key.
pub(crate) const RECORD_HEADER_LEN: usize = 16;
/// Largest key a record can carry. The tree's own key ceiling is far
/// below this; the bound exists so a damaged length cannot ask for a
/// reservation of arbitrary size.
const MAX_RECORD_KEY_LEN: u32 = 64 * 1024;

/// One value as it was appended, with the key it belongs to.
pub(crate) struct BlobRecordRef<'a> {
    /// The key as the tree stores it for this entry.
    pub(crate) key: &'a [u8],
    /// The value's bytes.
    pub(crate) value: &'a [u8],
}

impl BlobRecordRef<'_> {
    /// Bytes this record occupies in its file.
    pub(crate) fn encoded_len(&self) -> u64 {
        (RECORD_HEADER_LEN + self.key.len() + self.value.len()) as u64
    }

    /// Append this record to `out`.
    pub(crate) fn encode(&self, out: &mut Vec<u8>) {
        let key_len = u32::try_from(self.key.len()).expect("blob record key fits in u32");
        let value_len = u64::try_from(self.value.len()).expect("blob record value fits in u64");
        let sum = crate::engine::checksum::blob_record(self.key, self.value);
        out.reserve(RECORD_HEADER_LEN + self.key.len() + self.value.len());
        out.extend_from_slice(&sum.to_le_bytes());
        out.extend_from_slice(&key_len.to_le_bytes());
        out.extend_from_slice(&value_len.to_le_bytes());
        out.extend_from_slice(self.key);
        out.extend_from_slice(self.value);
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
    /// Bytes from the start of this record to the start of the next one.
    pub(crate) const fn encoded_len(&self) -> u64 {
        RECORD_HEADER_LEN as u64 + self.key_len as u64 + self.value_len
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
        let expected =
            self.key_len as usize + usize::try_from(self.value_len).unwrap_or(usize::MAX);
        if body.len() < expected {
            return Err(corrupt(format!(
                "blob record at offset {at} holds {} bytes after its header but describes {expected}",
                body.len()
            )));
        }
        let stored_key = &body[..self.key_len as usize];
        if stored_key != key {
            return Err(corrupt(format!(
                "blob record at offset {at} holds the key {stored_key:?} but was read for {key:?}, \
                 so its pointer names the wrong record"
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
        record.encode(&mut out);
        assert_eq!(out.len() as u64, record.encoded_len());

        let header = BlobRecordHeader::parse(&out, 0).unwrap();
        assert_eq!(header.key_len, key.len() as u32);
        assert_eq!(header.value_len, value.len() as u64);
        assert_eq!(header.encoded_len(), record.encoded_len());
        header.verify(&out[RECORD_HEADER_LEN..], key, 0).unwrap();
    }

    #[test]
    fn an_empty_value_round_trips() {
        let record = BlobRecordRef {
            key: b"k",
            value: b"",
        };
        let mut out = Vec::new();
        record.encode(&mut out);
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
        record.encode(&mut out);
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
        record.encode(&mut out);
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
        record.encode(&mut out);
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
