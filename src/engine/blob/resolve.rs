//! The one place a value body becomes the bytes a caller sees, so no read
//! resolves a pointer differently: only from a table that may hold them.

use std::io;

use super::pointer::BlobPointer;
use super::{BLOB_POINTER_LEN, corrupt};
use crate::engine::manifest::Version;

/// What a caller wants out of a body.
///
/// One function for both, so a length cannot report a pointer's 29 bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Want {
    /// The value's bytes.
    Bytes,
    /// Only the value's length, for its record's header and no read of its bytes.
    Length,
}

/// A body after resolution.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Body {
    /// The caller's own bytes are the value: hand them back with no copy.
    Inline,
    /// The bytes the pointer named, read and checked.
    Bytes(Vec<u8>),
    /// The named value's length, computed without reading it.
    Length(usize),
}

impl Body {
    /// `Inline` does not carry its length, so the caller supplies it.
    pub(crate) fn len(self, inline_len: usize) -> usize {
        match self {
            Body::Inline => inline_len,
            Body::Bytes(bytes) => bytes.len(),
            Body::Length(len) => len,
        }
    }
}

/// Resolve `value`, the body stored under `user_key`, into what `want` asks for.
///
/// A memtable hands values back as they were written, so its reads pass `false`.
pub(crate) fn body(
    version: &Version,
    user_key: &[u8],
    value: &[u8],
    may_hold_pointers: bool,
    want: Want,
) -> io::Result<Body> {
    // Not a table that may hold pointers, or not the pointer's width: the value.
    if !may_hold_pointers || !BlobPointer::is_pointer(value) {
        return Ok(Body::Inline);
    }

    // A length check cannot explain this arm: separation writes every 29-byte
    // body in such a table as a pointer, so these bytes are damage.
    let pointer = BlobPointer::decode(value)?.ok_or_else(|| {
        corrupt(format!(
            "a {BLOB_POINTER_LEN}-byte body for {user_key:?} is not a blob pointer, and the \
             table that holds it says it may hold pointers"
        ))
    })?;

    let file = version.blob_file(pointer.file_number).ok_or_else(|| {
        corrupt(format!(
            "the value for {user_key:?} lives in blob file {}, which this version does not name: \
             the file was collected while a pointer to it was still live",
            pointer.file_number
        ))
    })?;

    match want {
        Want::Bytes => Ok(Body::Bytes(file.read(
            user_key,
            pointer.offset,
            pointer.len,
        )?)),
        // The header alone, still enough to catch a damaged pointer length.
        Want::Length => {
            let len = file.value_len_at(pointer.offset)?;
            if len != pointer.len {
                return Err(corrupt(format!(
                    "blob pointer for {user_key:?} says {} bytes but the record at {} in blob \
                     file {} holds {len}",
                    pointer.len, pointer.offset, pointer.file_number
                )));
            }
            pointer.len_usize().map(Body::Length)
        }
    }
}

#[cfg(test)]
#[path = "resolve_tests.rs"]
mod tests;
