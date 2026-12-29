//! The one place a value body becomes the bytes a caller sees, so no read
//! resolves a pointer differently: the entry's value type says whether its
//! body is a pointer, and nothing else does.

use std::io;

use super::corrupt;
use super::pointer::BlobPointer;
use crate::engine::internal_key::VALUE_TYPE_BLOB_INDEX;
use crate::engine::manifest::Version;
use crate::slice::DbSlice;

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
    Bytes(DbSlice),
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

/// Resolve `value`, the body stored under `user_key` with value type
/// `value_type`, into what `want` asks for.
///
/// The type is the only test: a value entry's body is the value whatever its
/// length, and a blob-index entry's body is a pointer or damage. A memtable
/// holds no blob-index entry, so its reads resolve to inline.
pub(crate) fn body(
    version: &Version,
    user_key: &[u8],
    value_type: u8,
    value: &[u8],
    want: Want,
) -> io::Result<Body> {
    if value_type != VALUE_TYPE_BLOB_INDEX {
        return Ok(Body::Inline);
    }

    // A wrong length, a wrong version or a bad checksum is damage: read as
    // "not a pointer", a caller would be handed pointer bytes.
    let pointer = BlobPointer::decode(value)?;

    let file = version.blob_file(pointer.file_number).ok_or_else(|| {
        // No key bytes here: an error can be logged or handed to a caller.
        corrupt(format!(
            "a value of {} bytes lives in blob file {}, which this version does not name: \
             the file was collected while a pointer to it was still live",
            user_key.len(),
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
                    "a blob pointer says {} bytes but the record at {} in blob file {} holds \
                     {len}",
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
