//! Handing a value body back to a caller: the one place a pointer becomes
//! the bytes it names.
//!
//! A separated value leaves a [`BlobPointer`]'s 29 bytes in the tree, and
//! every read that returns a body - a point `get`, a `get_parts`, a scan, an
//! iterator, a merge fold over a base value or an operand - has to turn it
//! back into the value before the caller sees it. This module is that
//! turning, in one function, so no call site can resolve a body differently
//! from another.
//!
//! # Two checks, and neither may be skipped
//!
//! [`BlobPointer::decode`] checks the pointer's own checksum: the file
//! number, offset and length the body carries are the ones that were
//! written. [`BlobReader::read`](super::file::BlobReader::read) then checks
//! the record it lands on: its length and its key must be this value's, and
//! its checksum must cover the bytes on disk. A pointer whose checksum was
//! damaged and a pointer that survived but names a damaged record are both
//! [`corrupt`](super::corrupt), and neither is ever returned as a value: a
//! caller that read a wrong body as data would write it back, and the
//! damage would spread.
//!
//! # Why the table has to say so
//!
//! A body is told from an inline value by its length alone, so a real
//! 29-byte value looks exactly like a pointer. That is why the caller
//! passes the writing table's [`may_hold_pointers`]: a body of 29 bytes is
//! resolved only from a table that says it may hold pointers. A database
//! written with separation on and then read with it off still resolves,
//! because the flag is the table's own record and not the current option.
//!
//! [`may_hold_pointers`]: crate::engine::sstable::SsTableMeta::may_hold_pointers

use std::io;

use super::pointer::BlobPointer;
use super::{BLOB_POINTER_LEN, corrupt};
use crate::engine::manifest::Version;

/// What a caller wants to come out of a body.
///
/// Two requests, one function: a body that is a pointer is decoded and
/// checked either way, so a `get_size` cannot report a pointer's 29 bytes
/// as a value's length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Want {
    /// The value's bytes.
    Bytes,
    /// Only the value's length. A separated value costs its record's header
    /// and no read of its bytes.
    Length,
}

/// What came out of a body under [`body`]'s checks.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Body {
    /// The body was not a pointer from a table that may hold them, so the
    /// caller's own bytes are the value: hand them back as they are, with
    /// no copy.
    Inline,
    /// The bytes the pointer named, read out of their blob file and
    /// checked.
    Bytes(Vec<u8>),
    /// The length of the value the pointer named, checked against the
    /// pointer's own and computed without reading the value.
    Length(usize),
}

impl Body {
    /// The length the caller asked for, taking `Inline` as written.
    pub(crate) fn len(self, inline_len: usize) -> usize {
        match self {
            Body::Inline => inline_len,
            Body::Bytes(bytes) => bytes.len(),
            Body::Length(len) => len,
        }
    }
}

/// Resolve `value`, the body stored under `user_key`, into what `want` asks
/// for.
///
/// `may_hold_pointers` is the writing table's own flag
/// ([`SsTableMeta::may_hold_pointers`]); a memtable's values were written as
/// they were handed in and are never pointers, so a caller reading one
/// passes `false`.
///
/// [`SsTableMeta::may_hold_pointers`]: crate::engine::sstable::SsTableMeta::may_hold_pointers
pub(crate) fn body(
    version: &Version,
    user_key: &[u8],
    value: &[u8],
    may_hold_pointers: bool,
    want: Want,
) -> io::Result<Body> {
    // The cheap answer first, and the one every database written with
    // separation off takes: not a table that may hold pointers, or not a
    // body of the pointer's width, so this is the value itself.
    if !may_hold_pointers || !BlobPointer::is_pointer(value) {
        return Ok(Body::Inline);
    }

    // `is_pointer` is exactly the length `decode` wants, so the `None` arm
    // cannot come from a length check. It is still an error rather than a
    // fallback to inline bytes: a table that says it may hold pointers was
    // written with separation on, and separation writes every 29-byte body
    // as a pointer, so pointer-shaped bytes here are damage.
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
        // The header alone. The record's own length is checked against the
        // pointer's, which is what a length-only caller needs and what
        // catches a pointer whose length was damaged. Its key and value are
        // not read, so this is not a verification of the record's bytes: a
        // caller that wants those asks for `Want::Bytes` and pays the read.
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
