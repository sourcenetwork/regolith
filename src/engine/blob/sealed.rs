//! Sealing blob files: the same AEAD frames the tables and the log use, under
//! a domain of their own.
//!
//! A sealed blob file is a header followed by sealed records:
//!
//! ```text
//! header   [magic: 8][key id: u32][salt: 16][nonce: 12][tag: 16]
//! record   [plain length: u64][nonce: 12][ciphertext][tag: 16]
//! ```
//!
//! The plaintext of a record is the record [`super::record`] encodes, header
//! and all, so a pointer's offset still names where its record starts and its
//! length still names the value's bytes. Each record is one frame, with the
//! associated data `[b'L'][salt][offset]`: reading one value opens only the
//! record it names, and a record copied elsewhere fails its tag.
//!
//! The key id is in the header, so a file rotates keys with the tables: the
//! key it names is the one every record of it was sealed under. The header's
//! own tag is over the bytes in front of it, so a key with the right id and the
//! wrong bytes is refused when the file is opened, not at the first read.

use std::io;
use std::ops::Range;

use crate::encryption::KeyId;
use crate::engine::seal::{DOMAIN_BLOB, Keyring, OVERHEAD, Sealer};

use super::corrupt;

/// Header magic. Its bytes 4..8 read as a record's key length, past the limit
/// any record header can carry, so an unsealed file cannot begin with it.
pub(crate) const MAGIC: [u8; 8] = [b'R', b'E', b'G', b'O', 0xFF, 0xFF, 0xFF, 0xFF];
const SALT_LEN: usize = 16;
const KEY_ID_AT: usize = 8;
const SALT_AT: usize = 12;
const SEAL_AT: usize = SALT_AT + SALT_LEN;
/// Bytes of a sealed file's header.
pub(crate) const HEADER_LEN: usize = SEAL_AT + OVERHEAD;
/// Bytes of the plaintext length in front of a sealed record's frame.
pub(crate) const FRAME_PREFIX_LEN: usize = 8;

/// The key and the identity every record of one sealed blob file is bound to.
#[derive(Clone)]
pub(crate) struct BlobSeal {
    sealer: Sealer,
    salt: [u8; SALT_LEN],
}

impl BlobSeal {
    /// The seal for a new blob file: the provider's current key and a fresh
    /// salt.
    pub(crate) fn fresh(keyring: &Keyring) -> io::Result<Self> {
        let mut salt = [0u8; SALT_LEN];
        getrandom::fill(&mut salt).map_err(|e| {
            io::Error::other(format!("the operating system gave no random bytes: {e}"))
        })?;
        Ok(Self {
            sealer: keyring.current()?,
            salt,
        })
    }

    fn aad(&self, offset: u64) -> [u8; 1 + SALT_LEN + 8] {
        let mut aad = [0u8; 1 + SALT_LEN + 8];
        aad[0] = DOMAIN_BLOB;
        aad[1..1 + SALT_LEN].copy_from_slice(&self.salt);
        aad[1 + SALT_LEN..].copy_from_slice(&offset.to_le_bytes());
        aad
    }

    /// The header bytes that carry this seal's key id and salt.
    pub(crate) fn encode_header(&self) -> io::Result<Vec<u8>> {
        let mut out = Vec::with_capacity(HEADER_LEN);
        out.extend_from_slice(&MAGIC);
        out.extend_from_slice(&self.sealer.id().0.to_le_bytes());
        out.extend_from_slice(&self.salt);
        let aad = header_aad(&out);
        self.sealer.seal_frame(&aad, &[], &mut out)?;
        Ok(out)
    }

    /// The seal of a blob file whose header is `header`, once `keyring`
    /// provides the key the header names and the header verifies under it.
    pub(crate) fn open_header(
        keyring: Option<&Keyring>,
        header: &[u8],
        file_number: u64,
    ) -> io::Result<Self> {
        let keyring = keyring.ok_or_else(|| crate::Error::KeyProviderRequired.into_io_error())?;
        if header.len() < HEADER_LEN || header[..MAGIC.len()] != MAGIC {
            return Err(corrupt(format!(
                "blob file {file_number} is sealed but its header is truncated"
            )));
        }
        let id = KeyId(u32::from_le_bytes(
            header[KEY_ID_AT..SALT_AT]
                .try_into()
                .map_err(|_| corrupt(format!("blob file {file_number} has a truncated key id")))?,
        ));
        let sealer = keyring.sealer(id)?;
        let (bound, seal) = header[..HEADER_LEN].split_at(SEAL_AT);
        if sealer
            .open_frame(&header_aad(bound), &mut seal.to_vec())
            .is_none()
        {
            return Err(corrupt(format!(
                "the header of blob file {file_number} does not verify under key id {}; the key \
                 is wrong or the file is damaged",
                id.0
            )));
        }
        let mut salt = [0u8; SALT_LEN];
        salt.copy_from_slice(&bound[SALT_AT..]);
        Ok(Self { sealer, salt })
    }

    /// Append `plain` to `out` as one sealed record written at `offset`.
    pub(crate) fn seal_record(
        &self,
        offset: u64,
        plain: &[u8],
        out: &mut Vec<u8>,
    ) -> io::Result<()> {
        let len = u64::try_from(plain.len()).map_err(|_| {
            corrupt(format!(
                "a {}-byte blob record does not fit the 64-bit length a sealed record carries",
                plain.len()
            ))
        })?;
        out.extend_from_slice(&len.to_le_bytes());
        self.sealer.seal_frame(&self.aad(offset), plain, out)
    }

    /// Open the frame `frame` (nonce, ciphertext and tag) of the record written
    /// at `offset` in place, returning where its plaintext sits in `frame`.
    pub(crate) fn open_frame(
        &self,
        offset: u64,
        frame: &mut [u8],
        file_number: u64,
    ) -> io::Result<Range<usize>> {
        self.sealer
            .open_frame(&self.aad(offset), frame)
            .ok_or_else(|| {
                corrupt(format!(
                    "blob record at offset {offset} in blob file {file_number} does not verify \
                     under key id {}; the key is wrong or the record is damaged",
                    self.sealer.id().0
                ))
            })
    }
}

/// What a header's tag covers. Longer than a record's associated data, so
/// neither tag stands for the other.
fn header_aad(bound: &[u8]) -> Vec<u8> {
    let mut aad = Vec::with_capacity(1 + bound.len());
    aad.push(DOMAIN_BLOB);
    aad.extend_from_slice(bound);
    aad
}

/// Bytes the frame holding `plain_len` plaintext bytes spans on disk:
/// prefix, nonce, ciphertext and tag.
pub(crate) fn frame_len(plain_len: usize) -> Option<usize> {
    FRAME_PREFIX_LEN
        .checked_add(OVERHEAD)?
        .checked_add(plain_len)
}

/// What a sealed record's prefix declares: the plaintext length and the bytes
/// it spans on disk, checked against the bytes the file holds from `offset`
/// onwards.
pub(crate) fn frame_extent(
    prefix: &[u8],
    offset: u64,
    file_number: u64,
    available: u64,
) -> io::Result<FrameExtent> {
    if prefix.len() < FRAME_PREFIX_LEN {
        return Err(corrupt(format!(
            "blob record at offset {offset} in blob file {file_number} ends inside its \
             {FRAME_PREFIX_LEN}-byte frame prefix"
        )));
    }
    let plain_len = u64::from_le_bytes(match prefix[..FRAME_PREFIX_LEN].try_into() {
        Ok(bytes) => bytes,
        Err(_) => {
            return Err(corrupt(format!(
                "blob record at offset {offset} in blob file {file_number} is truncated"
            )));
        }
    });
    let total = (FRAME_PREFIX_LEN as u64)
        .checked_add(OVERHEAD as u64)
        .and_then(|body| body.checked_add(plain_len))
        .ok_or_else(|| {
            corrupt(format!(
                "blob record at offset {offset} in blob file {file_number} describes a \
                 {plain_len}-byte payload, longer than the address space"
            ))
        })?;
    if total > available {
        return Err(corrupt(format!(
            "blob record at offset {offset} in blob file {file_number} describes {total} bytes \
             but its file has {available} from that offset"
        )));
    }
    let total = usize::try_from(total).map_err(|_| {
        corrupt(format!(
            "the blob record at {offset} in blob file {file_number} is longer than this target \
             can read"
        ))
    })?;
    Ok(FrameExtent { plain_len, total })
}

/// What a sealed record's frame prefix says about the record at its offset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct FrameExtent {
    /// Length of the plaintext record the frame holds.
    pub(crate) plain_len: u64,
    /// Bytes the whole frame spans on disk.
    pub(crate) total: usize,
}
