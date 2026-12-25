//! The recovery helper refuses a record whose checksum alone is damaged (#320).
//!
//! `vsep::check_recovered` drives the crash and power-loss checks, which live in Linux-gated
//! binaries. This file compiles the same helper natively, so the checksum rule it rests on can be
//! exercised where the fault shim cannot run.

// Native-only: the helper reads and rewrites files directly.
#![cfg(not(target_arch = "wasm32"))]

use std::path::{Path, PathBuf};

use regolith::Db;
use tempfile::TempDir;

mod common;
#[path = "common/vsep.rs"]
mod vsep;

const OPS: usize = 8;
const VALUE_LEN: usize = 1500;

fn key(i: usize) -> Vec<u8> {
    format!("blob_ck_{i:04}").into_bytes()
}

fn value(i: usize) -> Vec<u8> {
    let mut v = common::fault::garbage(i as u64, VALUE_LEN);
    // No value may pass for a pointer, which starts with the format byte 1.
    v[0] = 0xFF;
    v
}

fn blob_files(db_dir: &Path) -> Vec<PathBuf> {
    let mut paths: Vec<PathBuf> = std::fs::read_dir(db_dir.join("blobs"))
        .expect("the store made a blob directory")
        .map(|entry| entry.unwrap().path())
        .filter(|path| path.extension().is_some_and(|ext| ext == "blob"))
        .collect();
    paths.sort();
    paths
}

/// The record at `at`: where its checksum is, and the key it carries.
fn first_record(path: &Path) -> (usize, Vec<u8>) {
    let bytes = std::fs::read(path).unwrap();
    let key_len = u32::from_le_bytes(bytes[4..8].try_into().unwrap()) as usize;
    (0, bytes[16..16 + key_len].to_vec())
}

/// The pointer that names the record at `at`, in the layout a `VALUE_TYPE_BLOB_INDEX` entry holds
/// it: format byte 1, the file number, the offset, the length, and a checksum this test never
/// reads. On this branch a read resolves a pointer, so the stored bytes cannot be asked for
/// through the public API; they are the same 29 bytes either way.
fn pointer_to(path: &Path, at: usize) -> Vec<u8> {
    let bytes = std::fs::read(path).unwrap();
    let file_number: u64 = path
        .file_stem()
        .and_then(|stem| stem.to_str())
        .and_then(|stem| stem.parse().ok())
        .expect("a blob file is named for its number");
    let len = u64::from_le_bytes(bytes[at + 8..at + 16].try_into().unwrap());
    let mut pointer = Vec::with_capacity(29);
    pointer.push(1);
    pointer.extend_from_slice(&file_number.to_le_bytes());
    pointer.extend_from_slice(&(at as u64).to_le_bytes());
    pointer.extend_from_slice(&len.to_le_bytes());
    pointer.extend_from_slice(&[0; 4]);
    pointer
}

/// The message a check panicked with; a check that did not panic is itself the failure.
fn panic_message(run: impl FnOnce() + std::panic::UnwindSafe) -> String {
    let payload = match std::panic::catch_unwind(run) {
        Ok(()) => panic!("the helper accepted a record whose checksum was damaged"),
        Err(payload) => payload,
    };
    match payload.downcast_ref::<String>() {
        Some(message) => message.clone(),
        None => payload
            .downcast_ref::<&str>()
            .map(|message| message.to_string())
            .unwrap_or_default(),
    }
}

/// A record whose checksum alone is changed fails the helper exactly as `BlobReader::read` fails it,
/// even though its length and its value bytes are the ones the pointer names.
#[test]
fn the_recovery_helper_refuses_a_record_whose_checksum_alone_is_damaged() {
    let tmp = TempDir::new().unwrap();
    let db_dir = tmp.path().join("db");
    {
        let db = Db::open(&db_dir, vsep::reopen_options()).unwrap();
        for i in 0..OPS {
            db.put(&key(i), &value(i)).unwrap();
        }
        db.flush().unwrap();
        db.close().unwrap();
    }

    let files = blob_files(&db_dir);
    assert!(!files.is_empty(), "no flush separated a value");
    let (at, stored_key) = first_record(&files[0]);
    let live = (0..OPS)
        .find(|i| stored_key.ends_with(&key(*i)))
        .unwrap_or_else(|| {
            panic!(
                "the first record of {} carries no key this test wrote: {:?}",
                files[0].display(),
                String::from_utf8_lossy(&stored_key)
            )
        });

    // The pointer that names the record, so `resolve` is asked for a live value. Built from the
    // record rather than read back, because a read resolves the pointer it finds.
    let body = pointer_to(&files[0], at);
    assert!(
        vsep::pointer_file(&body).is_some(),
        "the stored body is not a pointer the helper resolves"
    );

    // The checker is not vacuous: the record as written passes, and it holds the value.
    assert_eq!(vsep::resolve(&db_dir, &key(live), &body), value(live));
    let records = vsep::walk_blob_file(&files[0]);
    assert!(records > 0);

    // Damage the checksum and nothing else: the header's lengths, the key and the value stay as
    // they were, so the length checks and the byte comparison both still pass.
    flip_checksum(&files[0], at);

    let message = panic_message(|| {
        vsep::resolve(&db_dir, &key(live), &body);
    });
    assert!(
        message.contains("checksum"),
        "resolve reported {message:?}, not a checksum failure"
    );
    let path = files[0].clone();
    let message = panic_message(move || {
        vsep::walk_blob_file(&path);
    });
    assert!(
        message.contains("checksum"),
        "the walk reported {message:?}, not a checksum failure"
    );
}

fn flip_checksum(path: &Path, at: usize) {
    let mut bytes = std::fs::read(path).unwrap();
    for byte in &mut bytes[at..at + 4] {
        *byte ^= 0xFF;
    }
    std::fs::write(path, &bytes).unwrap();
}
