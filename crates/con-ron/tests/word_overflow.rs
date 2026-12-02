//! Streams whose counts or bound variable indices sum past `u64::MAX`
//! (issue #4, task #198): each one reached an unchecked `u64` `+` and
//! panicked (exit 3, "a worker failed [at inductive Eq, fold position 0]").
//! Every such sum now goes through `core_types::add_word`, so each stream is
//! the port's `Native` decline — exit 2, naming the word limit — in both
//! modes, and never a panic.  The fixtures are the reporter's, one per site.

use std::path::Path;
use std::process::Command;

const FIXTURES: [&str; 10] = [
    "bvar-bound-min.ndjson",
    "bvar-index-overflow.1-bound.ndjson",
    "bvar-index-overflow.2-lift.ndjson",
    "ctor-numfields-min.ndjson",
    "export-count-overflow.1-fields.ndjson",
    "export-count-overflow.2-rec-indices.ndjson",
    "export-count-overflow.3-rec-counts.ndjson",
    "rec-count-overflow.1-block-counts.ndjson",
    "rec-count-overflow.2-class-read.ndjson",
    "rec-count-overflow.3-iota-frame.ndjson",
];

#[test]
fn word_overflow_is_a_native_decline() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fixtures/word_overflow");
    for f in FIXTURES {
        for mode in ["--verified", "--trusted"] {
            let out = Command::new(env!("CARGO_BIN_EXE_con-ron"))
                .arg(mode)
                .arg("--jobs=1")
                .arg(dir.join(f))
                .output()
                .expect("con-ron runs");
            let err = String::from_utf8_lossy(&out.stderr);
            assert_eq!(out.status.code(), Some(2), "{} {}: {}", f, mode, err);
            assert!(
                err.contains("declined: a count or bound variable index does not fit a 64-bit word"),
                "{} {}: {}",
                f,
                mode,
                err
            );
            assert!(!err.contains("panicked"), "{} {}: {}", f, mode, err);
        }
    }
}
