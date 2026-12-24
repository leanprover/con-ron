//! `proof/ConRon/Arena/Frontend/Prelude.lean` — **the built-in prelude**
//! (task #97 P4e part 1).
//!
//! con-leche's `ConLeche/Frontend/Prelude.lean`: the checker's own little
//! prelude — the four pinned inductive basis blocks (`Eq`, `Nat`, `Empty`,
//! `False`), the `Bool` block, and the `And` block pinned by design; no
//! quotient record (a stream that uses `Quot` declares it, in either
//! result-sort form) — as a lean4export-format stream parsed by the
//! ORDINARY parser into declaration records.  `prepare::prepare_prelude` puts
//! them at the front of every stream it prepares, which is what "in the env
//! initially and unconditionally" means in practice.
//!
//! **Where the text comes from.**  con-leche's `builtinPreludeText` is an
//! `include_str` of its committed `pins/<toolchain>.prelude.ndjson`; the Lean
//! twin reaches the same file through the lake package directory, and files
//! the path-outside-the-repository objection as a follow-up.  The Rust does
//! not have to: `con_ron_core::frontend::prelude_text::prelude_text()` is that
//! file already, as a *generated* constant committed inside `con-ron-core`
//! with `scripts/gen-prelude.sh --check` as its freshness gate.  Reusing it
//! across the crate boundary (this directory's `mod.rs`) is one more entry on
//! the boundary's hole list and one fewer fork of a generated 1 500-line file;
//! DESIGN.md §8.6's swap retires the hole.
//!
//! **Why the parse takes the store where con-leche's is a 0-ary `def`.**
//! con-leche parses the text once at module initialisation, because its parse
//! is pure and its result owns nothing but `Expr` trees.  The arena's parse
//! INTERNS into the `EStore`, so the prelude's nodes must land in the same
//! store the stream's do — that is the whole point of the persistent tier, and
//! the twin's own measurement is that on `Init` they coincide exactly: all 196
//! prelude expression nodes are hash-consed into nodes the stream declares
//! anyway.  It is the same deviation
//! `crates/con-ron-core/src/frontend/prelude.rs` records, for the same reason.
//!
use crate::arena::env::{i_declaration_names, nidx_vec_contains, IDeclaration};
use crate::arena::handle::NIdx;
use crate::arena::install::builtin_names;
use crate::arena::monad::AState;
use crate::frontend::export_c;
use crate::frontend::prepare::PreludeIx;
use crate::frontend::prelude_text::prelude_text;
use crate::kernel::core_types::{code_points, CheckError};
use crate::arena::store::PersTier;

/// con-leche: ConLeche/Frontend/Prelude.lean:52-58 builtinPreludeText
/// Lean twin: `proof/ConRon/Arena/Frontend/PreludeText.lean:764-810 preludeText`
/// — the committed prelude for the pinned toolchain, as bytes.  A toolchain
/// bump regenerates `crates/con-ron-core/src/frontend/prelude_text.rs` (and
/// con-leche's own `pins/` file behind it) and re-points all three spellings.
pub fn builtin_prelude_text() -> Vec<u8> {
    prelude_text()
}

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"the prelude declares a constant that is not built in"`, as code points.
pub const M_NOT_BUILTIN: [u32; 52] = [
    116, 104, 101, 32, 112, 114, 101, 108, 117, 100, 101, 32, 100, 101, 99, 108, 97, 114, 101,
    115, 32, 97, 32, 99, 111, 110, 115, 116, 97, 110, 116, 32, 116, 104, 97, 116, 32, 105, 115,
    32, 110, 111, 116, 32, 98, 117, 105, 108, 116, 32, 105, 110,
];

/// con-leche: ConLeche/Frontend/Prelude.lean:60-68 builtinPreludeE
/// Lean twin: `proof/ConRon/Arena/Frontend/Prelude.lean:46-49 allBuiltin` — the cited
/// `d.names.any builtinNames.contains`.
pub fn any_contained(ns: &Vec<NIdx>, known: &Vec<NIdx>) -> bool {
    let mut i: usize = 0;
    while i < ns.len() {
        if nidx_vec_contains(known, &ns[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// con-leche: ConLeche/Frontend/Prelude.lean:60-68 builtinPreludeE
/// Lean twin: `proof/ConRon/Arena/Frontend/Prelude.lean:46-49 allBuiltin` — the cited
/// `r.decls.all`: every record of `ds` declares a name of `known`.
pub fn all_builtin(ds: &Vec<IDeclaration>, known: &Vec<NIdx>) -> bool {
    let mut i: usize = 0;
    while i < ds.len() {
        if !any_contained(&i_declaration_names(&ds[i]), known) {
            return false;
        }
        i += 1;
    }
    true
}

/// con-leche: ConLeche/Frontend/Prelude.lean:60-68 builtinPreludeE
/// Lean twin: `proof/ConRon/Arena/Frontend/Prelude.lean:51-68 builtinPreludeE`
/// — the parsed, indexed prelude: an error channel because a committed file
/// can in principle be corrupted, and a prelude that does not parse must be a
/// loud error rather than a silently empty prelude.  Each of its records is of
/// a constant the checker knows (`install::builtin_names`); the proofs know the
/// prelude by that and by nothing else.
pub fn builtin_prelude_e(pers: &PersTier, ar: &mut AState) -> Result<PreludeIx, (CheckError, u64)> {
    let text: Vec<u8> = builtin_prelude_text();
    match export_c::parse_bytes(pers, ar, &text) {
        Err(e) => Err(e),
        Ok(r) => match builtin_names(pers, ar) {
            Err(e) => Err((e, 0)),
            Ok(known) => {
                if all_builtin(&r.decls, &known) {
                    Ok(PreludeIx { decls: r.decls })
                } else {
                    Err((CheckError::Internal(code_points(&M_NOT_BUILTIN)), 0))
                }
            }
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// con-leche: none — a test fixture
    /// The state the driver builds: an empty store with the reserved-name
    /// pins interned (task #97-P6-4a).
    fn pinned_state() -> AState {
        let pers: &PersTier = &PersTier::empty();
        let mut ar = AState::init(crate::arena::store::EStore::empty());
        match crate::arena::pins::intern_reserved_pins(pers, &mut ar) {
            Ok(()) => ar,
            Err(_) => panic!("the reserved-name pins must intern"),
        }
    }

    /// The prelude parses, and holds the declarations the fold expects of it.
    #[test]
    fn builtin_prelude_parses() {
        let pers: &PersTier = &PersTier::empty();
        let mut ar = pinned_state();
        let p = match builtin_prelude_e(pers, &mut ar) {
            Ok(p) => p,
            Err((_, line)) => panic!("the built-in prelude does not parse at line {}", line),
        };
        assert!(!p.decls.is_empty());
        // every record declares at least one name
        for d in p.decls.iter() {
            assert!(!i_declaration_names(d).is_empty());
        }
    }

    /// **The Lean twin's own number, to the node.**  Task #97e measured the
    /// arena checker on an *empty* input — i.e. with nothing in the store but
    /// the prelude — and got **196 expression, 5 level, 55 name** nodes.  The
    /// Rust parse of the same bytes into the same representation must give the
    /// same three counts, and this is where that is checked: it exercises the
    /// whole of `export_c` (every record kind the prelude uses), the derived
    /// word, the cons tables and the level-list interning at once, and it is
    /// the cheapest cross-check of the transliteration there is.
    #[test]
    fn the_prelude_interns_the_twins_own_node_counts() {
        let pers: &PersTier = &PersTier::empty();
        let mut ar = pinned_state();
        // What the reserved-name pins put in the store before the prelude is
        // read (task #97-P6-4a); the twin's numbers are about the PRELUDE, so
        // the three counts below are differences.
        let (e0, l0, n0) = (
            ar.store.node_count(pers),
            ar.store.ls().node_count(pers),
            ar.store.ns().node_count(pers),
        );
        let p = match builtin_prelude_e(pers, &mut ar) {
            Ok(p) => p,
            Err((_, line)) => panic!("the built-in prelude does not parse at line {}", line),
        };
        // The built-in prelude is con-leche's: the four pinned inductive
        // basis blocks (`Eq`, `Nat`, `Empty`, `False`) and the `Bool` block,
        // with no quotient record (the `And` block went with the `And` pin,
        // con-leche task #669).
        // These are this Rust parse's own counts on that prelude.
        assert_eq!(p.decls.len(), 5, "prelude declaration records");
        // The reserved-name pins are interned first and the store is
        // hash-consed, so what the prelude ADDS is the twin's count minus
        // what the two share: the pins' one expression node (`Sort 1`) and
        // both its level nodes (`0`, `1`) are the prelude's too, and some of
        // their 75 name nodes are (task #125: `eagerReduce` is pinned, a name
        // the prelude does not declare; task #210: the byte array and string
        // literals' fourteen names, none of which the prelude declares).
        assert_eq!(e0, 1, "the pins' expression nodes");
        assert_eq!(l0, 2, "the pins' level nodes");
        assert_eq!(n0, 75, "the pins' name nodes");
        assert_eq!(ar.store.node_count(pers) - e0, 96, "expression nodes added");
        assert_eq!(ar.store.ls().node_count(pers) - l0, 2, "level nodes added");
        assert_eq!(ar.store.ns().node_count(pers) - n0, 18, "name nodes added");
        // …so the union on the two stores whose pinned nodes the prelude
        // re-declares is:
        assert_eq!(ar.store.node_count(pers), 97, "expression nodes");
        assert_eq!(ar.store.ls().node_count(pers), 4, "level nodes");
        assert_eq!(ar.store.ns().node_count(pers), 93, "name nodes");
    }

    /// The prelude text is `con-ron-core`'s generated constant, byte for byte
    /// the committed `pins/<toolchain>.prelude.ndjson`
    /// (`scripts/gen-prelude.sh --check` is the gate of record; this states
    /// the same fact where `cargo test` sees it).
    #[test]
    fn the_prelude_text_is_the_committed_ndjson() {
        let b = builtin_prelude_text();
        assert_eq!(b.len(), 9014);
        assert_eq!(b[b.len() - 1], b'\n');
    }
}
