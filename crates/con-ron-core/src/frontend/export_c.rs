//! `proof/ConRon/Arena/Frontend/ExportC.lean` — **the export parser INTO THE
//! STORE** (DESIGN.md §8.3 "Parsing", task #97 P4e part 1).
//!
//! con-leche's `ConLeche/Frontend/ExportC.lean`, clause for clause, with one
//! change: **no `Expr` is ever built**.  Where `con_ron_core::frontend::
//! export_c` keeps `IdTable<Name>` / `IdTable<Level>` / `IdTable<Expr>` of
//! *values*, this keeps `IdTable<NIdx>` / `IdTable<LIdx>` / `IdTable<EIdx>` of
//! **handles** into the persistent tier of the `EStore`; a table hit is the
//! same shared node it is there, by handle rather than by `ron::ptr` bump, so
//! the export's own sharing is preserved exactly (DESIGN.md §8.3,
//! con-leche's lesson 25).
//!
//! The scanner is NOT twinned and the prelude text is reused — see this
//! directory's `mod.rs`.  `scan_line_fwd`, `newline_from` and `IdTable` are
//! `con_ron_core::frontend::{scan_fast, scan_types}`'s, at the three handle
//! kinds.
//!
//! **Neither the projection-function rewrite nor the in-process modeller
//! exist any more** (con-leche's `uniform-inds` merge, task #105): every
//! inductive block is pushed as one `IndDecl`, unconditionally, and the
//! uniform installer (`crate::arena::inductives`, the kernel lane's) does
//! what used to need a rewrite and a generated `_model` family.
//!
//! ## Deviations
//!
//! * **`AM (StateD ⊕ RecordVerdict)` is `Result<(), LineErr>` over a
//!   `&mut EStore` and a `&mut StateD`** — one error channel with two arms
//!   instead of a monad over a sum, and both states threaded by mutable
//!   reference instead of returned.  con-leche threads `StateD` linearly for
//!   the reason Rust's `&mut` gives for free (its task-#78 note: a handler
//!   that closes over the state holds it at RC 2 and every insert inside
//!   copies it).  [`LineErr`]'s message arm carries a whole `CheckError` where
//!   con-ron-core's carries a `Vec<u32>`: `EStore::intern` declines with
//!   `Native` at the handle-index cap (DESIGN.md §8.3) and that kind has to reach
//!   the exit code.
//! * **every message is a `Vec<u32>` of code points** (DESIGN.md §3.3) built
//!   from a function-local `const M: [u32; N]` and `core_types::code_points`,
//!   with `text::cat`/`cat3`, `name::render`, `name::display_str` and `text::u64_str` for what
//!   con-leche's `s!"…"` interpolates.  `size_error` drops its interpolated
//!   byte count, as con-ron-core's does and for the same reason.  A `NIdx` in
//!   a message is READ BACK (`env::read_name`) and then rendered, which is the
//!   twin's `← readName` exactly.
//! * **`Nat` is `u64`** for every stream index and count (DESIGN.md §3.3),
//!   and con-leche's truncating `Nat` subtraction is [`sat_sub`].
//! * **the subset's helpers.**  §3.4 has no closures, no iterator adapters and
//!   no `?`, and Aeneas duplicates the code AFTER a loop into every loop exit,
//!   so a long function with loops in the middle of it is split: each loop is
//!   its own function whose tail is one line, and the caller is a chain of
//!   `match`es.  `validate_ind_d` and `install_ind_d` are the two that needed
//!   it, exactly as in con-ron-core; every piece cites the whole of the
//!   function it came out of.
//! * **the reader is not here.**  `foldChunks`/`parseFileS`
//!   (`ConLeche/Frontend/Stream.lean` since con-leche task #329) are `IO`, which DESIGN.md §8.4 forbids in (B) and which the twin does not
//!   port either; the driver owns the reads and calls [`chunk_step`] and
//!   [`chunk_finish`] in the loop [`parse_chunks`] spells out purely.
//! * **the builders read the state directly.**  Since con-leche task #329
//!   its builders (`nameOfF`, `levelOfF`, `exprOfF`, `cvOfF`, `ruleOfF`,
//!   `validateIndF`, `indBlockOfF`, `declOfF`) take the three table lookups
//!   as parameters (`Lk`), so that the rounds parse can run them over a
//!   window's partly built tables, and `processLineCoreD` is `declOf` then
//!   `pushDecl`.  The serial parse hands them the state's own tables
//!   (`StateD.lk`), which is what the port reads: the same computation, the
//!   port's own functions, each citing the builder it mirrors.

use crate::arena::env;
use crate::arena::env::{i_rec_rule_parsed, IConstantInfo, IConstantVal, IDeclaration, IRecRule};
use crate::arena::handle::{EIdx, LIdx, NIdx};
use crate::arena::monad::AState;
use crate::arena::store::{ENodeView, EStore, LNodeView, NNodeView};
use crate::frontend::types::{record_verdict_to_error, RecordVerdict};
use crate::frontend::nat_decimal;
use crate::frontend::scan_fast;
use crate::frontend::scan_types;
use crate::frontend::scan_types::{
    id_table_get, id_table_insert, id_table_singleton, scan_err_render, CVRec, DeclRec,
    ErrTag, ExprRec, HintsRec, IdTable, IndCtorRec, IndRecRec, IndTypeRec, LevelRec, LineRec,
    NameRec, RuleRec, ScanErr,
};
use crate::frontend::text;
use crate::kernel::core_types;
use crate::kernel::core_types::CheckError;
use crate::kernel::env::{IndFlags, QuotKind, ReducibilityHint};
use crate::kernel::expr;
use crate::kernel::name;
use crate::ron::hashmap::{Dup, Eq2};
// The arena's tables are the epoch-stamped open-addressed map
// (DESIGN.md's `Task #97-P6-4b`), aliased so that every use site below
// reads as it did.  `ron::hashmap::HashMap` is still what `crates/con-ron`
// uses, and is still the one with proofs.
use crate::ron::hashmap2::HashMap2 as HashMap;
use crate::arena::store::PersTier;

// ---------------------------------------------------------------------------
// The error channel (`Types.lean`'s note, `ExportC.lean`'s `fail`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/Export.lean:108 M
/// The two ways applying one line can fail: a checker error (the twin's
/// `fail`, which is `AM`'s `throw`) or a record verdict (the twin's
/// `StateD ⊕ RecordVerdict`'s right summand).  Merging them into one `Result`
/// is con-ron-core's deviation, kept; the two arms are told apart again at
/// [`line_err_to_check`], where the line number is in hand.
pub enum LineErr {
    Err(CheckError),
    Verdict(RecordVerdict),
}

/// con-leche: ConLeche/Kernel/Error.lean:15-34 CheckError
/// Lean twin: `proof/ConRon/Arena/Monad.lean:147-152 fail` — the one failure
/// primitive, lifted into the parse's merged channel.
pub fn fail<T>(e: CheckError) -> Result<T, LineErr> {
    Err(LineErr::Err(e))
}

/// con-leche: none — `fail (.internal …)`, the twin's spelling of con-leche's `throw` in `M`
/// An internal parse failure at a code-point message.
pub fn merr<T>(msg: Vec<u32>) -> Result<T, LineErr> {
    Err(LineErr::Err(core_types::internal(msg)))
}

/// con-leche: none — `.inr (.declined …)`, the decline half of `StateD ⊕ RecordVerdict`
pub fn declined<T>(what: Vec<u32>) -> Result<T, LineErr> {
    Err(LineErr::Verdict(RecordVerdict::Declined(what)))
}

/// con-leche: none — `.inr (.invalid …)`, the reject half of `StateD ⊕ RecordVerdict`
pub fn invalid<T>(what: Vec<u32>) -> Result<T, LineErr> {
    Err(LineErr::Verdict(RecordVerdict::Invalid(what)))
}

/// con-leche: none — the `AM`/verdict pair resolved against the line it was read at
/// The `applyFinalLine`/`feedChunk` arms that turn a failure into
/// `(e, line)` and a record verdict into `(v.toError, line)`.
pub fn line_err_to_check(e: LineErr, line_no: u64) -> (CheckError, u64) {
    match e {
        LineErr::Err(e) => (e, line_no),
        LineErr::Verdict(v) => (record_verdict_to_error(v), line_no),
    }
}

/// con-leche: none — `x - y` on a `Nat`, which truncates at zero; Rust's `u64` subtraction does not
/// Two message positions and one offset read it.
pub fn sat_sub(a: u64, b: u64) -> u64 {
    if a >= b {
        a - b
    } else {
        0
    }
}

/// con-leche: none — `sat_sub` on the scanner's `usize` offsets
/// A scan failure inside a line is reported at its offset IN the line.
pub fn rel_offset(off: usize, i: usize) -> usize {
    if off >= i {
        off - i
    } else {
        0
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:582-592 ScanErr.toError
/// A syntactic failure as the checker's error, at its offset in the line.  A
/// string that is not Unicode text — bytes that are not UTF-8, or an escaped
/// surrogate without its pair — denotes no `String`, so the export is
/// rejected (`Invalid`, exit 1); every other syntactic failure is malformed
/// input (`Internal`, exit 3).  Deviation: the port has one tag con-leche has
/// not got (`ErrTag::IndexOverflow`, `scan_types`' deviation 1), and under the
/// full-outcome ruling that one is `Native` — the port's own decline, and the
/// one `Native` the twin does not mirror (task #98-NATIVE,
/// `Refine2/Frontend/Shape.lean`'s `ScanOverflowErr`).  Found at task #87.
pub fn scan_err_to_check(e: &ScanErr) -> CheckError {
    match e.what {
        ErrTag::IndexOverflow => core_types::native(scan_err_render(e)),
        ErrTag::BadUtf8 => core_types::invalid(scan_err_render(e)),
        ErrTag::BadSurrogate => core_types::invalid(scan_err_render(e)),
        _ => core_types::internal(scan_err_render(e)),
    }
}

// ---------------------------------------------------------------------------
// Fuel (`ExportC.lean:72-84` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: none — the fuel every DAG walk of the frontend is run at
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:84-90 storeFuel` — the
/// store's node count, which bounds the length of any path through it because
/// a child is interned before its parent.  con-leche's walks are structural on
/// `Expr` and need none.
pub fn store_fuel(pers: &PersTier, ar: &EStore) -> u64 {
    ar.node_count(pers) as u64 + 1
}

// ---------------------------------------------------------------------------
// The direct parse state (`ExportC.lean:88-128` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ExportC.lean:57-61 StateD
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:94-107 StateD` — the
/// direct parse state: stream-index-keyed tables of HANDLES (a table hit is
/// the same shared node, named by its handle) and the parsed declarations as
/// `IDeclaration`.  Every field the modeller and the projection rewrite used
/// is gone with them (task #105).
///
/// `names` and `levels` have no default: index 0 of each is the format's
/// implicit `Name.anonymous` / `Level.zero`, and over handles that means the
/// handle those two nodes were interned at, which only [`state_d_init`] can
/// know.
pub struct StateD {
    pub names: IdTable<NIdx>,
    pub levels: IdTable<LIdx>,
    pub exprs: IdTable<EIdx>,
    pub decls: Vec<IDeclaration>,
}

/// con-leche: ConLeche/Frontend/ExportC.lean:560-562 StateD.init
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:521-530 StateD.init` —
/// the initial parse state.  Over handles it INTERNS: index 0 of the name
/// table is the format's implicit `Name.anonymous` and index 0 of the level
/// table its `Level.zero`, in the PERSISTENT tier, which is the tier the whole
/// parse appends to (`scratch_on` is `false` on `EStore::empty` and the parse
/// never enables the scratch one).
pub fn state_d_init(pers: &PersTier, ar: &mut EStore) -> Result<StateD, CheckError> {
    let n0 = match ar.intern_name(pers, NNodeView::Anonymous) {
        Err(e) => return Err(e),
        Ok(h) => h,
    };
    let l0 = match ar.intern_level(pers, LNodeView::Zero) {
        Err(e) => return Err(e),
        Ok(h) => h,
    };
    Ok(StateD {
        names: id_table_singleton(n0),
        levels: id_table_singleton(l0),
        exprs: scan_types::id_table_empty(),
        decls: Vec::new(),
    })
}

// ---------------------------------------------------------------------------
// Booking a pushed record (`ExportC.lean:65-72` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ExportC.lean:67-71 pushDecl
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:109-115 pushDecl` —
/// one parsed record, appended: the decoder keeps the file's records in the
/// file's order.  What used to sit here — the constants-and-heights
/// bookkeeping the in-process modeller read (`noteDecl`) — is gone with the
/// modeller: `pushDecl` is a plain state update now, in no monad at all.
pub fn push_decl(st: &mut StateD, d: IDeclaration) {
    st.decls.push(d);
}

// ---------------------------------------------------------------------------
// The table reads (`ExportC.lean:165-198` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ExportC.lean:73-76 StateD.name
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:117-122 StateD.name`
pub fn st_name(st: &StateD, i: u64) -> Result<NIdx, LineErr> {
    match id_table_get(&st.names, i) {
        Some(n) => Ok(n.dup2()),
        None => {
            const M_UNDEF_NAME: [u32; 21] = [
                117, 110, 100, 101, 102, 105, 110, 101, 100, 32, 110, 97, 109, 101, 32, 105,
                110, 100, 101, 120, 32,
            ];
            merr(text::cat(
                core_types::code_points(&M_UNDEF_NAME),
                &text::u64_str(i),
            ))
        }
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:78-81 StateD.level
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:124-129 StateD.level`
pub fn st_level(st: &StateD, i: u64) -> Result<LIdx, LineErr> {
    match id_table_get(&st.levels, i) {
        Some(l) => Ok(l.dup2()),
        None => {
            const M_UNDEF_LEVEL: [u32; 22] = [
                117, 110, 100, 101, 102, 105, 110, 101, 100, 32, 108, 101, 118, 101, 108,
                32, 105, 110, 100, 101, 120, 32,
            ];
            merr(text::cat(
                core_types::code_points(&M_UNDEF_LEVEL),
                &text::u64_str(i),
            ))
        }
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:83-86 StateD.expr
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:131-136 StateD.expr`
pub fn st_expr(st: &StateD, i: u64) -> Result<EIdx, LineErr> {
    match id_table_get(&st.exprs, i) {
        Some(e) => Ok(e.dup2()),
        None => {
            const M_UNDEF_EXPR: [u32; 21] = [
                117, 110, 100, 101, 102, 105, 110, 101, 100, 32, 101, 120, 112, 114, 32,
                105, 110, 100, 101, 120, 32,
            ];
            merr(text::cat(
                core_types::code_points(&M_UNDEF_EXPR),
                &text::u64_str(i),
            ))
        }
    }
}

/// con-leche: none — `is.mapM st.name`, which §3.4 forbids as an iterator adapter
/// A name-index list resolved, as an index loop whose tail is one line (the
/// parse's level-parameter and constructor lists).
pub fn st_names(st: &StateD, is: &Vec<u64>) -> Result<Vec<NIdx>, LineErr> {
    let mut out: Vec<NIdx> = Vec::with_capacity(is.len());
    let n = is.len();
    let mut i = 0usize;
    while i < n {
        match st_name(st, is[i]) {
            Err(e) => return Err(e),
            Ok(v) => out.push(v),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: none — `us.mapM st.level` (see `st_names`)
pub fn st_levels(st: &StateD, is: &Vec<u64>) -> Result<Vec<LIdx>, LineErr> {
    let mut out: Vec<LIdx> = Vec::with_capacity(is.len());
    let n = is.len();
    let mut i = 0usize;
    while i < n {
        match st_level(st, is[i]) {
            Err(e) => return Err(e),
            Ok(v) => out.push(v),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:83-86 StateD.expr
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:138-142 getDeclD` —
/// declaration-level expression lookup: the table read.  (The frontend
/// tree-size budget that used to sit here was retired at con-leche's task
/// #215.)
pub fn get_decl_d(st: &StateD, i: u64) -> Result<EIdx, LineErr> {
    st_expr(st, i)
}

// ---------------------------------------------------------------------------
// The rebinding test (`ExportC.lean:202-222` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ExportC.lean:175-177 reboundError
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:146-149 reboundError`
/// — the rebinding error, named once.  `what` is one of three
/// `const [u32; N]` literals at the call sites, con-leche's
/// `"name"`/`"level"`/`"expression"`.
pub fn rebound_error(what: &[u32], i: u64) -> Vec<u32> {
    const A_IDX: [u32; 7] = [
        32, 105, 110, 100, 101, 120, 32,
    ];
    const B_BOUND: [u32; 17] = [
        32, 105, 115, 32, 97, 108, 114, 101, 97, 100, 121, 32, 98, 111, 117, 110, 100,
    ];
    let s = text::cat3(
        core_types::code_points(what),
        &core_types::code_points(&A_IDX),
        &text::u64_str(i),
    );
    text::cat(s, &core_types::code_points(&B_BOUND))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:179-188 StateD.freshName
/// con-leche: ConLeche/Frontend/Scan/Types.lean:375-384 IdTable.bound
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:151-156 StateD.freshName`
/// — every table entry is bound once: a line that binds an index a previous
/// line already bound is a parse error.  `scan_types` has no `bound`, so the
/// test reads the table instead (`IdTable.bound_eq`, which con-leche proves
/// beside the definition).  The state is BORROWED for the reason the twin's
/// `@& StateD` and `@[noinline]` exist: con-leche measured a 17 % parse-phase
/// instruction increase when an owned read let the compiler deconstruct the
/// state before the test.
pub fn st_fresh_name(st: &StateD, i: u64) -> Result<(), LineErr> {
    match id_table_get(&st.names, i) {
        Some(_) => {
            const W_NAME: [u32; 4] = [
                110, 97, 109, 101,
            ];
            merr(rebound_error(&W_NAME, i))
        }
        None => Ok(()),
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:189-190 StateD.freshLevel
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:158-161 StateD.freshLevel`
pub fn st_fresh_level(st: &StateD, i: u64) -> Result<(), LineErr> {
    match id_table_get(&st.levels, i) {
        Some(_) => {
            const W_LEVEL: [u32; 5] = [
                108, 101, 118, 101, 108,
            ];
            merr(rebound_error(&W_LEVEL, i))
        }
        None => Ok(()),
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:191-192 StateD.freshExpr
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:163-166 StateD.freshExpr`
pub fn st_fresh_expr(st: &StateD, i: u64) -> Result<(), LineErr> {
    match id_table_get(&st.exprs, i) {
        Some(_) => {
            const W_EXPR: [u32; 10] = [
                101, 120, 112, 114, 101, 115, 115, 105, 111, 110,
            ];
            merr(rebound_error(&W_EXPR, i))
        }
        None => Ok(()),
    }
}

// ---------------------------------------------------------------------------
// Table entries (`ExportC.lean:228-282` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ExportC.lean:196-200 parseNameEntryD
/// con-leche: ConLeche/Frontend/ExportC.lean:116-120 nameOfF
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:170-182 parseNameEntryD`
/// — a name-table entry: the node is INTERNED and the table records its
/// handle.  The parent index is resolved before the freshness test, as in the
/// cited `do` block.
pub fn parse_name_entry_d(
    pers: &PersTier,
    ar: &mut EStore,
    st: &mut StateD,
    i: u64,
    r: &NameRec,
) -> Result<(), LineErr> {
    let v = match r {
        NameRec::Str(pre, s) => match st_name(st, *pre) {
            Err(e) => return Err(e),
            Ok(p) => match st_fresh_name(st, i) {
                Err(e) => return Err(e),
                Ok(()) => NNodeView::Str(p, core_types::code_points(s)),
            },
        },
        NameRec::Num(pre, k) => match st_name(st, *pre) {
            Err(e) => return Err(e),
            Ok(p) => match st_fresh_name(st, i) {
                Err(e) => return Err(e),
                Ok(()) => NNodeView::Num(p, *k),
            },
        },
    };
    match ar.intern_name(pers, v) {
        Err(e) => fail(e),
        Ok(h) => {
            id_table_insert(&mut st.names, i, h);
            Ok(())
        }
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:202-206 parseLevelEntryD
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:184-193 parseLevelEntryD`
/// — a level-table entry, interned.
pub fn parse_level_entry_d(
    pers: &PersTier,
    ar: &mut EStore,
    st: &mut StateD,
    i: u64,
    r: &LevelRec,
) -> Result<(), LineErr> {
    match st_fresh_level(st, i) {
        Err(e) => return Err(e),
        Ok(()) => {}
    }
    let v = match parse_level_rec_d(st, r) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    match ar.intern_level(pers, v) {
        Err(e) => fail(e),
        Ok(h) => {
            id_table_insert(&mut st.levels, i, h);
            Ok(())
        }
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:122-128 levelOfF
/// The node-view half of `parse_level_entry_d`: the view built from the
/// children's table handles.  Split out so the entry point is a `match` chain
/// with no `?` (§3.4), as con-ron-core's `parse_level_rec_d` is.
pub fn parse_level_rec_d(st: &StateD, r: &LevelRec) -> Result<LNodeView, LineErr> {
    match r {
        LevelRec::Succ(u) => match st_level(st, *u) {
            Err(e) => Err(e),
            Ok(a) => Ok(LNodeView::Succ(a)),
        },
        LevelRec::Max(a, b) => match st_level(st, *a) {
            Err(e) => Err(e),
            Ok(x) => match st_level(st, *b) {
                Err(e) => Err(e),
                Ok(y) => Ok(LNodeView::Max(x, y)),
            },
        },
        LevelRec::Imax(a, b) => match st_level(st, *a) {
            Err(e) => Err(e),
            Ok(x) => match st_level(st, *b) {
                Err(e) => Err(e),
                Ok(y) => Ok(LNodeView::Imax(x, y)),
            },
        },
        LevelRec::Param(n) => match st_name(st, *n) {
            Err(e) => Err(e),
            Ok(p) => Ok(LNodeView::Param(p)),
        },
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:208-212 parseExprEntryD
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:195-226 parseExprEntryD`
/// — an expression-table entry: the node is interned from the children's
/// HANDLES, and the packed derived word `Expr.data` computes is computed by
/// `intern` out of the children's derived columns (task #97a's `der_of_view`).
/// Binder names are display data the official kernel's equality and hash
/// ignore; ours are anonymous on every parsed binder, so handle equality is
/// α-equivalence downstream, exactly as `==` is in con-leche.
pub fn parse_expr_entry_d(
    pers: &PersTier,
    ar: &mut EStore,
    st: &mut StateD,
    i: u64,
    r: &ExprRec,
) -> Result<(), LineErr> {
    match st_fresh_expr(st, i) {
        Err(e) => return Err(e),
        Ok(()) => {}
    }
    match parse_expr_rec_d(pers, ar, st, r) {
        Err(e) => Err(e),
        Ok(h) => {
            id_table_insert(&mut st.exprs, i, h);
            Ok(())
        }
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:130-157 exprOfF
/// The value half of `parse_expr_entry_d` (see `parse_level_rec_d`), which
/// here INTERNS rather than returning a view: a `const` node's universe
/// arguments are one `LsIdx` of their own (`intern_levels`), which is what
/// keeps the `const` node two words (DESIGN.md §8.3), so the arm cannot hand
/// a single view back.
pub fn parse_expr_rec_d(
    pers: &PersTier,
    ar: &mut EStore,
    st: &StateD,
    r: &ExprRec,
) -> Result<EIdx, LineErr> {
    match r {
        ExprRec::Bvar(k) => match ar.intern(pers, ENodeView::BVar(*k)) {
            Err(e) => fail(e),
            Ok(h) => Ok(h),
        },
        ExprRec::Sort(u) => match st_level(st, *u) {
            Err(e) => Err(e),
            Ok(l) => match ar.intern(pers, ENodeView::Sort(l)) {
                Err(e) => fail(e),
                Ok(h) => Ok(h),
            },
        },
        ExprRec::Const(n, us) => match st_name(st, *n) {
            Err(e) => Err(e),
            Ok(nm) => match st_levels(st, us) {
                Err(e) => Err(e),
                Ok(ls) => match ar.intern_levels(pers, ls) {
                    Err(e) => fail(e),
                    Ok(lsh) => match ar.intern(pers, ENodeView::Const(nm, lsh)) {
                        Err(e) => fail(e),
                        Ok(h) => Ok(h),
                    },
                },
            },
        },
        ExprRec::App(f, a) => match st_expr(st, *f) {
            Err(e) => Err(e),
            Ok(x) => match st_expr(st, *a) {
                Err(e) => Err(e),
                Ok(y) => match ar.intern(pers, ENodeView::App(x, y)) {
                    Err(e) => fail(e),
                    Ok(h) => Ok(h),
                },
            },
        },
        ExprRec::Lam(ty, bd) => match st_expr(st, *ty) {
            Err(e) => Err(e),
            Ok(t) => match st_expr(st, *bd) {
                Err(e) => Err(e),
                Ok(b) => match ar.intern(pers, ENodeView::Lam(t, b)) {
                    Err(e) => fail(e),
                    Ok(h) => Ok(h),
                },
            },
        },
        ExprRec::ForallE(ty, bd) => match st_expr(st, *ty) {
            Err(e) => Err(e),
            Ok(t) => match st_expr(st, *bd) {
                Err(e) => Err(e),
                Ok(b) => match ar.intern(pers, ENodeView::ForallE(t, b)) {
                    Err(e) => fail(e),
                    Ok(h) => Ok(h),
                },
            },
        },
        ExprRec::LetE(ty, vl, bd) => match st_expr(st, *ty) {
            Err(e) => Err(e),
            Ok(t) => match st_expr(st, *vl) {
                Err(e) => Err(e),
                Ok(v) => match st_expr(st, *bd) {
                    Err(e) => Err(e),
                    Ok(b) => match ar.intern(pers, ENodeView::LetE(t, v, b)) {
                        Err(e) => fail(e),
                        Ok(h) => Ok(h),
                    },
                },
            },
        },
        ExprRec::Proj(tn, ix, s) => match st_name(st, *tn) {
            Err(e) => Err(e),
            Ok(t) => match st_expr(st, *s) {
                Err(e) => Err(e),
                Ok(x) => match ar.intern(pers, ENodeView::Proj(t, *ix, x)) {
                    Err(e) => fail(e),
                    Ok(h) => Ok(h),
                },
            },
        },
        ExprRec::NatVal(digits) => match nat_decimal::from_decimal(digits) {
            None => merr(scan_types::err_tag_describe(&ErrTag::BadNatVal)),
            Some(n) => match ar.intern(pers, ENodeView::Lit(expr::literal_nat(n))) {
                Err(e) => fail(e),
                Ok(h) => Ok(h),
            },
        },
        ExprRec::StrVal(s) => {
            let l = expr::literal_str(core_types::code_points(s));
            match ar.intern(pers, ENodeView::Lit(l)) {
                Err(e) => fail(e),
                Ok(h) => Ok(h),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Declaration records (`ExportC.lean:288-404` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ExportC.lean:216-222 cvOfF
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:230-237 parseCVD` — a
/// declaration's common data; the type stays a handle.  Pure in the store: it
/// is three table reads and nothing is interned.
pub fn parse_cv_d(st: &StateD, cv: &CVRec) -> Result<IConstantVal, LineErr> {
    match st_name(st, cv.name) {
        Err(e) => Err(e),
        Ok(nm) => match get_decl_d(st, cv.ty) {
            Err(e) => Err(e),
            Ok(ty) => match st_names(st, &cv.level_params) {
                Err(e) => Err(e),
                Ok(lps) => Ok(IConstantVal {
                    name: nm,
                    level_params: lps,
                    ty,
                }),
            },
        },
    }
}


/// con-leche: ConLeche/Frontend/ExportC.lean:224-230 indPiTeleLen
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:239-248 indPiTeleLen`
/// — the syntactic Π-telescope length of a declared type: official counts a
/// constructor's binders by walking `is_pi` without reducing, and the count
/// past the parameters is the `numFields` of the constructor it generates.
///
/// The twin's fuelled recursion is a `while` here (this directory's loop
/// relaxation); `-loops-to-rec` gives the recursion back.
pub fn ind_pi_tele_len(pers: &PersTier, ar: &EStore, fuel: u64, h: &EIdx) -> Result<u64, LineErr> {
    let mut n: u64 = 0;
    let mut cur = h.dup2();
    let mut left = fuel;
    while left > 0 {
        match env::view_e(pers, ar, &cur) {
            Err(e) => return fail(e),
            Ok(ENodeView::ForallE(_, b)) => {
                cur = b;
                n += 1;
            }
            Ok(_) => return Ok(n),
        }
        left -= 1;
    }
    const M_FUEL_TELE: [u32; 28] = [
        102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 105,
        110, 100, 80, 105, 84, 101, 108, 101, 76, 101, 110,
    ];
    merr(core_types::code_points(&M_FUEL_TELE))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:254-256 ruleOfF
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:250-254 parseRuleD` —
/// one recursor rule of an inductive record, resolved.  The install-computed
/// fields carry con-leche's own parse placeholders.
pub fn parse_rule_d(st: &StateD, ru: &RuleRec) -> Result<IRecRule, LineErr> {
    match st_name(st, ru.ctor) {
        Err(e) => Err(e),
        Ok(c) => match get_decl_d(st, ru.rhs) {
            Err(e) => Err(e),
            Ok(rhs) => Ok(i_rec_rule_parsed(c, ru.nfields, rhs)),
        },
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:254-256 ruleOfF
/// A recursor record's whole rule list (`r.rules.mapM (parseRuleD st)`).
pub fn parse_rules_d(st: &StateD, rus: &Vec<RuleRec>) -> Result<Vec<IRecRule>, LineErr> {
    let mut out: Vec<IRecRule> = Vec::with_capacity(rus.len());
    let n = rus.len();
    let mut i = 0usize;
    while i < n {
        match parse_rule_d(st, &rus[i]) {
            Err(e) => return Err(e),
            Ok(r) => out.push(r),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: none — `scan_types::CVRec` derives nothing (DESIGN.md §3.4)
/// `validate_ind_d` returns the block's constructor records reordered, which
/// con-leche gets for free from Lean's sharing.
pub fn cv_rec_dup(cv: &CVRec) -> CVRec {
    let mut lps: Vec<u64> = Vec::with_capacity(cv.level_params.len());
    let n = cv.level_params.len();
    let mut i = 0usize;
    while i < n {
        lps.push(cv.level_params[i]);
        i += 1;
    }
    CVRec {
        name: cv.name,
        level_params: lps,
        ty: cv.ty,
    }
}

/// con-leche: none — `scan_types::IndCtorRec` derives nothing; see `cv_rec_dup`
pub fn ind_ctor_rec_dup(c: &IndCtorRec) -> IndCtorRec {
    IndCtorRec {
        cv: cv_rec_dup(&c.cv),
        is_unsafe: c.is_unsafe,
        num_fields: c.num_fields,
        num_params: c.num_params,
        cidx: c.cidx,
        induct: c.induct,
    }
}

// ---------------------------------------------------------------------------
// `validateIndD` (`ExportC.lean:419-516` of the twin) and its pieces
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ExportC.lean:232-238 IndTypeRec.flags
/// The record's feature flags, as the checker stores them: all five keys
/// present, or none (`None`).
pub fn ind_type_rec_flags(t: &IndTypeRec) -> Option<IndFlags> {
    match (t.is_impredicative, t.is_k, t.has_projections, t.has_eta, t.has_large_elim) {
        (Some(i), Some(k), Some(p), Some(e), Some(l)) => Some(IndFlags {
            is_impredicative: i,
            is_k: k,
            has_projections: p,
            has_eta: e,
            has_large_elim: l,
        }),
        _ => None,
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:240-243 IndTypeRec.flagsPartial
/// Some but not all of the five feature-flag keys are present.
pub fn ind_type_rec_flags_partial(t: &IndTypeRec) -> bool {
    ind_type_rec_flags(t).is_none()
        && (t.is_impredicative.is_some()
            || t.is_k.is_some()
            || t.has_projections.is_some()
            || t.has_eta.is_some()
            || t.has_large_elim.is_some())
}

/// con-leche: ConLeche/Frontend/ExportC.lean:245-252 blockFlagsErr
/// The cited `tys.any (·.flagsPartial)`.
pub fn any_ty_flags_partial(tys: &Vec<IndTypeRec>) -> bool {
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        if ind_type_rec_flags_partial(&tys[i]) {
            return true;
        }
        i += 1;
    }
    false
}

/// con-leche: ConLeche/Frontend/ExportC.lean:245-252 blockFlagsErr
/// The cited `tys.all (·.flags.isSome)`.
pub fn all_ty_flagged(tys: &Vec<IndTypeRec>) -> bool {
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        if !ind_type_rec_flags(&tys[i]).is_some() {
            return false;
        }
        i += 1;
    }
    true
}

/// con-leche: ConLeche/Frontend/ExportC.lean:245-252 blockFlagsErr
/// The cited `tys.all (·.flags.isNone)`.
pub fn all_ty_unflagged(tys: &Vec<IndTypeRec>) -> bool {
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        if !ind_type_rec_flags(&tys[i]).is_none() {
            return false;
        }
        i += 1;
    }
    true
}

/// con-leche: ConLeche/Frontend/ExportC.lean:245-252 blockFlagsErr
/// What is wrong with a block's feature flags, if anything: a type record with
/// some but not all of the five, or type records that disagree on carrying
/// them.
pub fn block_flags_err(tys: &Vec<IndTypeRec>) -> Option<Vec<u32>> {
    if any_ty_flags_partial(tys) {
        const M_FLAGS_PARTIAL: [u32; 129] = [
            97, 110, 32, 105, 110, 100, 117, 99, 116, 105, 118, 101, 32, 116, 121, 112,
            101, 32, 114, 101, 99, 111, 114, 100, 32, 99, 97, 114, 114, 105, 101, 115, 32,
            115, 111, 109, 101, 32, 98, 117, 116, 32, 110, 111, 116, 32, 97, 108, 108, 32,
            111, 102, 32, 116, 104, 101, 32, 102, 101, 97, 116, 117, 114, 101, 32, 102,
            108, 97, 103, 115, 32, 105, 115, 73, 109, 112, 114, 101, 100, 105, 99, 97,
            116, 105, 118, 101, 44, 32, 105, 115, 75, 44, 32, 104, 97, 115, 80, 114, 111,
            106, 101, 99, 116, 105, 111, 110, 115, 44, 32, 104, 97, 115, 69, 116, 97, 44,
            32, 104, 97, 115, 76, 97, 114, 103, 101, 69, 108, 105, 109,
        ];
        Some(core_types::code_points(&M_FLAGS_PARTIAL))
    } else if all_ty_flagged(tys) || all_ty_unflagged(tys) {
        None
    } else {
        const M_FLAGS_DISAGREE: [u32; 79] = [
            116, 104, 101, 32, 105, 110, 100, 117, 99, 116, 105, 118, 101, 32, 98, 108, 111,
            99, 107, 39, 115, 32, 116, 121, 112, 101, 32, 114, 101, 99, 111, 114, 100, 115,
            32, 100, 105, 115, 97, 103, 114, 101, 101, 32, 111, 110, 32, 119, 104, 101, 116,
            104, 101, 114, 32, 116, 104, 101, 121, 32, 99, 97, 114, 114, 121, 32, 102, 101,
            97, 116, 117, 114, 101, 32, 102, 108, 97, 103, 115,
        ];
        Some(core_types::code_points(&M_FLAGS_DISAGREE))
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::any_ty_unsafe_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::any_ty_unsafe_refines, then delete this line
/// The cited `tys.any (·.isUnsafe)`.
pub fn any_ty_unsafe(tys: &Vec<IndTypeRec>) -> bool {
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        if tys[i].is_unsafe {
            return true;
        }
        i += 1;
    }
    false
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::any_ty_nested_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::any_ty_nested_refines, then delete this line
/// The cited `tys.any (·.numNested != 0)`.
pub fn any_ty_nested(tys: &Vec<IndTypeRec>) -> bool {
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        if tys[i].num_nested != 0 {
            return true;
        }
        i += 1;
    }
    false
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::all_num_params_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::all_num_params_refines, then delete this line
/// The cited `nPs.all (· == nPd)`.
pub fn all_num_params(tys: &Vec<IndTypeRec>, n_pd: u64) -> bool {
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        if tys[i].num_params != n_pd {
            return false;
        }
        i += 1;
    }
    true
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::ty_names_of_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::ty_names_of_refines, then delete this line
/// The cited `tys.mapM fun t => st.name t.cv.name`.
pub fn ty_names_of(st: &StateD, tys: &Vec<IndTypeRec>) -> Result<Vec<NIdx>, LineErr> {
    let mut out: Vec<NIdx> = Vec::with_capacity(tys.len());
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        match st_name(st, tys[i].cv.name) {
            Err(e) => return Err(e),
            Ok(v) => out.push(v),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::ty_types_of_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::ty_types_of_refines, then delete this line
/// The cited `tys.mapM fun t => getDeclD st t.cv.type`.
pub fn ty_types_of(st: &StateD, tys: &Vec<IndTypeRec>) -> Result<Vec<EIdx>, LineErr> {
    let mut out: Vec<EIdx> = Vec::with_capacity(tys.len());
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        match get_decl_d(st, tys[i].cv.ty) {
            Err(e) => return Err(e),
            Ok(v) => out.push(v),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::listed_ctors_of_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::listed_ctors_of_refines, then delete this line
/// The cited `tys.mapM fun t => t.ctors.mapM st.name`.
pub fn listed_ctors_of(
    st: &StateD,
    tys: &Vec<IndTypeRec>,
) -> Result<Vec<Vec<NIdx>>, LineErr> {
    let mut out: Vec<Vec<NIdx>> = Vec::with_capacity(tys.len());
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        match st_names(st, &tys[i].ctors) {
            Err(e) => return Err(e),
            Ok(v) => out.push(v),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::ctor_names_of_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::ctor_names_of_refines, then delete this line
/// The cited `cts.mapM fun c => st.name c.cv.name`.
pub fn ctor_names_of(st: &StateD, cts: &Vec<IndCtorRec>) -> Result<Vec<NIdx>, LineErr> {
    let mut out: Vec<NIdx> = Vec::with_capacity(cts.len());
    let n = cts.len();
    let mut i = 0usize;
    while i < n {
        match st_name(st, cts[i].cv.name) {
            Err(e) => return Err(e),
            Ok(v) => out.push(v),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::flatten_listed_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::flatten_listed_refines, then delete this line
/// The cited `listed.flatten`.
pub fn flatten_listed(listed: &Vec<Vec<NIdx>>) -> Vec<NIdx> {
    let mut out: Vec<NIdx> = Vec::new();
    let n = listed.len();
    let mut i = 0usize;
    while i < n {
        let m = listed[i].len();
        let mut j = 0usize;
        while j < m {
            out.push(listed[i][j].dup2());
            j += 1;
        }
        i += 1;
    }
    out
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::names_have_dup_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::names_have_dup_refines, then delete this line
/// The cited `flat.Nodup`, decided: does the flattened constructor list repeat
/// a name?  A handle-keyed set pass, as `con_ron_core::frontend::export_c`'s
/// is (a `HashMap<_, bool>`), and not the quadratic scan: Aeneas answers
/// "Returns inside of nested loops are not supported yet" to the latter
/// (measured at this task).  Handle equality is name equality, which is sound
/// because `denoteN` is injective (task #97a's `denoteN_inj`).
pub fn names_have_dup(flat: &Vec<NIdx>) -> bool {
    let mut seen: HashMap<NIdx, bool> = HashMap::with_capacity(flat.len());
    let n = flat.len();
    let mut i = 0usize;
    while i < n {
        if seen.contains_key(&flat[i]) {
            return true;
        }
        seen.insert(flat[i].dup2(), true);
        i += 1;
    }
    false
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::ctor_index_of_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::ctor_index_of_refines, then delete this line
/// The cited `ctorNames.foldl … ({}, 0)`: the constructor records by name,
/// **LAST record wins** — the cited fold's `Std.HashMap.insert` overwrites,
/// and task #87's refinement of `validateIndD` found that the difference is
/// observable (with a repeated constructor name the two sides run
/// `check_one_ctor` on *different* records).
pub fn ctor_index_of(ns: &Vec<NIdx>) -> HashMap<NIdx, u64> {
    let mut m: HashMap<NIdx, u64> = HashMap::with_capacity(ns.len());
    let n = ns.len();
    let mut i = 0usize;
    while i < n {
        m.insert(ns[i].dup2(), i as u64);
        i += 1;
    }
    m
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::no_such_ctor_error_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::no_such_ctor_error_refines, then delete this line
/// `"No such constructor {n}"`.
pub fn no_such_ctor_error(n: &Vec<u32>) -> Vec<u32> {
    const A_NOSUCH: [u32; 20] = [
        78, 111, 32, 115, 117, 99, 104, 32, 99, 111, 110, 115, 116, 114, 117, 99, 116, 111,
        114, 32,
    ];
    text::cat(core_types::code_points(&A_NOSUCH), n)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::ctor_count_error_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::ctor_count_error_refines, then delete this line
/// `"the inductive block lists {a} constructors and carries {b} constructor
/// records"`.
pub fn ctor_count_error(a: u64, b: u64) -> Vec<u32> {
    const A_LISTS: [u32; 26] = [
        116, 104, 101, 32, 105, 110, 100, 117, 99, 116, 105, 118, 101, 32, 98, 108, 111, 99,
        107, 32, 108, 105, 115, 116, 115, 32,
    ];
    const B_LISTS: [u32; 26] = [
        32, 99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114, 115, 32, 97, 110, 100, 32,
        99, 97, 114, 114, 105, 101, 115, 32,
    ];
    const C_LISTS: [u32; 20] = [
        32, 99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114, 32, 114, 101, 99, 111, 114,
        100, 115,
    ];
    let s = text::cat3(
        core_types::code_points(&A_LISTS),
        &text::u64_str(a),
        &core_types::code_points(&B_LISTS),
    );
    text::cat3(s, &text::u64_str(b), &core_types::code_points(&C_LISTS))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::cidx_error_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::cidx_error_refines, then delete this line
/// `"constructor {n} declares cidx {ci}; it is constructor {j} of {t}"`.
pub fn cidx_error(n: &Vec<u32>, ci: u64, j: u64, t: &Vec<u32>) -> Vec<u32> {
    const A_CTOR: [u32; 12] = [
        99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114, 32,
    ];
    const B_DECLARES: [u32; 10] = [
        32, 100, 101, 99, 108, 97, 114, 101, 115, 32,
    ];
    const C_CIDX: [u32; 5] = [
        99, 105, 100, 120, 32,
    ];
    const D_ITIS: [u32; 20] = [
        59, 32, 105, 116, 32, 105, 115, 32, 99, 111, 110, 115, 116, 114, 117, 99, 116, 111,
        114, 32,
    ];
    const E_OF: [u32; 4] = [
        32, 111, 102, 32,
    ];
    let s = text::cat3(
        core_types::code_points(&A_CTOR),
        n,
        &core_types::code_points(&B_DECLARES),
    );
    let s = text::cat3(s, &core_types::code_points(&C_CIDX), &text::u64_str(ci));
    let s = text::cat3(s, &core_types::code_points(&D_ITIS), &text::u64_str(j));
    text::cat3(s, &core_types::code_points(&E_OF), t)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::induct_error_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::induct_error_refines, then delete this line
/// `"constructor {n} declares induct {iw}; it is a constructor of {t}"`.
pub fn induct_error(n: &Vec<u32>, iw: &Vec<u32>, t: &Vec<u32>) -> Vec<u32> {
    const A_CTOR: [u32; 12] = [
        99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114, 32,
    ];
    const B_DECLARES: [u32; 10] = [
        32, 100, 101, 99, 108, 97, 114, 101, 115, 32,
    ];
    const C_INDUCT: [u32; 7] = [
        105, 110, 100, 117, 99, 116, 32,
    ];
    const D_CTOROF: [u32; 25] = [
        59, 32, 105, 116, 32, 105, 115, 32, 97, 32, 99, 111, 110, 115, 116, 114, 117, 99,
        116, 111, 114, 32, 111, 102, 32,
    ];
    let s = text::cat3(
        core_types::code_points(&A_CTOR),
        n,
        &core_types::code_points(&B_DECLARES),
    );
    let s = text::cat3(s, &core_types::code_points(&C_INDUCT), iw);
    text::cat3(s, &core_types::code_points(&D_CTOROF), t)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::fields_error_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::fields_error_refines, then delete this line
/// `"constructor {n} declares {f} fields at {p} parameters; its type has {b}
/// binders"`.
pub fn fields_error(n: &Vec<u32>, f: u64, p: u64, b: u64) -> Vec<u32> {
    const A_CTOR: [u32; 12] = [
        99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114, 32,
    ];
    const B_DECLARES: [u32; 10] = [
        32, 100, 101, 99, 108, 97, 114, 101, 115, 32,
    ];
    const C_FIELDS: [u32; 11] = [
        32, 102, 105, 101, 108, 100, 115, 32, 97, 116, 32,
    ];
    const D_PARAMS: [u32; 26] = [
        32, 112, 97, 114, 97, 109, 101, 116, 101, 114, 115, 59, 32, 105, 116, 115, 32, 116,
        121, 112, 101, 32, 104, 97, 115, 32,
    ];
    const E_BINDERS: [u32; 8] = [
        32, 98, 105, 110, 100, 101, 114, 115,
    ];
    let s = text::cat3(
        core_types::code_points(&A_CTOR),
        n,
        &core_types::code_points(&B_DECLARES),
    );
    let s = text::cat3(s, &text::u64_str(f), &core_types::code_points(&C_FIELDS));
    let s = text::cat3(s, &text::u64_str(p), &core_types::code_points(&D_PARAMS));
    text::cat3(s, &text::u64_str(b), &core_types::code_points(&E_BINDERS))
}

/// con-leche: none — `s!"{← readName n}"`, the twin's one message idiom
/// A name handle READ BACK and rendered: `denoteN` (`env::read_name`) then
/// `name::render`.  Every `validate_ind_d` message that names a declaration
/// goes through it, which is what keeps the arena's verdict text the pure
/// checker's word for word.
pub fn show_name(pers: &PersTier, ar: &EStore, h: &NIdx) -> Result<Vec<u32>, LineErr> {
    match env::read_name(pers, ar, h) {
        Err(e) => fail(e),
        Ok(n) => Ok(name::render(&n)),
    }
}

/// con-leche: none — `s!"{← ns.mapM readName}"`, the twin's message idiom at a list
/// A list of name handles READ BACK and rendered as Lean's `toString` of a
/// `List Name` renders, `[a, b]`, each name through `show_name`.
pub fn show_names(pers: &PersTier, ar: &EStore, ns: &Vec<NIdx>) -> Result<Vec<u32>, LineErr> {
    const OPEN: [u32; 1] = [91];
    const SEP: [u32; 2] = [44, 32];
    const CLOSE: [u32; 1] = [93];
    let mut out = core_types::code_points(&OPEN);
    let n = ns.len();
    let mut i = 0usize;
    while i < n {
        let s = match show_name(pers, ar, &ns[i]) {
            Err(e) => return Err(e),
            Ok(v) => v,
        };
        if i > 0 {
            out = text::cat(out, &core_types::code_points(&SEP));
        }
        out = text::cat(out, &s);
        i += 1;
    }
    Ok(text::cat(out, &core_types::code_points(&CLOSE)))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:258-278 allMismatchF
/// The cited `an == tyNames` on handles: the same names in the same order
/// (handle equality is name equality, `denoteN` being injective).
pub fn names_eq(a: &Vec<NIdx>, b: &Vec<NIdx>) -> bool {
    let n = a.len();
    if n != b.len() {
        return false;
    }
    let mut i = 0usize;
    while i < n {
        if !a[i].eq2(&b[i]) {
            return false;
        }
        i += 1;
    }
    true
}

/// con-leche: ConLeche/Frontend/ExportC.lean:258-278 allMismatchF
/// `"inductive type {n} lists {an} in its all field; the block's types are
/// {ts}"`.
pub fn ty_all_error(n: &Vec<u32>, an: &Vec<u32>, ts: &Vec<u32>) -> Vec<u32> {
    const A_TY: [u32; 15] = [
        105, 110, 100, 117, 99, 116, 105, 118, 101, 32, 116, 121, 112, 101, 32,
    ];
    const B_LISTS: [u32; 7] = [
        32, 108, 105, 115, 116, 115, 32,
    ];
    const C_ALL: [u32; 41] = [
        32, 105, 110, 32, 105, 116, 115, 32, 97, 108, 108, 32, 102, 105, 101, 108,
        100, 59, 32, 116, 104, 101, 32, 98, 108, 111, 99, 107, 39, 115, 32, 116,
        121, 112, 101, 115, 32, 97, 114, 101, 32,
    ];
    let s = text::cat3(core_types::code_points(&A_TY), n, &core_types::code_points(&B_LISTS));
    text::cat3(text::cat(s, an), &core_types::code_points(&C_ALL), ts)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:258-278 allMismatchF
/// `"recursor {n} lists {an} in its all field; the block's types are
/// {ts}"`.
pub fn rec_all_error(n: &Vec<u32>, an: &Vec<u32>, ts: &Vec<u32>) -> Vec<u32> {
    const A_REC: [u32; 9] = [
        114, 101, 99, 117, 114, 115, 111, 114, 32,
    ];
    const B_LISTS: [u32; 7] = [
        32, 108, 105, 115, 116, 115, 32,
    ];
    const C_ALL: [u32; 41] = [
        32, 105, 110, 32, 105, 116, 115, 32, 97, 108, 108, 32, 102, 105, 101, 108,
        100, 59, 32, 116, 104, 101, 32, 98, 108, 111, 99, 107, 39, 115, 32, 116,
        121, 112, 101, 115, 32, 97, 114, 101, 32,
    ];
    let s = text::cat3(core_types::code_points(&A_REC), n, &core_types::code_points(&B_LISTS));
    text::cat3(text::cat(s, an), &core_types::code_points(&C_ALL), ts)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:258-278 allMismatchF
/// The first loop's body at one type record: its `all`, resolved, against
/// the block's type names.  The record's own name is resolved only for the
/// message, as con-leche's `{← nm t.cv.name}` is.
pub fn check_ty_all(
    pers: &PersTier,
    ar: &EStore,
    st: &StateD,
    ty_names: &Vec<NIdx>,
    t: &IndTypeRec,
) -> Result<(), LineErr> {
    let an = match st_names(st, &t.all) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    if names_eq(&an, ty_names) {
        return Ok(());
    }
    let tn = match st_name(st, t.cv.name) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let ns = match show_name(pers, ar, &tn) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let als = match show_names(pers, ar, &an) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let ts = match show_names(pers, ar, ty_names) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    invalid(ty_all_error(&ns, &als, &ts))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:258-278 allMismatchF
/// The second loop's body at one recursor record, as `check_ty_all`.
pub fn check_rec_all(
    pers: &PersTier,
    ar: &EStore,
    st: &StateD,
    ty_names: &Vec<NIdx>,
    r: &IndRecRec,
) -> Result<(), LineErr> {
    let an = match st_names(st, &r.all) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    if names_eq(&an, ty_names) {
        return Ok(());
    }
    let rn = match st_name(st, r.cv.name) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let ns = match show_name(pers, ar, &rn) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let als = match show_names(pers, ar, &an) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let ts = match show_names(pers, ar, ty_names) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    invalid(rec_all_error(&ns, &als, &ts))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:258-278 allMismatchF
/// The first loop, `for t in tys`.
pub fn all_mismatch_tys(
    pers: &PersTier,
    ar: &EStore,
    st: &StateD,
    ty_names: &Vec<NIdx>,
    tys: &Vec<IndTypeRec>,
) -> Result<(), LineErr> {
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        match check_ty_all(pers, ar, st, ty_names, &tys[i]) {
            Err(e) => return Err(e),
            Ok(()) => {}
        }
        i += 1;
    }
    Ok(())
}

/// con-leche: ConLeche/Frontend/ExportC.lean:258-278 allMismatchF
/// The second loop, `for r in rcs`.
pub fn all_mismatch_recs(
    pers: &PersTier,
    ar: &EStore,
    st: &StateD,
    ty_names: &Vec<NIdx>,
    rcs: &Vec<IndRecRec>,
) -> Result<(), LineErr> {
    let n = rcs.len();
    let mut i = 0usize;
    while i < n {
        match check_rec_all(pers, ar, st, ty_names, &rcs[i]) {
            Err(e) => return Err(e),
            Ok(()) => {}
        }
        i += 1;
    }
    Ok(())
}

/// con-leche: ConLeche/Frontend/ExportC.lean:258-278 allMismatchF
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:256-274 allMismatchD` —
/// **the block's `all` lists** (con-leche issue #27): the first type or
/// recursor record whose `all` is not the block's type names in the block's
/// order is an `invalid` verdict.  Official's replay gathers the block from a
/// type's `all` and compares each stored recursor, `all` included, with the
/// generated one; nothing reads the list beyond this check.  Deviation:
/// con-leche returns the message as an `Option String` and its caller makes
/// the verdict; the port returns the verdict through [`LineErr`].
pub fn all_mismatch(
    pers: &PersTier,
    ar: &EStore,
    st: &StateD,
    ty_names: &Vec<NIdx>,
    tys: &Vec<IndTypeRec>,
    rcs: &Vec<IndRecRec>,
) -> Result<(), LineErr> {
    match all_mismatch_tys(pers, ar, st, ty_names, tys) {
        Err(e) => Err(e),
        Ok(()) => all_mismatch_recs(pers, ar, st, ty_names, rcs),
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::check_one_ctor_refines, then delete this line
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::check_one_ctor_refines, then delete this line
/// One constructor record, validated against the block's own declarations:
/// the redundant `cidx` and `induct` fields and the declared `numFields`.
pub fn check_one_ctor(
    pers: &PersTier,
    ar: &EStore,
    fuel: u64,
    st: &StateD,
    n: &NIdx,
    t: &NIdx,
    c: &IndCtorRec,
    j: u64,
    n_pd: u64,
) -> Result<(), LineErr> {
    match c.cidx {
        None => {}
        Some(ci) => {
            if ci != j {
                let ns = match show_name(pers, ar, n) {
                    Err(e) => return Err(e),
                    Ok(v) => v,
                };
                let ts = match show_name(pers, ar, t) {
                    Err(e) => return Err(e),
                    Ok(v) => v,
                };
                return invalid(cidx_error(&ns, ci, j, &ts));
            }
        }
    }
    match c.induct {
        None => {}
        Some(iw) => {
            let iwn = match st_name(st, iw) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            if !iwn.eq2(t) {
                let ns = match show_name(pers, ar, n) {
                    Err(e) => return Err(e),
                    Ok(v) => v,
                };
                let is = match show_name(pers, ar, &iwn) {
                    Err(e) => return Err(e),
                    Ok(v) => v,
                };
                let ts = match show_name(pers, ar, t) {
                    Err(e) => return Err(e),
                    Ok(v) => v,
                };
                return invalid(induct_error(&ns, &is, &ts));
            }
        }
    }
    // `numFields`: official counts the constructor's own Π binders without
    // reducing and stores the count past the parameters, so a record that
    // declares another number is not the generated constructor.
    let cty = match get_decl_d(st, c.cv.ty) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let b = match ind_pi_tele_len(pers, ar, fuel, &cty) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    if n_pd + c.num_fields != b {
        let ns = match show_name(pers, ar, n) {
            Err(e) => return Err(e),
            Ok(v) => v,
        };
        return invalid(fields_error(&ns, c.num_fields, n_pd, b));
    }
    Ok(())
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::order_type_ctors_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::order_type_ctors_refines, then delete this line
/// One type former's constructors, in the order the type record LISTS them,
/// each with that type `t`, its `induct`: the inner `for` of the twin's
/// reordering, with the accumulator passed by value.
pub fn order_type_ctors(
    pers: &PersTier,
    ar: &EStore,
    fuel: u64,
    st: &StateD,
    t: &NIdx,
    ns: &Vec<NIdx>,
    cts: &Vec<IndCtorRec>,
    ctor_ix: &HashMap<NIdx, u64>,
    n_pd: u64,
    out: Vec<(IndCtorRec, NIdx)>,
) -> Result<Vec<(IndCtorRec, NIdx)>, LineErr> {
    let mut out = out;
    let n = ns.len();
    let mut j: u64 = 0;
    let mut i = 0usize;
    while i < n {
        let nm = &ns[i];
        let k = match ctor_ix.get(nm) {
            None => match show_name(pers, ar, nm) {
                Err(e) => return Err(e),
                Ok(v) => return invalid(no_such_ctor_error(&v)),
            },
            Some(k) => *k as usize,
        };
        if k >= cts.len() {
            match show_name(pers, ar, nm) {
                Err(e) => return Err(e),
                Ok(v) => return invalid(no_such_ctor_error(&v)),
            }
        }
        match check_one_ctor(pers, ar, fuel, st, nm, t, &cts[k], j, n_pd) {
            Err(e) => return Err(e),
            Ok(()) => {}
        }
        out.push((ind_ctor_rec_dup(&cts[k]), t.dup2()));
        j += 1;
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::order_block_ctors_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::order_block_ctors_refines, then delete this line
/// **The constructors IN THE BLOCK'S OWN ORDER**, `types[].ctors` in type
/// order: a record array in another order is the same block, and the recursor
/// generated from it is the same one; each with the type that lists it, its
/// `induct` (the record's own claim, where it makes one, is that type).
pub fn order_block_ctors(
    pers: &PersTier,
    ar: &EStore,
    fuel: u64,
    st: &StateD,
    ty_names: &Vec<NIdx>,
    listed: &Vec<Vec<NIdx>>,
    cts: &Vec<IndCtorRec>,
    ctor_ix: &HashMap<NIdx, u64>,
    n_pd: u64,
) -> Result<Vec<(IndCtorRec, NIdx)>, LineErr> {
    let mut out: Vec<(IndCtorRec, NIdx)> = Vec::new();
    let n = ty_names.len();
    let mut t_at = 0usize;
    while t_at < n {
        match order_type_ctors(
            pers,
            ar,
            fuel,
            st,
            &ty_names[t_at],
            &listed[t_at],
            cts,
            ctor_ix,
            n_pd,
            out,
        ) {
            Err(e) => return Err(e),
            Ok(o) => out = o,
        }
        t_at += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::rec_params_error_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::rec_params_error_refines, then delete this line
/// `"recursor {rn} declares {a} parameters; the block declares {b}"`.
pub fn rec_params_error(rn: &Vec<u32>, a: u64, b: u64) -> Vec<u32> {
    const A_REC: [u32; 9] = [
        114, 101, 99, 117, 114, 115, 111, 114, 32,
    ];
    const B_DECLARES: [u32; 10] = [
        32, 100, 101, 99, 108, 97, 114, 101, 115, 32,
    ];
    const C_PARAMS: [u32; 32] = [
        32, 112, 97, 114, 97, 109, 101, 116, 101, 114, 115, 59, 32, 116, 104, 101, 32, 98,
        108, 111, 99, 107, 32, 100, 101, 99, 108, 97, 114, 101, 115, 32,
    ];
    let s = text::cat3(
        core_types::code_points(&A_REC),
        rn,
        &core_types::code_points(&B_DECLARES),
    );
    let s = text::cat3(s, &text::u64_str(a), &core_types::code_points(&C_PARAMS));
    text::cat(s, &text::u64_str(b))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::rec_motives_error_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::rec_motives_error_refines, then delete this line
/// `"recursor {rn} declares {a} motives; the block has {b} inductive types"`.
pub fn rec_motives_error(rn: &Vec<u32>, a: u64, b: u64) -> Vec<u32> {
    const A_REC: [u32; 9] = [
        114, 101, 99, 117, 114, 115, 111, 114, 32,
    ];
    const B_DECLARES: [u32; 10] = [
        32, 100, 101, 99, 108, 97, 114, 101, 115, 32,
    ];
    const C_MOTIVES: [u32; 24] = [
        32, 109, 111, 116, 105, 118, 101, 115, 59, 32, 116, 104, 101, 32, 98, 108, 111, 99,
        107, 32, 104, 97, 115, 32,
    ];
    const D_INDTYPES: [u32; 16] = [
        32, 105, 110, 100, 117, 99, 116, 105, 118, 101, 32, 116, 121, 112, 101, 115,
    ];
    let s = text::cat3(
        core_types::code_points(&A_REC),
        rn,
        &core_types::code_points(&B_DECLARES),
    );
    let s = text::cat3(s, &text::u64_str(a), &core_types::code_points(&C_MOTIVES));
    text::cat3(s, &text::u64_str(b), &core_types::code_points(&D_INDTYPES))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::rec_minors_error_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::rec_minors_error_refines, then delete this line
/// `"recursor {rn} declares {a} minor premises; the block has {b}
/// constructors"`.
pub fn rec_minors_error(rn: &Vec<u32>, a: u64, b: u64) -> Vec<u32> {
    const A_REC: [u32; 9] = [
        114, 101, 99, 117, 114, 115, 111, 114, 32,
    ];
    const B_DECLARES: [u32; 10] = [
        32, 100, 101, 99, 108, 97, 114, 101, 115, 32,
    ];
    const C_MINORS: [u32; 31] = [
        32, 109, 105, 110, 111, 114, 32, 112, 114, 101, 109, 105, 115, 101, 115, 59, 32,
        116, 104, 101, 32, 98, 108, 111, 99, 107, 32, 104, 97, 115, 32,
    ];
    const D_CTORS: [u32; 13] = [
        32, 99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114, 115,
    ];
    let s = text::cat3(
        core_types::code_points(&A_REC),
        rn,
        &core_types::code_points(&B_DECLARES),
    );
    let s = text::cat3(s, &text::u64_str(a), &core_types::code_points(&C_MINORS));
    text::cat3(s, &text::u64_str(b), &core_types::code_points(&D_CTORS))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::rec_indices_error_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::rec_indices_error_refines, then delete this line
/// `"recursor {rn} declares {a} indices; {t} has {b} at {p} parameters"`.
pub fn rec_indices_error(rn: &Vec<u32>, a: u64, t: &Vec<u32>, b: u64, p: u64) -> Vec<u32> {
    const A_REC: [u32; 9] = [
        114, 101, 99, 117, 114, 115, 111, 114, 32,
    ];
    const B_DECLARES: [u32; 10] = [
        32, 100, 101, 99, 108, 97, 114, 101, 115, 32,
    ];
    const C_INDICES: [u32; 10] = [
        32, 105, 110, 100, 105, 99, 101, 115, 59, 32,
    ];
    const D_HAS: [u32; 5] = [
        32, 104, 97, 115, 32,
    ];
    const E_AT: [u32; 4] = [
        32, 97, 116, 32,
    ];
    const F_PARAMS: [u32; 11] = [
        32, 112, 97, 114, 97, 109, 101, 116, 101, 114, 115,
    ];
    let s = text::cat3(
        core_types::code_points(&A_REC),
        rn,
        &core_types::code_points(&B_DECLARES),
    );
    let s = text::cat3(s, &text::u64_str(a), &core_types::code_points(&C_INDICES));
    let s = text::cat3(s, t, &core_types::code_points(&D_HAS));
    let s = text::cat3(s, &text::u64_str(b), &core_types::code_points(&E_AT));
    text::cat3(s, &text::u64_str(p), &core_types::code_points(&F_PARAMS))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::check_rec_indices_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::check_rec_indices_refines, then delete this line
/// `numIndices` of `T.rec` is what is left of `T`'s own telescope once the
/// parameters are peeled; unreadable at a former declared at a definition, and
/// then not checked.
pub fn check_rec_indices(
    pers: &PersTier,
    ar: &EStore,
    fuel: u64,
    rn: &NIdx,
    t_pre: &NIdx,
    num_indices: u64,
    ty_names: &Vec<NIdx>,
    ty_types: &Vec<EIdx>,
    n_pd: u64,
) -> Result<(), LineErr> {
    let n = ty_names.len();
    let mut i = 0usize;
    while i < n {
        if ty_names[i].eq2(t_pre) {
            match env::pi_sort_tele_len(pers, ar, fuel, &ty_types[i]) {
                Err(e) => return fail(e),
                Ok(None) => {}
                Ok(Some(k)) => {
                    if n_pd + num_indices != k {
                        let rs = match show_name(pers, ar, rn) {
                            Err(e) => return Err(e),
                            Ok(v) => v,
                        };
                        let ts = match show_name(pers, ar, t_pre) {
                            Err(e) => return Err(e),
                            Ok(v) => v,
                        };
                        return invalid(rec_indices_error(
                            &rs,
                            num_indices,
                            &ts,
                            sat_sub(k, n_pd),
                            n_pd,
                        ));
                    }
                }
            }
        }
        i += 1;
    }
    Ok(())
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::check_one_rec_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::check_one_rec_refines, then delete this line
/// One recursor record: the counts the GENERATED recursor carries.  Its K flag
/// is the record's own, which the fold's check compares with the block.
pub fn check_one_rec(
    pers: &PersTier,
    ar: &EStore,
    fuel: u64,
    st: &StateD,
    r: &IndRecRec,
    ty_names: &Vec<NIdx>,
    ty_types: &Vec<EIdx>,
    n_pd: u64,
    n_types: u64,
    n_ctors: u64,
) -> Result<(), LineErr> {
    let rn = match st_name(st, r.cv.name) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    if r.num_params != n_pd {
        match show_name(pers, ar, &rn) {
            Err(e) => return Err(e),
            Ok(v) => return invalid(rec_params_error(&v, r.num_params, n_pd)),
        }
    }
    if r.num_motives != n_types {
        match show_name(pers, ar, &rn) {
            Err(e) => return Err(e),
            Ok(v) => return invalid(rec_motives_error(&v, r.num_motives, n_types)),
        }
    }
    if r.num_minors != n_ctors {
        match show_name(pers, ar, &rn) {
            Err(e) => return Err(e),
            Ok(v) => return invalid(rec_minors_error(&v, r.num_minors, n_ctors)),
        }
    }
    match env::view_n(pers, ar, &rn) {
        Err(e) => fail(e),
        Ok(NNodeView::Str(t_pre, last)) => {
            const R_REC: [u32; 3] = [
                114, 101, 99,
            ];
            if text::cps_beq(&last, &R_REC) {
                check_rec_indices(pers, ar, fuel, &rn, &t_pre, r.num_indices, ty_names, ty_types, n_pd)
            } else {
                Ok(())
            }
        }
        Ok(_) => Ok(()),
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::check_rec_records_refines, then delete this line
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::check_rec_records_refines, then delete this line
/// Every recursor record of the block.  NOT run at a NESTED block — the kernel
/// specialises a nested block into a mutual one with a mimic type per nested
/// occurrence, and the recursors it generates are the SPECIALISED block's.
pub fn check_rec_records(
    pers: &PersTier,
    ar: &EStore,
    fuel: u64,
    st: &StateD,
    rcs: &Vec<IndRecRec>,
    ty_names: &Vec<NIdx>,
    ty_types: &Vec<EIdx>,
    n_pd: u64,
    n_types: u64,
    n_ctors: u64,
) -> Result<(), LineErr> {
    let n = rcs.len();
    let mut i = 0usize;
    while i < n {
        match check_one_rec(
            pers,
            ar, fuel, st, &rcs[i], ty_names, ty_types, n_pd, n_types, n_ctors,
        ) {
            Err(e) => return Err(e),
            Ok(()) => {}
        }
        i += 1;
    }
    Ok(())
}

/// con-leche: ConLeche/Frontend/ExportC.lean:280-428 validateIndF
/// con-leche: CHANGED since 0580a1aa — re-port, re-test, re-prove export_c::validate_ind_d_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:281-383 validateIndD`
/// con-leche: CHANGED since b3998526 — re-port, re-test, re-prove export_c::validate_ind_d_refines, then delete this line
/// — **an inductive record, VALIDATED**: the half of the record's processing
/// that reads the state and changes nothing.  Every guard, every verdict and
/// every message is con-leche's; what changed is that a name comparison is a
/// handle comparison and that a structural read of a type is a `view`.
///
/// Deviation: con-leche returns `RecordVerdict ⊕ (List (IndCtorRec × Name) × Nat)` and
/// the port returns the verdict through [`LineErr`], the module's one merged
/// error channel.  The twin's two `for`/`mut` loops are the functions above
/// (this module's note).
pub fn validate_ind_d(
    pers: &PersTier,
    ar: &EStore,
    st: &StateD,
    tys: &Vec<IndTypeRec>,
    cts: &Vec<IndCtorRec>,
    rcs: &Vec<IndRecRec>,
) -> Result<(Vec<(IndCtorRec, NIdx)>, u64), LineErr> {
    // an `unsafe inductive` is DECLINED, not an error
    if any_ty_unsafe(tys) {
        const M_UNSAFE_IND: [u32; 28] = [
            117, 110, 115, 97, 102, 101, 32, 105, 110, 100, 117, 99, 116, 105, 118, 101, 32,
            100, 101, 99, 108, 97, 114, 97, 116, 105, 111, 110,
        ];
        return declined(core_types::code_points(&M_UNSAFE_IND));
    }
    // THE FEATURE FLAGS: a type record carries all five or none, and a
    // block's records agree on which; the install validates what they say
    match block_flags_err(tys) {
        Some(msg) => return invalid(msg),
        None => {}
    }
    // THE DECLARED PARAMETER COUNT: well defined for the block exactly when
    // its type records AGREE on it
    let n_pd = if tys.len() == 0 { 0 } else { tys[0].num_params };
    if !all_num_params(tys, n_pd) {
        const M_NUMPARAMS: [u32; 56] = [
            105, 110, 100, 117, 99, 116, 105, 118, 101, 32, 98, 108, 111, 99, 107, 32, 119,
            104, 111, 115, 101, 32, 116, 121, 112, 101, 32, 114, 101, 99, 111, 114, 100,
            115, 32, 100, 105, 115, 97, 103, 114, 101, 101, 32, 111, 110, 32, 110, 117, 109,
            80, 97, 114, 97, 109, 115,
        ];
        return declined(core_types::code_points(&M_NUMPARAMS));
    }
    // THE BLOCK'S REDUNDANT FIELDS: consistency checks between the stream's
    // own fields, whose verdict is `.invalid` — the fold never sees such a
    // block
    let ty_names = match ty_names_of(st, tys) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    // `all` (con-leche issue #27), on the type and recursor records
    match all_mismatch(pers, ar, st, &ty_names, tys, rcs) {
        Err(e) => return Err(e),
        Ok(()) => {}
    }
    let ty_types = match ty_types_of(st, tys) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let listed = match listed_ctors_of(st, tys) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let ctor_names = match ctor_names_of(st, cts) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    let flat = flatten_listed(&listed);
    if names_have_dup(&flat) {
        const M_DUP_CTOR: [u32; 55] = [
            100, 117, 112, 108, 105, 99, 97, 116, 101, 32, 99, 111, 110, 115, 116, 114, 117,
            99, 116, 111, 114, 32, 110, 97, 109, 101, 32, 105, 110, 32, 97, 110, 32, 105,
            110, 100, 117, 99, 116, 105, 118, 101, 32, 116, 121, 112, 101, 39, 115, 32, 99,
            116, 111, 114, 115,
        ];
        return invalid(core_types::code_points(&M_DUP_CTOR));
    }
    if flat.len() != cts.len() {
        return invalid(ctor_count_error(flat.len() as u64, cts.len() as u64));
    }
    let ctor_ix = ctor_index_of(&ctor_names);
    let fuel = store_fuel(pers, ar);
    let ordered = match order_block_ctors(pers, ar, fuel, st, &ty_names, &listed, cts, &ctor_ix, n_pd)
    {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    // the recursor records: the counts the GENERATED recursor carries.  NOT at
    // a NESTED block.
    let nested = any_ty_nested(tys);
    let n_types = tys.len() as u64;
    let n_ctors = ordered.len() as u64;
    if !nested {
        match check_rec_records(
            pers,
            ar, fuel, st, rcs, &ty_names, &ty_types, n_pd, n_types, n_ctors,
        ) {
            Err(e) => return Err(e),
            Ok(()) => {}
        }
    }
    Ok((ordered, n_pd))
}

// ---------------------------------------------------------------------------
// `installIndD` (`ExportC.lean:368-391` of the twin) and its pieces
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ExportC.lean:430-447 indBlockOfF
/// The cited `types ++ ctors ++ recs`: the block's `IConstantInfo`s, built in
/// three loops each of which is its own function.
pub fn ind_block_of(
    st: &StateD,
    tys: &Vec<IndTypeRec>,
    cts: &Vec<(IndCtorRec, NIdx)>,
    rcs: &Vec<IndRecRec>,
) -> Result<Vec<IConstantInfo>, LineErr> {
    match ind_block_types(st, tys, Vec::new()) {
        Err(e) => Err(e),
        Ok(b) => match ind_block_ctors(st, cts, b) {
            Err(e) => Err(e),
            Ok(b2) => ind_block_recs(st, rcs, b2),
        },
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:430-447 indBlockOfF
/// The cited `tys.mapM`.
pub fn ind_block_types(
    st: &StateD,
    tys: &Vec<IndTypeRec>,
    out: Vec<IConstantInfo>,
) -> Result<Vec<IConstantInfo>, LineErr> {
    let mut out = out;
    let n = tys.len();
    let mut i = 0usize;
    while i < n {
        match parse_cv_d(st, &tys[i].cv) {
            Err(e) => return Err(e),
            Ok(cv) => {
                let mut caps = env::i_ind_caps_default();
                caps.flags = ind_type_rec_flags(&tys[i]);
                out.push(IConstantInfo::IndInfo(cv, caps))
            }
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:430-447 indBlockOfF
/// The cited `cts.mapM`: each constructor with the type that lists it as its
/// `induct`.
pub fn ind_block_ctors(
    st: &StateD,
    cts: &Vec<(IndCtorRec, NIdx)>,
    out: Vec<IConstantInfo>,
) -> Result<Vec<IConstantInfo>, LineErr> {
    let mut out = out;
    let n = cts.len();
    let mut i = 0usize;
    while i < n {
        let c = &cts[i].0;
        match parse_cv_d(st, &c.cv) {
            Err(e) => return Err(e),
            Ok(cv) => out.push(IConstantInfo::CtorInfo(cv, c.num_params, c.num_fields, cts[i].1.dup2())),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:430-447 indBlockOfF
/// The cited `rcs.mapM`.
pub fn ind_block_recs(
    st: &StateD,
    rcs: &Vec<IndRecRec>,
    out: Vec<IConstantInfo>,
) -> Result<Vec<IConstantInfo>, LineErr> {
    let mut out = out;
    let n = rcs.len();
    let mut i = 0usize;
    while i < n {
        let r = &rcs[i];
        let rules = match parse_rules_d(st, &r.rules) {
            Err(e) => return Err(e),
            Ok(v) => v,
        };
        match parse_cv_d(st, &r.cv) {
            Err(e) => return Err(e),
            Ok(cv) => out.push(IConstantInfo::RecInfo(
                cv,
                r.num_params + r.num_motives + r.num_minors + r.num_indices,
                r.num_params + r.num_motives + r.num_minors,
                r.k,
                rules,
            )),
        }
        i += 1;
    }
    Ok(out)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:430-447 indBlockOfF
/// con-leche: ConLeche/Frontend/ExportC.lean:507-512 processLineCoreD
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:385-410 installIndD` —
/// **an inductive record, INSTALLED**: the block's constants, pushed as one
/// `IndDecl`.  Every change to the state a validated inductive record makes
/// is here.
///
/// con-leche's own `installIndD` used to build the projection-owner table and
/// run the in-process modeller here (`registerProjOwners`, `InModel.generate`
/// through the `wants`/`inModel` gate); the uniform installer (task #105,
/// `crate::arena::inductives`, the kernel lane's) replaces both, so the parser
/// has nothing left to do but push the block.
///
/// **EVERY BLOCK IS AN `IndDecl`**: the fold recognises a pinned block by its
/// members' names (`basisNameHit`) and its check compares it with the pin.
pub fn install_ind_d(
    st: &mut StateD,
    tys: &Vec<IndTypeRec>,
    cts: Vec<(IndCtorRec, NIdx)>,
    rcs: &Vec<IndRecRec>,
    n_pd: u64,
) -> Result<(), LineErr> {
    let block = match ind_block_of(st, tys, &cts, rcs) {
        Err(e) => return Err(e),
        Ok(v) => v,
    };
    push_decl(st, IDeclaration::IndDecl(block, n_pd));
    Ok(())
}

// ---------------------------------------------------------------------------
// The line (`ExportC.lean:577-655` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ExportC.lean:449-501 declOfF
/// `"definition with safety {Display.str s}"`.
pub fn safety_error(s: &Vec<u32>) -> Vec<u32> {
    const A_SAFETY: [u32; 23] = [
        100, 101, 102, 105, 110, 105, 116, 105, 111, 110, 32, 119, 105, 116, 104, 32, 115,
        97, 102, 101, 116, 121, 32,
    ];
    text::cat(core_types::code_points(&A_SAFETY), &name::display_str(s))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:449-501 declOfF
/// `"unknown quotient kind {Display.str k}"`.
pub fn quot_kind_error(k: &Vec<u32>) -> Vec<u32> {
    const A_QUOTKIND: [u32; 22] = [
        117, 110, 107, 110, 111, 119, 110, 32, 113, 117, 111, 116, 105, 101, 110, 116, 32,
        107, 105, 110, 100, 32,
    ];
    text::cat(core_types::code_points(&A_QUOTKIND), &name::display_str(k))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:449-501 declOfF
/// The `#QUOT` record's `kind` word, as the kernel's `QuotKind`.
pub fn quot_kind_of(k: &Vec<u32>) -> Option<QuotKind> {
    const K_TYPE: [u32; 4] = [
        116, 121, 112, 101,
    ];
    const K_CTOR: [u32; 4] = [
        99, 116, 111, 114,
    ];
    const K_LIFT: [u32; 4] = [
        108, 105, 102, 116,
    ];
    const K_IND: [u32; 3] = [
        105, 110, 100,
    ];
    if text::cps_beq(k, &K_TYPE) {
        Some(QuotKind::Type)
    } else if text::cps_beq(k, &K_CTOR) {
        Some(QuotKind::Ctor)
    } else if text::cps_beq(k, &K_LIFT) {
        Some(QuotKind::Lift)
    } else if text::cps_beq(k, &K_IND) {
        Some(QuotKind::Ind)
    } else {
        None
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:507-512 processLineCoreD
/// con-leche: ConLeche/Frontend/ExportC.lean:449-501 declOfF
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:412-462 processLineCoreD`
/// — the record's own semantics: the declaration kinds, producing
/// `IDeclaration` records.  Every branch, guard and error string is
/// con-leche's; the projection-function rewrite that used to run in the
/// `.defn`/`.thm` arms is gone with the modeller (task #105), so every arm now
/// pushes the record it parsed, unconditionally, and `push_decl` no longer
/// fails — the function only needs the store IMMUTABLY, for `validate_ind_d`.
pub fn process_line_core_d(
    pers: &PersTier,
    ar: &EStore,
    st: &mut StateD,
    d: &DeclRec,
) -> Result<(), LineErr> {
    match d {
        DeclRec::Ax(cvr, is_unsafe) => {
            let cvp = match parse_cv_d(st, cvr) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            if *is_unsafe {
                const M_UNSAFE_AX: [u32; 12] = [
                    117, 110, 115, 97, 102, 101, 32, 97, 120, 105, 111, 109,
                ];
                return declined(core_types::code_points(&M_UNSAFE_AX));
            }
            // `Quot.sound` is the FOLD's: the axiom record is forwarded like
            // any other, and `sorryAx` with it.
            push_decl(st, IDeclaration::AxiomDecl(cvp));
            Ok(())
        }
        DeclRec::Defn(cvr, value, hints, safety) => {
            let cvp = match parse_cv_d(st, cvr) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            const S_SAFE: [u32; 4] = [
                115, 97, 102, 101,
            ];
            if !text::cps_beq(safety, &S_SAFE) {
                return declined(safety_error(safety));
            }
            let vl = match get_decl_d(st, *value) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            let h = match hints {
                HintsRec::Abbrev => ReducibilityHint::Abbrev,
                HintsRec::Opaque => ReducibilityHint::Opaque,
                HintsRec::Regular(n) => ReducibilityHint::Regular(*n),
            };
            push_decl(st, IDeclaration::DefnDecl(cvp, vl, h));
            Ok(())
        }
        DeclRec::Thm(cvr, value) => {
            let cvp = match parse_cv_d(st, cvr) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            let vl = match get_decl_d(st, *value) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            push_decl(st, IDeclaration::ThmDecl(cvp, vl));
            Ok(())
        }
        DeclRec::Opaq(cvr, value, is_unsafe) => {
            let cvp = match parse_cv_d(st, cvr) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            if *is_unsafe {
                const M_UNSAFE_OPAQ: [u32; 25] = [
                    117, 110, 115, 97, 102, 101, 32, 111, 112, 97, 113, 117, 101, 32, 100,
                    101, 99, 108, 97, 114, 97, 116, 105, 111, 110,
                ];
                return declined(core_types::code_points(&M_UNSAFE_OPAQ));
            }
            let vl = match get_decl_d(st, *value) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            push_decl(st, IDeclaration::OpaqueDecl(cvp, vl));
            Ok(())
        }
        DeclRec::Quot(cvr, kind) => {
            // ONE RECORD PER `#QUOT` LINE: the constant as the file declares
            // it, at the kind the file declares it at
            let cv = match parse_cv_d(st, cvr) {
                Err(e) => return Err(e),
                Ok(v) => v,
            };
            match quot_kind_of(kind) {
                None => merr(quot_kind_error(kind)),
                Some(qk) => {
                    push_decl(st, IDeclaration::QuotDecl(qk, cv));
                    Ok(())
                }
            }
        }
        DeclRec::Ind(tys, cts, rcs) => match validate_ind_d(pers, ar, st, tys, cts, rcs) {
            Err(e) => Err(e),
            Ok((cts2, n_pd)) => install_ind_d(st, tys, cts2, rcs, n_pd),
        },
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:514-521 applyDeclD
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:464-469 applyDeclD` —
/// a declaration record.  `sorryAx` is the FOLD's: the parse forwards every
/// declaration record, the `sorryAx` axiom record included.
pub fn apply_decl_d(pers: &PersTier, ar: &EStore, st: &mut StateD, d: &DeclRec) -> Result<(), LineErr> {
    process_line_core_d(pers, ar, st, d)
}

/// con-leche: ConLeche/Frontend/ExportC.lean:523-534 applyRecord
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:471-484 applyRecord` —
/// **one record applied** to the parse state.  The scanned record is
/// con-leche's own (`Scan/Fast.lean`, reused); what this does with it is
/// resolve the indices and INTERN the nodes.  The header and a blank line
/// change nothing (where they may stand is `apply_line`'s).
pub fn apply_record(pers: &PersTier, ar: &mut AState, st: &mut StateD, r: &LineRec) -> Result<(), LineErr> {
    match r {
        LineRec::Expr(i, e) => parse_expr_entry_d(pers, &mut ar.store, st, *i, e),
        LineRec::Name(i, n) => parse_name_entry_d(pers, &mut ar.store, st, *i, n),
        LineRec::Level(i, l) => parse_level_entry_d(pers, &mut ar.store, st, *i, l),
        LineRec::Decl(d) => apply_decl_d(pers, &ar.store, st, d),
        LineRec::Header => Ok(()),
        LineRec::Blank => Ok(()),
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:536-544 LineRec.placed
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:486-493 lineRecPlaced` —
/// **where a line may stand**: the format's first line is its `meta` header
/// (`first`), and every later line is a record — the header only first, every
/// other record never first, a blank line nowhere.
pub fn line_rec_placed(first: bool, r: &LineRec) -> bool {
    match r {
        LineRec::Header => first,
        LineRec::Blank => false,
        _ => !first,
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:546-550 LineRec.misplaced
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:495-500 lineRecMisplaced` —
/// what a line that stands where it may not is told.
pub fn line_rec_misplaced(r: &LineRec) -> Vec<u32> {
    match r {
        LineRec::Header => {
            const M_META: [u32; 32] = [
                97, 32, 109, 101, 116, 97, 32, 108, 105, 110, 101, 32, 97, 102, 116, 101, 114,
                32, 116, 104, 101, 32, 102, 105, 114, 115, 116, 32, 108, 105, 110, 101,
            ];
            core_types::code_points(&M_META)
        }
        LineRec::Blank => {
            const M_BLANK: [u32; 12] = [97, 32, 98, 108, 97, 110, 107, 32, 108, 105, 110, 101];
            core_types::code_points(&M_BLANK)
        }
        _ => {
            const M_FIRST: [u32; 37] = [
                116, 104, 101, 32, 102, 105, 114, 115, 116, 32, 108, 105, 110, 101, 32, 105,
                115, 32, 110, 111, 116, 32, 116, 104, 101, 32, 109, 101, 116, 97, 32, 104, 101,
                97, 100, 101, 114,
            ];
            core_types::code_points(&M_FIRST)
        }
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:552-556 applyLine
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:502-508 applyLine` —
/// **THE SEMANTIC LAYER**: one scanned line, after `line_no` lines, applied to
/// the parse state if it stands where it may.
pub fn apply_line(pers: &PersTier, ar: &mut AState, st: &mut StateD, r: &LineRec, line_no: u64) -> Result<(), LineErr> {
    if line_rec_placed(line_no == 0, r) {
        apply_record(pers, ar, st, r)
    } else {
        merr(line_rec_misplaced(r))
    }
}

// ---------------------------------------------------------------------------
// The line feed and the drivers (`ExportC.lean:663-836` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Frontend/ParseResult.lean:25-29 ParseResultD
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:512-519 ParseResultD`
/// — the direct parse result: the declarations over handles.  No arena
/// conversion: the handles already point into the persistent tier the fold
/// will read.  con-leche's receipts (the projection rewrites, the modelled
/// blocks, the generated-record counts) are gone with the modeller (task
/// #105).
pub struct ParseResultD {
    /// the FILE's declaration records, in the file's order
    pub decls: Vec<IDeclaration>,
}

/// con-leche: ConLeche/Frontend/ExportC.lean:578-579 ParseResultD.ofState
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:532-535 ParseResultD.ofState`
/// — the result: the file's records, in the file's order.
pub fn parse_result_of_state(st: StateD) -> ParseResultD {
    ParseResultD { decls: st.decls }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:594-605 applyFinalLine
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:537-549 applyFinalLine`
/// — scan and apply the LAST line of a stream, the one no newline ends,
/// after `line_no` lines.  A syntactic failure is reported at its offset in
/// the line.  con-leche calls
/// `scanLineSpec` and lets `@[csimp]` substitute `scanLineFwd`; this calls
/// `scan_line_fwd`, which is what all three binaries execute.
pub fn apply_final_line(
    pers: &PersTier,
    ar: &mut AState,
    st: &mut StateD,
    b: &[u8],
    i: usize,
    line_no: u64,
) -> Result<(), (CheckError, u64)> {
    match scan_fast::scan_line_fwd(b, i) {
        Err(e) => Err((
            scan_err_to_check(&ScanErr {
                offset: rel_offset(e.offset, i),
                what: e.what,
            }),
            line_no + 1,
        )),
        Ok((r, _)) => match apply_line(pers, ar, st, &r, line_no) {
            Err(e) => Err(line_err_to_check(e, line_no + 1)),
            Ok(()) => Ok(()),
        },
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:607-641 feedChunk
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:551-580 feedChunk` —
/// every COMPLETE line of the chunk from `i`, applied in order: the line count
/// and where the incomplete tail begins.  A line a chunk cut in half is told
/// from a malformed one by whether the rest of the chunk holds a newline at
/// all — which is why a scan failure is not immediately an error.
pub fn feed_chunk(
    pers: &PersTier,
    ar: &mut AState,
    st: &mut StateD,
    b: &[u8],
    i: usize,
    line_no: u64,
) -> Result<(u64, usize), (CheckError, u64)> {
    let mut i = i;
    let mut line_no = line_no;
    while i < b.len() {
        match scan_fast::scan_line_fwd(b, i) {
            Err(e) => {
                if scan_fast::newline_from(b, i) {
                    return Err((
                        scan_err_to_check(&ScanErr {
                            offset: rel_offset(e.offset, i),
                            what: e.what,
                        }),
                        line_no + 1,
                    ));
                }
                return Ok((line_no, i));
            }
            Ok((r, j)) => {
                // `0` is the recogniser's "the buffer ended before a newline
                // did": these bytes are an incomplete tail, not a line.
                if j == 0 {
                    return Ok((line_no, i));
                }
                match apply_line(pers, ar, st, &r, line_no) {
                    Err(e) => return Err(line_err_to_check(e, line_no + 1)),
                    Ok(()) => {}
                }
                if i >= j {
                    const M_NOPROG: [u32; 33] = [
                        116, 104, 101, 32, 108, 105, 110, 101, 32, 115, 99, 97, 110, 110,
                        101, 114, 32, 109, 97, 100, 101, 32, 110, 111, 32, 112, 114, 111,
                        103, 114, 101, 115, 115,
                    ];
                    return Err((
                        core_types::internal(core_types::code_points(&M_NOPROG)),
                        line_no + 1,
                    ));
                }
                i = j;
                line_no += 1;
            }
        }
    }
    Ok((line_no, i))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:643-644 chunkSize
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:582-584 chunkSize` — how
/// many bytes the streaming driver asks for at a time.
pub const CHUNK_SIZE: usize = 4 * 1024 * 1024;

/// con-leche: none — `USize.size`, the number of machine words
/// Rust spells it `usize::BITS`, and the comparison is in `u128` because
/// `1 << 64` does not fit the type it bounds.
pub const USIZE_SIZE: u128 = 1u128 << usize::BITS;

/// con-leche: ConLeche/Frontend/ExportC.lean:646-654 sizeError
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:586-590 sizeError` —
/// **THE SIZE GUARD**: the byte reader addresses its buffer by machine word,
/// so an input of `USize.size` bytes or more is refused before any of it is
/// read.  The error carries line 0: there is no line to name.  The port drops
/// the interpolated byte count (`2^64` renders in no `u64`), as con-ron-core's
/// does.
pub fn size_error() -> (CheckError, u64) {
    const M_SIZE: [u32; 36] = [
        97, 110, 32, 105, 110, 112, 117, 116, 32, 111, 102, 32, 85, 83, 105, 122, 101, 46,
        115, 105, 122, 101, 32, 98, 121, 116, 101, 115, 32, 111, 114, 32, 109, 111, 114, 101,
    ];
    (
        core_types::not_implemented(core_types::code_points(&M_SIZE)),
        0,
    )
}

/// con-leche: ConLeche/Frontend/ExportC.lean:656-668 parseBytes
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:592-605 parseBytes` —
/// **wholesale direct parse of a byte buffer**: the whole input fed at once,
/// then the last line.  The specification the streaming parse is proved equal
/// to.
pub fn parse_bytes(pers: &PersTier, ar: &mut AState, b: &[u8]) -> Result<ParseResultD, (CheckError, u64)> {
    if (b.len() as u128) >= USIZE_SIZE {
        return Err(size_error());
    }
    let mut st = match state_d_init(pers, &mut ar.store) {
        Err(e) => return Err((e, 0)),
        Ok(v) => v,
    };
    match feed_chunk(pers, ar, &mut st, b, 0, 0) {
        Err(e) => Err(e),
        Ok((line_no, tail)) => parse_bytes_final(pers, ar, st, b, tail, line_no),
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:656-668 parseBytes
/// The cited tail of `parseBytes`: the last line, the one no newline ends.
pub fn parse_bytes_final(
    pers: &PersTier,
    ar: &mut AState,
    st: StateD,
    b: &[u8],
    tail: usize,
    line_no: u64,
) -> Result<ParseResultD, (CheckError, u64)> {
    let mut st = st;
    if tail < b.len() {
        match apply_final_line(pers, ar, &mut st, b, tail, line_no) {
            Err(e) => return Err(e),
            Ok(()) => {}
        }
    }
    Ok(parse_result_of_state(st))
}

/// con-leche: ConLeche/Frontend/ExportC.lean:688-698 chunkStep
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:607-619 chunkStep` —
/// **one chunk of the stream, applied**: the carried incomplete tail is put in
/// front of the new bytes, every complete line of the buffer is fed, and the
/// new incomplete tail is cut off for the next chunk; `total` counts the bytes
/// read before this chunk, for the size guard.
pub fn chunk_step(
    pers: &PersTier,
    ar: &mut AState,
    st: &mut StateD,
    carry: Vec<u8>,
    line_no: u64,
    total: u64,
    buf0: &[u8],
) -> Result<(Vec<u8>, u64, u64), (CheckError, u64)> {
    if (total as u128) + (buf0.len() as u128) >= USIZE_SIZE {
        return Err(size_error());
    }
    let buf: Vec<u8> = if carry.len() == 0 {
        buf0.to_vec()
    } else {
        let mut v = carry;
        v.extend_from_slice(buf0);
        v
    };
    match feed_chunk(pers, ar, st, &buf[..], 0, line_no) {
        Err(e) => Err(e),
        Ok((line_no2, tail)) => Ok((
            buf[tail..].to_vec(),
            line_no2,
            total + (buf0.len() as u64),
        )),
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:698-705 chunkFinish
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:621-628 chunkFinish` —
/// the end of the stream: the carried tail, if any, is its last line.
pub fn chunk_finish(
    pers: &PersTier,
    ar: &mut AState,
    st: StateD,
    carry: &[u8],
    line_no: u64,
) -> Result<ParseResultD, (CheckError, u64)> {
    let mut st = st;
    if carry.len() == 0 {
        return Ok(parse_result_of_state(st));
    }
    match apply_final_line(pers, ar, &mut st, carry, 0, line_no) {
        Err(e) => Err(e),
        Ok(()) => Ok(parse_result_of_state(st)),
    }
}

/// con-leche: ConLeche/Frontend/ExportC.lean:707-726 parseChunks
/// Lean twin: `proof/ConRon/Arena/Frontend/ExportC.lean:630-644 parseChunksGo`
/// — **THE STREAMING PARSE, PURELY**: `chunk_step` folded over a list of
/// chunks, `chunk_finish` at its end — what the driver's read loop does with
/// the chunks its handle hands out, minus the reads.  The list is folded
/// whole: an empty chunk contributes nothing and the fold goes on, so the
/// parse of a list of chunks is the parse of their concatenation, however it
/// was cut.  The twin's `parseChunksGo` is this loop; `-loops-to-rec` gives it
/// back.
pub fn parse_chunks(
    pers: &PersTier,
    ar: &mut AState,
    chunks: &Vec<Vec<u8>>,
) -> Result<ParseResultD, (CheckError, u64)> {
    let mut st = match state_d_init(pers, &mut ar.store) {
        Err(e) => return Err((e, 0)),
        Ok(v) => v,
    };
    let mut carry: Vec<u8> = Vec::new();
    let mut line_no: u64 = 0;
    let mut total: u64 = 0;
    let n = chunks.len();
    let mut i = 0usize;
    while i < n {
        match chunk_step(pers, ar, &mut st, carry, line_no, total, &chunks[i][..]) {
            Err(e) => return Err(e),
            Ok((c2, l, t)) => {
                carry = c2;
                line_no = l;
                total = t;
            }
        }
        i += 1;
    }
    chunk_finish(pers, ar, st, &carry[..], line_no)
}

/// con-leche: ConLeche/Frontend/CheckerIO.lean:205-215 foldChunks
/// **Where the reader loop's bytes come from** (task #97-P5-Driver): the one
/// input seam of the parse, declared here and implemented in the driver over a
/// file handle.  `foldChunks` reads through a handle too (the class's
/// `openRead` and `read`), forward up to the file's size; this seam is a trait,
/// not the class, and reads forward to the first empty read.  The reads have no
/// model here, so the refinement is
/// stated under a hypothesis that the reads ARE a list of chunks
/// (`Refine2/Frontend/Source.lean`'s `ReadsAs`), which is the one thing about
/// the input the binary trusts.
pub trait ChunkSource {
    /// con-leche: ConLeche/Frontend/CheckerIO.lean:205-215 foldChunks
    /// The next buffer of the input, read strictly forward, never seeked:
    /// EMPTY exactly at the end of the input.  A source whose read fails
    /// answers empty too and keeps the failure for its owner, who reports it
    /// instead of any verdict.
    fn next_chunk(&mut self) -> Vec<u8>;
}

/// con-leche: ConLeche/Frontend/CheckerIO.lean:205-215 foldChunks
/// Lean twin: none — the reads have no model; `Refine2/Frontend/Source.lean`'s
/// `parse_source_eq` makes this `parse_chunks` over the chunks read.
/// **THE READER LOOP**, moved here from the driver by task #97-P5-Driver:
/// `parse_chunks`' loop with the reads interleaved — the same `state_d_init`,
/// one `chunk_step` per buffer the source hands out, and `chunk_finish` at
/// the first empty one.  The input is never held whole: each buffer is fed to
/// the step and dropped, so the source may be a pipe and no scratch file
/// exists (con-leche task #180).
pub fn parse_source<S: ChunkSource>(
    pers: &PersTier,
    ar: &mut AState,
    src: &mut S,
) -> Result<ParseResultD, (CheckError, u64)> {
    let mut st = match state_d_init(pers, &mut ar.store) {
        Err(e) => return Err((e, 0)),
        Ok(v) => v,
    };
    let mut carry: Vec<u8> = Vec::new();
    let mut line_no: u64 = 0;
    let mut total: u64 = 0;
    loop {
        let buf: Vec<u8> = src.next_chunk();
        if buf.len() == 0 {
            return chunk_finish(pers, ar, st, &carry[..], line_no);
        }
        match chunk_step(pers, ar, &mut st, carry, line_no, total, &buf[..]) {
            Err(e) => return Err(e),
            Ok((c2, l, t)) => {
                carry = c2;
                line_no = l;
                total = t;
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::kernel::env as cenv;

    /// The hand-written export snippets of `con_ron_core::frontend::
    /// export_c`'s tests, which are con-leche's own fixtures in miniature.
    /// The Lean twin of task #97e has no `#guard`s of its own — it was
    /// measured against the 348 e2e fixtures and `Init` — so these are the
    /// snippets both Rust parsers are checked on, and the point of the
    /// comparison is that the arena's answers are the tree parser's.
    fn minimal() -> &'static str {
        concat!(
            "{\"meta\":{\"exporter\":{\"name\":\"lean4export\"}}}\n",
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":1}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}\n"
        )
    }

    fn mutual_block() -> &'static str {
        concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"mk\"}}\n",
            "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"U\"}}\n",
            "{\"in\":4,\"str\":{\"pre\":3,\"str\":\"mk\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":1}\n",
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"ie\":2,\"const\":{\"name\":3,\"us\":[]}}\n",
            "{\"inductive\":{\"ctors\":[",
            "{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,",
            "\"numParams\":0,\"type\":1},",
            "{\"isUnsafe\":false,\"levelParams\":[],\"name\":4,\"numFields\":0,",
            "\"numParams\":0,\"type\":2}],\"recs\":[],\"types\":[",
            "{\"all\":[1,3],\"ctors\":[2],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,",
            "\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,",
            "\"numParams\":0,\"type\":0},",
            "{\"all\":[1,3],\"ctors\":[4],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,",
            "\"levelParams\":[],\"name\":3,\"numIndices\":0,\"numNested\":0,",
            "\"numParams\":0,\"type\":0}]}}\n"
        )
    }

    fn bad_fields() -> &'static str {
        concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"T\"}}\n",
            "{\"in\":2,\"str\":{\"pre\":1,\"str\":\"mk\"}}\n",
            "{\"il\":1,\"succ\":0}\n",
            "{\"ie\":0,\"sort\":1}\n",
            "{\"ie\":1,\"const\":{\"name\":1,\"us\":[]}}\n",
            "{\"inductive\":{\"ctors\":[",
            "{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":3,",
            "\"numParams\":0,\"type\":1}],\"recs\":[],\"types\":[",
            "{\"all\":[1],\"ctors\":[2],\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":false,",
            "\"levelParams\":[],\"name\":1,\"numIndices\":0,\"numNested\":0,",
            "\"numParams\":0,\"type\":0}]}}\n"
        )
    }

    /// A one-type block whose single constructor takes no field and whose
    /// former lands in `Prop`: official's `is_K_target`.  The parser does not
    /// decide it: the recursor record's `k` is carried into the constant.
    fn k_like_block(k: &str) -> String {
        k_like_block_all(k, "1")
    }

    /// `k_like_block` with the recursor record's `all` as given (the type
    /// record's is the block's own, `[1]`).
    fn k_like_block_all(k: &str, rec_all: &str) -> String {
        format!(
            concat!(
                "{{\"in\":1,\"str\":{{\"pre\":0,\"str\":\"K\"}}}}\n",
                "{{\"in\":2,\"str\":{{\"pre\":1,\"str\":\"mk\"}}}}\n",
                "{{\"in\":3,\"str\":{{\"pre\":1,\"str\":\"rec\"}}}}\n",
                "{{\"ie\":0,\"sort\":0}}\n",
                "{{\"ie\":1,\"const\":{{\"name\":1,\"us\":[]}}}}\n",
                "{{\"inductive\":{{\"ctors\":[",
                "{{\"isUnsafe\":false,\"levelParams\":[],\"name\":2,\"numFields\":0,",
                "\"numParams\":0,\"type\":1}}],\"recs\":[",
                "{{\"all\":[{}],\"isUnsafe\":false,\"k\":{},\"levelParams\":[],\"name\":3,",
                "\"numIndices\":0,\"numMinors\":1,\"numMotives\":1,\"numParams\":0,",
                "\"rules\":[],\"type\":1}}],\"types\":[",
                "{{\"all\":[1],\"ctors\":[2],\"isRec\":false,\"isReflexive\":false,",
                "\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"numIndices\":0,",
                "\"numNested\":0,\"numParams\":0,\"type\":0}}]}}}}\n"
            ),
            rec_all,
            k
        )
    }

    fn s_of(v: &[u32]) -> String {
        v.iter().filter_map(|c| char::from_u32(*c)).collect()
    }

    /// The message of a `CheckError`, as a Rust string: `CheckError` carries
    /// code points and derives no `Debug`.
    fn msg(e: &CheckError) -> String {
        let m = match e {
            CheckError::NotImplemented(m)
            | CheckError::Invalid(m)
            | CheckError::Internal(m)
            | CheckError::Native(m) => m,
        };
        s_of(m)
    }

    fn tag(e: &CheckError) -> &'static str {
        match e {
            CheckError::NotImplemented(_) => "declined",
            CheckError::Invalid(_) => "invalid",
            CheckError::Internal(_) => "internal",
            CheckError::Native(_) => "native",
        }
    }

    fn show(e: &(CheckError, u64)) -> String {
        format!("{} at line {}: {}", tag(&e.0), e.1, msg(&e.0))
    }

    fn shown(r: &Result<ParseResultD, (CheckError, u64)>) -> String {
        match r {
            Ok(_) => "an accepted parse".to_string(),
            Err(e) => show(e),
        }
    }

    /// One snippet, parsed into a fresh store: the result and the store's
    /// three node counts.
    struct Parsed {
        r: Result<ParseResultD, (CheckError, u64)>,
        n_e: usize,
        n_l: usize,
        n_n: usize,
    }

    /// The `meta` header every stream begins with (con-leche task #488).
    const HEADER: &str = "{\"meta\":{\"exporter\":{\"name\":\"lean4export\"}}}\n";

    /// A snippet as a stream: the header in front, unless it has one already.
    fn with_header(text: &str) -> String {
        if text.starts_with("{\"meta\"") {
            text.to_string()
        } else {
            format!("{}{}", HEADER, text)
        }
    }

    /// A snippet parsed as a stream: line numbers count the header, line 1.
    fn parse(text: &str) -> Parsed {
        let pers: &PersTier = &PersTier::empty();
        let mut ar = AState::init(EStore::empty());
        let r = parse_bytes(pers, &mut ar, with_header(text).as_bytes());
        Parsed {
            r,
            n_e: ar.store.node_count(pers),
            n_l: ar.store.ls().node_count(pers),
            n_n: ar.store.ns().node_count(pers),
        }
    }

    /// A `NIdx` read back and rendered, as a Rust string: the tests' own
    /// `readName`, which is what every `validate_ind_d` message does.
    fn nm(pers: &PersTier, ar: &EStore, h: &NIdx) -> String {
        match env::read_name(pers, ar, h) {
            Ok(n) => s_of(&name::render(&n)),
            Err(_) => "<dangling>".to_string(),
        }
    }

    // The side-by-side against the `Expr`-tree parser was here until task
    // #97-SWAP deleted that parser: this module IS the parser now.  What the
    // comparison bought — that the two agree on every outcome class and
    // declaration count — is `scripts/diff-e2e.sh`'s job from here, over 383
    // fixtures rather than eight snippets, and DESIGN.md's task #97-P4e
    // section holds the numbers the snippet sweep produced while both existed.

    // --- the tests ---------------------------------------------------------

    /// A minimal stream: the header, one name, one level, one sort and an
    /// axiom over it.
    #[test]
    fn a_minimal_stream_parses() {
        let pers: &PersTier = &PersTier::empty();
        let mut ar = AState::init(EStore::empty());
        let r = parse_bytes(pers, &mut ar, minimal().as_bytes()).unwrap_or_else(|e| panic!("{}", show(&e)));
        assert_eq!(r.decls.len(), 1);
        match &r.decls[0] {
            IDeclaration::AxiomDecl(cv) => assert_eq!(nm(pers, &ar.store, &cv.name), "A"),
            _ => panic!("not an axiom"),
        }
    }

    /// An undefined index is a parse error naming the line, not a panic.
    #[test]
    fn an_undefined_index_is_a_parse_error() {
        let p = parse("{\"ie\":0,\"sort\":7}\n");
        match &p.r {
            Err((CheckError::Internal(m), 2)) => {
                assert!(s_of(m).contains("undefined level index 7"), "{}", s_of(m));
            }
            other => panic!("{}", shown(other)),
        }
    }

    /// **An index is bound once**: a second entry at an index a previous line
    /// bound is a parse error naming the table.
    #[test]
    fn rebinding_a_table_index_is_a_parse_error() {
        for (s, what) in [
            (
                concat!(
                    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
                    "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"B\"}}\n"
                ),
                "name index 1 is already bound",
            ),
            (
                concat!("{\"il\":1,\"succ\":0}\n", "{\"il\":1,\"succ\":0}\n"),
                "level index 1 is already bound",
            ),
            (
                concat!("{\"ie\":0,\"sort\":0}\n", "{\"ie\":0,\"sort\":0}\n"),
                "expression index 0 is already bound",
            ),
        ] {
            let p = parse(s);
            match &p.r {
                Err((CheckError::Internal(m), 3)) => assert_eq!(s_of(m), what),
                other => panic!("{}: {}", what, shown(other)),
            }
        }
    }

    /// An unsafe declaration is a DECLINE, not an error.
    #[test]
    fn unsafe_declarations_decline() {
        let s = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"axiom\":{\"isUnsafe\":true,\"levelParams\":[],\"name\":1,\"type\":0}}\n"
        );
        let p = parse(s);
        match &p.r {
            Err((CheckError::NotImplemented(w), _)) => assert_eq!(s_of(w), "unsafe axiom"),
            other => panic!("{}", shown(other)),
        }
    }

    /// **One record per `#QUOT` line**: the decoder emits the constant the
    /// file declares, at the kind it declares it at, and matches nothing
    /// against a pin.
    #[test]
    fn a_quot_record_is_one_quot_decl() {
        let pers: &PersTier = &PersTier::empty();
        let s = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Whatever\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"quot\":{\"kind\":\"lift\",\"levelParams\":[],\"name\":1,\"type\":0}}\n"
        );
        let mut ar = AState::init(EStore::empty());
        let r = parse_bytes(pers, &mut ar, with_header(s).as_bytes()).unwrap_or_else(|e| panic!("{}", show(&e)));
        assert_eq!(r.decls.len(), 1);
        match &r.decls[0] {
            IDeclaration::QuotDecl(k, cv) => {
                assert_eq!(cenv::quot_kind_slot(k), 2);
                assert_eq!(nm(pers, &ar.store, &cv.name), "Whatever");
            }
            _ => panic!("not a quotient record"),
        }
    }

    /// An unknown quotient kind is a parse error.
    #[test]
    fn an_unknown_quotient_kind_is_a_parse_error() {
        let s = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"Q\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"quot\":{\"kind\":\"nope\",\"levelParams\":[],\"name\":1,\"type\":0}}\n"
        );
        let p = parse(s);
        match &p.r {
            Err((CheckError::Internal(m), 4)) => {
                assert_eq!(s_of(m), "unknown quotient kind \"nope\"")
            }
            other => panic!("{}", shown(other)),
        }
    }

    /// **A mutual block is pushed as one `IndDecl`, unconditionally** (task
    /// #105: the in-process modeller and its `wants`/decline gate are gone —
    /// every inductive block, mutual or nested included, installs through the
    /// kernel's uniform installer now, which this module's tests do not run).
    /// The frontend's only job at a mutual block is the shape validation
    /// `validate_ind_d` already covers; this one is well formed, so the parse
    /// accepts it as a single record naming both members.
    #[test]
    fn a_mutual_block_is_one_ind_decl() {
        let s = mutual_block();
        let p = parse(s);
        match &p.r {
            Ok(r) => {
                assert_eq!(r.decls.len(), 1);
                match &r.decls[0] {
                    IDeclaration::IndDecl(block, 0) => assert_eq!(block.len(), 4),
                    _ => panic!("not an inductive block"),
                }
            }
            other => panic!("{}", shown(other)),
        }
    }

    /// A block whose constructor declares the wrong `numFields` is INVALID
    /// (exit 1), not declined: the stream contradicts its own declarations.
    /// The message names the constructor, which means the handle was read back
    /// (`show_name`).
    #[test]
    fn a_contradicted_redundant_field_is_invalid() {
        let p = parse(bad_fields());
        match &p.r {
            Err((CheckError::Invalid(w), _)) => {
                let m = s_of(w);
                assert!(m.contains("T.mk declares 3 fields"), "{}", m);
            }
            other => panic!("{}", shown(other)),
        }
    }

    /// **The block's `all` lists** (con-leche issue #27): a recursor record
    /// whose `all` is not the block's type names is INVALID (exit 1), and the
    /// message names it.  A record without the key is a malformed line.
    #[test]
    fn a_wrong_all_list_is_invalid() {
        for bad in ["", "1,1", "2"] {
            let p = parse(&k_like_block_all("true", bad));
            match &p.r {
                Err((CheckError::Invalid(w), _)) => {
                    let m = s_of(w);
                    assert!(m.contains("recursor K.rec lists"), "{}", m);
                    assert!(m.contains("the block's types are [K]"), "{}", m);
                }
                other => panic!("{}: {}", bad, shown(other)),
            }
        }
        let missing = mutual_block().replacen("{\"all\":[1,3],", "{", 1);
        match &parse(&missing).r {
            Err((CheckError::Internal(_), _)) => {}
            other => panic!("{}", shown(other)),
        }
        let swapped = mutual_block().replacen("\"all\":[1,3]", "\"all\":[3,1]", 1);
        match &parse(&swapped).r {
            Err((CheckError::Invalid(w), _)) => {
                let m = s_of(w);
                assert!(m.contains("inductive type T lists [U, T]"), "{}", m);
            }
            other => panic!("{}", shown(other)),
        }
    }

    /// **The record's `k` is the constant's**: the parser no longer compares
    /// it with `is_K_target` (upstream task #480: the fold's check does), so
    /// either flag parses, and the recursor carries the one the record
    /// declares.
    #[test]
    fn the_recursor_carries_the_records_k() {
        for (k, want) in [("false", false), ("true", true)] {
            let p = parse(&k_like_block(k));
            match &p.r {
                Ok(r) => {
                    assert_eq!(r.decls.len(), 1);
                    match &r.decls[0] {
                        IDeclaration::IndDecl(b, _) => match &b[2] {
                            IConstantInfo::RecInfo(_, _, _, kk, _) => assert_eq!(*kk, want),
                            _ => panic!("the block's third constant is not its recursor"),
                        },
                        _ => panic!("not an inductive record"),
                    }
                }
                other => panic!("{}", shown(other)),
            }
        }
    }

    /// The chunk boundary: the same stream parsed in small chunks gives the
    /// same records AND the same store, because an incomplete line is carried
    /// and not misreported.  An empty chunk anywhere contributes nothing.
    #[test]
    fn chunking_does_not_change_the_parse() {
        let pers: &PersTier = &PersTier::empty();
        let s = minimal();
        let whole = parse(s);
        let (wd, wn) = match &whole.r {
            Ok(r) => (r.decls.len(), (whole.n_e, whole.n_l, whole.n_n)),
            other => panic!("{}", shown(other)),
        };
        for chunk in [1usize, 2, 7, 8, 13, 64] {
            let cs: Vec<Vec<u8>> = s.as_bytes().chunks(chunk).map(|c| c.to_vec()).collect();
            let mut ar = AState::init(EStore::empty());
            let r = parse_chunks(pers, &mut ar, &cs)
                .unwrap_or_else(|e| panic!("chunk {}: {}", chunk, show(&e)));
            assert_eq!(r.decls.len(), wd, "chunk {}", chunk);
            assert_eq!(
                (ar.store.node_count(pers), ar.store.ls().node_count(pers), ar.store.ns().node_count(pers)),
                wn,
                "chunk {}",
                chunk
            );
            assert_eq!(cs.concat(), s.as_bytes());
        }
        // an empty chunk anywhere is a no-op
        let b = s.as_bytes();
        let cs: Vec<Vec<u8>> = vec![
            b[..70].to_vec(),
            Vec::new(),
            b[70..71].to_vec(),
            b[71..].to_vec(),
            Vec::new(),
        ];
        let mut ar = AState::init(EStore::empty());
        let r = parse_chunks(pers, &mut ar, &cs)
            .unwrap_or_else(|e| panic!("{}", show(&e)));
        assert_eq!(r.decls.len(), wd);
    }

    /// A final line with no newline is applied (`applyFinalLine`).
    #[test]
    fn a_final_line_without_a_newline_is_applied() {
        let s = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":0}}"
        );
        let p = parse(s);
        match &p.r {
            Ok(r) => assert_eq!(r.decls.len(), 1),
            other => panic!("{}", shown(other)),
        }
    }

    /// The size guard's message is a decline at line 0 (`sizeError`).
    #[test]
    fn the_size_guard_declines_at_line_zero() {
        let (e, line) = size_error();
        assert_eq!(line, 0);
        assert_eq!(tag(&e), "declined");
        assert!(msg(&e).starts_with("an input of"));
    }


    /// **THE NODE COUNTS.**  DESIGN.md §8.3's claim about the parse is that
    /// the export already externalises the DAG, so the persistent tier holds
    /// exactly one node per export entry — the twin measured that on `Init`
    /// (6 136 571 expression nodes against `init.counts`' own sum).  On a
    /// snippet the same identity is checkable by hand: the expression node
    /// count is the number of `"ie"` lines, the name count the number of
    /// `"in"` lines plus the implicit `Name.anonymous` at index 0, and the
    /// level count the number of `"il"` lines plus the implicit `Level.zero`.
    #[test]
    fn the_node_counts_are_the_streams_own_entry_counts() {
        let k_true = k_like_block("true");
        for s in [minimal(), k_true.as_str()] {
            let ie = s.matches("{\"ie\":").count();
            let iname = s.matches("{\"in\":").count();
            let il = s.matches("{\"il\":").count();
            let p = parse(s);
            assert!(p.r.is_ok(), "{}", shown(&p.r));
            assert_eq!(p.n_e, ie, "expression nodes");
            assert_eq!(p.n_n, iname + 1, "name nodes");
            assert_eq!(p.n_l, il + 1, "level nodes");
        }
    }

    /// **Hash-consing, at the parse.**  Two export entries that spell the same
    /// term are ONE node: the export's `ie` indices are the sharing, and the
    /// cons table finds the rest.  con-leche's tree parse cannot say this —
    /// its two entries are two allocations that only `==` relates.
    #[test]
    fn two_equal_entries_are_one_node() {
        let pers: &PersTier = &PersTier::empty();
        let s = concat!(
            "{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}\n",
            "{\"ie\":0,\"sort\":0}\n",
            "{\"ie\":1,\"sort\":0}\n",
            "{\"axiom\":{\"isUnsafe\":false,\"levelParams\":[],\"name\":1,\"type\":1}}\n"
        );
        let mut ar = AState::init(EStore::empty());
        let r = parse_bytes(pers, &mut ar, with_header(s).as_bytes())
            .unwrap_or_else(|e| panic!("{}", show(&e)));
        assert_eq!(r.decls.len(), 1);
        // two `ie` entries, one interned node
        assert_eq!(ar.store.node_count(pers), 1);
    }

    /// The parse appends to the PERSISTENT tier and never enables the scratch
    /// one (DESIGN.md §8.3: every node the frontend makes is persistent).
    #[test]
    fn the_parse_stays_in_the_persistent_tier() {
        let pers: &PersTier = &PersTier::empty();
        let mut ar = AState::init(EStore::empty());
        let r = parse_bytes(pers, &mut ar, minimal().as_bytes())
            .unwrap_or_else(|e| panic!("{}", show(&e)));
        assert_eq!(r.decls.len(), 1);
        assert_eq!(ar.store.scr_count(), 0);
        assert_eq!(ar.store.pers_count(pers), ar.store.node_count(pers));
        match &r.decls[0] {
            IDeclaration::AxiomDecl(cv) => {
                assert!(cv.ty.is_persistent());
                assert!(cv.name.is_persistent());
            }
            _ => panic!("not an axiom"),
        }
    }
}
