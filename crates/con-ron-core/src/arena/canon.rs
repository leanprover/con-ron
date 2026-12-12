//! `arena::canon` — the level-parameter canonical form, over handles.
//!
//! The Rust twin of `proof/ConRon/Arena/Canon.lean`, which is con-leche's
//! `Kernel/Canon.lean`: the canonical form a stream's block is matched against
//! a pinned basis block up to, and the lockstep comparisons built on it.
//!
//! ## One function per algorithm: the lockstep one
//!
//! con-leche carries each comparison TWICE — a SPECIFICATION that builds
//! `ConstantInfo.canon` of both sides and compares the results, and a `…Fast`
//! twin that descends both sides together — joined by `@[csimp]`, so the
//! executed comparison is the lockstep one.  The arena has ONE function per
//! algorithm and it is the LOCKSTEP one, so each item below carries a
//! `con-leche:` line per collapsed declaration; `con_ron_core::kernel::canon`
//! made the same collapse for the same reason.
//!
//! ## The renaming is two lists, not a function
//!
//! con-leche's `canonNameMap ps : Name → Name` sends the `i`-th level
//! parameter to `.num .anonymous i`.  Over handles "building a name" means
//! INTERNING one, so the map cannot be computed on demand — and DESIGN.md §3.4
//! forbids the function value anyway.  The numbered names are interned ONCE by
//! `canon_names`, and the renaming is the pure two-list lookup
//! `canon_name_map ps cs n`.  One `cs` serves both sides of every comparison,
//! because each comparison tests the two parameter lists for equal LENGTH
//! before it looks at a term and `canon_names` depends on the length alone.

use crate::arena::core::CORE_WALK_FUEL;
use crate::arena::env::{
    IConstantInfo, IConstantVal, IIndCaps, IRecRule, IRecRuleFire,
};
use crate::arena::handle::{EIdx, LIdx, LsIdx, NIdx};
use crate::arena::monad::{fail, intern_n_node, view, view_l, view_ls, AState};
use crate::arena::store::{ENodeView, LNodeView, NNodeView};
use crate::kernel::core_types::{code_points, CheckError};
use crate::kernel::env as cenv;
use crate::kernel::expr;
use crate::ron::hashmap::{Dup, Eq2};
use crate::arena::store::PersTier;

// ---------------------------------------------------------------------------
// The messages of this module's declines
// ---------------------------------------------------------------------------

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: canonLevelEq"`, as code points.
pub const M_FUEL_CANON_LEVEL: [u32; 28] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 99, 97,
    110, 111, 110, 76, 101, 118, 101, 108, 69, 113
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: canonExprEq"`, as code points.
pub const M_FUEL_CANON_EXPR: [u32; 27] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 99, 97,
    110, 111, 110, 69, 120, 112, 114, 69, 113
];

// ---------------------------------------------------------------------------
// The renaming (`Canon.lean:46-73` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Canon.lean:57-63 canonNameMap
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_names_go_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:52-63 canonNamesGo` — the `n`
/// numbered names `⟨0⟩ … ⟨n-1⟩` the canonical form renames a constant's level
/// parameters to, interned.  The counter runs UP so the list comes out in
/// index order; no fuel, because the recursion is structural on the count.
pub fn canon_names_go(
    pers: &PersTier,
    st: &mut AState,
    i: u64,
    n: u64,
    out: Vec<NIdx>,
) -> Result<Vec<NIdx>, CheckError> {
    if n == 0 {
        Ok(out)
    } else {
        match intern_n_node(pers, st, NNodeView::Anonymous) {
            Err(e) => Err(e),
            Ok(a) => match intern_n_node(pers, st, NNodeView::Num(a, i)) {
                Err(e) => Err(e),
                Ok(h) => {
                    let mut out2 = out;
                    out2.push(h);
                    canon_names_go(pers, st, i + 1, n - 1, out2)
                }
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:57-63 canonNameMap
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_names_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:65-67 canonNames` — the numbered
/// names for a level-parameter list of length `n`.
pub fn canon_names(pers: &PersTier, st: &mut AState, n: u64) -> Result<Vec<NIdx>, CheckError> {
    canon_names_go(pers, st, 0, n, Vec::new())
}

/// con-leche: ConLeche/Kernel/Canon.lean:57-63 canonNameMap
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_name_map_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:69-77 canonNameMap` — the
/// renaming a constant's own parameter list induces: the `i`-th parameter
/// becomes the `i`-th numbered name, anything else is left alone.  PURE (the
/// numerals are interned already) and a function of two lists rather than a
/// function VALUE (DESIGN.md §3.4).
pub fn canon_name_map(ps: &Vec<NIdx>, cs: &Vec<NIdx>, n: &NIdx) -> NIdx {
    canon_name_map_from(ps, cs, n, 0)
}

/// con-leche: ConLeche/Kernel/Canon.lean:57-63 canonNameMap
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_name_map_from_refines, then delete this line
/// The cited `ps.findIdx?` as an index recursion (DESIGN.md §3.4 forbids the
/// closure), with the `cs.getD i n` fall-through of a short `cs` inlined.
pub fn canon_name_map_from(ps: &Vec<NIdx>, cs: &Vec<NIdx>, n: &NIdx, i: usize) -> NIdx {
    if i >= ps.len() {
        n.dup2()
    } else if ps[i].eq2(n) {
        if i < cs.len() {
            cs[i].dup2()
        } else {
            n.dup2()
        }
    } else {
        canon_name_map_from(ps, cs, n, i + 1)
    }
}

// ---------------------------------------------------------------------------
// Levels (`Canon.lean:75-117` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Canon.lean:28-35 canonLevel
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_level_eq_refines, then delete this line
/// con-leche: ConLeche/Kernel/Canon.lean:113-133 canonExprEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_level_eq_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:81-103 canonLevelEq` —
/// `canonLevel ps u == canonLevel ps' v`, decided in lockstep on the two level
/// handles.  `canonLevel` preserves every node's constructor (it rewrites only
/// the `.param` leaf), so the two canonical forms are equal iff the originals
/// agree constructor by constructor down to their leaves.
pub fn canon_level_eq(
    pers: &PersTier,
    st: &AState,
    ps: &Vec<NIdx>,
    ps2: &Vec<NIdx>,
    cs: &Vec<NIdx>,
    fuel: u64,
    u: &LIdx,
    v: &LIdx,
) -> Result<bool, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_CANON_LEVEL)))
    } else {
        match view_l(pers, st, u) {
            Err(e) => Err(e),
            Ok(a) => match view_l(pers, st, v) {
                Err(e) => Err(e),
                Ok(b) => canon_level_eq_at(pers, st, ps, ps2, cs, fuel - 1, a, b),
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:113-133 canonExprEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_level_eq_at_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:81-103 canonLevelEq` — the arms,
/// past the two views.  Split at the twin's own `match` boundary so the views'
/// borrows end before the recursion (task #97-P4c's rule).
pub fn canon_level_eq_at(
    pers: &PersTier,
    st: &AState,
    ps: &Vec<NIdx>,
    ps2: &Vec<NIdx>,
    cs: &Vec<NIdx>,
    fuel: u64,
    a: LNodeView,
    b: LNodeView,
) -> Result<bool, CheckError> {
    match (a, b) {
        (LNodeView::Zero, LNodeView::Zero) => Ok(true),
        (LNodeView::Succ(x), LNodeView::Succ(y)) => {
            canon_level_eq(pers, st, ps, ps2, cs, fuel, &x, &y)
        }
        (LNodeView::Max(x, y), LNodeView::Max(x2, y2)) => {
            match canon_level_eq(pers, st, ps, ps2, cs, fuel, &x, &x2) {
                Err(e) => Err(e),
                Ok(r) => {
                    if r {
                        canon_level_eq(pers, st, ps, ps2, cs, fuel, &y, &y2)
                    } else {
                        Ok(false)
                    }
                }
            }
        }
        (LNodeView::Imax(x, y), LNodeView::Imax(x2, y2)) => {
            match canon_level_eq(pers, st, ps, ps2, cs, fuel, &x, &x2) {
                Err(e) => Err(e),
                Ok(r) => {
                    if r {
                        canon_level_eq(pers, st, ps, ps2, cs, fuel, &y, &y2)
                    } else {
                        Ok(false)
                    }
                }
            }
        }
        (LNodeView::Param(n), LNodeView::Param(n2)) => {
            Ok(canon_name_map(ps, cs, &n).eq2(&canon_name_map(ps2, cs, &n2)))
        }
        _ => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:113-133 canonExprEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_level_list_eq_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:105-115 canonLevelListEq` — the
/// `.const` clause's `us.map (canonLevel m) == us'.map (canonLevel m')`, at
/// two universe-argument lists read out of the level-list store.  The cited
/// two-`List` recursion is one cursor.
pub fn canon_level_list_eq(
    pers: &PersTier,
    st: &AState,
    ps: &Vec<NIdx>,
    ps2: &Vec<NIdx>,
    cs: &Vec<NIdx>,
    fuel: u64,
    us: &Vec<LIdx>,
    vs: &Vec<LIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= us.len() && i >= vs.len() {
        Ok(true)
    } else if i >= us.len() || i >= vs.len() {
        Ok(false)
    } else {
        match canon_level_eq(pers, st, ps, ps2, cs, fuel, &us[i], &vs[i]) {
            Err(e) => Err(e),
            Ok(r) => {
                if r {
                    canon_level_list_eq(pers, st, ps, ps2, cs, fuel, us, vs, i + 1)
                } else {
                    Ok(false)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:113-133 canonExprEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_levels_eq_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:117-121 canonLevelsEq` — the same
/// at two interned universe-argument LIST handles.
pub fn canon_levels_eq(
    pers: &PersTier,
    st: &AState,
    ps: &Vec<NIdx>,
    ps2: &Vec<NIdx>,
    cs: &Vec<NIdx>,
    fuel: u64,
    us: &LsIdx,
    vs: &LsIdx,
) -> Result<bool, CheckError> {
    match view_ls(pers, st, us) {
        Err(e) => Err(e),
        Ok(a) => match view_ls(pers, st, vs) {
            Err(e) => Err(e),
            Ok(b) => canon_level_list_eq(pers, st, ps, ps2, cs, fuel, &a, &b, 0),
        },
    }
}

// ---------------------------------------------------------------------------
// Terms (`Canon.lean:119-163` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Canon.lean:37-55 canonExpr
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_expr_eq_refines, then delete this line
/// con-leche: ConLeche/Kernel/Canon.lean:113-133 canonExprEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_expr_eq_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:125-163 canonExprEq` — **the
/// agreement for expressions**, in lockstep on two handles.  `canonExpr`
/// preserves every node's constructor (it rewrites only levels, and resets the
/// binder metadata to the same constant on both sides), so the two canonical
/// forms are equal iff the originals agree constructor by constructor down to
/// their leaves.  The binder metadata is NOT compared, exactly as the cited
/// clause does not: `canonExpr` writes `⟨.never⟩` on both sides.
pub fn canon_expr_eq(
    pers: &PersTier,
    st: &AState,
    ps: &Vec<NIdx>,
    ps2: &Vec<NIdx>,
    cs: &Vec<NIdx>,
    fuel: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_CANON_EXPR)))
    } else {
        match view(pers, st, a) {
            Err(e) => Err(e),
            Ok(va) => match view(pers, st, b) {
                Err(e) => Err(e),
                Ok(vb) => canon_expr_eq_at(pers, st, ps, ps2, cs, fuel - 1, va, vb),
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:113-133 canonExprEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_expr_eq_at_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:125-163 canonExprEq` — the ten
/// arms, past the two views.
pub fn canon_expr_eq_at(
    pers: &PersTier,
    st: &AState,
    ps: &Vec<NIdx>,
    ps2: &Vec<NIdx>,
    cs: &Vec<NIdx>,
    fuel: u64,
    va: ENodeView,
    vb: ENodeView,
) -> Result<bool, CheckError> {
    match (va, vb) {
        (ENodeView::BVar(i), ENodeView::BVar(j)) => Ok(i == j),
        (ENodeView::FVar(i, t), ENodeView::FVar(j, t2)) => {
            if i == j {
                canon_expr_eq(pers, st, ps, ps2, cs, fuel, &t, &t2)
            } else {
                Ok(false)
            }
        }
        (ENodeView::Sort(u), ENodeView::Sort(v)) => {
            canon_level_eq(pers, st, ps, ps2, cs, fuel, &u, &v)
        }
        (ENodeView::Const(n, us), ENodeView::Const(n2, us2)) => {
            if n.eq2(&n2) {
                canon_levels_eq(pers, st, ps, ps2, cs, fuel, &us, &us2)
            } else {
                Ok(false)
            }
        }
        (ENodeView::App(f, x), ENodeView::App(f2, x2)) => {
            canon_expr_eq_two(pers, st, ps, ps2, cs, fuel, &f, &f2, &x, &x2)
        }
        (ENodeView::Lam(t, bd), ENodeView::Lam(t2, bd2)) => {
            canon_expr_eq_two(pers, st, ps, ps2, cs, fuel, &t, &t2, &bd, &bd2)
        }
        (ENodeView::ForallE(t, bd), ENodeView::ForallE(t2, bd2)) => {
            canon_expr_eq_two(pers, st, ps, ps2, cs, fuel, &t, &t2, &bd, &bd2)
        }
        (ENodeView::LetE(t, v, bd), ENodeView::LetE(t2, v2, bd2)) => {
            match canon_expr_eq(pers, st, ps, ps2, cs, fuel, &t, &t2) {
                Err(e) => Err(e),
                Ok(r) => {
                    if r {
                        canon_expr_eq_two(pers, st, ps, ps2, cs, fuel, &v, &v2, &bd, &bd2)
                    } else {
                        Ok(false)
                    }
                }
            }
        }
        (ENodeView::Lit(l), ENodeView::Lit(l2)) => Ok(expr::literal_beq(&l, &l2)),
        (ENodeView::Proj(s, i, e), ENodeView::Proj(s2, i2, e2)) => {
            if s.eq2(&s2) && i == i2 {
                canon_expr_eq(pers, st, ps, ps2, cs, fuel, &e, &e2)
            } else {
                Ok(false)
            }
        }
        _ => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:113-133 canonExprEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_expr_eq_two_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:125-163 canonExprEq` — the twin's
/// `if ← canonExprEq … then canonExprEq … else pure false`, which four of its
/// arms spell identically.  One function rather than four copies.
pub fn canon_expr_eq_two(
    pers: &PersTier,
    st: &AState,
    ps: &Vec<NIdx>,
    ps2: &Vec<NIdx>,
    cs: &Vec<NIdx>,
    fuel: u64,
    a: &EIdx,
    a2: &EIdx,
    b: &EIdx,
    b2: &EIdx,
) -> Result<bool, CheckError> {
    match canon_expr_eq(pers, st, ps, ps2, cs, fuel, a, a2) {
        Err(e) => Err(e),
        Ok(r) => {
            if r {
                canon_expr_eq(pers, st, ps, ps2, cs, fuel, b, b2)
            } else {
                Ok(false)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Constants (`Canon.lean:165-238` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Canon.lean:65-70 ConstantVal.canon
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::i_constant_val_canon_eq_refines, then delete this line
/// con-leche: ConLeche/Kernel/Canon.lean:170-173 ConstantVal.canonEq
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::i_constant_val_canon_eq_refines, then delete this line
/// con-leche: ConLeche/Kernel/Canon.lean:175-180 ConstantVal.canonEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::i_constant_val_canon_eq_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:167-178 IConstantVal.canonEq` —
/// two constants have the same canonical common data.  The numbered
/// level-parameter lists are equal exactly when they are equally long, which
/// is why the length test stands in for comparing them — and why ONE
/// `canon_names` serves both sides.
pub fn i_constant_val_canon_eq(
    pers: &PersTier,
    st: &mut AState,
    cv: &IConstantVal,
    cv2: &IConstantVal,
) -> Result<bool, CheckError> {
    if cv.name.eq2(&cv2.name) && cv.level_params.len() == cv2.level_params.len() {
        match canon_names(pers, st, cv.level_params.len() as u64) {
            Err(e) => Err(e),
            Ok(cs) => canon_expr_eq(
                pers,
                st,
                &cv.level_params,
                &cv2.level_params,
                &cs,
                CORE_WALK_FUEL,
                &cv.ty,
                &cv2.ty,
            ),
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Kernel/Env.lean:90-122 RecRuleFire
/// con-leche: ConLeche/Kernel/Canon.lean:42-47 RecRuleFire.beqP
/// Lean twin: none — the twin's derived `DecidableEq` (`==`), which Rust cannot derive (§3.4); equality of a
/// rule's firing mode (the comparands by handle, which is `Expr`'s `==` and
/// the derived `DecidableEq` at once: interning is injective).
pub fn i_rec_rule_fire_beq(a: &IRecRuleFire, b: &IRecRuleFire) -> bool {
    match (a, b) {
        (IRecRuleFire::Plain, IRecRuleFire::Plain) => true,
        (IRecRuleFire::Nested(l1, p1), IRecRuleFire::Nested(l2, p2)) => {
            lidx_vec_beq(l1, l2, 0) && eidx_vec_beq(p1, p2, 0)
        }
        (IRecRuleFire::Levels(l1), IRecRuleFire::Levels(l2)) => lidx_vec_beq(l1, l2, 0),
        _ => false,
    }
}

/// con-leche: none — handle-list equality; Lean twin: the `==` of `List LIdx`
/// A level-handle list compared elementwise (a handle comparison is word
/// equality, DESIGN.md §8.3).
pub fn lidx_vec_beq(a: &Vec<LIdx>, b: &Vec<LIdx>, i: usize) -> bool {
    if i >= a.len() && i >= b.len() {
        true
    } else if i >= a.len() || i >= b.len() {
        false
    } else if a[i].eq2(&b[i]) {
        lidx_vec_beq(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: none — handle-list equality; Lean twin: the `==` of `List EIdx`
/// An expression-handle list compared elementwise.
pub fn eidx_vec_beq(a: &Vec<EIdx>, b: &Vec<EIdx>, i: usize) -> bool {
    if i >= a.len() && i >= b.len() {
        true
    } else if i >= a.len() || i >= b.len() {
        false
    } else if a[i].eq2(&b[i]) {
        eidx_vec_beq(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: none — handle-list equality; Lean twin: the `==` of `List NIdx`
/// A name-handle list compared elementwise.
pub fn nidx_vec_beq(a: &Vec<NIdx>, b: &Vec<NIdx>, i: usize) -> bool {
    if i >= a.len() && i >= b.len() {
        true
    } else if i >= a.len() || i >= b.len() {
        false
    } else if a[i].eq2(&b[i]) {
        nidx_vec_beq(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:198-205 canonRulesEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::i_rec_rule_eq_but_rhs_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:180-194 canonRulesEq` — the
/// twin's `{ r with rhs := default } == { r' with rhs := default }`: every
/// field of the rule but its right-hand side.
pub fn i_rec_rule_eq_but_rhs(r: &IRecRule, r2: &IRecRule) -> bool {
    r.ctor.eq2(&r2.ctor) && r.nfields == r2.nfields && i_rec_rule_fire_beq(&r.fire, &r2.fire)
}

/// con-leche: ConLeche/Kernel/Canon.lean:198-205 canonRulesEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_rules_eq_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:180-194 canonRulesEq` — rule
/// lists compared through the canonical form of each rule's right-hand side.
/// The two `_, _ => false` arms of the twin are the length mismatch.
pub fn canon_rules_eq(
    pers: &PersTier,
    st: &AState,
    ps: &Vec<NIdx>,
    ps2: &Vec<NIdx>,
    cs: &Vec<NIdx>,
    fuel: u64,
    rs: &Vec<IRecRule>,
    rs2: &Vec<IRecRule>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= rs.len() && i >= rs2.len() {
        Ok(true)
    } else if i >= rs.len() || i >= rs2.len() {
        Ok(false)
    } else if !i_rec_rule_eq_but_rhs(&rs[i], &rs2[i]) {
        Ok(false)
    } else {
        match canon_expr_eq(pers, st, ps, ps2, cs, fuel, &rs[i].rhs, &rs2[i].rhs) {
            Err(e) => Err(e),
            Ok(r) => {
                if r {
                    canon_rules_eq(pers, st, ps, ps2, cs, fuel, rs, rs2, i + 1)
                } else {
                    Ok(false)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:72-84 ConstantInfo.canon
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::i_constant_info_canon_eq_refines, then delete this line
/// con-leche: ConLeche/Kernel/Canon.lean:224-226 ConstantInfo.canonEq
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::i_constant_info_canon_eq_refines, then delete this line
/// con-leche: ConLeche/Kernel/Canon.lean:228-243 ConstantInfo.canonEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::i_constant_info_canon_eq_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:196-221 IConstantInfo.canonEq` —
/// two stored constants have the same canonical form.  `.indInfo`'s
/// capabilities are not compared (`canon` resets both to `{}`), and a
/// projection table is compared as it stands.
pub fn i_constant_info_canon_eq(
    pers: &PersTier,
    st: &mut AState,
    ci: &IConstantInfo,
    ci2: &IConstantInfo,
) -> Result<bool, CheckError> {
    match (ci, ci2) {
        (IConstantInfo::AxiomInfo(cv), IConstantInfo::AxiomInfo(cv2)) => {
            i_constant_val_canon_eq(pers, st, cv, cv2)
        }
        (IConstantInfo::DefnInfo(cv, v, h), IConstantInfo::DefnInfo(cv2, v2, h2)) => {
            if cenv::reducibility_hint_beq(h, h2) {
                canon_eq_cv_and_value(pers, st, cv, cv2, v, v2)
            } else {
                Ok(false)
            }
        }
        (IConstantInfo::ThmInfo(cv), IConstantInfo::ThmInfo(cv2)) => {
            i_constant_val_canon_eq(pers, st, cv, cv2)
        }
        (IConstantInfo::IndInfo(cv, _), IConstantInfo::IndInfo(cv2, _)) => {
            i_constant_val_canon_eq(pers, st, cv, cv2)
        }
        (IConstantInfo::CtorInfo(cv, np, nf, t), IConstantInfo::CtorInfo(cv2, np2, nf2, t2)) => {
            if np == np2 && nf == nf2 && t.eq2(t2) {
                i_constant_val_canon_eq(pers, st, cv, cv2)
            } else {
                Ok(false)
            }
        }
        (
            IConstantInfo::RecInfo(cv, mi, rp, is_k, rs),
            IConstantInfo::RecInfo(cv2, mi2, rp2, is_k2, rs2),
        ) => {
            if mi == mi2 && rp == rp2 && is_k == is_k2 {
                canon_eq_cv_and_rules(pers, st, cv, cv2, rs, rs2)
            } else {
                Ok(false)
            }
        }
        _ => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:228-243 ConstantInfo.canonEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_eq_cv_and_value_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:196-221 IConstantInfo.canonEq` —
/// the `.defnInfo` arm's tail (a stored theorem has no value since con-leche
/// task #329 THMVAL): the common data, then the value at the same names,
/// split at the twin's own `let cs` boundary.
pub fn canon_eq_cv_and_value(
    pers: &PersTier,
    st: &mut AState,
    cv: &IConstantVal,
    cv2: &IConstantVal,
    v: &EIdx,
    v2: &EIdx,
) -> Result<bool, CheckError> {
    match i_constant_val_canon_eq(pers, st, cv, cv2) {
        Err(e) => Err(e),
        Ok(r) => {
            if !r {
                Ok(false)
            } else {
                match canon_names(pers, st, cv.level_params.len() as u64) {
                    Err(e) => Err(e),
                    Ok(cs) => canon_expr_eq(
                        pers,
                        st,
                        &cv.level_params,
                        &cv2.level_params,
                        &cs,
                        CORE_WALK_FUEL,
                        v,
                        v2,
                    ),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:228-243 ConstantInfo.canonEqFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_eq_cv_and_rules_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:196-221 IConstantInfo.canonEq` —
/// the `.recInfo` arm's tail: the common data, then the rule list.
pub fn canon_eq_cv_and_rules(
    pers: &PersTier,
    st: &mut AState,
    cv: &IConstantVal,
    cv2: &IConstantVal,
    rs: &Vec<IRecRule>,
    rs2: &Vec<IRecRule>,
) -> Result<bool, CheckError> {
    match i_constant_val_canon_eq(pers, st, cv, cv2) {
        Err(e) => Err(e),
        Ok(r) => {
            if !r {
                Ok(false)
            } else {
                match canon_names(pers, st, cv.level_params.len() as u64) {
                    Err(e) => Err(e),
                    Ok(cs) => canon_rules_eq(
                        pers,
                        st,
                        &cv.level_params,
                        &cv2.level_params,
                        &cs,
                        CORE_WALK_FUEL,
                        rs,
                        rs2,
                        0,
                    ),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Canon.lean:259-262 canonEqList
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_eq_list_refines, then delete this line
/// con-leche: ConLeche/Kernel/Canon.lean:264-268 canonEqListFast
/// con-leche: CHANGED since ae06c0a0 — re-port, re-test, re-prove canon::canon_eq_list_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Canon.lean:223-230 canonEqList` — two blocks
/// are the same, member for member, up to the canonical form.
pub fn canon_eq_list(
    pers: &PersTier,
    st: &mut AState,
    xs: &Vec<IConstantInfo>,
    ys: &Vec<IConstantInfo>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= xs.len() && i >= ys.len() {
        Ok(true)
    } else if i >= xs.len() || i >= ys.len() {
        Ok(false)
    } else {
        match i_constant_info_canon_eq(pers, st, &xs[i], &ys[i]) {
            Err(e) => Err(e),
            Ok(r) => {
                if r {
                    canon_eq_list(pers, st, xs, ys, i + 1)
                } else {
                    Ok(false)
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Pointer-first equality of what an install pushes
//
// con-leche's `…beqP` compares every `Expr` by its memoised `==` and the rest
// by its derived `DecidableEq`.  Over handles both are handle equality
// (interning is injective, DESIGN.md §8.3), so each `beqP` and the derived
// equality it decides are one function here; Rust has no derive (§3.4).
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Env.lean:83-88 ConstantVal
/// con-leche: ConLeche/Kernel/Canon.lean:31-33 ConstantVal.beqP
/// Lean twin: none — the twin's derived `DecidableEq` (`==`), which Rust cannot derive (§3.4); field by
/// field.
pub fn i_constant_val_beq(a: &IConstantVal, b: &IConstantVal) -> bool {
    a.name.eq2(&b.name) && nidx_vec_beq(&a.level_params, &b.level_params, 0) && a.ty.eq2(&b.ty)
}

/// con-leche: ConLeche/Kernel/Env.lean:124-141 RecRule
/// con-leche: ConLeche/Kernel/Canon.lean:52-54 RecRule.beqP
/// Lean twin: none — the twin's derived `DecidableEq` (`==`), which Rust cannot derive (§3.4);
/// `i_rec_rule_eq_but_rhs` and the right-hand side.
pub fn i_rec_rule_beq(a: &IRecRule, b: &IRecRule) -> bool {
    i_rec_rule_eq_but_rhs(a, b) && a.rhs.eq2(&b.rhs)
}

/// con-leche: ConLeche/Kernel/Env.lean:124-141 RecRule
/// con-leche: ConLeche/Kernel/Canon.lean:17-21 listBeqBy
/// `listBeqBy RecRule.beqP`: a rule list compared elementwise.
pub fn i_rec_rules_beq(a: &Vec<IRecRule>, b: &Vec<IRecRule>, i: usize) -> bool {
    if i >= a.len() && i >= b.len() {
        true
    } else if i >= a.len() || i >= b.len() {
        false
    } else if i_rec_rule_beq(&a[i], &b[i]) {
        i_rec_rules_beq(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Env.lean:196-242 IndCaps
/// Lean twin: `proof/ConRon/Arena/Env.lean:80-104 IIndCaps` — the cited `deriving
/// DecidableEq`, the `decide (c = c')` of `ConstantInfo.beqP`'s `.indInfo` arm.
pub fn i_ind_caps_beq(a: &IIndCaps, b: &IIndCaps) -> bool {
    a.eta == b.eta
        && nidx_vec_beq(&a.all, &b.all, 0)
        && a.nparams == b.nparams
        && a.n_idx == b.n_idx
        && nidx_vec_beq(&a.ctors, &b.ctors, 0)
        && a.never_zero == b.never_zero
        && cenv::ind_flags_opt_beq(&a.flags, &b.flags)
}

/// con-leche: ConLeche/Kernel/Env.lean:303-327 ConstantInfo
/// con-leche: ConLeche/Kernel/Canon.lean:63-73 ConstantInfo.beqP
/// Lean twin: none — the twin's derived `DecidableEq` (`==`), which Rust cannot derive (§3.4); **`ConstantInfo`
/// equality**, constructor for constructor: what a pinned block's record is
/// compared with its pin by (`arena::basis::pin_agrees`), and the exact
/// `find? natName = some natA` of `reduceElemOk`.
pub fn i_constant_info_beq(a: &IConstantInfo, b: &IConstantInfo) -> bool {
    match (a, b) {
        (IConstantInfo::AxiomInfo(x), IConstantInfo::AxiomInfo(y)) => {
            i_constant_val_beq(x, y)
        }
        (IConstantInfo::DefnInfo(x, v, h), IConstantInfo::DefnInfo(y, w, h2)) => {
            i_constant_val_beq(x, y) && v.eq2(w) && cenv::reducibility_hint_beq(h, h2)
        }
        (IConstantInfo::ThmInfo(x), IConstantInfo::ThmInfo(y)) => i_constant_val_beq(x, y),
        (IConstantInfo::IndInfo(x, c), IConstantInfo::IndInfo(y, d)) => {
            i_constant_val_beq(x, y) && i_ind_caps_beq(c, d)
        }
        (IConstantInfo::CtorInfo(x, p, f, t), IConstantInfo::CtorInfo(y, q, g, u)) => {
            i_constant_val_beq(x, y) && p == q && f == g && t.eq2(u)
        }
        (IConstantInfo::RecInfo(x, m, p, k, rs), IConstantInfo::RecInfo(y, n, q, k2, ss)) => {
            i_constant_val_beq(x, y) && m == n && p == q && k == k2 && i_rec_rules_beq(rs, ss, 0)
        }
        _ => false,
    }
}
