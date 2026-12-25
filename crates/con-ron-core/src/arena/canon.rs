//! `arena::canon` — pointer-first equality of what an install pushes, over handles.
//!
//! con-leche's `Kernel/Canon.lean`: element-wise list comparison and the
//! `beqP` comparisons of constants, recursor rules and their firing data.  The
//! Lean twin has no module of its own: over handles each is the derived
//! `DecidableEq` (`==`), which Rust cannot derive (§3.4).  (The
//! level-parameter canonical form the pinned `And` was matched up to, the
//! twin's `Arena/Canon.lean`, went with the `And` pin, con-leche task #669.)

use crate::arena::env::{
    IConstantInfo, IConstantVal, IIndCaps, IRecRule, IRecRuleFire,
};
use crate::arena::handle::{EIdx, LIdx, NIdx};
use crate::kernel::env as cenv;
use crate::ron::hashmap::Eq2;

/// con-leche: ConLeche/Kernel/Env.lean:124-156 RecRuleFire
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

// ---------------------------------------------------------------------------
// Pointer-first equality of what an install pushes
//
// con-leche's `…beqP` compares every `Expr` by its memoised `==` and the rest
// by its derived `DecidableEq`.  Over handles both are handle equality
// (interning is injective, DESIGN.md §8.3), so each `beqP` and the derived
// equality it decides are one function here; Rust has no derive (§3.4).
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Env.lean:117-122 ConstantVal
/// con-leche: ConLeche/Kernel/Canon.lean:31-33 ConstantVal.beqP
/// Lean twin: none — the twin's derived `DecidableEq` (`==`), which Rust cannot derive (§3.4); field by
/// field.
pub fn i_constant_val_beq(a: &IConstantVal, b: &IConstantVal) -> bool {
    a.name.eq2(&b.name) && nidx_vec_beq(&a.level_params, &b.level_params, 0) && a.ty.eq2(&b.ty)
}

/// con-leche: ConLeche/Kernel/Canon.lean:52-54 RecRule.beqP
/// Lean twin: none — the twin's derived `DecidableEq` (`==`), which Rust cannot
/// derive (§3.4); every field of the rule but its right-hand side, which
/// `i_rec_rule_beq` compares last.
pub fn i_rec_rule_eq_but_rhs(r: &IRecRule, r2: &IRecRule) -> bool {
    r.ctor.eq2(&r2.ctor) && r.nfields == r2.nfields && i_rec_rule_fire_beq(&r.fire, &r2.fire)
}

/// con-leche: ConLeche/Kernel/Env.lean:158-175 RecRule
/// con-leche: ConLeche/Kernel/Canon.lean:52-54 RecRule.beqP
/// Lean twin: none — the twin's derived `DecidableEq` (`==`), which Rust cannot derive (§3.4);
/// `i_rec_rule_eq_but_rhs` and the right-hand side.
pub fn i_rec_rule_beq(a: &IRecRule, b: &IRecRule) -> bool {
    i_rec_rule_eq_but_rhs(a, b) && a.rhs.eq2(&b.rhs)
}

/// con-leche: ConLeche/Kernel/Env.lean:158-175 RecRule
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

/// con-leche: ConLeche/Kernel/Env.lean:230-276 IndCaps
/// Lean twin: `proof/ConRon/Arena/Env.lean:64-88 IIndCaps` — the cited `deriving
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

/// con-leche: ConLeche/Kernel/Env.lean:337-361 ConstantInfo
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
