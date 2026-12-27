//! `arena::loop_spec` — partial evaluation of loops: the syntactic part.
//!
//! The Rust twin of `proof/ConRon/Arena/LoopSpec.lean`, function for function, which is the
//! twin of con-leche's `ConLeche/Cached/LoopSpec.lean`.  con-leche's module note says what the
//! partial evaluation of loops does; the Lean twin's note lists the deviations of
//! representation.  The functions of the knot (`loop_iota`, `spec_rule`, `mark_rule`) are in
//! `arena::core`.

use crate::arena::core::{
    bool_false_name, bool_true_name, byte_array_get_as_nat_name, byte_array_size_name, find_rule, has_loose_bvar_b_fast,
    iota_no_cert, nat_add_name, nat_beq_name, nat_bin_op_of_name, nat_ble_name, nat_div_name, nat_gcd_name,
    nat_land_name, nat_lor_name, nat_mod_name, nat_mul_name, nat_pow_name, nat_shift_left_name,
    nat_shift_right_name, nat_sub_name, nat_xor_name, empty_levels, get_d_eidx, rec_fire_level_count, rule_body_at, zero_level,
    CORE_WALK_FUEL,
};
use crate::arena::core_state::{fired_key, spec_key, SpecKey, SpecRec};
use crate::arena::env;
use crate::arena::env::{IConstantInfo, IConstantVal, IFEnv, IRecRule};
use crate::arena::expr_ops::{
    bvar_b, eidx_copy_upto, get_app_args, get_app_fn, instantiate_lift_fast, instantiate_rev_range,
    mk_app_n_from,
};
use crate::arena::handle::{EIdx, LsIdx, NIdx, ETAG_APP, ETAG_BVAR, ETAG_CONST, ETAG_FORALL_E, ETAG_FVAR, ETAG_LAM, ETAG_LET_E, ETAG_PROJ};
use crate::arena::monad::{
    derived_e, eidx_nat_key, fail, fail_dangling_e, fail_dangling_ls, intern_e_app, intern_e_bvar, intern_e_const,
    intern_e_forall_e, intern_e_fvar, intern_e_lam, intern_e_let_e, intern_e_proj, intern_e_sort, intern_n_node, view, view_app,
    view_bind, view_const, view_const_name, view_fvar_idx, view_fvar_ty, view_ls_len, view_proj, AState, EIdxNat,
};
use crate::arena::pins::{pin_nat_succ, pin_nat_zero};
use crate::arena::prop_read::{num_args, peel_pis};
use crate::arena::store::{ENodeView, NNodeView, PersTier};
use crate::kernel::core_types::{add_word, code_points, CheckError};
use crate::kernel::expr;
use crate::ron::hashmap::{Dup, Eq2};
use crate::ron::hashmap2::HashMap2 as HashMap;
use crate::ron::ptr;
use crate::ron::ptr::P;
use std::vec::Vec;

// ---------------------------------------------------------------------------
// The messages of this module's declines
// ---------------------------------------------------------------------------

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: unspec"`, as code points.
pub const M_FUEL_UNSPEC: [u32; 22] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 117, 110, 115,
    112, 101, 99,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"mkAppRev: past the end"`, as code points.
pub const M_APP_REV: [u32; 22] = [
    109, 107, 65, 112, 112, 82, 101, 118, 58, 32, 112, 97, 115, 116, 32, 116, 104, 101, 32, 101,
    110, 100,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: specialise"`, as code points.
pub const M_FUEL_SPECIALISE: [u32; 26] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 115, 112, 101,
    99, 105, 97, 108, 105, 115, 101,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: markHyps"`, as code points.
pub const M_FUEL_MARK_HYPS: [u32; 24] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 109, 97, 114,
    107, 72, 121, 112, 115,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: marks"`, as code points.
pub const M_FUEL_MARKS: [u32; 21] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 109, 97, 114,
    107, 115,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"specRuleBody: the recursor is not stored"`, as code points.
pub const M_SPEC_RULE_BODY: [u32; 40] = [
    115, 112, 101, 99, 82, 117, 108, 101, 66, 111, 100, 121, 58, 32, 116, 104, 101, 32, 114,
    101, 99, 117, 114, 115, 111, 114, 32, 105, 115, 32, 110, 111, 116, 32, 115, 116, 111, 114,
    101, 100,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"getProjSpecs: no such specialised recursor"`, as code points.
pub const M_PROJ_SPECS: [u32; 42] = [
    103, 101, 116, 80, 114, 111, 106, 83, 112, 101, 99, 115, 58, 32, 110, 111, 32, 115, 117, 99,
    104, 32, 115, 112, 101, 99, 105, 97, 108, 105, 115, 101, 100, 32, 114, 101, 99, 117, 114,
    115, 111, 114,
];

// ---------------------------------------------------------------------------
// Positions
// ---------------------------------------------------------------------------

/// con-leche: none — a stored count as a position in a vector (DESIGN.md §3.3)
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:38-41 clampTo` — `n`, or the length `m` where `n` is
/// past it: the ranges it bounds read the same.
pub fn clamp_to(n: u64, m: usize) -> usize {
    if n < m as u64 {
        n as usize
    } else {
        m
    }
}

// ---------------------------------------------------------------------------
// Open values
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/LoopSpec.lean:58-59 isOpen
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:45-50 isOpen` — `e` has a loose bound variable.  The
/// cached bound, recomputed where it is saturated (`bvar_b`): under that many binders a closed term
/// can have a saturated one.
#[inline(always)]
pub fn is_open(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<bool, CheckError> {
    match bvar_b(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(b) => Ok(b != 0),
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:58-59 isOpen
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:52-57 anyOpen` — is one of `args[i..]` open?
pub fn any_open(pers: &PersTier, st: &mut AState, args: &Vec<EIdx>, i: usize) -> Result<bool, CheckError> {
    if i >= args.len() {
        Ok(false)
    } else {
        match is_open(pers, st, &args[i]) {
            Err(er) => Err(er),
            Ok(true) => Ok(true),
            Ok(false) => any_open(pers, st, args, i + 1),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:62-65 instRevRangeAt
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:59-63 instRevRangeAt` — `instantiate_rev_range` at
/// values that may be open (`opn`): the substitution then lifts them under binders.
pub fn inst_rev_range_at(
    pers: &PersTier,
    st: &mut AState,
    opn: bool,
    t: &EIdx,
    args: &Vec<EIdx>,
    s: usize,
    i: usize,
) -> Result<EIdx, CheckError> {
    if opn {
        let vs: Vec<EIdx> = eidx_copy_upto(args, i, s, Vec::new());
        instantiate_lift_fast(pers, st, CORE_WALK_FUEL, t, &vs, 0)
    } else {
        instantiate_rev_range(pers, st, CORE_WALK_FUEL, t, args, s, i, 0)
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:444-448 mkAppRange
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:65-71 mkAppRange` — `f` applied to `args[i..j]`.
pub fn mk_app_range(
    pers: &PersTier,
    st: &mut AState,
    f: &EIdx,
    args: &Vec<EIdx>,
    i: usize,
    j: usize,
) -> Result<EIdx, CheckError> {
    if i < j && i < args.len() {
        match intern_e_app(pers, st, f.dup2(), args[i].dup2()) {
            Err(er) => Err(er),
            Ok(g) => mk_app_range(pers, st, &g, args, i + 1, j),
        }
    } else {
        Ok(f.dup2())
    }
}

// ---------------------------------------------------------------------------
// The specialised recursors' constants
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/LoopSpec.lean:68-71 specBase
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:75-77 specBase` — the number the specialised
/// recursors are counted from: past what the derived word's free-variable range can hold.
pub const SPEC_BASE: u64 = 32768;

/// con-leche: ConLeche/Cached/LoopSpec.lean:73-77 specConst
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:79-86 specConst` — **the constant of the specialised
/// recursor number `i`**: a free variable typed by a free variable of the same index.
pub fn spec_const(pers: &PersTier, st: &mut AState, i: u64) -> Result<EIdx, CheckError> {
    match zero_level(st) {
        Err(er) => Err(er),
        Ok(z) => {
            match intern_e_sort(pers, st, z) {
                Err(er) => Err(er),
                Ok(s) => {
                    match add_word(SPEC_BASE, i) {
                        Err(er) => Err(er),
                        Ok(n) => {
                            match intern_e_fvar(pers, st, n, s) {
                                Err(er) => Err(er),
                                Ok(t) => intern_e_fvar(pers, st, n, t),
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:80-83 specNum?
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:88-105 specNum?` — the number of a specialised
/// recursor's constant.
pub fn spec_num(pers: &PersTier, st: &AState, e: &EIdx) -> Result<Option<u64>, CheckError> {
    if e.tag() == ETAG_FVAR {
        match view_fvar_idx(pers, st, e) {
            None => fail_dangling_e(),
            Some(i) => {
                if i < SPEC_BASE {
                    Ok(None)
                } else {
                    match view_fvar_ty(pers, st, e) {
                        None => fail_dangling_e(),
                        Some(t) => {
                            if t.tag() == ETAG_FVAR {
                                match view_fvar_idx(pers, st, &t) {
                                    None => fail_dangling_e(),
                                    Some(j) => {
                                        if i == j {
                                            Ok(Some(i - SPEC_BASE))
                                        } else {
                                            Ok(None)
                                        }
                                    }
                                }
                            } else {
                                Ok(None)
                            }
                        }
                    }
                }
            }
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:84-86 mentionsSpec
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:107-111 mentionsSpec` — can `e` mention a specialised
/// recursor?
#[inline(always)]
pub fn mentions_spec(pers: &PersTier, st: &AState, e: &EIdx) -> bool {
    let der: u64 = derived_e(pers, st, e);
    expr::fvar_of_data(der) == expr::sat_range()
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:96-98 hasSpecsM
/// con-leche: ConLeche/Cached/CoreC.lean:300-303 hasSpecsAtM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:113-117 hasSpecs` — the declaration has specialised a
/// recursor.
#[inline(always)]
pub fn has_specs(st: &AState) -> bool {
    st.caches.loops.specs.len() != 0
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:99-106 specHeadM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:119-121 specAt` — the specialised recursor number `i`.
pub fn spec_at(st: &AState, i: u64) -> Option<P<SpecRec>> {
    if i < st.caches.loops.specs.len() as u64 {
        Some(ptr::clone(&st.caches.loops.specs[i as usize]))
    } else {
        None
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:125-160 SpecRec
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:79-110 ISpecRec` — is the record a marker's?
pub fn is_marker(sr: &SpecRec) -> bool {
    match sr.mark {
        None => false,
        Some(_) => true,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:99-106 specHeadM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:123-132 specHead` — the specialised recursor a spine is
/// headed by; none at a marker.
pub fn spec_head(pers: &PersTier, st: &AState, e: &EIdx) -> Result<Option<(u64, P<SpecRec>)>, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(h) => {
            match spec_num(pers, st, &h) {
                Err(er) => Err(er),
                Ok(None) => Ok(None),
                Ok(Some(i)) => match spec_at(st, i) {
                    None => Ok(None),
                    Some(sr) => {
                        if is_marker(&sr) {
                            Ok(None)
                        } else {
                            Ok(Some((i, sr)))
                        }
                    }
                },
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The tables, read and written
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:136-140 specsPush`.
pub fn specs_push(st: &mut AState, sr: SpecRec) {
    st.caches.loops.specs.push(ptr::new(sr))
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:142-145 specIxSet`.
pub fn spec_ix_set(st: &mut AState, k: EIdxNat, i: u64) {
    let _ = st.caches.loops.spec_ix.insert(k, i);
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:147-149 specIxProbe`.
pub fn spec_ix_probe(st: &AState, k: &EIdxNat) -> Option<u64> {
    match st.caches.loops.spec_ix.get(k) {
        Some(r) => Some(*r),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:151-156 specIxSetIfNew` — an insert that keeps an entry
/// that is there.
pub fn spec_ix_set_if_new(st: &mut AState, k: EIdxNat, i: u64) {
    match spec_ix_probe(st, &k) {
        Some(_) => {}
        None => spec_ix_set(st, k, i),
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:158-161 projIxSet`.
pub fn proj_ix_set(st: &mut AState, k: SpecKey, i: u64) {
    let _ = st.caches.loops.proj_ix.insert(k, i);
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:163-165 projIxProbe`.
pub fn proj_ix_probe(st: &AState, k: &SpecKey) -> Option<u64> {
    match st.caches.loops.proj_ix.get(k) {
        Some(r) => Some(*r),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:167-170 ruleCSet`.
pub fn rule_c_set(st: &mut AState, k: SpecKey, b: &EIdx) {
    let _ = st.caches.loops.rule_c.insert(k, b.dup2());
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:172-174 ruleCProbe`.
pub fn rule_c_probe(st: &AState, k: &SpecKey) -> Option<EIdx> {
    match st.caches.loops.rule_c.get(k) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:176-179 markIxSet`.
pub fn mark_ix_set(st: &mut AState, k: EIdxNat, i: u64) {
    let _ = st.caches.loops.mark_ix.insert(k, i);
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:181-183 markIxProbe`.
pub fn mark_ix_probe(st: &AState, k: &EIdxNat) -> Option<u64> {
    match st.caches.loops.mark_ix.get(k) {
        Some(r) => Some(*r),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:584-591 memoMark
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:185-188 markCSet` — the memo of the marking walk, written.
pub fn mark_c_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.loops.mark_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:584-591 memoMark
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:190-192 markCProbe` — the memo of the marking walk, read.
pub fn mark_c_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.loops.mark_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:667-672 markStoredM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:194-197 markCClear` — the memo of the marking walk, dropped
/// at its end.
pub fn mark_c_clear(st: &mut AState) {
    st.caches.loops.mark_c = HashMap::new()
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:89-94 modifyLoops
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:199-202 hypsSet`.
pub fn hyps_set(st: &mut AState, e: &EIdx, cj: &NIdx) {
    let _ = st.caches.loops.hyps.insert(e.dup2(), cj.dup2());
    st.caches.loops.has_hyps = true
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:204-207 hypCtor` — the constructor whose rule has
/// produced `e` as an induction hypothesis, if one has.
pub fn hyp_ctor(st: &AState, e: &EIdx) -> Option<NIdx> {
    match st.caches.loops.hyps.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:415-417 markFiredM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:209-213 markFired` — record that the rule for `cj` of
/// the specialised recursor number `i` has fired.
pub fn mark_fired(st: &mut AState, i: u64, cj: &NIdx) {
    let _ = st.caches.loops.fired.insert(fired_key(i, cj), true);
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:215-218 hasFired` — has the rule for `cj` of the
/// specialised recursor number `i` fired?
pub fn has_fired(st: &AState, i: u64, cj: &NIdx) -> bool {
    match st.caches.loops.fired.get(&fired_key(i, cj)) {
        Some(_) => true,
        None => false,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:125-130 recordOut
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:225-228 outCSet`.
pub fn out_c_set(st: &mut AState, e: &EIdx, r: &Option<EIdx>) {
    let _ = st.caches.loops.out_c.insert(e.dup2(), opt_eidx_dup(r));
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:125-130 recordOut
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:230-233 inCSet` — the way back.
pub fn in_c_set(st: &mut AState, r: &EIdx, e: &EIdx) {
    let _ = st.caches.loops.in_c.insert(r.dup2(), e.dup2());
}

/// con-leche: none — a copy of an optional handle
pub fn opt_eidx_dup(r: &Option<EIdx>) -> Option<EIdx> {
    match r {
        Some(x) => Some(x.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:235-237 outCProbe`.
pub fn out_c_probe(st: &AState, e: &EIdx) -> Option<Option<EIdx>> {
    match st.caches.loops.out_c.get(e) {
        Some(r) => Some(opt_eidx_dup(r)),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:239-241 inCProbe`.
pub fn in_c_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.loops.in_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:125-130 recordOut
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:243-249 recordOut` — record that `e` unfolds to `r`, in
/// both directions.
pub fn record_out(st: &mut AState, e: &EIdx, r: &Option<EIdx>) {
    out_c_set(st, e, r);
    match r {
        None => {}
        Some(x) => in_c_set(st, x, e),
    }
}

// ---------------------------------------------------------------------------
// Unfolding one
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/StateC.lean:162-163 SpecRec.majorPos
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:253-255 ISpecRec.majorPos` — the position of the major
/// premise among a specialised recursor's arguments.
#[inline(always)]
pub fn major_pos(sr: &SpecRec) -> u64 {
    sr.k + crate::kernel::expr_ops::sub_nat(sr.m_i, sr.r_p)
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:110-112 projChain
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:257-263 mkProjs` — the projections `ps[i..]`, innermost
/// first, around `e`.
pub fn mk_projs(
    pers: &PersTier,
    st: &mut AState,
    e: &EIdx,
    ps: &Vec<(NIdx, u64)>,
    i: usize,
) -> Result<EIdx, CheckError> {
    if i >= ps.len() {
        Ok(e.dup2())
    } else {
        match intern_e_proj(pers, st, ps[i].0.dup2(), ps[i].1, e.dup2()) {
            Err(er) => Err(er),
            Ok(x) => mk_projs(pers, st, &x, ps, i + 1),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:118-123 SpecRec.unfold
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:265-270 specUnfoldHead` — the recursor at its prefix.
pub fn spec_unfold_head(
    pers: &PersTier,
    st: &mut AState,
    sr: &SpecRec,
    args: &Vec<EIdx>,
) -> Result<EIdx, CheckError> {
    if sr.k == 0 {
        Ok(sr.out.dup2())
    } else {
        match any_open(pers, st, args, 0) {
            Err(er) => Err(er),
            Ok(o) => {
                inst_rev_range_at(pers, st, o, &sr.out, args, 0, clamp_to(sr.k, args.len()))
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:118-123 SpecRec.unfold
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:272-279 specUnfold` — `R args`, for `R` the constant of
/// `sr`, as the recursor's application.
pub fn spec_unfold(
    pers: &PersTier,
    st: &mut AState,
    sr: &SpecRec,
    args: &Vec<EIdx>,
) -> Result<EIdx, CheckError> {
    match spec_unfold_head(pers, st, sr, args) {
        Err(er) => Err(er),
        Ok(f) => {
            let m: usize = clamp_to(major_pos(sr) + 1, args.len());
            match mk_app_range(pers, st, &f, args, clamp_to(sr.k, args.len()), m) {
                Err(er) => Err(er),
                Ok(f1) => {
                    match mk_projs(pers, st, &f1, &sr.projs, 0) {
                        Err(er) => Err(er),
                        Ok(f2) => mk_app_n_from(pers, st, &f2, args, m),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:281-289 mkAppRev` — `f` applied to `args[..n]`, the last
/// one first: a spine's arguments as the walk has pushed them.
pub fn mk_app_rev(
    pers: &PersTier,
    st: &mut AState,
    f: &EIdx,
    args: &Vec<EIdx>,
    n: usize,
) -> Result<EIdx, CheckError> {
    if n == 0 {
        Ok(f.dup2())
    } else if n - 1 < args.len() {
        match intern_e_app(pers, st, f.dup2(), args[n - 1].dup2()) {
            Err(er) => Err(er),
            Ok(g) => mk_app_rev(pers, st, &g, args, n - 1),
        }
    } else {
        fail(CheckError::Internal(code_points(&M_APP_REV)))
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:291-303 unspecSpine` — its local `spine`: the head's
/// answer `r` applied to the arguments, `None` where nothing has changed.
pub fn unspec_spine(
    pers: &PersTier,
    st: &mut AState,
    e: &EIdx,
    r: &Option<EIdx>,
    args: &Vec<EIdx>,
    chg: bool,
) -> Result<Option<EIdx>, CheckError> {
    match r {
        None => {
            if chg {
                match mk_app_rev(pers, st, e, args, args.len()) {
                    Err(er) => Err(er),
                    Ok(x) => Ok(Some(x)),
                }
            } else {
                Ok(None)
            }
        }
        Some(h) => {
            match mk_app_rev(pers, st, h, args, args.len()) {
                Err(er) => Err(er),
                Ok(x) => Ok(Some(x)),
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:305-309 orSelf` — the answer, or the term itself.
#[inline(always)]
pub fn or_self(r: &Option<EIdx>, e: &EIdx) -> EIdx {
    match r {
        None => e.dup2(),
        Some(x) => x.dup2(),
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:331-356 unspecGo` — **unfold every specialised recursor
/// in the spine `e args`** (`args` in push order, `chg`: one of them has changed); `None` where
/// there is none, so that a term without one stays the same handle.  The memo is the
/// declaration's (`out_c`, `in_c`); a spine's entry is its topmost node.
pub fn unspec_go(
    pers: &PersTier,
    st: &mut AState,
    fuel: u64,
    e: &EIdx,
    args: Vec<EIdx>,
    chg: bool,
) -> Result<Option<EIdx>, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_UNSPEC)))
    } else if mentions_spec(pers, st, e) {
        let t: u32 = e.tag();
        if t == ETAG_APP {
            if args.len() == 0 {
                match out_c_probe(st, e) {
                    Some(r) => Ok(r),
                    None => {
                        match unspec_app(pers, st, fuel - 1, e, args, chg) {
                            Err(er) => Err(er),
                            Ok(r) => {
                                record_out(st, e, &r);
                                Ok(r)
                            }
                        }
                    }
                }
            } else {
                unspec_app(pers, st, fuel - 1, e, args, chg)
            }
        } else if t == ETAG_FVAR {
            unspec_fvar(pers, st, e, &args, chg)
        } else {
            match out_c_probe(st, e) {
                Some(r) => unspec_spine(pers, st, e, &r, &args, chg),
                None => {
                    match unspec_node(pers, st, fuel - 1, e) {
                        Err(er) => Err(er),
                        Ok(r) => {
                            record_out(st, e, &r);
                            unspec_spine(pers, st, e, &r, &args, chg)
                        }
                    }
                }
            }
        }
    } else {
        unspec_spine(pers, st, e, &None, &args, chg)
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:317-327 unspecFVar` — its `fvar` clause: a specialised
/// recursor's constant, unfolded at the arguments.
pub fn unspec_fvar(
    pers: &PersTier,
    st: &mut AState,
    e: &EIdx,
    args: &Vec<EIdx>,
    chg: bool,
) -> Result<Option<EIdx>, CheckError> {
    match spec_num(pers, st, e) {
        Err(er) => Err(er),
        Ok(None) => unspec_spine(pers, st, e, &None, args, chg),
        Ok(Some(i)) => match spec_at(st, i) {
            None => unspec_spine(pers, st, e, &None, args, chg),
            Some(sr) => {
                let xs: Vec<EIdx> = eidx_rev_upto(args, args.len(), Vec::new());
                match spec_unfold(pers, st, &sr, &xs) {
                    Err(er) => Err(er),
                    Ok(x) => Ok(Some(x)),
                }
            }
        },
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:311-315 eidxRevUpto` — the entries of `args[..n]`, the
/// last one first, after `out`.
pub fn eidx_rev_upto(args: &Vec<EIdx>, n: usize, out: Vec<EIdx>) -> Vec<EIdx> {
    if n == 0 {
        out
    } else if n - 1 < args.len() {
        let mut out2: Vec<EIdx> = out;
        out2.push(args[n - 1].dup2());
        eidx_rev_upto(args, n - 1, out2)
    } else {
        out
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:358-369 unspecApp` — its `app` clause: the argument, then
/// on down the spine.
pub fn unspec_app(
    pers: &PersTier,
    st: &mut AState,
    fuel: u64,
    e: &EIdx,
    args: Vec<EIdx>,
    chg: bool,
) -> Result<Option<EIdx>, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_UNSPEC)))
    } else {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, a)) => {
                match unspec_go(pers, st, fuel - 1, &a, Vec::new(), false) {
                    Err(er) => Err(er),
                    Ok(r) => {
                        let mut args2: Vec<EIdx> = args;
                        match r {
                            None => {
                                args2.push(a);
                                unspec_go(pers, st, fuel - 1, &f, args2, chg)
                            }
                            Some(x) => {
                                args2.push(x);
                                unspec_go(pers, st, fuel - 1, &f, args2, true)
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:147-187 unspecGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:371-402 unspecNode` — its clauses for a binder, a
/// let-expression and a projection.
pub fn unspec_node(
    pers: &PersTier,
    st: &mut AState,
    fuel: u64,
    e: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_UNSPEC)))
    } else {
        match view(pers, st, e) {
            Err(er) => Err(er),
            Ok(ENodeView::Lam(t, b)) => {
                match unspec_go(pers, st, fuel - 1, &t, Vec::new(), false) {
                    Err(er) => Err(er),
                    Ok(t2) => {
                        match unspec_go(pers, st, fuel - 1, &b, Vec::new(), false) {
                            Err(er) => Err(er),
                            Ok(b2) => {
                                if opt_is_none(&t2) && opt_is_none(&b2) {
                                    Ok(None)
                                } else {
                                    match intern_e_lam(pers, st, or_self(&t2, &t), or_self(&b2, &b)) {
                                        Err(er) => Err(er),
                                        Ok(x) => Ok(Some(x)),
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Ok(ENodeView::ForallE(t, b)) => {
                match unspec_go(pers, st, fuel - 1, &t, Vec::new(), false) {
                    Err(er) => Err(er),
                    Ok(t2) => {
                        match unspec_go(pers, st, fuel - 1, &b, Vec::new(), false) {
                            Err(er) => Err(er),
                            Ok(b2) => {
                                if opt_is_none(&t2) && opt_is_none(&b2) {
                                    Ok(None)
                                } else {
                                    match intern_e_forall_e(pers, st, or_self(&t2, &t), or_self(&b2, &b)) {
                                        Err(er) => Err(er),
                                        Ok(x) => Ok(Some(x)),
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Ok(ENodeView::LetE(t, v, b)) => {
                match unspec_go(pers, st, fuel - 1, &t, Vec::new(), false) {
                    Err(er) => Err(er),
                    Ok(t2) => {
                        match unspec_go(pers, st, fuel - 1, &v, Vec::new(), false) {
                            Err(er) => Err(er),
                            Ok(v2) => {
                                match unspec_go(pers, st, fuel - 1, &b, Vec::new(), false) {
                                    Err(er) => Err(er),
                                    Ok(b2) => {
                                        if opt_is_none(&t2) && opt_is_none(&v2) && opt_is_none(&b2) {
                                            Ok(None)
                                        } else {
                                            match intern_e_let_e(pers, st, or_self(&t2, &t), or_self(&v2, &v), or_self(&b2, &b)) {
                                                Err(er) => Err(er),
                                                Ok(x) => Ok(Some(x)),
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
            Ok(ENodeView::Proj(sn, i, b)) => match unspec_go(pers, st, fuel - 1, &b, Vec::new(), false) {
                Err(er) => Err(er),
                Ok(None) => Ok(None),
                Ok(Some(y)) => {
                    match intern_e_proj(pers, st, sn, i, y) {
                        Err(er) => Err(er),
                        Ok(x) => Ok(Some(x)),
                    }
                }
            },
            Ok(_) => Ok(None),
        }
    }
}

/// con-leche: none — `Option.isNone`
#[inline(always)]
pub fn opt_is_none(r: &Option<EIdx>) -> bool {
    match r {
        None => true,
        Some(_) => false,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:194-203 unspecM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:406-412 unspec` — **a term that leaves `whnf`'s loop**
/// mentions no specialised recursor: each one unfolded.
pub fn unspec(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<EIdx, CheckError> {
    if has_specs(st) {
        match unspec_go(pers, st, CORE_WALK_FUEL, e, Vec::new(), false) {
            Err(er) => Err(er),
            Ok(r) => Ok(or_self(&r, e)),
        }
    } else {
        Ok(e.dup2())
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:205-210 enterLoopM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:414-419 enterLoop` — a term that enters `whnf`'s loop, as
/// the loop knows it if it came from there.
pub fn enter_loop(st: &AState, e: &EIdx) -> EIdx {
    match in_c_probe(st, e) {
        None => e.dup2(),
        Some(x) => x,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:212-215 knownAsM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:421-426 knownAs` — the closed term `e` of the loop as it was
/// called there before it left, if it mentions no specialised constant and has left before.
pub fn known_as(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<Option<EIdx>, CheckError> {
    match is_open(pers, st, e) {
        Err(er) => Err(er),
        Ok(true) => Ok(None),
        Ok(false) => {
            if mentions_spec(pers, st, e) {
                Ok(None)
            } else {
                Ok(in_c_probe(st, e))
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Making one
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/LoopSpec.lean:243-249 ctorParams
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:430-437 ctorParams` — the number of parameters of the
/// constructor of the first rule.
pub fn ctor_params(pers: &PersTier, fe: &IFEnv, rules: &Vec<IRecRule>) -> u64 {
    if rules.len() == 0 {
        0
    } else {
        match env::ifenv_find(pers, fe, &rules[0].ctor) {
            Some(IConstantInfo::CtorInfo(_, n_p, _, _)) => *n_p,
            Some(_) => 0,
            None => 0,
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:251-257 isNatRules
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:439-447 isNatRules` — are the rules those for `Nat.zero`
/// and `Nat.succ`, in this order?
pub fn is_nat_rules(st: &AState, n_p: u64, rules: &Vec<IRecRule>) -> Result<bool, CheckError> {
    if rules.len() < 2 {
        Ok(false)
    } else {
        match pin_nat_zero(st) {
            Err(er) => Err(er),
            Ok(nz) => {
                match pin_nat_succ(st) {
                    Err(er) => Err(er),
                    Ok(ns) => {
                        Ok(rules[0].ctor.eq2(&nz)
                            && rules[1].ctor.eq2(&ns)
                            && n_p == 0
                            && rules[0].nfields == 0
                            && rules[1].nfields == 1)
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:259-269 specialisable
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:449-458 specialisableRules` — its test of the rules
/// `rules[i..]`.
pub fn specialisable_rules(
    pers: &PersTier,
    fe: &IFEnv,
    is_k: bool,
    n_p: u64,
    rules: &Vec<IRecRule>,
    i: usize,
) -> bool {
    if i >= rules.len() {
        true
    } else {
        match env::ifenv_find(pers, fe, &rules[i].ctor) {
            Some(IConstantInfo::CtorInfo(cvj, n_p2, _, induct)) => {
                if *n_p2 == n_p && iota_no_cert(pers, fe, is_k, induct, rec_fire_level_count(&rules[i], &cvj.level_params)) {
                    specialisable_rules(pers, fe, is_k, n_p, rules, i + 1)
                } else {
                    false
                }
            }
            Some(_) => false,
            None => false,
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:259-269 specialisable
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:460-473 specialisable` — a recursor whose every rule fires
/// without a certificate, at the levels `us`, and whose rules' constructors have the same number
/// of parameters.
pub fn specialisable(
    pers: &PersTier,
    st: &AState,
    fe: &IFEnv,
    cv: &IConstantVal,
    us: &LsIdx,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
) -> Result<bool, CheckError> {
    match view_ls_len(pers, st, us) {
        None => fail_dangling_ls(),
        Some(usl) => {
            if usl != cv.level_params.len() {
                Ok(false)
            } else if m_i < r_p {
                Ok(false)
            } else {
                match peel_pis(pers, st, m_i + 1, &cv.ty) {
                    Err(er) => Err(er),
                    Ok(None) => Ok(false),
                    Ok(Some(_)) => Ok(specialisable_rules(pers, fe, is_k, ctor_params(pers, fe, rules), rules, 0)),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:475-484 litOpNames` — the operations computed on literals,
/// the first eight.
pub fn lit_op_names(st: &mut AState) -> Result<Vec<NIdx>, CheckError> {
    match nat_add_name(st) {
        Err(er) => Err(er),
        Ok(ad) => {
            match nat_sub_name(st) {
                Err(er) => Err(er),
                Ok(su) => {
                    match nat_mul_name(st) {
                        Err(er) => Err(er),
                        Ok(mu) => {
                            match nat_pow_name(st) {
                                Err(er) => Err(er),
                                Ok(po) => {
                                    match nat_beq_name(st) {
                                        Err(er) => Err(er),
                                        Ok(be) => {
                                            match nat_ble_name(st) {
                                                Err(er) => Err(er),
                                                Ok(bl) => {
                                                    match nat_div_name(st) {
                                                        Err(er) => Err(er),
                                                        Ok(di) => {
                                                            match nat_mod_name(st) {
                                                                Err(er) => Err(er),
                                                                Ok(md) => {
                                                                    let mut out: Vec<NIdx> = Vec::new();
                                                                    out.push(ad);
                                                                    out.push(su);
                                                                    out.push(mu);
                                                                    out.push(po);
                                                                    out.push(be);
                                                                    out.push(bl);
                                                                    out.push(di);
                                                                    out.push(md);
                                                                    lit_op_names_rest(st, out)
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:475-484 litOpNames` — the other eight.
pub fn lit_op_names_rest(st: &mut AState, out: Vec<NIdx>) -> Result<Vec<NIdx>, CheckError> {
    match nat_gcd_name(st) {
        Err(er) => Err(er),
        Ok(gc) => {
            match nat_land_name(st) {
                Err(er) => Err(er),
                Ok(la) => {
                    match nat_lor_name(st) {
                        Err(er) => Err(er),
                        Ok(lo) => {
                            match nat_xor_name(st) {
                                Err(er) => Err(er),
                                Ok(xo) => {
                                    match nat_shift_left_name(st) {
                                        Err(er) => Err(er),
                                        Ok(sl) => {
                                            match nat_shift_right_name(st) {
                                                Err(er) => Err(er),
                                                Ok(sr) => {
                                                    match byte_array_size_name(st) {
                                                        Err(er) => Err(er),
                                                        Ok(bs) => {
                                                            match byte_array_get_as_nat_name(st) {
                                                                Err(er) => Err(er),
                                                                Ok(bg) => {
                                                                    let mut out2: Vec<NIdx> = out;
                                                                    out2.push(gc);
                                                                    out2.push(la);
                                                                    out2.push(lo);
                                                                    out2.push(xo);
                                                                    out2.push(sl);
                                                                    out2.push(sr);
                                                                    out2.push(bs);
                                                                    out2.push(bg);
                                                                    Ok(out2)
                                                                }
                                                            }
                                                        }
                                                    }
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:486-494 allDefnOrAbsent` — each of `ns[i..]` is a
/// definition where it is stored.
pub fn all_defn_or_absent(pers: &PersTier, fe: &IFEnv, ns: &Vec<NIdx>, i: usize) -> bool {
    if i >= ns.len() {
        true
    } else {
        match env::ifenv_find(pers, fe, &ns[i]) {
            None => all_defn_or_absent(pers, fe, ns, i + 1),
            Some(IConstantInfo::DefnInfo(_, _, _)) => all_defn_or_absent(pers, fe, ns, i + 1),
            Some(_) => false,
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:496-502 plainCtorOrAbsent` — a truth value is a constructor
/// without fields where it is stored.
pub fn plain_ctor_or_absent(pers: &PersTier, fe: &IFEnv, n: &NIdx) -> bool {
    match env::ifenv_find(pers, fe, n) {
        None => true,
        Some(IConstantInfo::CtorInfo(cv, _, _, _)) => cv.ty.tag() != ETAG_FORALL_E,
        Some(_) => false,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:504-509 ctorOrAbsent` — a constructor, or not stored.
pub fn ctor_or_absent(pers: &PersTier, fe: &IFEnv, n: &NIdx) -> bool {
    match env::ifenv_find(pers, fe, n) {
        None => true,
        Some(IConstantInfo::CtorInfo(_, _, _, _)) => true,
        Some(_) => false,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:511-515 isStoredCtor` — stored as a constructor.
pub fn is_stored_ctor(pers: &PersTier, fe: &IFEnv, n: &NIdx) -> bool {
    match env::ifenv_find(pers, fe, n) {
        Some(IConstantInfo::CtorInfo(_, _, _, _)) => true,
        Some(_) => false,
        None => false,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:271-291 litOpsOk
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:517-528 litOpsOk` — the constants the core computes with
/// are what it takes them for, where they are stored.  Loops are specialised only then.
pub fn lit_ops_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match lit_op_names(st) {
        Err(er) => Err(er),
        Ok(ops) => {
            if all_defn_or_absent(pers, fe, &ops, 0) {
                match bool_true_name(st) {
                    Err(er) => Err(er),
                    Ok(t) => {
                        match bool_false_name(st) {
                            Err(er) => Err(er),
                            Ok(f) => {
                                match pin_nat_succ(st) {
                                    Err(er) => Err(er),
                                    Ok(ns) => {
                                        match pin_nat_zero(st) {
                                            Err(er) => Err(er),
                                            Ok(nz) => {
                                                Ok(plain_ctor_or_absent(pers, fe, &t)
                                                    && plain_ctor_or_absent(pers, fe, &f)
                                                    && ctor_or_absent(pers, fe, &ns)
                                                    && is_stored_ctor(pers, fe, &nz))
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            } else {
                Ok(false)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:314-319 prefixBVars
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:530-537 maxBVar` — the largest loose bound of `pre[i..]`
/// and `n`.
pub fn max_bvar(
    pers: &PersTier,
    st: &mut AState,
    pre: &Vec<EIdx>,
    i: usize,
    n: u64,
) -> Result<u64, CheckError> {
    if i >= pre.len() {
        Ok(n)
    } else {
        match bvar_b(pers, st, CORE_WALK_FUEL, &pre[i]) {
            Err(er) => Err(er),
            Ok(b) => {
                max_bvar(pers, st, pre, i + 1, if n < b { b } else { n })
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:295-316 looseBVarsGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:539-545 anyLoose` — does one of `pre[i..]` mention the
/// loose variable `j`?
pub fn any_loose(
    pers: &PersTier,
    st: &mut AState,
    j: u64,
    pre: &Vec<EIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= pre.len() {
        Ok(false)
    } else {
        match has_loose_bvar_b_fast(pers, st, j, &pre[i]) {
            Err(er) => Err(er),
            Ok(true) => Ok(true),
            Ok(false) => any_loose(pers, st, j, pre, i + 1),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:314-319 prefixBVars
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:547-553 prefixBVars` — the loose variables below `n` of a
/// prefix, after those in `out`, largest first.
pub fn prefix_bvars(
    pers: &PersTier,
    st: &mut AState,
    pre: &Vec<EIdx>,
    n: u64,
    out: Vec<u64>,
) -> Result<Vec<u64>, CheckError> {
    if n == 0 {
        Ok(out)
    } else {
        match any_loose(pers, st, n - 1, pre, 0) {
            Err(er) => Err(er),
            Ok(true) => {
                let mut out2: Vec<u64> = out;
                out2.push(n - 1);
                prefix_bvars(pers, st, pre, n - 1, out2)
            },
            Ok(false) => prefix_bvars(pers, st, pre, n - 1, out),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:321-326 renumber
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:555-571 renumber` — the values, in push order (the one for
/// `#(n - 1)` first), of the bound variables below `n`: the `q`-th of the `k` parameters, `ps[q..]`
/// the ones from there on, is `#(k - 1 - q)`; any other is not used.
pub fn renumber(
    pers: &PersTier,
    st: &mut AState,
    n: u64,
    ps: &Vec<u64>,
    q: usize,
    out: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    if n == 0 {
        Ok(out)
    } else if q < ps.len() && ps[q] == n - 1 {
        match intern_e_bvar(pers, st, (ps.len() - (q + 1)) as u64) {
            Err(er) => Err(er),
            Ok(b) => {
                let mut out2: Vec<EIdx> = out;
                out2.push(b);
                renumber(pers, st, n - 1, ps, q + 1, out2)
            }
        }
    } else {
        match intern_e_bvar(pers, st, 0) {
            Err(er) => Err(er),
            Ok(b) => {
                let mut out2: Vec<EIdx> = out;
                out2.push(b);
                renumber(pers, st, n - 1, ps, q, out2)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:334-342 abstractVars
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:573-580 instLiftAll` — `pre[i..]` over the renumbered
/// variables `vs`, after `out`.
pub fn inst_lift_all(
    pers: &PersTier,
    st: &mut AState,
    vs: &Vec<EIdx>,
    pre: &Vec<EIdx>,
    i: usize,
    out: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    if i >= pre.len() {
        Ok(out)
    } else {
        match instantiate_lift_fast(pers, st, CORE_WALK_FUEL, &pre[i], vs, 0) {
            Err(er) => Err(er),
            Ok(x) => {
                let mut out2: Vec<EIdx> = out;
                out2.push(x);
                inst_lift_all(pers, st, vs, pre, i + 1, out2)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:334-342 abstractVars
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:582-589 overParams` — the arguments over the parameters `ps`.
pub fn over_params(
    pers: &PersTier,
    st: &mut AState,
    ps: &Vec<u64>,
    pre: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    if ps.len() == 0 {
        Ok(pre)
    } else {
        match renumber(pers, st, ps[0] + 1, ps, 0, Vec::new()) {
            Err(er) => Err(er),
            Ok(vs) => inst_lift_all(pers, st, &vs, &pre, 0, Vec::new()),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:334-342 abstractVars
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:591-600 abstractVars` — the arguments `pre` with their
/// loose bound variables renumbered as parameters, and these variables, the parameters' values here.
pub fn abstract_vars(
    pers: &PersTier,
    st: &mut AState,
    pre: Vec<EIdx>,
) -> Result<(Vec<u64>, Vec<EIdx>), CheckError> {
    match max_bvar(pers, st, &pre, 0, 0) {
        Err(er) => Err(er),
        Ok(n) => {
            if n <= 1 {
                // one variable that is `#0` already
                let mut ps: Vec<u64> = Vec::new();
                if n == 1 {
                    ps.push(0);
                }
                Ok((ps, pre))
            } else {
                match prefix_bvars(pers, st, &pre, n, Vec::new()) {
                    Err(er) => Err(er),
                    Ok(ps) => match over_params(pers, st, &ps, pre) {
                        Err(er) => Err(er),
                        Ok(pre1) => Ok((ps, pre1)),
                    },
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:328-332 newSpecM
/// con-leche: ConLeche/Cached/LoopSpec.lean:344-364 getSpecM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:602-613 newSpec` — its making: the next number for the
/// recursor at the prefix `pre`, which is the term `key`, and `out` with its specialised constants
/// unfolded.
#[allow(clippy::too_many_arguments)]
pub fn new_spec(
    st: &mut AState,
    c: &NIdx,
    us: &LsIdx,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    n_p: u64,
    k: u64,
    pre: Vec<EIdx>,
    key: &EIdx,
    out: EIdx,
) -> Result<u64, CheckError> {
    match is_nat_rules(st, n_p, rules) {
        Err(er) => Err(er),
        Ok(nat) => {
            let i: u64 = st.caches.loops.specs.len() as u64;
            let k1: EIdxNat = eidx_nat_key(key, k);
            let k2: EIdxNat = eidx_nat_key(&out, k);
            let sr: SpecRec = SpecRec {
                rec_n: c.dup2(),
                us: us.dup2(),
                k,
                pre,
                out,
                m_i,
                r_p,
                is_k,
                rules: env::i_rec_rules_dup(rules),
                n_p,
                is_nat: nat,
                projs: Vec::new(),
                root: i,
                mark: None,
            };
            specs_push(st, sr);
            spec_ix_set(st, k1, i);
            spec_ix_set_if_new(st, k2, i);
            Ok(i)
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:344-364 getSpecM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:615-634 getSpec` — **the specialised recursor of
/// `c.{us} pre`**, made on first use: its number, and the bound variables that are its parameters'
/// values here.  A prefix that is known with its specialised constants unfolded is the same
/// recursor's.
#[allow(clippy::too_many_arguments)]
pub fn get_spec(
    pers: &PersTier,
    st: &mut AState,
    c: &NIdx,
    us: &LsIdx,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    n_p: u64,
    pre: Vec<EIdx>,
) -> Result<(u64, Vec<u64>), CheckError> {
    match abstract_vars(pers, st, pre) {
        Err(er) => Err(er),
        Ok((ps, pre1)) => {
            let k: u64 = ps.len() as u64;
            match intern_e_const(pers, st, c.dup2(), us.dup2()) {
                Err(er) => Err(er),
                Ok(hd) => match mk_app_n_from(pers, st, &hd, &pre1, 0) {
                    Err(er) => Err(er),
                    Ok(key) => match spec_ix_probe(st, &eidx_nat_key(&key, k)) {
                        Some(i) => Ok((i, ps)),
                        None => match unspec(pers, st, &key) {
                            Err(er) => Err(er),
                            Ok(out) => match spec_ix_probe(st, &eidx_nat_key(&out, k)) {
                                Some(i) => {
                                    spec_ix_set(st, eidx_nat_key(&key, k), i);
                                    Ok((i, ps))
                                }
                                None => {
                                    match new_spec(st, c, us, m_i, r_p, is_k, rules, n_p, k, pre1, &key, out) {
                                        Err(er) => Err(er),
                                        Ok(i) => Ok((i, ps)),
                                    }
                                }
                            },
                        },
                    },
                },
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:366-373 getProjSpecM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:636-645 getProjSpec` — the projection `(sn, j)` of the
/// specialised recursor number `i`, made on first use.
pub fn get_proj_spec(st: &mut AState, i: u64, sr: &SpecRec, sn: &NIdx, j: u64) -> u64 {
    match proj_ix_probe(st, &spec_key(i, sn, j)) {
        Some(i2) => i2,
        None => {
            let i2: u64 = st.caches.loops.specs.len() as u64;
            specs_push(st, spec_rec_projected(sr, sn, j));
            proj_ix_set(st, spec_key(i, sn, j), i2);
            i2
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:366-373 getProjSpecM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:636-645 getProjSpec` — the record with one more projection.
pub fn spec_rec_projected(sr: &SpecRec, sn: &NIdx, j: u64) -> SpecRec {
    let mut projs: Vec<(NIdx, u64)> = projs_dup_from(&sr.projs, 0, Vec::new());
    projs.push((sn.dup2(), j));
    SpecRec {
        rec_n: sr.rec_n.dup2(),
        us: sr.us.dup2(),
        k: sr.k,
        pre: eidx_copy_upto(&sr.pre, sr.pre.len(), 0, Vec::new()),
        out: sr.out.dup2(),
        m_i: sr.m_i,
        r_p: sr.r_p,
        is_k: sr.is_k,
        rules: env::i_rec_rules_dup(&sr.rules),
        n_p: sr.n_p,
        is_nat: sr.is_nat,
        projs,
        root: sr.root,
        mark: opt_eidx_dup(&sr.mark),
    }
}

/// con-leche: none — a copy of `ps[i..]`, after `out`
pub fn projs_dup_from(ps: &Vec<(NIdx, u64)>, i: usize, out: Vec<(NIdx, u64)>) -> Vec<(NIdx, u64)> {
    if i >= ps.len() {
        out
    } else {
        let mut out2: Vec<(NIdx, u64)> = out;
        out2.push((ps[i].0.dup2(), ps[i].1));
        projs_dup_from(ps, i + 1, out2)
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:375-381 getProjSpecsM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:647-656 getProjSpecs` — `get_proj_specs` at a stack of
/// projections: `stk[..h]`, the innermost one on top (`stk[h - 1]`).
pub fn get_proj_specs_down(
    st: &mut AState,
    i: u64,
    stk: &Vec<(NIdx, u64)>,
    h: usize,
) -> Result<u64, CheckError> {
    if h == 0 {
        Ok(i)
    } else {
        match spec_at(st, i) {
            Some(sr) => {
                let i2: u64 = get_proj_spec(st, i, &sr, &stk[h - 1].0, stk[h - 1].1);
                get_proj_specs_down(st, i2, stk, h - 1)
            }
            None => fail(CheckError::Internal(code_points(&M_PROJ_SPECS))),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:383-396 foldProjsM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:658-672 foldProjs` — **projections folded into the
/// loop**: `(R p⃗ i⃗ x).j` is the projected recursor's application, and so for the further projections
/// `stk[..h]` (`get_proj_specs_down`).
pub fn fold_projs(
    pers: &PersTier,
    st: &mut AState,
    b: &EIdx,
    sn: &NIdx,
    j: u64,
    stk: &Vec<(NIdx, u64)>,
    h: usize,
) -> Result<Option<EIdx>, CheckError> {
    match spec_head(pers, st, b) {
        Err(er) => Err(er),
        Ok(None) => Ok(None),
        Ok(Some((i, sr))) => {
            match get_app_args(pers, st, CORE_WALK_FUEL, b) {
                Err(er) => Err(er),
                Ok(args) => {
                    if args.len() as u64 == major_pos(&sr) + 1 {
                        let i2: u64 = get_proj_spec(st, i, &sr, sn, j);
                        match get_proj_specs_down(st, i2, stk, h) {
                            Err(er) => Err(er),
                            Ok(i3) => {
                                match spec_const(pers, st, i3) {
                                    Err(er) => Err(er),
                                    Ok(c) => {
                                        match mk_app_n_from(pers, st, &c, &args, 0) {
                                            Err(er) => Err(er),
                                            Ok(x) => Ok(Some(x)),
                                        }
                                    }
                                }
                            }
                        }
                    } else {
                        Ok(None)
                    }
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Specialising a normalised body
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/LoopSpec.lean:399-403 closeLams
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:676-681 closeLamsNAt` — `n` λs of domain `z` around `b`.
pub fn close_lams_at(
    pers: &PersTier,
    st: &mut AState,
    z: &EIdx,
    n: u64,
    b: &EIdx,
) -> Result<EIdx, CheckError> {
    if n == 0 {
        Ok(b.dup2())
    } else {
        match intern_e_lam(pers, st, z.dup2(), b.dup2()) {
            Err(er) => Err(er),
            Ok(x) => close_lams_at(pers, st, z, n - 1, &x),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:399-403 closeLams
/// Lean twin: `proof/ConRon/Arena/Inductives/GenRec.lean:87-91 closeLams` — `n` λs around `b`.
pub fn close_lams(pers: &PersTier, st: &mut AState, n: u64, b: &EIdx) -> Result<EIdx, CheckError> {
    match zero_level(st) {
        Err(er) => Err(er),
        Ok(u) => {
            match intern_e_sort(pers, st, u) {
                Err(er) => Err(er),
                Ok(z) => close_lams_at(pers, st, &z, n, b),
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:405-413 specRuleBodyM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:689-696 appBVars` — `f` applied to the bound variables
/// `#(k - 1) … #0`.
pub fn app_bvars(pers: &PersTier, st: &mut AState, f: &EIdx, k: u64) -> Result<EIdx, CheckError> {
    if k == 0 {
        Ok(f.dup2())
    } else {
        match intern_e_bvar(pers, st, k - 1) {
            Err(er) => Err(er),
            Ok(b) => {
                match intern_e_app(pers, st, f.dup2(), b) {
                    Err(er) => Err(er),
                    Ok(g) => app_bvars(pers, st, &g, k - 1),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:405-413 specRuleBodyM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:698-703 specRuleBodyAt` — the stored rule's body `body` at
/// the prefix, with the specialised recursor at its parameters for the induction hypotheses' prefix.
pub fn spec_rule_body_at(
    pers: &PersTier,
    st: &mut AState,
    i: u64,
    sr: &SpecRec,
    nfields: u64,
    body: &EIdx,
) -> Result<EIdx, CheckError> {
    match spec_const(pers, st, i) {
        Err(er) => Err(er),
        Ok(c) => {
            match app_bvars(pers, st, &c, sr.k) {
                Err(er) => Err(er),
                Ok(r) => {
                    let mut vs0: Vec<EIdx> = Vec::with_capacity(sr.pre.len() + 1);
                    vs0.push(r);
                    let vs: Vec<EIdx> = eidx_copy_upto(&sr.pre, sr.pre.len(), 0, vs0);
                    instantiate_lift_fast(pers, st, CORE_WALK_FUEL, body, &vs, nfields)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:405-413 specRuleBodyM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:705-716 specRuleBody` — **the rule of the specialised
/// recursor number `i`** (`sr`, without projections) for the constructor of `rl`, before
/// normalisation.
pub fn spec_rule_body(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    i: u64,
    sr: &SpecRec,
    rl: &IRecRule,
) -> Result<EIdx, CheckError> {
    match env::ifenv_find(pers, fe, &sr.rec_n) {
        Some(IConstantInfo::RecInfo(cv, _, r_p, _, rules)) => {
            match find_rule(rules, &rl.ctor, 0) {
                None => fail(CheckError::Internal(code_points(&M_SPEC_RULE_BODY))),
                Some(j) => {
                    let rs = &rules[j];
                    match rule_body_at(pers, st, &sr.rec_n, &rl.ctor, &cv.level_params, &rs.rhs, *r_p, rs.nfields, &sr.us) {
                        Err(er) => Err(er),
                        Ok(body) => spec_rule_body_at(pers, st, i, sr, rl.nfields, &body),
                    }
                }
            }
        }
        Some(_) => fail(CheckError::Internal(code_points(&M_SPEC_RULE_BODY))),
        None => fail(CheckError::Internal(code_points(&M_SPEC_RULE_BODY))),
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:375-381 getProjSpecsM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:647-656 getProjSpecs` — the specialised recursor number
/// `i`, projected by `projs[q..]`.
pub fn get_proj_specs(
    st: &mut AState,
    i: u64,
    projs: &Vec<(NIdx, u64)>,
    q: usize,
) -> Result<u64, CheckError> {
    if q >= projs.len() {
        Ok(i)
    } else {
        match spec_at(st, i) {
            Some(sr) => {
                let i2: u64 = get_proj_spec(st, i, &sr, &projs[q].0, projs[q].1);
                get_proj_specs(st, i2, projs, q + 1)
            }
            None => fail(CheckError::Internal(code_points(&M_PROJ_SPECS))),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:419-427 specAppM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:718-725 appVars` — `f` applied to the bound variables
/// `ps[q..]`.
pub fn app_vars(
    pers: &PersTier,
    st: &mut AState,
    f: &EIdx,
    ps: &Vec<u64>,
    q: usize,
) -> Result<EIdx, CheckError> {
    if q >= ps.len() {
        Ok(f.dup2())
    } else {
        match intern_e_bvar(pers, st, ps[q]) {
            Err(er) => Err(er),
            Ok(b) => {
                match intern_e_app(pers, st, f.dup2(), b) {
                    Err(er) => Err(er),
                    Ok(g) => app_vars(pers, st, &g, ps, q + 1),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:419-427 specAppM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:727-735 specApp` — the recursor `c.{us}` at the prefix
/// `pre`, projected (`projs`) and applied to `args[s..]`, as its specialised recursor's
/// application.
#[allow(clippy::too_many_arguments)]
pub fn spec_app(
    pers: &PersTier,
    st: &mut AState,
    c: &NIdx,
    us: &LsIdx,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    n_p: u64,
    pre: Vec<EIdx>,
    projs: &Vec<(NIdx, u64)>,
    args: &Vec<EIdx>,
    s: usize,
) -> Result<EIdx, CheckError> {
    match get_spec(pers, st, c, us, m_i, r_p, is_k, rules, n_p, pre) {
        Err(er) => Err(er),
        Ok(p) => {
            match get_proj_specs(st, p.0, projs, 0) {
                Err(er) => Err(er),
                Ok(i) => {
                    match spec_const(pers, st, i) {
                        Err(er) => Err(er),
                        Ok(h) => {
                            match app_vars(pers, st, &h, &p.1, 0) {
                                Err(er) => Err(er),
                                Ok(f) => mk_app_n_from(pers, st, &f, args, s),
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:737-739 setEidx` — `args` with `x` at position `i`.
pub fn set_eidx(args: &Vec<EIdx>, i: usize, x: EIdx) -> Vec<EIdx> {
    let mut out: Vec<EIdx> = eidx_copy_upto(args, i, 0, Vec::with_capacity(args.len()));
    out.push(x);
    eidx_copy_upto(args, args.len(), i + 1, out)
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:741-747 anyNonBVar` — is one of `args[i..k]` no variable?
pub fn any_non_bvar(args: &Vec<EIdx>, i: usize, k: usize) -> bool {
    if i < k && i < args.len() {
        if args[i].tag() == ETAG_BVAR {
            any_non_bvar(args, i + 1, k)
        } else {
            true
        }
    } else {
        false
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:749-757 instPre` — `pre[i..]` at the parameters
/// `args[..k]`, after `out`.
pub fn inst_pre(
    pers: &PersTier,
    st: &mut AState,
    opn: bool,
    pre: &Vec<EIdx>,
    args: &Vec<EIdx>,
    k: usize,
    i: usize,
    out: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    if i >= pre.len() {
        Ok(out)
    } else {
        match inst_rev_range_at(pers, st, opn, &pre[i], args, 0, k) {
            Err(er) => Err(er),
            Ok(x) => {
                let mut out2: Vec<EIdx> = out;
                out2.push(x);
                inst_pre(pers, st, opn, pre, args, k, i + 1, out2)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:761-771 specialise` — **specialise what a head-normalised
/// body is stuck on**: the recursor at its head, through projections and major premises, becomes
/// its specialised recursor.
pub fn specialise(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_SPECIALISE)))
    } else {
        match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
            Err(er) => Err(er),
            Ok(h) => {
                let t: u32 = h.tag();
                if t == ETAG_PROJ {
                    specialise_head(pers, st, fe, fuel - 1, e)
                } else if t == ETAG_CONST {
                    specialise_const(pers, st, fe, fuel - 1, e, &h)
                } else if t == ETAG_FVAR {
                    specialise_spec(pers, st, fe, fuel - 1, e)
                } else {
                    Ok(e.dup2())
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:773-793 specialiseConst` — at a constant: a stored recursor
/// that can be specialised.
pub fn specialise_const(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
    h: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_SPECIALISE)))
    } else {
        match view_const(pers, st, h) {
            None => fail_dangling_e(),
            Some((c, us)) => {
                match env::ifenv_find(pers, fe, &c) {
                    Some(IConstantInfo::RecInfo(cv, m_i, r_p, is_k, rules)) => {
                        match get_app_args(pers, st, CORE_WALK_FUEL, e) {
                            Err(er) => Err(er),
                            Ok(args) => {
                                let p: usize = clamp_to(*m_i, args.len());
                                if p < args.len() {
                                    match specialisable(pers, st, fe, cv, &us, *m_i, *r_p, *is_k, rules) {
                                        Err(er) => Err(er),
                                        Ok(false) => Ok(e.dup2()),
                                        Ok(true) => {
                                            match specialise(pers, st, fe, fuel - 1, &args[p]) {
                                                Err(er) => Err(er),
                                                Ok(major) => {
                                                    let q: usize = clamp_to(*r_p, args.len());
                                                    let pre: Vec<EIdx> = eidx_copy_upto(&args, q, 0, Vec::new());
                                                    let args2: Vec<EIdx> = set_eidx(&args, p, major);
                                                    let none: Vec<(NIdx, u64)> = Vec::new();
                                                    spec_app(pers, st, &c, &us, *m_i, *r_p, *is_k, rules, ctor_params(pers, fe, rules), pre, &none, &args2, q)
                                                }
                                            }
                                        }
                                    }
                                } else {
                                    Ok(e.dup2())
                                }
                            }
                        }
                    }
                    Some(_) => Ok(e.dup2()),
                    None => Ok(e.dup2()),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:431-459 specialiseM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:795-814 specialiseSpec` — at a specialised recursor: one
/// with a parameter that is no variable here is specialised to its value too.
pub fn specialise_spec(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_SPECIALISE)))
    } else {
        match spec_head(pers, st, e) {
            Err(er) => Err(er),
            Ok(None) => Ok(e.dup2()),
            Ok(Some((_, sr))) => {
                match get_app_args(pers, st, CORE_WALK_FUEL, e) {
                    Err(er) => Err(er),
                    Ok(args) => {
                        let p: usize = clamp_to(major_pos(&sr), args.len());
                        let k: usize = clamp_to(sr.k, args.len());
                        if p < args.len() && any_non_bvar(&args, 0, k) {
                            match specialise(pers, st, fe, fuel - 1, &args[p]) {
                                Err(er) => Err(er),
                                Ok(major) => {
                                    match any_open(pers, st, &args, 0) {
                                        Err(er) => Err(er),
                                        Ok(o) => {
                                            match inst_pre(pers, st, o, &sr.pre, &args, k, 0, Vec::new()) {
                                                Err(er) => Err(er),
                                                Ok(pre) => {
                                                    let args2: Vec<EIdx> = set_eidx(&args, p, major);
                                                    spec_app(pers, st, &sr.rec_n, &sr.us, sr.m_i, sr.r_p, sr.is_k, &sr.rules, sr.n_p, pre, &sr.projs, &args2, k)
                                                }
                                            }
                                        }
                                    }
                                }
                            }
                        } else {
                            Ok(e.dup2())
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:469-477 specialiseHeadM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:816-835 specialiseHead` — the spine `e` with the
/// projection at its head specialised.
pub fn specialise_head(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_SPECIALISE)))
    } else if e.tag() == ETAG_APP {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, a)) => {
                match specialise_head(pers, st, fe, fuel - 1, &f) {
                    Err(er) => Err(er),
                    Ok(f2) => intern_e_app(pers, st, f2, a),
                }
            }
        }
    } else if e.tag() == ETAG_PROJ {
        match view_proj(pers, st, e) {
            None => fail_dangling_e(),
            Some((sn, j, b)) => {
                match specialise(pers, st, fe, fuel - 1, &b) {
                    Err(er) => Err(er),
                    Ok(b2) => {
                        let none: Vec<(NIdx, u64)> = Vec::new();
                        match fold_projs(pers, st, &b2, &sn, j, &none, 0) {
                            Err(er) => Err(er),
                            Ok(Some(x)) => Ok(x),
                            Ok(None) => intern_e_proj(pers, st, sn, j, b2),
                        }
                    }
                }
            }
        }
    } else {
        Ok(e.dup2())
    }
}

// ---------------------------------------------------------------------------
// The hypotheses
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/LoopSpec.lean:483-490 markHypM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:841-851 markHyp` — record `a` where it is an induction
/// hypothesis, from the rule for `cj`: headed by the recursor `c`; with loose bound variables too, in
/// the normalisation of a body.
pub fn mark_hyp(
    pers: &PersTier,
    st: &mut AState,
    c: &NIdx,
    cj: &NIdx,
    a: &EIdx,
) -> Result<(), CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, a) {
        Err(er) => Err(er),
        Ok(h) => {
            if h.tag() == ETAG_CONST {
                match view_const_name(pers, st, &h) {
                    None => fail_dangling_e(),
                    Some(c2) => {
                        if c2.eq2(c) {
                            hyps_set(st, a, cj);
                            Ok(())
                        } else {
                            Ok(())
                        }
                    }
                }
            } else {
                Ok(())
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:492-495 markHypsGo
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:853-863 markHypsGo` — along the spine.
pub fn mark_hyps_go(
    pers: &PersTier,
    st: &mut AState,
    c: &NIdx,
    cj: &NIdx,
    fuel: u64,
    e: &EIdx,
) -> Result<(), CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_MARK_HYPS)))
    } else if e.tag() == ETAG_APP {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, a)) => {
                match mark_hyp(pers, st, c, cj, &a) {
                    Err(er) => Err(er),
                    Ok(()) => mark_hyps_go(pers, st, c, cj, fuel - 1, &f),
                }
            }
        }
    } else {
        Ok(())
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:497-500 markHypsM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:865-869 markHyps` — record the induction hypotheses among
/// the arguments of an ι step's reduct, from the rule for `cj`.  The flag is the run's
/// (`Pins::loop_partial_eval`, con-leche's `LoopState.enabled`).
#[inline(always)]
pub fn mark_hyps(
    pers: &PersTier,
    st: &mut AState,
    c: &NIdx,
    cj: &NIdx,
    e: &EIdx,
) -> Result<(), CheckError> {
    if st.pins.loop_partial_eval {
        mark_hyps_go(pers, st, c, cj, CORE_WALK_FUEL, e)
    } else {
        Ok(())
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:507-510 ruleNatVar
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:871-875 ruleNatVar` — the variable that is the field, in
/// a rule for `Nat.succ`.
pub fn rule_nat_var(st: &AState, first: bool, ctor: &NIdx) -> Result<Option<u64>, CheckError> {
    match pin_nat_succ(st) {
        Err(er) => Err(er),
        Ok(ns) => {
            if first && ctor.eq2(&ns) {
                Ok(Some(0))
            } else {
                Ok(None)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:217-228 inBodyM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:877-882 IBodySave` — the memos for open terms and the
/// variable, set aside for the normalisation of one body, or for a call of the core outside of the loop.
pub struct BodySave {
    pub open_core_c: HashMap<EIdx, EIdx>,
    pub open_whnf_c: HashMap<EIdx, EIdx>,
    pub nat_var: Option<u64>,
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:217-228 inBodyM
/// con-leche: ConLeche/Cached/LoopSpec.lean:230-234 outsideM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:884-894 enterBody` — into a body in which `v` is the
/// field of the rule for `Nat.succ`; with `None`, out of the loop: into no body, for a call of the plain
/// core.  The loops' other tables stay, and grow.
pub fn enter_body(st: &mut AState, v: Option<u64>) -> BodySave {
    BodySave {
        open_core_c: core::mem::replace(&mut st.caches.loops.open_core_c, HashMap::new()),
        open_whnf_c: core::mem::replace(&mut st.caches.loops.open_whnf_c, HashMap::new()),
        nat_var: core::mem::replace(&mut st.caches.loops.nat_var, v),
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:217-228 inBodyM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:896-899 leaveBody` — and back.
pub fn leave_body(st: &mut AState, b: BodySave) {
    st.caches.loops.open_core_c = b.open_core_c;
    st.caches.loops.open_whnf_c = b.open_whnf_c;
    st.caches.loops.nat_var = b.nat_var
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:512-516 litOpArity?
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:901-909 litOpArity?` — the number of arguments of an
/// operation the core computes on literals.
pub fn lit_op_arity(st: &mut AState, c: &NIdx) -> Result<Option<u64>, CheckError> {
    match nat_bin_op_of_name(st, c) {
        Err(er) => Err(er),
        Ok(Some(_)) => Ok(Some(2)),
        Ok(None) => {
            match byte_array_get_as_nat_name(st) {
                Err(er) => Err(er),
                Ok(bg) => {
                    match byte_array_size_name(st) {
                        Err(er) => Err(er),
                        Ok(bs) => {
                            if c.eq2(&bg) {
                                Ok(Some(2))
                            } else if c.eq2(&bs) {
                                Ok(Some(1))
                            } else {
                                Ok(None)
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:518-525 isPendingLitOp
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:911-918 isPendingLitOp` — an operation the core computes on
/// literals that is not to be unfolded: an argument is a variable (`opn`) or missing, and can be a literal
/// later.  At the head of a body (`body`), which may be applied to further arguments, one at its number of
/// arguments is left alone too: only its instance is computed, or unfolded.
pub fn is_pending_lit_op(st: &mut AState, body: bool, opn: bool, c: &NIdx, nargs: u64) -> Result<bool, CheckError> {
    match lit_op_arity(st, c) {
        Err(er) => Err(er),
        Ok(Some(n)) => Ok(opn || nargs < n || (body && nargs == n)),
        Ok(None) => Ok(false),
    }
}

// ---------------------------------------------------------------------------
// Markers
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/LoopSpec.lean:529-539 getMarkM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:922-935 getMark` — the number of the marker of the
/// term `body` with `k` parameters, made on first use.
pub fn get_mark(pers: &PersTier, st: &mut AState, body: &EIdx, k: u64) -> Result<u64, CheckError> {
    match mark_ix_probe(st, &eidx_nat_key(body, k)) {
        Some(i) => Ok(i),
        None => match unspec(pers, st, body) {
            Err(er) => Err(er),
            Ok(out) => match intern_n_node(pers, st, NNodeView::Anonymous) {
                Err(er) => Err(er),
                Ok(nm) => match empty_levels(st) {
                    Err(er) => Err(er),
                    Ok(us) => {
                        let i: u64 = st.caches.loops.specs.len() as u64;
                        let sr: SpecRec = SpecRec {
                            rec_n: nm,
                            us,
                            k,
                            pre: Vec::new(),
                            out,
                            m_i: 0,
                            r_p: 0,
                            is_k: false,
                            rules: Vec::new(),
                            n_p: 0,
                            is_nat: false,
                            projs: Vec::new(),
                            root: i,
                            mark: Some(body.dup2()),
                        };
                        specs_push(st, sr);
                        mark_ix_set(st, eidx_nat_key(body, k), i);
                        Ok(i)
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:541-546 markM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:937-943 markOf` — **the marker of the term `e`**: a
/// constant that stands for `e`, with its loose bound variables as parameters, applied to these
/// variables.
pub fn mark_of(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<EIdx, CheckError> {
    let mut pre: Vec<EIdx> = Vec::with_capacity(1);
    pre.push(e.dup2());
    match abstract_vars(pers, st, pre) {
        Err(er) => Err(er),
        Ok((ps, pre1)) => {
            let body: EIdx = get_d_eidx(&pre1, 0, e);
            match get_mark(pers, st, &body, ps.len() as u64) {
                Err(er) => Err(er),
                Ok(i) => match spec_const(pers, st, i) {
                    Err(er) => Err(er),
                    Ok(f) => app_vars(pers, st, &f, &ps, 0),
                },
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:548-554 isDirect
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:945-958 isDirect` — a term that does not wait for its
/// evaluation: an application of a variable or of a specialised constant, or a chain of projections of one.
pub fn is_direct(pers: &PersTier, st: &AState, fuel: u64, e: &EIdx) -> Result<bool, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_MARKS)))
    } else if e.tag() == ETAG_APP {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, _)) => is_direct(pers, st, fuel - 1, &f),
        }
    } else if e.tag() == ETAG_PROJ {
        match view_proj(pers, st, e) {
            None => fail_dangling_e(),
            Some((_, _, b)) => is_direct(pers, st, fuel - 1, &b),
        }
    } else {
        Ok(e.tag() == ETAG_BVAR || e.tag() == ETAG_FVAR)
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:556-564 keepsHead
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:960-966 isFormer` — is the constant a constructor or a
/// type former?
pub fn is_former(pers: &PersTier, fe: &IFEnv, c: &NIdx) -> bool {
    match env::ifenv_find(pers, fe, c) {
        Some(IConstantInfo::CtorInfo(_, _, _, _)) => true,
        Some(IConstantInfo::IndInfo(_, _)) => true,
        Some(_) => false,
        None => false,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:556-564 keepsHead
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:968-977 keepsHead` — an application that stays in a
/// rule, with its arguments marked: one that is direct, or whose head is a constructor or a type former,
/// so that it is its own weak head normal form.
pub fn keeps_head(pers: &PersTier, st: &AState, fe: &IFEnv, e: &EIdx) -> Result<bool, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(h) => {
            if h.tag() == ETAG_CONST {
                match view_const_name(pers, st, &h) {
                    None => fail_dangling_e(),
                    Some(c) => Ok(is_former(pers, fe, &c)),
                }
            } else {
                is_direct(pers, st, CORE_WALK_FUEL, &h)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:566-575 isCode
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:979-994 isCode` — is `e` a λ-expression with something
/// to prepare under its λs?  Not where its body is a variable, a value or an application that stays in a
/// rule (`keeps_head`).
pub fn is_code(pers: &PersTier, st: &AState, fe: &IFEnv, fuel: u64, e: &EIdx) -> Result<bool, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_MARKS)))
    } else if e.tag() == ETAG_LAM {
        match view_bind(pers, st, e) {
            None => fail_dangling_e(),
            Some((_, b)) => {
                if b.tag() == ETAG_LAM {
                    is_code(pers, st, fe, fuel - 1, &b)
                } else if b.tag() == ETAG_APP || b.tag() == ETAG_PROJ {
                    match keeps_head(pers, st, fe, &b) {
                        Err(er) => Err(er),
                        Ok(k) => Ok(!k),
                    }
                } else {
                    Ok(b.tag() == ETAG_LET_E)
                }
            }
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:577-578 updApp
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:996-998 updApp` — `e = f a` with `f` and `a` replaced.
pub fn upd_app(
    pers: &PersTier,
    st: &mut AState,
    e: &EIdx,
    f: &EIdx,
    a: &EIdx,
    f2: EIdx,
    a2: EIdx,
) -> Result<EIdx, CheckError> {
    if f2.eq2(f) && a2.eq2(a) {
        Ok(e.dup2())
    } else {
        intern_e_app(pers, st, f2, a2)
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:580-582 updProj
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1000-1002 updProj` — `e = b.j` with `b` replaced.
pub fn upd_proj(
    pers: &PersTier,
    st: &mut AState,
    e: &EIdx,
    sn: NIdx,
    j: u64,
    b: &EIdx,
    b2: EIdx,
) -> Result<EIdx, CheckError> {
    if b2.eq2(b) {
        Ok(e.dup2())
    } else {
        intern_e_proj(pers, st, sn, j, b2)
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:595-609 markArgM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1006-1033 markArg` — **an argument of a prepared rule,
/// which is not evaluated yet**: a marker for it (`mark_of`), so that what is in it is prepared when, and
/// if, it is evaluated.  A term without variables of the rule stays, and so does what is a weak head
/// normal form, with the fields of a constructor application treated alike.
pub fn mark_arg(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_MARKS)))
    } else {
        match is_open(pers, st, e) {
            Err(er) => Err(er),
            Ok(false) => Ok(e.dup2()),
            Ok(true) => {
                if e.tag() == ETAG_LAM {
                    match is_code(pers, st, fe, CORE_WALK_FUEL, e) {
                        Err(er) => Err(er),
                        Ok(true) => mark_of(pers, st, e),
                        Ok(false) => Ok(e.dup2()),
                    }
                } else if e.tag() == ETAG_APP {
                    match mark_c_probe(st, e) {
                        Some(r) => Ok(r),
                        None => match mark_arg_app(pers, st, fe, fuel - 1, e) {
                            Err(er) => Err(er),
                            Ok(r) => {
                                mark_c_set(st, e, &r);
                                Ok(r)
                            }
                        },
                    }
                } else if e.tag() == ETAG_PROJ {
                    match view_proj(pers, st, e) {
                        None => fail_dangling_e(),
                        Some((sn, j, b)) => match is_direct(pers, st, CORE_WALK_FUEL, &b) {
                            Err(er) => Err(er),
                            Ok(true) => match mark_arg(pers, st, fe, fuel - 1, &b) {
                                Err(er) => Err(er),
                                Ok(b2) => upd_proj(pers, st, e, sn, j, &b, b2),
                            },
                            Ok(false) => mark_of(pers, st, e),
                        },
                    }
                } else if e.tag() == ETAG_LET_E {
                    mark_of(pers, st, e)
                } else {
                    Ok(e.dup2())
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:595-609 markArgM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1035-1040 markArgApp` — its clause for an application,
/// past the memo.
pub fn mark_arg_app(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_MARKS)))
    } else {
        match keeps_head(pers, st, fe, e) {
            Err(er) => Err(er),
            Ok(true) => mark_args(pers, st, fe, fuel - 1, e),
            Ok(false) => mark_of(pers, st, e),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:611-617 markArgsM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1042-1059 markArgs` — the spine `e` with its arguments
/// marked.
pub fn mark_args(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_MARKS)))
    } else if e.tag() == ETAG_APP {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, a)) => match mark_args(pers, st, fe, fuel - 1, &f) {
                Err(er) => Err(er),
                Ok(f2) => match mark_arg(pers, st, fe, fuel - 1, &a) {
                    Err(er) => Err(er),
                    Ok(a2) => upd_app(pers, st, e, &f, &a, f2, a2),
                },
            },
        }
    } else if e.tag() == ETAG_PROJ {
        match view_proj(pers, st, e) {
            None => fail_dangling_e(),
            Some((sn, j, b)) => match mark_arg(pers, st, fe, fuel - 1, &b) {
                Err(er) => Err(er),
                Ok(b2) => upd_proj(pers, st, e, sn, j, &b, b2),
            },
        }
    } else {
        Ok(e.dup2())
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:623-641 markBodyM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1063-1065 stuckArg` — the position from the end of the
/// major premise `p`, among `n` arguments.
pub fn stuck_arg(p: u64, n: u64) -> Option<u64> {
    if p < n {
        Some(n - 1 - p)
    } else {
        None
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:623-641 markBodyM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1067-1085 stuckOn` — the position from the end of the
/// argument that the spine `e`, of the head `h`, is stuck on.
pub fn stuck_on(
    pers: &PersTier,
    st: &AState,
    fe: &IFEnv,
    h: &EIdx,
    e: &EIdx,
) -> Result<Option<u64>, CheckError> {
    if h.tag() == ETAG_CONST {
        match view_const_name(pers, st, h) {
            None => fail_dangling_e(),
            Some(c) => match env::ifenv_find(pers, fe, &c) {
                Some(IConstantInfo::RecInfo(_, m_i, _, _, _)) => match num_args(pers, st, CORE_WALK_FUEL, e) {
                    Err(er) => Err(er),
                    Ok(n) => Ok(stuck_arg(*m_i, n)),
                },
                Some(_) => Ok(None),
                None => Ok(None),
            },
        }
    } else if h.tag() == ETAG_FVAR {
        match spec_head(pers, st, e) {
            Err(er) => Err(er),
            Ok(Some((_, sr))) => match num_args(pers, st, CORE_WALK_FUEL, e) {
                Err(er) => Err(er),
                Ok(n) => Ok(stuck_arg(major_pos(&sr), n)),
            },
            Ok(None) => Ok(None),
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:643-652 markForcedM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1087-1099 isForcedArg` — is the term with the head `h`,
/// which a head is stuck on, marked as an argument is?  Not where it is a head normal form.
pub fn is_forced_arg(pers: &PersTier, st: &mut AState, fe: &IFEnv, h: &EIdx) -> Result<bool, CheckError> {
    if h.tag() == ETAG_CONST {
        match view_const_name(pers, st, h) {
            None => fail_dangling_e(),
            Some(c) => match env::ifenv_find(pers, fe, &c) {
                Some(IConstantInfo::DefnInfo(_, _, _)) => match lit_op_arity(st, &c) {
                    Err(er) => Err(er),
                    Ok(Some(_)) => Ok(false),
                    Ok(None) => Ok(true),
                },
                Some(_) => Ok(false),
                None => Ok(false),
            },
        }
    } else {
        Ok(h.tag() == ETAG_LAM || h.tag() == ETAG_LET_E)
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:654-663 markSpineM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1101-1105 stuckPred` — the position from the end, one
/// argument further on.
pub fn stuck_pred(n: &Option<u64>) -> Option<u64> {
    match n {
        None => None,
        Some(k) => {
            if *k == 0 {
                None
            } else {
                Some(*k - 1)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:654-663 markSpineM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1126-1144 markSpine` — is the last argument the one that
/// the head is stuck on?
pub fn stuck_here(n: &Option<u64>) -> bool {
    match n {
        None => false,
        Some(k) => *k == 0,
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:623-641 markBodyM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1109-1116 markBody` — **mark what is not evaluated in a
/// head-normalised body**: the arguments, but not what the head is stuck on (`mark_forced`).
pub fn mark_body(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_MARKS)))
    } else {
        match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
            Err(er) => Err(er),
            Ok(h) => match stuck_on(pers, st, fe, &h, e) {
                Err(er) => Err(er),
                Ok(n) => mark_spine(pers, st, fe, fuel - 1, e, &n),
            },
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:643-652 markForcedM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1118-1124 markForced` — what a head is stuck on: a head
/// normal form as a body, any other term as an argument.
pub fn mark_forced(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_MARKS)))
    } else {
        match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
            Err(er) => Err(er),
            Ok(h) => match is_forced_arg(pers, st, fe, &h) {
                Err(er) => Err(er),
                Ok(true) => mark_arg(pers, st, fe, CORE_WALK_FUEL, e),
                Ok(false) => mark_body(pers, st, fe, fuel - 1, e),
            },
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:654-663 markSpineM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1126-1144 markSpine` — the spine `e` with its arguments
/// marked; the one at position `n` from the end is what the head is stuck on.
pub fn mark_spine(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
    n: &Option<u64>,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_MARKS)))
    } else if e.tag() == ETAG_APP {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, a)) => {
                let ra: Result<EIdx, CheckError> = if stuck_here(n) {
                    mark_forced(pers, st, fe, fuel - 1, &a)
                } else {
                    mark_arg(pers, st, fe, CORE_WALK_FUEL, &a)
                };
                match ra {
                    Err(er) => Err(er),
                    Ok(a2) => match mark_spine(pers, st, fe, fuel - 1, &f, &stuck_pred(n)) {
                        Err(er) => Err(er),
                        Ok(f2) => upd_app(pers, st, e, &f, &a, f2, a2),
                    },
                }
            }
        }
    } else if e.tag() == ETAG_PROJ {
        match view_proj(pers, st, e) {
            None => fail_dangling_e(),
            Some((sn, j, b)) => match mark_forced(pers, st, fe, fuel - 1, &b) {
                Err(er) => Err(er),
                Ok(b2) => upd_proj(pers, st, e, sn, j, &b, b2),
            },
        }
    } else {
        Ok(e.dup2())
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:667-672 markStoredM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1148-1153 markStored` — **mark what is not evaluated in
/// a body that is stored.**  The memo is for this walk only.
pub fn mark_stored(pers: &PersTier, st: &mut AState, fe: &IFEnv, e: &EIdx) -> Result<EIdx, CheckError> {
    match mark_body(pers, st, fe, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(r) => {
            mark_c_clear(st);
            Ok(r)
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:674-679 markCodeM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1155-1160 markCodeOne` — a marker for a closed
/// λ-expression that has something to prepare; any other term as it is.
pub fn mark_code_one(pers: &PersTier, st: &mut AState, fe: &IFEnv, a: &EIdx) -> Result<EIdx, CheckError> {
    match is_code(pers, st, fe, CORE_WALK_FUEL, a) {
        Err(er) => Err(er),
        Ok(false) => Ok(a.dup2()),
        Ok(true) => match is_open(pers, st, a) {
            Err(er) => Err(er),
            Ok(true) => Ok(a.dup2()),
            Ok(false) => mark_of(pers, st, a),
        },
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:674-679 markCodeM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1162-1168 markCode` — the terms `args[i..]`, after `out`.
pub fn mark_code(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    args: &Vec<EIdx>,
    i: usize,
    out: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    if i >= args.len() {
        Ok(out)
    } else {
        match mark_code_one(pers, st, fe, &args[i]) {
            Err(er) => Err(er),
            Ok(x) => {
                let mut out2: Vec<EIdx> = out;
                out2.push(x);
                mark_code(pers, st, fe, args, i + 1, out2)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:681-685 markEntryM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1170-1175 anyCode` — is one of `args[i..]` code?
pub fn any_code(
    pers: &PersTier,
    st: &AState,
    fe: &IFEnv,
    args: &Vec<EIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= args.len() {
        Ok(false)
    } else {
        match is_code(pers, st, fe, CORE_WALK_FUEL, &args[i]) {
            Err(er) => Err(er),
            Ok(true) => Ok(true),
            Ok(false) => any_code(pers, st, fe, args, i + 1),
        }
    }
}

/// con-leche: ConLeche/Cached/LoopSpec.lean:681-685 markEntryM
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1177-1180 markEntry` — the arguments with which a loop is
/// entered: a closed λ-expression among them is code that the loop runs, and gets a marker.
pub fn mark_entry(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    args: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    match any_code(pers, st, fe, &args, 0) {
        Err(er) => Err(er),
        Ok(false) => Ok(args),
        Ok(true) => mark_code(pers, st, fe, &args, 0, Vec::with_capacity(args.len())),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1457-1478 loopIotaI
/// Lean twin: `proof/ConRon/Arena/LoopSpec.lean:1182-1187 pushBVars` — the bound variables `ps[q..]`,
/// after `out`.
pub fn push_bvars(
    pers: &PersTier,
    st: &mut AState,
    ps: &Vec<u64>,
    q: usize,
    out: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    if q >= ps.len() {
        Ok(out)
    } else {
        match intern_e_bvar(pers, st, ps[q]) {
            Err(er) => Err(er),
            Ok(b) => {
                let mut out2: Vec<EIdx> = out;
                out2.push(b);
                push_bvars(pers, st, ps, q + 1, out2)
            }
        }
    }
}

