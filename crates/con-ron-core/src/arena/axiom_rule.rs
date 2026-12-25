//! `arena::axiom_rule` — **nothing the checker computes with rests on a
//! declared axiom**.
//!
//! The Rust twin of `proof/ConRon/Arena/AxiomRule.lean`, which is con-leche's
//! `Cached/AxiomRule.lean`.  A run that allows axioms (`--allow-axioms`) shows
//! something of a declaration under the condition that the axioms it depends on
//! can hold.  The checker itself uses constants a declaration does not mention:
//! it computes `Nat.div` on literals because the certificates checked at
//! `Nat.div`'s definition say what `Nat.div` is.  So such a run has one more
//! check over its records, after the check phase: no constant the checker
//! computes with, and none its certificates read, in any pin set, depends on a
//! non-standard axiom.  An input that fails it is declined.
//!
//! **Deviations.**
//!
//! * The walk's worklist is a vector read from the front, what a record mentions
//!   appended to it, where con-leche's list has it in front: the same constants
//!   are read, in another order, so where several axioms are in reach the
//!   message may name another one.
//! * con-leche's walk reads a record through a `fetch`, as a theorem's value of
//!   an `.olean` run is still in its file.  Here only the value is read through
//!   the trait (`ValueSource`); the record is `ds[i]`.

use crate::arena::core::{
    const_e, nat_div_mod_names, of_list_gate_names, push_nidx, CORE_WALK_FUEL,
};
use crate::arena::decl_check::{
    div_mod_cert_proofs, div_mod_decl_pin, div_mod_type_pins, of_list_proofs_of, of_list_type_pins_of,
};
use crate::arena::env::{
    i_constant_info_to_constant_val, nidx_vec_contains, IConstantInfo, IDeclaration,
    IRecRule,
};
use crate::arena::handle::{EIdx, NIdx};
use crate::arena::install::builtin_names;
use crate::arena::justify::builtin_axiom_name;
use crate::arena::monad::{fail, read_name_m, AState};
use crate::arena::nat_op_pin_set::INatOpPinSet;
use crate::arena::needs::{
    needs_expr, needs_exprs, needs_name, needs_names, needs_st_empty, pin_footprint, NeedsSt,
};
use crate::arena::pins::{pin_eq, pin_quot_sound, pin_sorry_ax, pin_string, pin_string_of_list};
use crate::arena::std_axioms::{
    choice_name, iff_intro_name, iff_name, iff_rec_name, nonempty_intro_name, nonempty_name,
    nonempty_rec_name, propext_name,
};
use crate::arena::store::PersTier;
use crate::arena::trust_axioms::{true_intro_name, true_name, trust_compiler_name};
use crate::frontend::nat_op_ground::{hoist_name_index, idx_get};
use crate::frontend::text;
use crate::kernel::core_types::{code_points, CheckError};
use crate::kernel::name;
use crate::kernel::name::Name;
use crate::ron::hashmap::{Dup, Eq2};
use crate::ron::hashmap2::HashMap2 as HashMap;

// ---------------------------------------------------------------------------
// The messages
// ---------------------------------------------------------------------------

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"the checker computes with or relies on "`, as code points.
pub const M_RULE_PRE: [u32; 39] = [
    116, 104, 101, 32, 99, 104, 101, 99, 107, 101, 114, 32, 99, 111, 109, 112, 117, 116, 101,
    115, 32, 119, 105, 116, 104, 32, 111, 114, 32, 114, 101, 108, 105, 101, 115, 32, 111, 110,
    32,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `", whose definition or certificates depend on the axiom "`, as code points.
pub const M_RULE_MID: [u32; 55] = [
    44, 32, 119, 104, 111, 115, 101, 32, 100, 101, 102, 105, 110, 105, 116, 105, 111, 110, 32,
    111, 114, 32, 99, 101, 114, 116, 105, 102, 105, 99, 97, 116, 101, 115, 32, 100, 101, 112,
    101, 110, 100, 32, 111, 110, 32, 116, 104, 101, 32, 97, 120, 105, 111, 109, 32,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"; --allow-axioms does not cover it"`, as code points.
pub const M_RULE_END: [u32; 34] = [
    59, 32, 45, 45, 97, 108, 108, 111, 119, 45, 97, 120, 105, 111, 109, 115, 32, 100, 111, 101,
    115, 32, 110, 111, 116, 32, 99, 111, 118, 101, 114, 32, 105, 116,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: axiomWalk"`, as code points.
pub const M_FUEL_AXIOM_WALK: [u32; 25] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 97, 120, 105,
    111, 109, 87, 97, 108, 107,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"the axioms' check: no such record"`, as code points.
pub const M_NO_RECORD: [u32; 33] = [
    116, 104, 101, 32, 97, 120, 105, 111, 109, 115, 39, 32, 99, 104, 101, 99, 107, 58, 32, 110,
    111, 32, 115, 117, 99, 104, 32, 114, 101, 99, 111, 114, 100,
];

// ---------------------------------------------------------------------------
// The names to start from
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/AxiomRule.lean:31-39 certExprs
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:34-40 typePinExprs` — the cited
/// `typePins`: each type pin's constant and its type, pushed onto `out`.
pub fn type_pin_exprs(
    pers: &PersTier,
    st: &mut AState,
    l: &Vec<(NIdx, EIdx)>,
    i: usize,
    out: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    if i >= l.len() {
        Ok(out)
    } else {
        match const_e(pers, st, &l[i].0) {
            Err(e) => Err(e),
            Ok(c) => {
                let mut out = out;
                out.push(c);
                out.push(l[i].1.dup2());
                type_pin_exprs(pers, st, l, i + 1, out)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:31-39 certExprs
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:42-55 certExprs` — a pin, its
/// certificates and its type pins, in this order.
pub fn pin_exprs(
    pers: &PersTier,
    st: &mut AState,
    pin: &EIdx,
    proofs: &Vec<EIdx>,
    type_pins: &Vec<(NIdx, EIdx)>,
) -> Result<Vec<EIdx>, CheckError> {
    let mut out: Vec<EIdx> = Vec::new();
    out.push(pin.dup2());
    let k: usize = proofs.len();
    let out = eidx_append(out, proofs, 0, k);
    type_pin_exprs(pers, st, type_pins, 0, out)
}

/// con-leche: none — `acc ++ es.drop i` over expression-handle lists
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:42-55 certExprs` — its `++`: the
/// handles of `es` from cursor `i` to `stop`, pushed onto `acc` in order.
pub fn eidx_append(acc: Vec<EIdx>, es: &Vec<EIdx>, i: usize, stop: usize) -> Vec<EIdx> {
    if i >= stop || i >= es.len() {
        acc
    } else {
        let mut acc = acc;
        acc.push(es[i].dup2());
        eidx_append(acc, es, i + 1, stop)
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:31-39 certExprs
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:42-55 certExprs` — **what a pin set
/// holds for `op`**: its pin, its certificates and its type pins.
pub fn cert_exprs(
    pers: &PersTier,
    st: &mut AState,
    ps: &INatOpPinSet,
    op: &NIdx,
) -> Result<Vec<EIdx>, CheckError> {
    match nat_div_mod_names(st) {
        Err(e) => Err(e),
        Ok(dms) => {
            if nidx_vec_contains(&dms, op) {
                match div_mod_decl_pin(st, ps, op) {
                    Err(e) => Err(e),
                    Ok(pin) => match div_mod_cert_proofs(st, ps, op) {
                        Err(e) => Err(e),
                        Ok(proofs) => match div_mod_type_pins(st, ps, op) {
                            Err(e) => Err(e),
                            Ok(tps) => pin_exprs(pers, st, &pin, &proofs, tps),
                        },
                    },
                }
            } else {
                cert_exprs_lits(pers, st, ps, op)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:31-39 certExprs
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:42-55 certExprs` — the cited chain's
/// other arms: `String`, the old string-literal rule's names, any other name.
pub fn cert_exprs_lits(
    pers: &PersTier,
    st: &mut AState,
    ps: &INatOpPinSet,
    op: &NIdx,
) -> Result<Vec<EIdx>, CheckError> {
    match pin_string(st) {
        Err(e) => Err(e),
        Ok(sn) => {
            if op.eq2(&sn) {
                pin_exprs(pers, st, &ps.string_pin, &ps.string_proofs, &ps.string_type_pins)
            } else {
                match of_list_gate_names(st) {
                    Err(e) => Err(e),
                    Ok(gs) => {
                        if nidx_vec_contains(&gs, op) {
                            match pin_string_of_list(st) {
                                Err(e) => Err(e),
                                Ok(sl) => {
                                    let b: bool = op.eq2(&sl);
                                    pin_exprs(pers, st, &ps.of_list_pin, of_list_proofs_of(ps, b), of_list_type_pins_of(ps, b))
                                }
                            }
                        } else {
                            Ok(Vec::new())
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:41-47 certFootprint
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:57-78 certFootprint` — **what the
/// check at `op` looks up beside its pins**.
pub fn cert_footprint(st: &mut AState, op: &NIdx) -> Result<Vec<NIdx>, CheckError> {
    match propext_name(st) {
        Err(e) => Err(e),
        Ok(pe) => {
            if op.eq2(&pe) {
                cert_footprint_propext(st)
            } else {
                match choice_name(st) {
                    Err(e) => Err(e),
                    Ok(ch) => {
                        if op.eq2(&ch) {
                            cert_footprint_choice(st)
                        } else {
                            cert_footprint_rest(st, op)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:41-47 certFootprint
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:57-78 certFootprint` — the arm of
/// `propext`: `Eq`, `Iff`, `Iff.intro`, `Iff.rec`.
pub fn cert_footprint_propext(st: &mut AState) -> Result<Vec<NIdx>, CheckError> {
    match pin_eq(st) {
        Err(e) => Err(e),
        Ok(a) => match iff_name(st) {
            Err(e) => Err(e),
            Ok(b) => match iff_intro_name(st) {
                Err(e) => Err(e),
                Ok(c) => match iff_rec_name(st) {
                    Err(e) => Err(e),
                    Ok(d) => {
                        let out: Vec<NIdx> = Vec::new();
                        let out = push_nidx(out, &a);
                        let out = push_nidx(out, &b);
                        let out = push_nidx(out, &c);
                        Ok(push_nidx(out, &d))
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:41-47 certFootprint
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:57-78 certFootprint` — the arm of
/// `Classical.choice`: `Nonempty`, `Nonempty.intro`, `Nonempty.rec`.
pub fn cert_footprint_choice(st: &mut AState) -> Result<Vec<NIdx>, CheckError> {
    match nonempty_name(st) {
        Err(e) => Err(e),
        Ok(a) => match nonempty_intro_name(st) {
            Err(e) => Err(e),
            Ok(b) => match nonempty_rec_name(st) {
                Err(e) => Err(e),
                Ok(c) => {
                    let out: Vec<NIdx> = Vec::new();
                    let out = push_nidx(out, &a);
                    let out = push_nidx(out, &b);
                    Ok(push_nidx(out, &c))
                }
            },
        },
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:41-47 certFootprint
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:57-78 certFootprint` — the arms of
/// `Quot.sound` (`Eq`) and `Lean.trustCompiler` (`True`, `True.intro`), and
/// every other name's (`pin_footprint`).
pub fn cert_footprint_rest(st: &mut AState, op: &NIdx) -> Result<Vec<NIdx>, CheckError> {
    match pin_quot_sound(st) {
        Err(e) => Err(e),
        Ok(qs) => {
            if op.eq2(&qs) {
                match pin_eq(st) {
                    Err(e) => Err(e),
                    Ok(a) => {
                        let out: Vec<NIdx> = Vec::new();
                        Ok(push_nidx(out, &a))
                    }
                }
            } else {
                match trust_compiler_name(st) {
                    Err(e) => Err(e),
                    Ok(tc) => {
                        if op.eq2(&tc) {
                            match true_name(st) {
                                Err(e) => Err(e),
                                Ok(a) => match true_intro_name(st) {
                                    Err(e) => Err(e),
                                    Ok(b) => {
                                        let out: Vec<NIdx> = Vec::new();
                                        let out = push_nidx(out, &a);
                                        Ok(push_nidx(out, &b))
                                    }
                                },
                            }
                        } else {
                            pin_footprint(st, op)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:49-52 certReads
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:80-87 certNeeds` — the cited
/// `(pins.flatMap (certExprs · op)).foldl NeedsSt.expr`, from cursor `i`.
pub fn cert_needs(
    pers: &PersTier,
    st: &mut AState,
    pins: &Vec<INatOpPinSet>,
    op: &NIdx,
    i: usize,
    x: NeedsSt,
) -> Result<NeedsSt, CheckError> {
    if i >= pins.len() {
        Ok(x)
    } else {
        match cert_exprs(pers, st, &pins[i], op) {
            Err(e) => Err(e),
            Ok(es) => match needs_exprs(pers, st, x, &es, 0) {
                Err(e) => Err(e),
                Ok(x2) => cert_needs(pers, st, pins, op, i + 1, x2),
            },
        }
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:49-52 certReads
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:89-94 certReads` — **the names the
/// checker reads for `op`**, itself among them.
pub fn cert_reads(
    pers: &PersTier,
    st: &mut AState,
    pins: &Vec<INatOpPinSet>,
    op: &NIdx,
) -> Result<Vec<NIdx>, CheckError> {
    match cert_footprint(st, op) {
        Err(e) => Err(e),
        Ok(fp) => {
            let x: NeedsSt = needs_names(needs_name(needs_st_empty(), op), &fp);
            match cert_needs(pers, st, pins, op, 0, x) {
                Err(e) => Err(e),
                Ok(x2) => Ok(x2.acc),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The walk
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/AxiomRule.lean:59-61 nonStdAxiomName
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:98-104 nonStdAxiomName` — **a
/// non-standard axiom's name**: other than Lean's standard ones and the
/// compiler-trust family; `sorryAx` is one.
pub fn non_std_axiom_name(st: &mut AState, n: &NIdx) -> Result<bool, CheckError> {
    match builtin_axiom_name(st, n) {
        Err(e) => Err(e),
        Ok(false) => Ok(true),
        Ok(true) => match pin_sorry_ax(st) {
            Err(e) => Err(e),
            Ok(sa) => Ok(n.eq2(&sa)),
        },
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:63-66 nonStdAxiom
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:106-111 nonStdAxiom` — **a non-standard
/// axiom's record**.
pub fn non_std_axiom(st: &mut AState, d: &IDeclaration) -> Result<bool, CheckError> {
    match d {
        IDeclaration::AxiomDecl(cv) => non_std_axiom_name(st, &cv.name),
        _ => Ok(false),
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:75-78 declaresSorry
/// `sorryAx`'s declaration (`sa`: its name).
pub fn declares_sorry(sa: &NIdx, d: &IDeclaration) -> bool {
    match d {
        IDeclaration::AxiomDecl(cv) => cv.name.eq2(sa),
        _ => false,
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:68-73 NeedsSt.record
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:113-119 recordRules` — the cited
/// `rules.foldl`, from cursor `i`: each rule's right-hand side, then its
/// constructor.
pub fn record_rules(
    pers: &PersTier,
    st: &mut AState,
    x: NeedsSt,
    rules: &Vec<IRecRule>,
    i: usize,
) -> Result<NeedsSt, CheckError> {
    if i >= rules.len() {
        Ok(x)
    } else {
        match needs_expr(pers, st, x, &rules[i].rhs) {
            Err(e) => Err(e),
            Ok(x1) => record_rules(pers, st, needs_name(x1, &rules[i].ctor), rules, i + 1),
        }
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:68-73 NeedsSt.record
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:121-127 NeedsSt.record` — **what a constant
/// of an inductive block mentions**.
pub fn record_const(
    pers: &PersTier,
    st: &mut AState,
    x: NeedsSt,
    ci: &IConstantInfo,
) -> Result<NeedsSt, CheckError> {
    let cv = i_constant_info_to_constant_val(ci);
    match needs_expr(pers, st, x, &cv.ty) {
        Err(e) => Err(e),
        Ok(x1) => match ci {
            IConstantInfo::RecInfo(_, _, _, _, rules) => record_rules(pers, st, x1, rules, 0),
            _ => Ok(x1),
        },
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:129-135 NeedsSt.records` — the cited
/// `block.foldl NeedsSt.record`, from cursor `i`.
pub fn record_consts(
    pers: &PersTier,
    st: &mut AState,
    x: NeedsSt,
    block: &Vec<IConstantInfo>,
    i: usize,
) -> Result<NeedsSt, CheckError> {
    if i >= block.len() {
        Ok(x)
    } else {
        match record_const(pers, st, x, &block[i]) {
            Err(e) => Err(e),
            Ok(x1) => record_consts(pers, st, x1, block, i + 1),
        }
    }
}

/// con-leche: ConLeche/Driver/CheckMain.lean:184-195 recordRead
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:191-209 axiomWalk` — its `val`.
/// **Where a theorem's value is**: in the store (`StoredValues`), or, of an
/// `.olean` run, still in its file (`driver::check_main::OleanValues`).
pub trait ValueSource {
    /// con-leche: ConLeche/Driver/CheckMain.lean:184-195 recordRead
    /// The value a theorem's record holds as `v`.
    fn value(&mut self, pers: &PersTier, st: &mut AState, v: &EIdx) -> Result<EIdx, CheckError>;
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:137-145 axiomRule
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:156-158 storedValue` — every value as
/// the record holds it: the cited `ds[i]?`.
pub struct StoredValues;

/// con-leche: ConLeche/Cached/AxiomRule.lean:137-145 axiomRule
impl ValueSource for StoredValues {
    /// con-leche: ConLeche/Cached/AxiomRule.lean:137-145 axiomRule
    fn value(&mut self, _pers: &PersTier, _st: &mut AState, v: &EIdx) -> Result<EIdx, CheckError> {
        Ok(v.dup2())
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:162-175 declReads` — a value record's
/// arm: its type's names, then its value's.
pub fn decl_reads_val(
    pers: &PersTier,
    st: &mut AState,
    ty: &EIdx,
    v: &EIdx,
) -> Result<Vec<NIdx>, CheckError> {
    match needs_expr(pers, st, needs_st_empty(), ty) {
        Err(e) => Err(e),
        Ok(x) => match needs_expr(pers, st, x, v) {
            Err(e) => Err(e),
            Ok(x2) => Ok(x2.acc),
        },
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:162-175 declReads` — **what a record
/// mentions**, one memoised walk; a theorem's value read through `src`.
pub fn decl_reads<V: ValueSource>(
    src: &mut V,
    pers: &PersTier,
    st: &mut AState,
    d: &IDeclaration,
) -> Result<Vec<NIdx>, CheckError> {
    match d {
        IDeclaration::AxiomDecl(cv) => decl_reads_type(pers, st, &cv.ty),
        IDeclaration::QuotDecl(_, cv) => decl_reads_type(pers, st, &cv.ty),
        IDeclaration::DefnDecl(cv, v, _) => decl_reads_val(pers, st, &cv.ty, v),
        IDeclaration::OpaqueDecl(cv, v) => decl_reads_val(pers, st, &cv.ty, v),
        IDeclaration::ThmDecl(cv, v) => match src.value(pers, st, v) {
            Err(e) => Err(e),
            Ok(v2) => decl_reads_val(pers, st, &cv.ty, &v2),
        },
        IDeclaration::IndDecl(block, _) => match record_consts(pers, st, needs_st_empty(), block, 0) {
            Err(e) => Err(e),
            Ok(x) => Ok(x.acc),
        },
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:162-175 declReads` — the arm of an axiom
/// and of a quotient constant: its type's names.
pub fn decl_reads_type(pers: &PersTier, st: &mut AState, ty: &EIdx) -> Result<Vec<NIdx>, CheckError> {
    match needs_expr(pers, st, needs_st_empty(), ty) {
        Err(e) => Err(e),
        Ok(x) => Ok(x.acc),
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:94-97 axiomRuleError
/// The decline's text: `op` rests on the axiom `a`.
pub fn axiom_rule_msg(op: &Name, a: &Name) -> Vec<u32> {
    let t = text::cat3(code_points(&M_RULE_PRE), &name::render(op), &code_points(&M_RULE_MID));
    text::cat3(t, &name::render(a), &code_points(&M_RULE_END))
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:94-97 axiomRuleError
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:177-183 axiomRuleError` — **the
/// decline**: `op` rests on the axiom `a`.
pub fn axiom_rule_error(pers: &PersTier, st: &mut AState, op: &NIdx, a: &NIdx) -> Result<CheckError, CheckError> {
    match read_name_m(pers, st, op) {
        Err(e) => Err(e),
        Ok(o) => match read_name_m(pers, st, a) {
            Err(e) => Err(e),
            Ok(x) => Ok(CheckError::NotImplemented(axiom_rule_msg(&o, &x))),
        },
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:103-123 axiomWalk
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:185-189 axiomWalkAt` — one record of the
/// walk, `d`, reached as `n`: no non-standard axiom, and the names it mentions.
pub fn axiom_walk_at<V: ValueSource>(
    src: &mut V,
    pers: &PersTier,
    st: &mut AState,
    op: &NIdx,
    n: &NIdx,
    d: &IDeclaration,
) -> Result<Vec<NIdx>, CheckError> {
    match non_std_axiom(st, d) {
        Err(e) => Err(e),
        Ok(true) => match axiom_rule_error(pers, st, op, n) {
            Err(e) => Err(e),
            Ok(e) => fail(e),
        },
        Ok(false) => decl_reads(src, pers, st, d),
    }
}

/// con-leche: none — `ns ++ rs` over name-handle lists
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:191-209 axiomWalk` — its `ns ++ rs`.  A
/// loop, not `needs::nidx_append`'s recursion: a proof mentions many names.
pub fn names_append(ns: Vec<NIdx>, rs: &Vec<NIdx>) -> Vec<NIdx> {
    let mut ns: Vec<NIdx> = ns;
    let mut k: usize = 0;
    while k < rs.len() {
        ns.push(rs[k].dup2());
        k += 1;
    }
    ns
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:103-123 axiomWalk
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:191-209 axiomWalk` — **the walk**: every
/// constant reached from `ns`, each read once (`seen`: those read so far, for
/// the operations before `op` too), none a non-standard axiom.  `idx` says
/// which record declares a name; a name nothing declares is passed over.  The
/// error carries the position of the record it names.  The fuel bounds the
/// names looked at.
pub fn axiom_walk<V: ValueSource>(
    src: &mut V,
    pers: &PersTier,
    st: &mut AState,
    idx: &HashMap<NIdx, u64>,
    ds: &Vec<IDeclaration>,
    op: &NIdx,
    ns: Vec<NIdx>,
    seen: &mut HashMap<NIdx, bool>,
) -> Result<(), (CheckError, u64)> {
    let mut ns: Vec<NIdx> = ns;
    let mut fuel: u64 = CORE_WALK_FUEL;
    let mut i: usize = 0;
    while i < ns.len() {
        if fuel == 0 {
            return Err((CheckError::Internal(code_points(&M_FUEL_AXIOM_WALK)), 0));
        }
        fuel -= 1;
        let n: NIdx = ns[i].dup2();
        i += 1;
        if !seen.contains_key(&n) {
            match idx_get(idx, &n) {
                None => (),
                Some(k) => {
                    if (k as usize) < ds.len() {
                        match axiom_walk_at(src, pers, st, op, &n, &ds[k as usize]) {
                            Err(e) => return Err((e, k)),
                            Ok(rs) => {
                                seen.insert(n, true);
                                ns = names_append(ns, &rs);
                            }
                        }
                    } else {
                        return Err((CheckError::Internal(code_points(&M_NO_RECORD)), k));
                    }
                }
            }
        }
    }
    Ok(())
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:125-133 axiomRuleGo
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:211-219 axiomRuleGo` — the walk from
/// what the checker reads for every name of `ops`.
#[allow(clippy::too_many_arguments)]
pub fn axiom_rule_go<V: ValueSource>(
    src: &mut V,
    pers: &PersTier,
    st: &mut AState,
    idx: &HashMap<NIdx, u64>,
    pins: &Vec<INatOpPinSet>,
    ds: &Vec<IDeclaration>,
    ops: &Vec<NIdx>,
    seen: &mut HashMap<NIdx, bool>,
) -> Result<(), (CheckError, u64)> {
    let mut i: usize = 0;
    while i < ops.len() {
        match axiom_rule_at(src, pers, st, idx, pins, ds, &ops[i], seen) {
            Err(e) => return Err(e),
            Ok(()) => (),
        }
        i += 1;
    }
    Ok(())
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:125-133 axiomRuleGo
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:211-219 axiomRuleGo` — one name's walk.
#[allow(clippy::too_many_arguments)]
pub fn axiom_rule_at<V: ValueSource>(
    src: &mut V,
    pers: &PersTier,
    st: &mut AState,
    idx: &HashMap<NIdx, u64>,
    pins: &Vec<INatOpPinSet>,
    ds: &Vec<IDeclaration>,
    op: &NIdx,
    seen: &mut HashMap<NIdx, bool>,
) -> Result<(), (CheckError, u64)> {
    match cert_reads(pers, st, pins, op) {
        Err(e) => Err((e, 0)),
        Ok(ns) => axiom_walk(src, pers, st, idx, ds, op, ns, seen),
    }
}

/// con-leche: ConLeche/Cached/AxiomRule.lean:137-145 axiomRule
/// con-leche: ConLeche/Driver/CheckMain.lean:197-206 axiomRuleG
/// Lean twin: `proof/ConRon/Arena/AxiomRule.lean:221-230 axiomRule` — **no constant the
/// checker computes with, and none its certificates read, depends on a
/// non-standard axiom**: the walk from what the checker reads for every name of
/// `builtin_names`, over the records `ds`, a theorem's value read through
/// `src`; asked of a run that allows axioms (`allow`).
pub fn axiom_rule<V: ValueSource>(
    src: &mut V,
    pers: &PersTier,
    st: &mut AState,
    allow: bool,
    pins: &Vec<INatOpPinSet>,
    ds: &Vec<IDeclaration>,
) -> Result<(), (CheckError, u64)> {
    if !allow {
        return Ok(());
    }
    let ops = match builtin_names(pers, st) {
        Err(e) => return Err((e, 0)),
        Ok(ops) => ops,
    };
    let idx = hoist_name_index(ds);
    let mut seen: HashMap<NIdx, bool> = HashMap::new();
    axiom_rule_go(src, pers, st, &idx, pins, ds, &ops, &mut seen)
}
