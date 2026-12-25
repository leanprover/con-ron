//! `arena::trust_axioms` — the compiler-trust family, over handles.
//!
//! The Rust twin of `proof/ConRon/Arena/TrustAxioms.lean`, which is
//! con-leche's `Kernel/TrustAxioms.lean` and `Kernel/TrustPins.lean`: the
//! reserved names of `Lean.trustCompiler`, `Lean.reduceNat` /
//! `Lean.reduceBool` and the two `ofReduce*` axioms, the pinned shapes they
//! are matched against, and the pinned defining expression the reduce opaques'
//! install compares their stored value with.
//!
//! Same deviations as `arena::std_axioms`: the pins are
//! `con_ron_core::kernel::{trust_axioms,trust_pins}`' own values, interned
//! (`arena::intern`'s module note), and the four environment PREDICATES —
//! `trustCompilerOk`, `reduceStoredOk`, `reduceElemOk`, `ofReduceAxOk`,
//! `reducePinGuard` — are `arena::decl_check`'s `…F` twins, which cite both
//! halves of con-leche's `Env`/`FEnv` pair.
//!
//! `trueCvA`, `trueIntroCvA`, `trustCompilerA` and `boolCvA` are hand-written
//! in con-leche rather than spliced, so `con-ron-core` carries them verbatim.
//! So, since con-leche's task #342, are `reduceNatCvA`, `reduceBoolCvA`,
//! `ofReduceNatA` and `ofReduceBoolA` (the raw pins at the two names).

use crate::arena::env::{nidx_vec_contains, IConstantVal};
use crate::arena::handle::{EIdx, NIdx};
use crate::arena::intern::{intern_cv, intern_expr};
use crate::arena::monad::{
    AState, intern_e_fvar,
};
use crate::kernel::core_types::CheckError;
use crate::kernel::trust_axioms as ctrust;
use crate::kernel::trust_pins;
use crate::ron::hashmap::Eq2;
use crate::arena::store::PersTier;

// ---------------------------------------------------------------------------
// The reserved names, interned (`TrustAxioms.lean:23-52` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:50-51 trueName
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:30-31 trueName`.
pub fn true_name(st: &mut AState) -> Result<NIdx, CheckError> {
    crate::arena::pins::pin_true(st)
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:53-54 trueIntroName
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:32-33 trueIntroName`.
pub fn true_intro_name(st: &mut AState) -> Result<NIdx, CheckError> {
    crate::arena::pins::pin_true_intro(st)
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:170-171 trustCompilerName
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:34-35 trustCompilerName`.
pub fn trust_compiler_name(st: &mut AState) -> Result<NIdx, CheckError> {
    crate::arena::pins::pin_trust_compiler(st)
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:56-57 reduceNatName
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:36-37 reduceNatName`.
pub fn reduce_nat_name(st: &mut AState) -> Result<NIdx, CheckError> {
    crate::arena::pins::pin_reduce_nat(st)
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:59-60 reduceBoolName
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:38-39 reduceBoolName`.
pub fn reduce_bool_name(st: &mut AState) -> Result<NIdx, CheckError> {
    crate::arena::pins::pin_reduce_bool(st)
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:173-174 ofReduceNatName
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:40-41 ofReduceNatName`.
pub fn of_reduce_nat_name(st: &mut AState) -> Result<NIdx, CheckError> {
    crate::arena::pins::pin_of_reduce_nat(st)
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:176-177 ofReduceBoolName
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:42-43 ofReduceBoolName`.
pub fn of_reduce_bool_name(st: &mut AState) -> Result<NIdx, CheckError> {
    crate::arena::pins::pin_of_reduce_bool(st)
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:62-63 reduceOpNames
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:45-50 reduceOpNames` — the
/// reduce operations pinned at their `opaque` install.  A `Vec` literal needs
/// its pushes (§3.4 has no `vec!`).
pub fn reduce_op_names(st: &mut AState) -> Result<Vec<NIdx>, CheckError> {
    match reduce_nat_name(st) {
        Err(e) => Err(e),
        Ok(a) => match reduce_bool_name(st) {
            Err(e) => Err(e),
            Ok(b) => {
                let mut out: Vec<NIdx> = Vec::with_capacity(2);
                out.push(a);
                out.push(b);
                Ok(out)
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:212-217 computedName
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:52-60 computedName` — **the names
/// whose constant the checker computes with**: a certified operation, a
/// compiler-trust operation, `String`.  Such a constant is installed only by
/// its own checks.
pub fn computed_name(st: &mut AState, n: &NIdx) -> Result<bool, CheckError> {
    match crate::arena::core::nat_op_name(st, n) {
        Err(e) => Err(e),
        Ok(true) => Ok(true),
        Ok(false) => match reduce_op_names(st) {
            Err(e) => Err(e),
            Ok(rs) => {
                if nidx_vec_contains(&rs, n) {
                    Ok(true)
                } else {
                    match crate::arena::pins::pin_string(st) {
                        Err(e) => Err(e),
                        Ok(sn) => Ok(n.eq2(&sn)),
                    }
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:65-67 ofReduceOp
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:62-67 ofReduceOp` — the
/// reduce operation an `ofReduce*` axiom speaks about.  con-leche's
/// `if n = ofReduceNatName` is a handle comparison here.
pub fn of_reduce_op(st: &mut AState, n: &NIdx) -> Result<NIdx, CheckError> {
    match of_reduce_nat_name(st) {
        Err(e) => Err(e),
        Ok(orn) => {
            if n.eq2(&orn) {
                reduce_nat_name(st)
            } else {
                reduce_bool_name(st)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The pinned shapes (`TrustAxioms.lean:54-108` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:75-76 trueCvA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:71-72 trueCvA`.
pub fn true_cv_a(pers: &PersTier, st: &mut AState) -> Result<IConstantVal, CheckError> {
    intern_cv(pers, st, &ctrust::true_cv_a())
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:78-79 trueIntroCvA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:73-74 trueIntroCvA`.
pub fn true_intro_cv_a(pers: &PersTier, st: &mut AState) -> Result<IConstantVal, CheckError> {
    intern_cv(pers, st, &ctrust::true_intro_cv_a())
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:81-82 trustCompilerA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:75-76 trustCompilerA`.
pub fn trust_compiler_a(pers: &PersTier, st: &mut AState) -> Result<IConstantVal, CheckError> {
    intern_cv(pers, st, &ctrust::trust_compiler_a())
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:84-85 boolCvA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:77-78 boolCvA`.
pub fn bool_cv_a(pers: &PersTier, st: &mut AState) -> Result<IConstantVal, CheckError> {
    intern_cv(pers, st, &ctrust::bool_cv_a())
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:87-89 reduceElemName
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:80-84 reduceElemName` — the
/// element inductive of a reduce operation.
pub fn reduce_elem_name(st: &mut AState, c: &NIdx) -> Result<NIdx, CheckError> {
    match reduce_nat_name(st) {
        Err(e) => Err(e),
        Ok(rn) => {
            if c.eq2(&rn) {
                crate::arena::pins::pin_nat(st)
            } else {
                crate::arena::core::bool_name(st)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:91-93 reduceElemTy
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:86-89 reduceElemTy` — the
/// element type of a reduce operation, as the pinned constant.
pub fn reduce_elem_ty(pers: &PersTier, st: &mut AState, c: &NIdx) -> Result<EIdx, CheckError> {
    match reduce_elem_name(st, c) {
        Err(e) => Err(e),
        Ok(n) => crate::arena::core::const_e(pers, st, &n),
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:111-112 reduceNatCvA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:91-93 reduceNatCvA` — the
/// pinned type of `Lean.reduceNat`.
pub fn reduce_nat_cv_a(pers: &PersTier, st: &mut AState) -> Result<IConstantVal, CheckError> {
    intern_cv(pers, st, &ctrust::reduce_nat_cv_a())
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:114-115 reduceBoolCvA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:94-95 reduceBoolCvA`.
pub fn reduce_bool_cv_a(pers: &PersTier, st: &mut AState) -> Result<IConstantVal, CheckError> {
    intern_cv(pers, st, &ctrust::reduce_bool_cv_a())
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:117-118 ofReduceNatA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:96-97 ofReduceNatA`.
pub fn of_reduce_nat_a(pers: &PersTier, st: &mut AState) -> Result<IConstantVal, CheckError> {
    intern_cv(pers, st, &ctrust::of_reduce_nat_a())
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:120-121 ofReduceBoolA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:98-99 ofReduceBoolA`.
pub fn of_reduce_bool_a(pers: &PersTier, st: &mut AState) -> Result<IConstantVal, CheckError> {
    intern_cv(pers, st, &ctrust::of_reduce_bool_a())
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:123-125 reduceOpCvA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:101-105 reduceOpCvA` — the
/// pinned type of a reduce operation.
pub fn reduce_op_cv_a(
    pers: &PersTier,
    st: &mut AState,
    c: &NIdx,
) -> Result<IConstantVal, CheckError>  {
    match reduce_nat_name(st) {
        Err(e) => Err(e),
        Ok(rn) => {
            if c.eq2(&rn) {
                reduce_nat_cv_a(pers, st)
            } else {
                reduce_bool_cv_a(pers, st)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:127-129 ofReducePinA
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:107-111 ofReducePinA` — the
/// pin an `ofReduce*` axiom is matched against.
pub fn of_reduce_pin_a(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
) -> Result<IConstantVal, CheckError>  {
    match of_reduce_nat_name(st) {
        Err(e) => Err(e),
        Ok(orn) => {
            if n.eq2(&orn) {
                of_reduce_nat_a(pers, st)
            } else {
                of_reduce_bool_a(pers, st)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The reduce-operation install pin (`TrustAxioms.lean:110-130` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/TrustPins.lean:42-43 reduceBoolDeclPin
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:115-117 reduceBoolDeclPin` —
/// `Lean.reduceBool`'s pinned value, `fun (b : Bool) => b`.
pub fn reduce_bool_decl_pin(pers: &PersTier, st: &mut AState) -> Result<EIdx, CheckError> {
    intern_expr(pers, st, &trust_pins::reduce_bool_decl_pin())
}

/// con-leche: ConLeche/Kernel/TrustPins.lean:45-46 reduceNatDeclPin
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:119-121 reduceNatDeclPin` —
/// `Lean.reduceNat`'s pinned value, `fun (n : Nat) => n`.
pub fn reduce_nat_decl_pin(pers: &PersTier, st: &mut AState) -> Result<EIdx, CheckError> {
    intern_expr(pers, st, &trust_pins::reduce_nat_decl_pin())
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:180-185 reduceDeclPin
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:123-127 reduceDeclPin` —
/// the pinned defining expression of a reduce operation.
pub fn reduce_decl_pin(pers: &PersTier, st: &mut AState, c: &NIdx) -> Result<EIdx, CheckError> {
    match reduce_nat_name(st) {
        Err(e) => Err(e),
        Ok(rn) => {
            if c.eq2(&rn) {
                reduce_nat_decl_pin(pers, st)
            } else {
                reduce_bool_decl_pin(pers, st)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:193-196 reduceCertVar
/// Lean twin: `proof/ConRon/Arena/TrustAxioms.lean:129-132 reduceCertVar` —
/// the identity certificate's variable: `fvar 0` at the element type.
pub fn reduce_cert_var(pers: &PersTier, st: &mut AState, c: &NIdx) -> Result<EIdx, CheckError> {
    match reduce_elem_ty(pers, st, c) {
        Err(e) => Err(e),
        Ok(ty) => intern_e_fvar(pers, st, 0, ty),
    }
}
