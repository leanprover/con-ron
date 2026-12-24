//! `arena::decl_check` — the declaration-level checks, over handles.
//!
//! The Rust twin of `proof/ConRon/Arena/DeclCheck.lean`, which is con-leche's
//! `Kernel/DeclCheck.lean` and the declaration-level halves of
//! `Kernel/Checker.lean`, `StdAxioms.lean` and `TrustAxioms.lean`.
//!
//! ## One twin per PAIR
//!
//! con-leche carries each of these functions twice — once reading the linear
//! environment and once the index (`DeclCheck.lean`'s `…F` mirrors, which is
//! what both binaries run).  The arena has ONE environment type, so each pair
//! collapses into one twin carrying a `con-leche:` line per collapsed
//! declaration, and the twin keeps the UNSUFFIXED name.
//!
//! ## No closures
//!
//! * `divModCertStmts`' eleven local lambdas are named functions here, and its
//!   twenty opening `let`s are one record (`CertCtx`) — the treatment task
//!   #97-P4c gives `natOpEquations`' eight (`NatEqCtx`), so the seven branches
//!   read as the twin's;
//! * `divModCertsGuard`'s `(… .zip …).all` is an index recursion, bounded by
//!   the shorter list, which is what a `zip` means.
//!
//! ## What is `arena::inductives`'
//!
//! The modeled and native inductive installs are the other half of this phase
//! (task #97-P4d part 2).  Eight of `DeclCheck.lean`'s declarations are
//! theirs, because they call into those modules and nothing here does.

use crate::arena::basis::{
    nat_a, quot_at, quot_form_ok, quot_pin_hit, quot_preds_ok,
};
use crate::arena::checker_base::{
    all_level_params_defined, consts_resolve_f_fast, unresolved_consts_fail,
};
use crate::arena::core::{
    append_eidx, byte_array_get_as_nat_name, byte_array_of_list, byte_array_size_name,
    byte_lit_supported, byte_list_cons, byte_list_nil, byte_op_equations, byte_op_guard,
    byte_op_stored_ok, byte_op_tower_ok, char_code, char_of_nat_ok, char_tower_ok, char_ty_ok,
    const_e_zero, is_valid_utf8_ty_ok, list_char_ty, nat_lit_supported, of_list_gate_names,
    str_table_ok, string_of_list_ok,
    bool_false_name, bool_name, bool_true_name, const_e, ensure_sort_core,
    infer_type_core, is_def_eq_core, lvl_eq, nat_add_name, nat_ap1, nat_ap2,
    nat_ble_name, nat_div_name, nat_gcd_name, nat_land_name, nat_lor_name, nat_mod_name,
    nat_mul_name, nat_op_guard, nat_op_stored_ok, nat_shift_left_name,
    nat_shift_right_name, nat_sub_name, nat_xor_name, subst_const0, subst_const_all,
    zero_level, CHECK_FUEL, CORE_WALK_FUEL,
};
use crate::arena::env::{
    i_constant_info_dup, i_constant_info_to_constant_val, ifenv_find, ifenv_pop_temp, ifenv_push, ifenv_set_flags,
    ifenv_push_temp, nidx_vec_contains, IConstantInfo, IConstantVal, IFEnv,
};
use crate::arena::env;
use crate::arena::expr_ops::{has_fvar_fast, loose_bvars_bounded_fast};
use crate::arena::handle::{EIdx, NIdx};
use crate::arena::monad::{
    AState, fail, intern_e_app, intern_e_const, intern_e_forall_e, intern_e_fvar, intern_e_lit,
    intern_e_proj, intern_e_sort, intern_l_node, intern_ls_node,
};
use crate::arena::nat_op_pin_set::INatOpPinSet;
use crate::arena::std_axioms::{
    choice_name, choice_a, i_constant_val_matches_pin, iff_intro_name,
    iff_intro_a, iff_name, iff_a, iff_rec_name, iff_rec_a, nonempty_intro_name,
    nonempty_intro_a, nonempty_name, nonempty_a, nonempty_rec_name, nonempty_rec_a,
    propext_name, propext_a,
};
use crate::arena::store::LNodeView;
use crate::arena::trust_axioms::{
    bool_cv_a, of_reduce_op, of_reduce_pin_a, reduce_cert_var, reduce_decl_pin,
    reduce_nat_name, reduce_op_cv_a, true_cv_a, true_intro_cv_a, true_intro_name, true_name,
    trust_compiler_a,
};
use crate::arena::pins::{
    pin_byte_array_is_valid_utf8, pin_char, pin_eq, pin_list, pin_list_cons, pin_list_nil,
    pin_list_utf8_encode, pin_nat, pin_nat_succ, pin_nat_zero, pin_string,
    pin_string_of_byte_array, pin_string_of_list, pin_uint8, pin_uint8_of_nat,
};
use crate::kernel::expr;
use crate::ron::nat;
use crate::kernel::core_types::{code_points, CheckError};
use crate::kernel::env::{CheckMode, QuotKind, ReducibilityHint};
use crate::ron::hashmap::{Dup, Eq2};
use crate::arena::store::PersTier;

// ---------------------------------------------------------------------------
// The messages of this module's declines
// ---------------------------------------------------------------------------

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported Nat.div/mod spelling: no pin variant matched"`, as code points.
pub const M_DIVMOD_NO_VARIANT: [u32; 56] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 78, 97, 116, 46, 100, 105,
    118, 47, 109, 111, 100, 32, 115, 112, 101, 108, 108, 105, 110, 103, 58, 32, 110, 111,
    32, 112, 105, 110, 32, 118, 97, 114, 105, 97, 110, 116, 32, 109, 97, 116, 99, 104,
    101, 100
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported Nat.div/mod environment"`, as code points.
pub const M_DIVMOD_ENV: [u32; 35] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 78, 97, 116, 46, 100, 105,
    118, 47, 109, 111, 100, 32, 101, 110, 118, 105, 114, 111, 110, 109, 101, 110, 116
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"Nat.div/mod operation not stored"`, as code points.
pub const M_DIVMOD_NOT_STORED: [u32; 32] = [
    78, 97, 116, 46, 100, 105, 118, 47, 109, 111, 100, 32, 111, 112, 101, 114, 97, 116,
    105, 111, 110, 32, 110, 111, 116, 32, 115, 116, 111, 114, 101, 100
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"nonstandard byte array operation environment (ByteArray.size)"`, as code points.
pub const M_NONSTD_BYTE_ENV_SIZE: [u32; 61] = [
    110, 111, 110, 115, 116, 97, 110, 100, 97, 114, 100, 32, 98, 121, 116, 101, 32, 97, 114,
    114, 97, 121, 32, 111, 112, 101, 114, 97, 116, 105, 111, 110, 32, 101, 110, 118, 105,
    114, 111, 110, 109, 101, 110, 116, 32, 40, 66, 121, 116, 101, 65, 114, 114, 97, 121, 46,
    115, 105, 122, 101, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"nonstandard byte array operation environment (ByteArray.getAsNat!)"`, as code points.
pub const M_NONSTD_BYTE_ENV_GET: [u32; 66] = [
    110, 111, 110, 115, 116, 97, 110, 100, 97, 114, 100, 32, 98, 121, 116, 101, 32, 97, 114,
    114, 97, 121, 32, 111, 112, 101, 114, 97, 116, 105, 111, 110, 32, 101, 110, 118, 105,
    114, 111, 110, 109, 101, 110, 116, 32, 40, 66, 121, 116, 101, 65, 114, 114, 97, 121, 46,
    103, 101, 116, 65, 115, 78, 97, 116, 33, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"nonstandard byte array operation environment (UInt8.ofNat)"`, as code points.
pub const M_NONSTD_BYTE_ENV_OFNAT: [u32; 58] = [
    110, 111, 110, 115, 116, 97, 110, 100, 97, 114, 100, 32, 98, 121, 116, 101, 32, 97, 114,
    114, 97, 121, 32, 111, 112, 101, 114, 97, 116, 105, 111, 110, 32, 101, 110, 118, 105,
    114, 111, 110, 109, 101, 110, 116, 32, 40, 85, 73, 110, 116, 56, 46, 111, 102, 78, 97,
    116, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"nonstandard byte array operation (ByteArray.size)"`, as code points.
pub const M_NONSTD_BYTE_SIZE: [u32; 49] = [
    110, 111, 110, 115, 116, 97, 110, 100, 97, 114, 100, 32, 98, 121, 116, 101, 32, 97, 114,
    114, 97, 121, 32, 111, 112, 101, 114, 97, 116, 105, 111, 110, 32, 40, 66, 121, 116, 101,
    65, 114, 114, 97, 121, 46, 115, 105, 122, 101, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"nonstandard byte array operation (ByteArray.getAsNat!)"`, as code points.
pub const M_NONSTD_BYTE_GET: [u32; 54] = [
    110, 111, 110, 115, 116, 97, 110, 100, 97, 114, 100, 32, 98, 121, 116, 101, 32, 97, 114,
    114, 97, 121, 32, 111, 112, 101, 114, 97, 116, 105, 111, 110, 32, 40, 66, 121, 116, 101,
    65, 114, 114, 97, 121, 46, 103, 101, 116, 65, 115, 78, 97, 116, 33, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"nonstandard byte array operation (UInt8.ofNat)"`, as code points.
pub const M_NONSTD_BYTE_OFNAT: [u32; 46] = [
    110, 111, 110, 115, 116, 97, 110, 100, 97, 114, 100, 32, 98, 121, 116, 101, 32, 97, 114,
    114, 97, 121, 32, 111, 112, 101, 114, 97, 116, 105, 111, 110, 32, 40, 85, 73, 110, 116,
    56, 46, 111, 102, 78, 97, 116, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"byte array operation not stored"`, as code points.
pub const M_BYTE_NOT_STORED: [u32; 31] = [
    98, 121, 116, 101, 32, 97, 114, 114, 97, 121, 32, 111, 112, 101, 114, 97, 116, 105, 111,
    110, 32, 110, 111, 116, 32, 115, 116, 111, 114, 101, 100,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported String: no pin variant's UTF-8 certificates checked"`, as code points.
pub const M_STR_NO_VARIANT: [u32; 63] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 83, 116, 114, 105, 110, 103,
    58, 32, 110, 111, 32, 112, 105, 110, 32, 118, 97, 114, 105, 97, 110, 116, 39, 115, 32,
    85, 84, 70, 45, 56, 32, 99, 101, 114, 116, 105, 102, 105, 99, 97, 116, 101, 115, 32, 99,
    104, 101, 99, 107, 101, 100,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported String environment (the UTF-8 certificates' constants)"`, as code points.
pub const M_STR_ENV: [u32; 66] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 83, 116, 114, 105, 110, 103,
    32, 101, 110, 118, 105, 114, 111, 110, 109, 101, 110, 116, 32, 40, 116, 104, 101, 32,
    85, 84, 70, 45, 56, 32, 99, 101, 114, 116, 105, 102, 105, 99, 97, 116, 101, 115, 39, 32,
    99, 111, 110, 115, 116, 97, 110, 116, 115, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported String.ofList: no pin variant's certificates checked"`, as code points.
pub const M_OFLIST_NO_VARIANT: [u32; 64] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 83, 116, 114, 105, 110, 103,
    46, 111, 102, 76, 105, 115, 116, 58, 32, 110, 111, 32, 112, 105, 110, 32, 118, 97, 114,
    105, 97, 110, 116, 39, 115, 32, 99, 101, 114, 116, 105, 102, 105, 99, 97, 116, 101, 115,
    32, 99, 104, 101, 99, 107, 101, 100,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported Char.ofNat: no pin variant's certificates checked"`, as code points.
pub const M_CHAROFNAT_NO_VARIANT: [u32; 61] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 67, 104, 97, 114, 46, 111,
    102, 78, 97, 116, 58, 32, 110, 111, 32, 112, 105, 110, 32, 118, 97, 114, 105, 97, 110,
    116, 39, 115, 32, 99, 101, 114, 116, 105, 102, 105, 99, 97, 116, 101, 115, 32, 99, 104,
    101, 99, 107, 101, 100,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported String.ofList environment (its certificates' constants)"`, as code points.
pub const M_OFLIST_ENV: [u32; 67] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 83, 116, 114, 105, 110, 103,
    46, 111, 102, 76, 105, 115, 116, 32, 101, 110, 118, 105, 114, 111, 110, 109, 101, 110,
    116, 32, 40, 105, 116, 115, 32, 99, 101, 114, 116, 105, 102, 105, 99, 97, 116, 101, 115,
    39, 32, 99, 111, 110, 115, 116, 97, 110, 116, 115, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported Char.ofNat environment (its certificates' constants)"`, as code points.
pub const M_CHAROFNAT_ENV: [u32; 64] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 67, 104, 97, 114, 46, 111,
    102, 78, 97, 116, 32, 101, 110, 118, 105, 114, 111, 110, 109, 101, 110, 116, 32, 40,
    105, 116, 115, 32, 99, 101, 114, 116, 105, 102, 105, 99, 97, 116, 101, 115, 39, 32, 99,
    111, 110, 115, 116, 97, 110, 116, 115, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"nonstandard String.ofList (its bytes are not List.utf8Encode's)"`, as code points.
pub const M_OFLIST_NONSTD: [u32; 63] = [
    110, 111, 110, 115, 116, 97, 110, 100, 97, 114, 100, 32, 83, 116, 114, 105, 110, 103,
    46, 111, 102, 76, 105, 115, 116, 32, 40, 105, 116, 115, 32, 98, 121, 116, 101, 115, 32,
    97, 114, 101, 32, 110, 111, 116, 32, 76, 105, 115, 116, 46, 117, 116, 102, 56, 69, 110,
    99, 111, 100, 101, 39, 115, 41,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"String.ofList certificate name not stored"`, as code points.
pub const M_OFLIST_NOT_STORED: [u32; 41] = [
    83, 116, 114, 105, 110, 103, 46, 111, 102, 76, 105, 115, 116, 32, 99, 101, 114, 116,
    105, 102, 105, 99, 97, 116, 101, 32, 110, 97, 109, 101, 32, 110, 111, 116, 32, 115, 116,
    111, 114, 101, 100,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported String: not the structure String.ofByteArray (toByteArray : ByteArray) (isValidUTF8 : toByteArray.IsValidUTF8)"`, as code points.
pub const M_STR_TABLE: [u32; 122] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 83, 116, 114, 105, 110, 103,
    58, 32, 110, 111, 116, 32, 116, 104, 101, 32, 115, 116, 114, 117, 99, 116, 117, 114,
    101, 32, 83, 116, 114, 105, 110, 103, 46, 111, 102, 66, 121, 116, 101, 65, 114, 114, 97,
    121, 32, 40, 116, 111, 66, 121, 116, 101, 65, 114, 114, 97, 121, 32, 58, 32, 66, 121,
    116, 101, 65, 114, 114, 97, 121, 41, 32, 40, 105, 115, 86, 97, 108, 105, 100, 85, 84,
    70, 56, 32, 58, 32, 116, 111, 66, 121, 116, 101, 65, 114, 114, 97, 121, 46, 73, 115, 86,
    97, 108, 105, 100, 85, 84, 70, 56, 41,
];


/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported compiler-trust opaque declaration"`, as code points.
pub const M_REDUCE_DECL: [u32; 45] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 99, 111, 109, 112, 105, 108,
    101, 114, 45, 116, 114, 117, 115, 116, 32, 111, 112, 97, 113, 117, 101, 32, 100, 101,
    99, 108, 97, 114, 97, 116, 105, 111, 110
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported compiler-trust opaque spelling: pin ground constants absent"`, as code points.
pub const M_REDUCE_PIN_ABSENT: [u32; 71] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 99, 111, 109, 112, 105, 108,
    101, 114, 45, 116, 114, 117, 115, 116, 32, 111, 112, 97, 113, 117, 101, 32, 115, 112,
    101, 108, 108, 105, 110, 103, 58, 32, 112, 105, 110, 32, 103, 114, 111, 117, 110, 100,
    32, 99, 111, 110, 115, 116, 97, 110, 116, 115, 32, 97, 98, 115, 101, 110, 116
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unsupported compiler-trust opaque spelling"`, as code points.
pub const M_REDUCE_SPELLING: [u32; 42] = [
    117, 110, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 99, 111, 109, 112, 105, 108,
    101, 114, 45, 116, 114, 117, 115, 116, 32, 111, 112, 97, 113, 117, 101, 32, 115, 112,
    101, 108, 108, 105, 110, 103
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"pinned compiler-trust opaque is not the identity"`, as code points.
pub const M_REDUCE_NOT_ID: [u32; 48] = [
    112, 105, 110, 110, 101, 100, 32, 99, 111, 109, 112, 105, 108, 101, 114, 45, 116, 114,
    117, 115, 116, 32, 111, 112, 97, 113, 117, 101, 32, 105, 115, 32, 110, 111, 116, 32,
    116, 104, 101, 32, 105, 100, 101, 110, 116, 105, 116, 121
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"duplicate declaration"`, as code points (`arena::checker_base`'s, spelled
/// again here because `install_basis_decl` is this module's).
pub const M_DUP_DECL: [u32; 21] = [
    100, 117, 112, 108, 105, 99, 97, 116, 101, 32, 100, 101, 99, 108, 97, 114, 97, 116,
    105, 111, 110
];

// ---------------------------------------------------------------------------
// The standard axioms' environment shape (`DeclCheck.lean:44-90` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
/// con-leche: ConLeche/Kernel/TrustAxioms.lean:166-176 ofReduceAxOk
/// con-leche: ConLeche/Kernel/Checker.lean:314-327 divModEnvGuard
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:42-50 eqStored` — the
/// `(fe.find? eqName).isSome` the three guards share: the environment holds
/// `Eq` only ever as a copy of its pin (at the stream's level-parameter names),
/// so presence is the whole test.
pub fn eq_stored(pers: &PersTier, st: &AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match pin_eq(st) {
        Err(e) => Err(e),
        Ok(en) => Ok(ifenv_find(pers, fe, &en).is_some()),
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the stored
/// `Iff` type former against the pin.  Factored out of the twin's `&&` cascade
/// so each lookup's `match` ends before the next one begins (task #14's borrow
/// rule, `con_ron_core::kernel::std_axioms::iff_pinned`'s arrangement).
pub fn iff_pinned(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match iff_name(st) {
        Err(e) => Err(e),
        Ok(n) => match ifenv_find(pers, fe, &n) {
            Some(IConstantInfo::IndInfo(cv_i, _)) => {
                let cv = crate::arena::env::i_constant_val_dup(cv_i);
                match iff_a(pers, st) {
                    Err(e) => Err(e),
                    Ok(p) => Ok(matches_pin_of_ci(&cv, &p)),
                }
            }
            _ => Ok(false),
        },
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:51-85 ConstantVal.matchesPin
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the
/// twin's `cvI.matchesPin (← (← iffA).toConstantVal)`: the pin's common data,
/// then the comparison.  One function, because six call sites spell it.
pub fn matches_pin_of_ci(cv: &IConstantVal, pin_ci: &IConstantInfo) -> bool {
    let pcv: IConstantVal = i_constant_info_to_constant_val(pin_ci);
    i_constant_val_matches_pin(cv, &pcv)
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the stored
/// `Iff.intro` against the pin, at the pinned arity `2 2`.
pub fn iff_intro_pinned(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match iff_intro_name(st) {
        Err(e) => Err(e),
        Ok(n) => match ifenv_find(pers, fe, &n) {
            Some(IConstantInfo::CtorInfo(cv_ii, n_p, n_f, _)) => {
                if *n_p == 2 && *n_f == 2 {
                    let cv = crate::arena::env::i_constant_val_dup(cv_ii);
                    match iff_intro_a(pers, st) {
                    Err(e) => Err(e),
                    Ok(p) => Ok(matches_pin_of_ci(&cv, &p)),
                }
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        },
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the stored
/// `Iff.rec` against the pin, at the pinned arity `4 4`.  Only its *type* is
/// used, never its reduction rules.
pub fn iff_rec_pinned(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match iff_rec_name(st) {
        Err(e) => Err(e),
        Ok(n) => match ifenv_find(pers, fe, &n) {
            Some(IConstantInfo::RecInfo(cv_ir, m_i, r_p, _, _)) => {
                if *m_i == 4 && *r_p == 4 {
                    let cv = crate::arena::env::i_constant_val_dup(cv_ir);
                    match iff_rec_a(pers, st) {
                    Err(e) => Err(e),
                    Ok(p) => Ok(matches_pin_of_ci(&cv, &p)),
                }
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        },
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the stored
/// `Nonempty` type former against the pin.
pub fn nonempty_pinned(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match nonempty_name(st) {
        Err(e) => Err(e),
        Ok(n) => match ifenv_find(pers, fe, &n) {
            Some(IConstantInfo::IndInfo(cv_n, _)) => {
                let cv = crate::arena::env::i_constant_val_dup(cv_n);
                match nonempty_a(pers, st) {
                    Err(e) => Err(e),
                    Ok(p) => Ok(matches_pin_of_ci(&cv, &p)),
                }
            }
            _ => Ok(false),
        },
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the stored
/// `Nonempty.intro` against the pin, at the pinned arity `1 1`.
pub fn nonempty_intro_pinned(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match nonempty_intro_name(st) {
        Err(e) => Err(e),
        Ok(n) => match ifenv_find(pers, fe, &n) {
            Some(IConstantInfo::CtorInfo(cv_ni, n_p, n_f, _)) => {
                if *n_p == 1 && *n_f == 1 {
                    let cv = crate::arena::env::i_constant_val_dup(cv_ni);
                    match nonempty_intro_a(pers, st) {
                    Err(e) => Err(e),
                    Ok(p) => Ok(matches_pin_of_ci(&cv, &p)),
                }
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        },
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the stored
/// `Nonempty.rec` against the pin, at the pinned arity `3 3`.
pub fn nonempty_rec_pinned(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match nonempty_rec_name(st) {
        Err(e) => Err(e),
        Ok(n) => match ifenv_find(pers, fe, &n) {
            Some(IConstantInfo::RecInfo(cv_nr, m_i, r_p, _, _)) => {
                if *m_i == 3 && *r_p == 3 {
                    let cv = crate::arena::env::i_constant_val_dup(cv_nr);
                    match nonempty_rec_a(pers, st) {
                    Err(e) => Err(e),
                    Ok(p) => Ok(matches_pin_of_ci(&cv, &p)),
                }
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        },
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:146-176 stdAxiomOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — is this
/// checked axiom one of the two recognized standard axioms, over
/// standardly-shaped stored `Iff` / `Nonempty` families (and the pinned `Eq`
/// basis)?  All three of each family's constants are pinned, not just the
/// type, because the verification has to REALIZE the axiom and nothing turns
/// an inhabitant of an opaque family into its fields except that family's own
/// recursor.
pub fn std_axiom_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
) -> Result<bool, CheckError> {
    match propext_name(st) {
        Err(e) => Err(e),
        Ok(pn) => {
            if cv.name.eq2(&pn) {
                std_axiom_ok_propext(pers, st, fe, cv)
            } else {
                match choice_name(st) {
                    Err(e) => Err(e),
                    Ok(cn) => {
                        if cv.name.eq2(&cn) {
                            std_axiom_ok_choice(pers, st, fe, cv)
                        } else {
                            Ok(false)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the
/// `propext` branch: the pinned `Eq` basis and the three `Iff` constants, then
/// the axiom's own type.
pub fn std_axiom_ok_propext(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
) -> Result<bool, CheckError> {
    match eq_stored(pers, st, fe) {
        Err(e) => Err(e),
        Ok(b) => {
            if !b {
                Ok(false)
            } else {
                match iff_pinned(pers, st, fe) {
                    Err(e) => Err(e),
                    Ok(b1) => {
                        if !b1 {
                            Ok(false)
                        } else {
                            std_axiom_ok_propext_rest(pers, st, fe, cv)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the two
/// remaining `Iff` constants and `propext`'s own type.
pub fn std_axiom_ok_propext_rest(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
) -> Result<bool, CheckError> {
    match iff_intro_pinned(pers, st, fe) {
        Err(e) => Err(e),
        Ok(b2) => {
            if !b2 {
                Ok(false)
            } else {
                match iff_rec_pinned(pers, st, fe) {
                    Err(e) => Err(e),
                    Ok(b3) => {
                        if !b3 {
                            Ok(false)
                        } else {
                            match propext_a(pers, st) {
                                Err(e) => Err(e),
                                Ok(p) => Ok(i_constant_val_matches_pin(cv, &p)),
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the
/// `Classical.choice` branch: the three `Nonempty` constants, then the axiom's
/// own type.
pub fn std_axiom_ok_choice(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
) -> Result<bool, CheckError> {
    match nonempty_pinned(pers, st, fe) {
        Err(e) => Err(e),
        Ok(b1) => {
            if !b1 {
                Ok(false)
            } else {
                match nonempty_intro_pinned(pers, st, fe) {
                    Err(e) => Err(e),
                    Ok(b2) => {
                        if !b2 {
                            Ok(false)
                        } else {
                            std_axiom_ok_choice_rest(pers, st, fe, cv)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/StdAxioms.lean:162-208 stdAxiomOk
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:52-97 stdAxiomOk` — the
/// recursor and `Classical.choice`'s own type.
pub fn std_axiom_ok_choice_rest(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
) -> Result<bool, CheckError> {
    match nonempty_rec_pinned(pers, st, fe) {
        Err(e) => Err(e),
        Ok(b3) => {
            if !b3 {
                Ok(false)
            } else {
                match choice_a(pers, st) {
                    Err(e) => Err(e),
                    Ok(c) => Ok(i_constant_val_matches_pin(cv, &c)),
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The compiler-trust family's environment shape (`DeclCheck.lean:92-152`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:133-144 trustCompilerOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:178-186 trustCompilerOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:101-114 trustCompilerOk` — the
/// stored `True` against its pin.
pub fn true_pinned(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match true_name(st) {
        Err(e) => Err(e),
        Ok(n) => match ifenv_find(pers, fe, &n) {
            Some(IConstantInfo::IndInfo(cv_t, _)) => {
                let cv = crate::arena::env::i_constant_val_dup(cv_t);
                match true_cv_a(pers, st) {
                    Err(e) => Err(e),
                    Ok(p) => Ok(i_constant_val_matches_pin(&cv, &p)),
                }
            }
            _ => Ok(false),
        },
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:133-144 trustCompilerOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:178-186 trustCompilerOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:101-114 trustCompilerOk` — the
/// stored `True.intro` against its pin, at the pinned arity `0 0`.
pub fn true_intro_pinned(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match true_intro_name(st) {
        Err(e) => Err(e),
        Ok(n) => match ifenv_find(pers, fe, &n) {
            Some(IConstantInfo::CtorInfo(cv_ti, n_p, n_f, _)) => {
                if *n_p == 0 && *n_f == 0 {
                    let cv = crate::arena::env::i_constant_val_dup(cv_ti);
                    match true_intro_cv_a(pers, st) {
                        Err(e) => Err(e),
                        Ok(p) => Ok(i_constant_val_matches_pin(&cv, &p)),
                    }
                } else {
                    Ok(false)
                }
            }
            _ => Ok(false),
        },
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:133-144 trustCompilerOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:178-186 trustCompilerOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:101-114 trustCompilerOk` — is
/// `Lean.trustCompiler` installable here?  The `True` family must be stored
/// with the pinned shapes, and the checked axiom's type must match the pin.
pub fn trust_compiler_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
) -> Result<bool, CheckError> {
    match true_pinned(pers, st, fe) {
        Err(e) => Err(e),
        Ok(b1) => {
            if !b1 {
                Ok(false)
            } else {
                match true_intro_pinned(pers, st, fe) {
                    Err(e) => Err(e),
                    Ok(b2) => {
                        if !b2 {
                            Ok(false)
                        } else {
                            match trust_compiler_a(pers, st) {
                                Err(e) => Err(e),
                                Ok(p) => Ok(i_constant_val_matches_pin(cv, &p)),
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:146-152 reduceStoredOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:188-192 reduceStoredOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:116-123 reduceStoredOk` — is
/// the reduce operation `c` stored as a checked opaque (`axiomInfo`, the
/// storage kind of every checked `opaque`) of the pinned type?
pub fn reduce_stored_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
) -> Result<bool, CheckError> {
    match ifenv_find(pers, fe, c) {
        Some(IConstantInfo::AxiomInfo(cv_r)) => {
            let cv = crate::arena::env::i_constant_val_dup(cv_r);
            match reduce_op_cv_a(pers, st, c) {
                Err(e) => Err(e),
                Ok(p) => Ok(i_constant_val_matches_pin(&cv, &p)),
            }
        }
        _ => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:154-164 reduceElemOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:194-203 reduceElemOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:125-139 reduceElemOk` — the
/// element-inductive shape an `ofReduce*` axiom needs: a stored `Nat` inductive
/// at the pin's `ConstantVal` resp. a standardly-shaped stored `Bool`.
pub fn reduce_elem_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
) -> Result<bool, CheckError> {
    match reduce_nat_name(st) {
        Err(e) => Err(e),
        Ok(rn) => {
            if c.eq2(&rn) {
                match pin_nat(st) {
                    Err(e) => Err(e),
                    Ok(nn) => match ifenv_find(pers, fe, &nn) {
                        Some(IConstantInfo::IndInfo(cv_n, _)) => {
                            let cv = crate::arena::env::i_constant_val_dup(cv_n);
                            match nat_a(pers, st) {
                                Err(e) => Err(e),
                                Ok(na) => Ok(i_constant_val_matches_pin(&cv, &i_constant_info_to_constant_val(&na))),
                            }
                        }
                        _ => Ok(false),
                    },
                }
            } else {
                reduce_elem_ok_bool(pers, st, fe)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:154-164 reduceElemOk
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:125-139 reduceElemOk` — the
/// `Bool` branch: a standardly-shaped stored `Bool` inductive.
pub fn reduce_elem_ok_bool(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match bool_name(st) {
        Err(e) => Err(e),
        Ok(bn) => match ifenv_find(pers, fe, &bn) {
            Some(IConstantInfo::IndInfo(cv_b, _)) => {
                let cv = crate::arena::env::i_constant_val_dup(cv_b);
                match bool_cv_a(pers, st) {
                    Err(e) => Err(e),
                    Ok(p) => Ok(i_constant_val_matches_pin(&cv, &p)),
                }
            }
            _ => Ok(false),
        },
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:166-176 ofReduceAxOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:205-211 ofReduceAxOkF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:141-150 ofReduceAxOk` — is
/// this checked axiom a pinned `ofReduce*` over a standardly-shaped
/// environment?
pub fn of_reduce_ax_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
) -> Result<bool, CheckError> {
    match of_reduce_op(st, &cv.name) {
        Err(e) => Err(e),
        Ok(c) => match eq_stored(pers, st, fe) {
            Err(e) => Err(e),
            Ok(b) => {
                if !b {
                    Ok(false)
                } else {
                    of_reduce_ax_ok_rest(pers, st, fe, cv, &c)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:166-176 ofReduceAxOk
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:141-150 ofReduceAxOk` — the
/// element and storage guards, then the axiom's own type.
pub fn of_reduce_ax_ok_rest(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
    c: &NIdx,
) -> Result<bool, CheckError> {
    match reduce_elem_ok(pers, st, fe, c) {
        Err(e) => Err(e),
        Ok(b1) => {
            if !b1 {
                Ok(false)
            } else {
                match reduce_stored_ok(pers, st, fe, c) {
                    Err(e) => Err(e),
                    Ok(b2) => {
                        if !b2 {
                            Ok(false)
                        } else {
                            match of_reduce_pin_a(pers, st, &cv.name) {
                                Err(e) => Err(e),
                                Ok(p) => Ok(i_constant_val_matches_pin(cv, &p)),
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:187-191 reducePinGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:213-217 reducePinGuardF
/// con-leche: ConLeche/Cached/ParsedC.lean:363-367 reducePinGuardC
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:152-161 reducePinGuard` —
/// syntactic guards on the generated reduce pin (checked once).
pub fn reduce_pin_guard(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
) -> Result<bool, CheckError> {
    match reduce_decl_pin(pers, st, c) {
        Err(e) => Err(e),
        Ok(p) => ground_guards(pers, st, fe, &p),
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:187-191 reducePinGuard
/// con-leche: ConLeche/Kernel/Checker.lean:329-339 divModPinGuard
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:152-161 reducePinGuard` (and
/// `groundGuards`, the same four on a different pin) — closed,
/// free-variable-free, level-monomorphic and resolving.  The twin writes the
/// four out twice; one function here.
pub fn ground_guards(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    p: &EIdx,
) -> Result<bool, CheckError> {
    match loose_bvars_bounded_fast(pers, st, CORE_WALK_FUEL, 0, p) {
        Err(e) => Err(e),
        Ok(b) => {
            if !b {
                Ok(false)
            } else {
                match has_fvar_fast(pers, st, CORE_WALK_FUEL, p) {
                    Err(e) => Err(e),
                    Ok(f) => {
                        if f {
                            Ok(false)
                        } else {
                            ground_guards_rest(pers, st, fe, p)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/TrustAxioms.lean:187-191 reducePinGuard
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:152-161 reducePinGuard` — the
/// two semantic guards, past the two syntactic ones.
pub fn ground_guards_rest(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    p: &EIdx,
) -> Result<bool, CheckError> {
    let empty: Vec<NIdx> = Vec::new();
    match all_level_params_defined(pers, st, &empty, p) {
        Err(e) => Err(e),
        Ok(d) => {
            if !d {
                Ok(false)
            } else {
                consts_resolve_f_fast(pers, st, fe, p)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The `Nat.div`/`Nat.mod` pin variants (`DeclCheck.lean:170-199` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Checker.lean:132-144 divModDeclPin
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:174-185 divModDeclPin` — the
/// pinned defining expression of a pin-certified WF-recursive op in one pin
/// variant.  con-leche's `c = natDivName` chain is a handle comparison here.
pub fn div_mod_decl_pin(
    st: &mut AState,
    ps: &INatOpPinSet,
    c: &NIdx,
) -> Result<EIdx, CheckError> {
    match div_mod_slot(st, c) {
        Err(e) => Err(e),
        Ok(0) => Ok(ps.div_pin.dup2()),
        Ok(1) => Ok(ps.gcd_pin.dup2()),
        Ok(2) => Ok(ps.land_pin.dup2()),
        Ok(3) => Ok(ps.lor_pin.dup2()),
        Ok(4) => Ok(ps.xor_pin.dup2()),
        Ok(5) => Ok(ps.shift_left_pin.dup2()),
        Ok(6) => Ok(ps.shift_right_pin.dup2()),
        Ok(_) => Ok(ps.mod_pin.dup2()),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:132-144 divModDeclPin
/// con-leche: ConLeche/Kernel/Checker.lean:146-156 divModCertProofs
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:174-185 divModDeclPin` — the
/// twin's seven-way `if c == …` chain, once: both `divModDeclPin` and
/// `divModCertProofs` walk it, and over handles each test interns a name.
/// `7` is the `else` arm, `Nat.mod`.
pub fn div_mod_slot(st: &mut AState, c: &NIdx) -> Result<u64, CheckError> {
    match nat_div_name(st) {
        Err(e) => Err(e),
        Ok(n) => {
            if c.eq2(&n) {
                Ok(0)
            } else {
                div_mod_slot_1(st, c)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:132-144 divModDeclPin
/// The chain's second test onward (`gcd`, `land`, `lor`).
pub fn div_mod_slot_1(st: &mut AState, c: &NIdx) -> Result<u64, CheckError> {
    match nat_gcd_name(st) {
        Err(e) => Err(e),
        Ok(n) => {
            if c.eq2(&n) {
                Ok(1)
            } else {
                match nat_land_name(st) {
                    Err(e) => Err(e),
                    Ok(n2) => {
                        if c.eq2(&n2) {
                            Ok(2)
                        } else {
                            match nat_lor_name(st) {
                                Err(e) => Err(e),
                                Ok(n3) => {
                                    if c.eq2(&n3) {
                                        Ok(3)
                                    } else {
                                        div_mod_slot_2(st, c)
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

/// con-leche: ConLeche/Kernel/Checker.lean:132-144 divModDeclPin
/// The chain's last three tests (`xor`, `shiftLeft`, `shiftRight`) and the
/// `else` arm.
pub fn div_mod_slot_2(st: &mut AState, c: &NIdx) -> Result<u64, CheckError> {
    match nat_xor_name(st) {
        Err(e) => Err(e),
        Ok(n) => {
            if c.eq2(&n) {
                Ok(4)
            } else {
                match nat_shift_left_name(st) {
                    Err(e) => Err(e),
                    Ok(n2) => {
                        if c.eq2(&n2) {
                            Ok(5)
                        } else {
                            match nat_shift_right_name(st) {
                                Err(e) => Err(e),
                                Ok(n3) => {
                                    if c.eq2(&n3) {
                                        Ok(6)
                                    } else {
                                        Ok(7)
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

/// con-leche: ConLeche/Kernel/Checker.lean:146-156 divModCertProofs
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:187-198 divModCertProofs` —
/// the certificate proof terms of a pin-certified WF-recursive op in one pin
/// variant, one per statement of `divModCertStmts`.
pub fn div_mod_cert_proofs(
    st: &mut AState,
    ps: &INatOpPinSet,
    c: &NIdx,
) -> Result<Vec<EIdx>, CheckError> {
    match div_mod_slot(st, c) {
        Err(e) => Err(e),
        Ok(0) => Ok(crate::arena::env::eidx_vec_dup(&ps.div_proofs)),
        Ok(1) => Ok(crate::arena::env::eidx_vec_dup(&ps.gcd_proofs)),
        Ok(2) => Ok(crate::arena::env::eidx_vec_dup(&ps.land_proofs)),
        Ok(3) => Ok(crate::arena::env::eidx_vec_dup(&ps.lor_proofs)),
        Ok(4) => Ok(crate::arena::env::eidx_vec_dup(&ps.xor_proofs)),
        Ok(5) => Ok(crate::arena::env::eidx_vec_dup(&ps.shift_left_proofs)),
        Ok(6) => Ok(crate::arena::env::eidx_vec_dup(&ps.shift_right_proofs)),
        Ok(_) => Ok(crate::arena::env::eidx_vec_dup(&ps.mod_proofs)),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:158-170 divModTypePins
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:200-212 divModTypePins` — the type
/// pins of a pin-certified WF-recursive op in one pin variant: the constants
/// its certificates use whose types differ between supported toolchains, each
/// with its type in this variant's toolchain.  Borrowed from the variant, not
/// copied: the gate only reads them.
pub fn div_mod_type_pins<'a>(
    st: &mut AState,
    ps: &'a INatOpPinSet,
    c: &NIdx,
) -> Result<&'a Vec<(NIdx, EIdx)>, CheckError> {
    match div_mod_slot(st, c) {
        Err(e) => Err(e),
        Ok(0) => Ok(&ps.div_type_pins),
        Ok(1) => Ok(&ps.gcd_type_pins),
        Ok(2) => Ok(&ps.land_type_pins),
        Ok(3) => Ok(&ps.lor_type_pins),
        Ok(4) => Ok(&ps.xor_type_pins),
        Ok(5) => Ok(&ps.shift_left_type_pins),
        Ok(6) => Ok(&ps.shift_right_type_pins),
        Ok(_) => Ok(&ps.mod_type_pins),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:172-179 typePinStored
/// con-leche: ConLeche/Kernel/DeclCheck.lean:241-245 typePinStoredF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:214-223 typePinStored` — the stored
/// type a type pin is compared against: the constant's type in the
/// environment.  An absent constant gives `Sort 0`, which nothing is compared
/// against: the guard (`div_mod_pin_guard`) requires every type-pinned
/// constant present.
pub fn type_pin_stored(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    n: &NIdx,
) -> Result<EIdx, CheckError> {
    match ifenv_find(pers, fe, n) {
        Some(ci) => Ok(i_constant_info_to_constant_val(ci).ty),
        None => match zero_level(st) {
            Err(e) => Err(e),
            Ok(z) => intern_e_sort(pers, st, z),
        },
    }
}

// ---------------------------------------------------------------------------
// The pinned characterization statements (`DeclCheck.lean:201-332`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:232-242 eqAt1` — the
/// statements' `Eq.{1} τ a b` former.
pub fn eq_at1(
    pers: &PersTier,
    st: &mut AState,
    ty: &EIdx,
    a: &EIdx,
    b: &EIdx,
) -> Result<EIdx, CheckError> {
    match zero_level(st) {
        Err(e) => Err(e),
        Ok(z) => match intern_l_node(pers, st, LNodeView::Succ(z)) {
            Err(e) => Err(e),
            Ok(one) => {
                let mut us: Vec<crate::arena::handle::LIdx> = Vec::with_capacity(1);
                us.push(one);
                match intern_ls_node(pers, st, us) {
                    Err(e) => Err(e),
                    Ok(hus) => eq_at1_app(pers, st, hus, ty, a, b),
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:232-242 eqAt1` — the three
/// applications, past the universe argument.
pub fn eq_at1_app(
    pers: &PersTier,
    st: &mut AState,
    hus: crate::arena::handle::LsIdx,
    ty: &EIdx,
    a: &EIdx,
    b: &EIdx,
) -> Result<EIdx, CheckError> {
    match pin_eq(st) {
        Err(e) => Err(e),
        Ok(en) => match intern_e_const(pers, st, en, hus) {
            Err(e) => Err(e),
            Ok(e0) => match intern_e_app(pers, st, e0, ty.dup2()) {
                Err(e) => Err(e),
                Ok(e1) => match intern_e_app(pers, st, e1, a.dup2()) {
                    Err(e) => Err(e),
                    Ok(e2) => intern_e_app(pers, st, e2, b.dup2()),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:244-249 natOne` — the numeral
/// `1` as `Nat.succ Nat.zero`.
pub fn nat_one(pers: &PersTier, st: &mut AState) -> Result<EIdx, CheckError> {
    match pin_nat_succ(st) {
        Err(e) => Err(e),
        Ok(s) => match pin_nat_zero(st) {
            Err(e) => Err(e),
            Ok(z) => match const_e(pers, st, &z) {
                Err(e) => Err(e),
                Ok(ze) => nat_ap1(pers, st, &s, &ze),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:251-255 natVar` — the open
/// statements' variables `x := fvar 0`, `y := fvar 1` at `Nat`.
pub fn nat_var(pers: &PersTier, st: &mut AState, i: u64) -> Result<EIdx, CheckError> {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(nt) => match const_e(pers, st, &nt) {
            Err(e) => Err(e),
            Ok(ty) => intern_e_fvar(pers, st, i, ty),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` —
/// the twenty `let`s the twin's `do` block opens with, as one record.  Over
/// handles each of them interns, and the seven branches below read exactly as
/// the twin's; this is task #97-P4c's `NatEqCtx` treatment of
/// `natOpEquations`' eight.
pub struct CertCtx {
    pub nat_ty: EIdx,
    pub x: EIdx,
    pub y: EIdx,
    pub one: EIdx,
    pub ble_n: NIdx,
    pub bool_ty: EIdx,
    pub b_t: EIdx,
    pub b_f: EIdx,
    pub z: EIdx,
    pub two: EIdx,
    pub mod_n: NIdx,
    pub div_n: NIdx,
    pub add_n: NIdx,
    pub mul_n: NIdx,
    pub sub_n: NIdx,
    pub gcd_n: NIdx,
    pub sl_n: NIdx,
    pub sr_n: NIdx,
    pub land_n: NIdx,
    pub lor_n: NIdx,
    pub xor_n: NIdx,
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// first half of the twin's opening `let`s: the types, the variables and the
/// two `Bool` constructors.
pub fn cert_ctx(pers: &PersTier, st: &mut AState) -> Result<CertCtx, CheckError> {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(nt) => match const_e(pers, st, &nt) {
            Err(e) => Err(e),
            Ok(nat_ty) => match nat_var(pers, st, 0) {
                Err(e) => Err(e),
                Ok(x) => match nat_var(pers, st, 1) {
                    Err(e) => Err(e),
                    Ok(y) => match nat_one(pers, st) {
                        Err(e) => Err(e),
                        Ok(one) => cert_ctx_bool(pers, st, nat_ty, x, y, one),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// `Bool` constants and the numerals `0` and `2`.
pub fn cert_ctx_bool(
    pers: &PersTier,
    st: &mut AState,
    nat_ty: EIdx,
    x: EIdx,
    y: EIdx,
    one: EIdx,
) -> Result<CertCtx, CheckError> {
    match nat_ble_name(st) {
        Err(e) => Err(e),
        Ok(ble_n) => match bool_name(st) {
            Err(e) => Err(e),
            Ok(bn) => match const_e(pers, st, &bn) {
                Err(e) => Err(e),
                Ok(bool_ty) => match bool_true_name(st) {
                    Err(e) => Err(e),
                    Ok(btn) => match const_e(pers, st, &btn) {
                        Err(e) => Err(e),
                        Ok(b_t) => match bool_false_name(st) {
                            Err(e) => Err(e),
                            Ok(bfn) => match const_e(pers, st, &bfn) {
                                Err(e) => Err(e),
                                Ok(b_f) => cert_ctx_nums(
                                    pers,
                                    st, nat_ty, x, y, one, ble_n, bool_ty, b_t, b_f,
                                ),
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// numerals and the eleven operation names.
pub fn cert_ctx_nums(
    pers: &PersTier,
    st: &mut AState,
    nat_ty: EIdx,
    x: EIdx,
    y: EIdx,
    one: EIdx,
    ble_n: NIdx,
    bool_ty: EIdx,
    b_t: EIdx,
    b_f: EIdx,
) -> Result<CertCtx, CheckError> {
    match pin_nat_zero(st) {
        Err(e) => Err(e),
        Ok(zn) => match const_e(pers, st, &zn) {
            Err(e) => Err(e),
            Ok(z) => match pin_nat_succ(st) {
                Err(e) => Err(e),
                Ok(sn) => match nat_ap1(pers, st, &sn, &one) {
                    Err(e) => Err(e),
                    Ok(two) => cert_ctx_names(
                        st, nat_ty, x, y, one, ble_n, bool_ty, b_t, b_f, z, two,
                    ),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// eleven operation names, in the twin's order.
pub fn cert_ctx_names(
    st: &mut AState,
    nat_ty: EIdx,
    x: EIdx,
    y: EIdx,
    one: EIdx,
    ble_n: NIdx,
    bool_ty: EIdx,
    b_t: EIdx,
    b_f: EIdx,
    z: EIdx,
    two: EIdx,
) -> Result<CertCtx, CheckError> {
    match nat_mod_name(st) {
        Err(e) => Err(e),
        Ok(mod_n) => match nat_div_name(st) {
            Err(e) => Err(e),
            Ok(div_n) => match nat_add_name(st) {
                Err(e) => Err(e),
                Ok(add_n) => match nat_mul_name(st) {
                    Err(e) => Err(e),
                    Ok(mul_n) => match nat_sub_name(st) {
                        Err(e) => Err(e),
                        Ok(sub_n) => match nat_gcd_name(st) {
                            Err(e) => Err(e),
                            Ok(gcd_n) => cert_ctx_names_rest(
                                st, nat_ty, x, y, one, ble_n, bool_ty, b_t, b_f, z, two,
                                mod_n, div_n, add_n, mul_n, sub_n, gcd_n,
                            ),
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// last five names, and the record.
#[allow(clippy::too_many_arguments)]
pub fn cert_ctx_names_rest(
    st: &mut AState,
    nat_ty: EIdx,
    x: EIdx,
    y: EIdx,
    one: EIdx,
    ble_n: NIdx,
    bool_ty: EIdx,
    b_t: EIdx,
    b_f: EIdx,
    z: EIdx,
    two: EIdx,
    mod_n: NIdx,
    div_n: NIdx,
    add_n: NIdx,
    mul_n: NIdx,
    sub_n: NIdx,
    gcd_n: NIdx,
) -> Result<CertCtx, CheckError> {
    match nat_shift_left_name(st) {
        Err(e) => Err(e),
        Ok(sl_n) => match nat_shift_right_name(st) {
            Err(e) => Err(e),
            Ok(sr_n) => match nat_land_name(st) {
                Err(e) => Err(e),
                Ok(land_n) => match nat_lor_name(st) {
                    Err(e) => Err(e),
                    Ok(lor_n) => match nat_xor_name(st) {
                        Err(e) => Err(e),
                        Ok(xor_n) => Ok(CertCtx {
                            nat_ty,
                            x,
                            y,
                            one,
                            ble_n,
                            bool_ty,
                            b_t,
                            b_f,
                            z,
                            two,
                            mod_n,
                            div_n,
                            add_n,
                            mul_n,
                            sub_n,
                            gcd_n,
                            sl_n,
                            sr_n,
                            land_n,
                            lor_n,
                            xor_n,
                        }),
                    },
                },
            },
        },
    }
}

/// con-leche: none — the one-element hypothesis list `[h]` of `divModCertStmts`
/// A `Vec` literal needs a push (§3.4 has no `vec!`).
pub fn cert_hyp1(h: EIdx) -> Vec<EIdx> {
    let mut hs: Vec<EIdx> = Vec::with_capacity(1);
    hs.push(h);
    hs
}

/// con-leche: none — the two-element hypothesis list `[h1, h2]` of `divModCertStmts`
/// As `cert_hyp1`.
pub fn cert_hyp2(h1: EIdx, h2: EIdx) -> Vec<EIdx> {
    let mut hs: Vec<EIdx> = Vec::with_capacity(2);
    hs.push(h1);
    hs.push(h2);
    hs
}

/// con-leche: none — the certificate list of `divModCertStmts`
/// One cons onto the statement list, as a function (§3.4 has no `vec!`).
pub fn cert_push(
    out: Vec<(Vec<EIdx>, EIdx)>,
    hyps: Vec<EIdx>,
    eq: EIdx,
) -> Vec<(Vec<EIdx>, EIdx)> {
    let mut out2 = out;
    out2.push((hyps, eq));
    out2
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// twin's `eqAt1 boolTy (← natAp2 bleN a b) r`, the guard shape all seven
/// branches are written with.
pub fn cert_guard(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    a: &EIdx,
    b: &EIdx,
    r: &EIdx,
) -> Result<EIdx, CheckError> {
    match nat_ap2(pers, st, &cx.ble_n, a, b) {
        Err(e) => Err(e),
        Ok(g) => {
            let bt = cx.bool_ty.dup2();
            eq_at1(pers, st, &bt, &g, r)
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// twin's `eqAt1 natTy (← natAp2 c x y) rhs`, the characteristic equation all
/// seven branches are written with.
pub fn cert_eq(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
    rhs: &EIdx,
) -> Result<EIdx, CheckError> {
    let x = cx.x.dup2();
    let y = cx.y.dup2();
    match nat_ap2(pers, st, c, &x, &y) {
        Err(e) => Err(e),
        Ok(lhs) => {
            let nt = cx.nat_ty.dup2();
            eq_at1(pers, st, &nt, &lhs, rhs)
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// bitwise branches' `op2 (div2 x two) (div2 y two)`, written three times in
/// the twin.
pub fn cert_halves(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<EIdx, CheckError>  {
    let (x, y, two, dn) = (cx.x.dup2(), cx.y.dup2(), cx.two.dup2(), cx.div_n.dup2());
    match nat_ap2(pers, st, &dn, &x, &two) {
        Err(e) => Err(e),
        Ok(hx) => match nat_ap2(pers, st, &dn, &y, &two) {
            Err(e) => Err(e),
            Ok(hy) => nat_ap2(pers, st, c, &hx, &hy),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` —
/// **the pinned characterization statements** of a pin-certified WF-recursive
/// op, in *open* form over `x := fvar 0`, `y := fvar 1` (the hypotheses become
/// `fvar 2, fvar 3`): per certificate, the list of hypothesis types and the
/// characteristic equation `Eq Nat lhs rhs`.  The guards are spelled with the
/// already-certified `Nat.ble` and the numeral `1` as `Nat.succ Nat.zero`.
pub fn div_mod_cert_stmts(
    pers: &PersTier,
    st: &mut AState,
    c: &NIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    match cert_ctx(pers, st) {
        Err(e) => Err(e),
        Ok(cx) => div_mod_cert_stmts_at(pers, st, &cx, c),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// seven-way branch, in the twin's order.
pub fn div_mod_cert_stmts_at(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    if c.eq2(&cx.gcd_n) {
        cert_gcd(pers, st, cx, c)
    } else if c.eq2(&cx.sl_n) {
        cert_shift_left(pers, st, cx, c)
    } else if c.eq2(&cx.sr_n) {
        cert_shift_right(pers, st, cx, c)
    } else if c.eq2(&cx.land_n) {
        cert_land(pers, st, cx, c)
    } else if c.eq2(&cx.lor_n) {
        cert_lor(pers, st, cx, c)
    } else if c.eq2(&cx.xor_n) {
        cert_xor(pers, st, cx, c)
    } else {
        cert_div_mod(pers, st, cx, c)
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` —
/// `gcd`: `1 ≤ x → gcd x y = gcd (y % x) x`, `x = 0 → gcd x y = y`.
pub fn cert_gcd(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    let (one, x, y, bt, bf, mn) = (
        cx.one.dup2(),
        cx.x.dup2(),
        cx.y.dup2(),
        cx.b_t.dup2(),
        cx.b_f.dup2(),
        cx.mod_n.dup2(),
    );
    match cert_guard(pers, st, cx, &one, &x, &bt) {
        Err(e) => Err(e),
        Ok(h1) => match cert_guard(pers, st, cx, &one, &x, &bf) {
            Err(e) => Err(e),
            Ok(h2) => match nat_ap2(pers, st, &mn, &y, &x) {
                Err(e) => Err(e),
                Ok(yx) => match nat_ap2(pers, st, c, &yx, &x) {
                    Err(e) => Err(e),
                    Ok(r1) => match cert_eq(pers, st, cx, c, &r1) {
                        Err(e) => Err(e),
                        Ok(e1) => match cert_eq(pers, st, cx, c, &y) {
                            Err(e) => Err(e),
                            Ok(e2) => Ok(cert_push(
                                cert_push(Vec::new(), cert_hyp1(h1), e1),
                                cert_hyp1(h2),
                                e2,
                            )),
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` —
/// `1 ≤ y → x <<< y = (2*x) <<< (y-1)`, `y = 0 → x <<< y = x`.
pub fn cert_shift_left(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    let (one, x, y, bt, bf, mul, sub, two) = (
        cx.one.dup2(),
        cx.x.dup2(),
        cx.y.dup2(),
        cx.b_t.dup2(),
        cx.b_f.dup2(),
        cx.mul_n.dup2(),
        cx.sub_n.dup2(),
        cx.two.dup2(),
    );
    match cert_guard(pers, st, cx, &one, &y, &bt) {
        Err(e) => Err(e),
        Ok(h1) => match cert_guard(pers, st, cx, &one, &y, &bf) {
            Err(e) => Err(e),
            Ok(h2) => match nat_ap2(pers, st, &mul, &two, &x) {
                Err(e) => Err(e),
                Ok(tx) => match nat_ap2(pers, st, &sub, &y, &one) {
                    Err(e) => Err(e),
                    Ok(y1) => match nat_ap2(pers, st, c, &tx, &y1) {
                        Err(e) => Err(e),
                        Ok(r1) => cert_two_eqs(pers, st, cx, c, h1, h2, r1, x),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// `pure [([h1], e1), ([h2], e2)]` the six non-`div`/`mod` branches end with.
pub fn cert_two_eqs(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
    h1: EIdx,
    h2: EIdx,
    r1: EIdx,
    r2: EIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    match cert_eq(pers, st, cx, c, &r1) {
        Err(e) => Err(e),
        Ok(e1) => match cert_eq(pers, st, cx, c, &r2) {
            Err(e) => Err(e),
            Ok(e2) => Ok(cert_push(
                cert_push(Vec::new(), cert_hyp1(h1), e1),
                cert_hyp1(h2),
                e2,
            )),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` —
/// `1 ≤ y → x >>> y = (x >>> (y-1)) / 2`, `y = 0 → x >>> y = x`.
pub fn cert_shift_right(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    let (one, x, y, bt, bf, div, sub, two) = (
        cx.one.dup2(),
        cx.x.dup2(),
        cx.y.dup2(),
        cx.b_t.dup2(),
        cx.b_f.dup2(),
        cx.div_n.dup2(),
        cx.sub_n.dup2(),
        cx.two.dup2(),
    );
    match cert_guard(pers, st, cx, &one, &y, &bt) {
        Err(e) => Err(e),
        Ok(h1) => match cert_guard(pers, st, cx, &one, &y, &bf) {
            Err(e) => Err(e),
            Ok(h2) => match nat_ap2(pers, st, &sub, &y, &one) {
                Err(e) => Err(e),
                Ok(y1) => match nat_ap2(pers, st, c, &x, &y1) {
                    Err(e) => Err(e),
                    Ok(inner) => match nat_ap2(pers, st, &div, &inner, &two) {
                        Err(e) => Err(e),
                        Ok(r1) => cert_two_eqs(pers, st, cx, c, h1, h2, r1, x),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` —
/// `1 ≤ x → x &&& y = 2*((x/2) &&& (y/2)) + (x%2)*(y%2)`, `x = 0 → … = 0`.
pub fn cert_land(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    let (one, x, y, bt, bf, add, mul, mn, two, z) = (
        cx.one.dup2(),
        cx.x.dup2(),
        cx.y.dup2(),
        cx.b_t.dup2(),
        cx.b_f.dup2(),
        cx.add_n.dup2(),
        cx.mul_n.dup2(),
        cx.mod_n.dup2(),
        cx.two.dup2(),
        cx.z.dup2(),
    );
    match cert_guard(pers, st, cx, &one, &x, &bt) {
        Err(e) => Err(e),
        Ok(h1) => match cert_guard(pers, st, cx, &one, &x, &bf) {
            Err(e) => Err(e),
            Ok(h2) => match cert_halves(pers, st, cx, c) {
                Err(e) => Err(e),
                Ok(rec1) => match nat_ap2(pers, st, &mul, &two, &rec1) {
                    Err(e) => Err(e),
                    Ok(t2) => match nat_ap2(pers, st, &mn, &x, &two) {
                        Err(e) => Err(e),
                        Ok(mx) => match nat_ap2(pers, st, &mn, &y, &two) {
                            Err(e) => Err(e),
                            Ok(my) => match nat_ap2(pers, st, &mul, &mx, &my) {
                                Err(e) => Err(e),
                                Ok(p) => match nat_ap2(pers, st, &add, &t2, &p) {
                                    Err(e) => Err(e),
                                    Ok(r1) => cert_two_eqs(pers, st, cx, c, h1, h2, r1, z),
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` —
/// `1 ≤ x → x ||| y = 2*((x/2) ||| (y/2)) + (x%2 + y%2 - (x%2)*(y%2))`,
/// `x = 0 → x ||| y = y`.
pub fn cert_lor(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    let (one, x, y, bt, bf) = (
        cx.one.dup2(),
        cx.x.dup2(),
        cx.y.dup2(),
        cx.b_t.dup2(),
        cx.b_f.dup2(),
    );
    match cert_guard(pers, st, cx, &one, &x, &bt) {
        Err(e) => Err(e),
        Ok(h1) => match cert_guard(pers, st, cx, &one, &x, &bf) {
            Err(e) => Err(e),
            Ok(h2) => match cert_lor_rhs(pers, st, cx, c) {
                Err(e) => Err(e),
                Ok(r1) => cert_two_eqs(pers, st, cx, c, h1, h2, r1, y),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// `lor` branch's right-hand side.
pub fn cert_lor_rhs(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<EIdx, CheckError> {
    let (x, y, add, mul, sub, mn, two) = (
        cx.x.dup2(),
        cx.y.dup2(),
        cx.add_n.dup2(),
        cx.mul_n.dup2(),
        cx.sub_n.dup2(),
        cx.mod_n.dup2(),
        cx.two.dup2(),
    );
    match cert_halves(pers, st, cx, c) {
        Err(e) => Err(e),
        Ok(rec1) => match nat_ap2(pers, st, &mul, &two, &rec1) {
            Err(e) => Err(e),
            Ok(t2) => match nat_ap2(pers, st, &mn, &x, &two) {
                Err(e) => Err(e),
                Ok(mx) => match nat_ap2(pers, st, &mn, &y, &two) {
                    Err(e) => Err(e),
                    Ok(my) => match nat_ap2(pers, st, &add, &mx, &my) {
                        Err(e) => Err(e),
                        Ok(s) => match nat_ap2(pers, st, &mul, &mx, &my) {
                            Err(e) => Err(e),
                            Ok(p) => match nat_ap2(pers, st, &sub, &s, &p) {
                                Err(e) => Err(e),
                                Ok(d) => nat_ap2(pers, st, &add, &t2, &d),
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` —
/// `1 ≤ x → x ^^^ y = 2*((x/2) ^^^ (y/2)) + (x%2 + y%2) % 2`,
/// `x = 0 → x ^^^ y = y`.
pub fn cert_xor(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    let (one, x, y, bt, bf) = (
        cx.one.dup2(),
        cx.x.dup2(),
        cx.y.dup2(),
        cx.b_t.dup2(),
        cx.b_f.dup2(),
    );
    match cert_guard(pers, st, cx, &one, &x, &bt) {
        Err(e) => Err(e),
        Ok(h1) => match cert_guard(pers, st, cx, &one, &x, &bf) {
            Err(e) => Err(e),
            Ok(h2) => match cert_xor_rhs(pers, st, cx, c) {
                Err(e) => Err(e),
                Ok(r1) => cert_two_eqs(pers, st, cx, c, h1, h2, r1, y),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// `xor` branch's right-hand side.
pub fn cert_xor_rhs(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<EIdx, CheckError> {
    let (x, y, add, mul, mn, two) = (
        cx.x.dup2(),
        cx.y.dup2(),
        cx.add_n.dup2(),
        cx.mul_n.dup2(),
        cx.mod_n.dup2(),
        cx.two.dup2(),
    );
    match cert_halves(pers, st, cx, c) {
        Err(e) => Err(e),
        Ok(rec1) => match nat_ap2(pers, st, &mul, &two, &rec1) {
            Err(e) => Err(e),
            Ok(t2) => match nat_ap2(pers, st, &mn, &x, &two) {
                Err(e) => Err(e),
                Ok(mx) => match nat_ap2(pers, st, &mn, &y, &two) {
                    Err(e) => Err(e),
                    Ok(my) => match nat_ap2(pers, st, &add, &mx, &my) {
                        Err(e) => Err(e),
                        Ok(s) => match nat_ap2(pers, st, &mn, &s, &two) {
                            Err(e) => Err(e),
                            Ok(m) => nat_ap2(pers, st, &add, &t2, &m),
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// twin's `else` branch, `Nat.div` and `Nat.mod`: three certificates, with
/// `recRhs`/`baseRhs` as the twin's two locals.
pub fn cert_div_mod(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    match cert_rec_rhs(pers, st, cx, c) {
        Err(e) => Err(e),
        Ok(rec_rhs) => {
            let base_rhs: EIdx = if c.eq2(&cx.div_n) {
                cx.z.dup2()
            } else {
                cx.x.dup2()
            };
            cert_div_mod_guards(pers, st, cx, c, rec_rhs, base_rhs)
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// twin's `recRhs`: `Nat.succ (c (x - y) y)` for `Nat.div`, `c (x - y) y` for
/// `Nat.mod`.
pub fn cert_rec_rhs(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
) -> Result<EIdx, CheckError>  {
    let (x, y, sub) = (cx.x.dup2(), cx.y.dup2(), cx.sub_n.dup2());
    match nat_ap2(pers, st, &sub, &x, &y) {
        Err(e) => Err(e),
        Ok(d) => match nat_ap2(pers, st, c, &d, &y) {
            Err(e) => Err(e),
            Ok(step) => {
                if c.eq2(&cx.div_n) {
                    match pin_nat_succ(st) {
                        Err(e) => Err(e),
                        Ok(sn) => nat_ap1(pers, st, &sn, &step),
                    }
                } else {
                    Ok(step)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// `div`/`mod` branch's four guards and three certificates.
pub fn cert_div_mod_guards(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
    rec_rhs: EIdx,
    base_rhs: EIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    let (one, x, y, bt, bf) = (
        cx.one.dup2(),
        cx.x.dup2(),
        cx.y.dup2(),
        cx.b_t.dup2(),
        cx.b_f.dup2(),
    );
    match cert_guard(pers, st, cx, &y, &x, &bt) {
        Err(e) => Err(e),
        Ok(h1) => match cert_guard(pers, st, cx, &one, &y, &bt) {
            Err(e) => Err(e),
            Ok(h2) => match cert_guard(pers, st, cx, &y, &x, &bf) {
                Err(e) => Err(e),
                Ok(h3) => match cert_guard(pers, st, cx, &one, &y, &bf) {
                    Err(e) => Err(e),
                    Ok(h4) => {
                        cert_div_mod_eqs(pers, st, cx, c, h1, h2, h3, h4, rec_rhs, base_rhs)
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:181-259 divModCertStmts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:456-468 divModCertStmts` — the
/// twin's `pure [([h1, h2], e1), ([h3], e2), ([h4], e2)]`.
#[allow(clippy::too_many_arguments)]
pub fn cert_div_mod_eqs(
    pers: &PersTier,
    st: &mut AState,
    cx: &CertCtx,
    c: &NIdx,
    h1: EIdx,
    h2: EIdx,
    h3: EIdx,
    h4: EIdx,
    rec_rhs: EIdx,
    base_rhs: EIdx,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    match cert_eq(pers, st, cx, c, &rec_rhs) {
        Err(e) => Err(e),
        Ok(e1) => match cert_eq(pers, st, cx, c, &base_rhs) {
            Err(e) => Err(e),
            Ok(e2) => {
                let out = cert_push(Vec::new(), cert_hyp2(h1, h2), e1);
                let out = cert_push(out, cert_hyp1(h3), e2.dup2());
                Ok(cert_push(out, cert_hyp1(h4), e2))
            }
        },
    }
}

// ---------------------------------------------------------------------------
// The certificate checks (`DeclCheck.lean:334-537` of the twin)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Checker.lean:261-274 divModCertApplied
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:470-488 divModCertApplied` —
/// the vendored proof applied to the statement's free variables (`x`, `y`,
/// then one `fvar` per hypothesis, carrying the hypothesis *type* as its
/// annotation — the checker's implicit local context).
pub fn div_mod_cert_applied(
    pers: &PersTier,
    st: &mut AState,
    proof_s: &EIdx,
    hyps: &Vec<EIdx>,
) -> Result<EIdx, CheckError> {
    match nat_var(pers, st, 0) {
        Err(e) => Err(e),
        Ok(x) => match nat_var(pers, st, 1) {
            Err(e) => Err(e),
            Ok(y) => match intern_e_app(pers, st, proof_s.dup2(), x) {
                Err(e) => Err(e),
                Ok(b1) => match intern_e_app(pers, st, b1, y) {
                    Err(e) => Err(e),
                    Ok(base) => div_mod_cert_applied_hyps(pers, st, base, hyps),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:261-274 divModCertApplied
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:470-488 divModCertApplied` —
/// the twin's three-way `match hyps with | [h1] | [h1, h2] | _`.
pub fn div_mod_cert_applied_hyps(
    pers: &PersTier,
    st: &mut AState,
    base: EIdx,
    hyps: &Vec<EIdx>,
) -> Result<EIdx, CheckError> {
    if hyps.len() == 1 {
        match intern_e_fvar(pers, st, 2, hyps[0].dup2()) {
            Err(e) => Err(e),
            Ok(f2) => intern_e_app(pers, st, base, f2),
        }
    } else if hyps.len() == 2 {
        match intern_e_fvar(pers, st, 2, hyps[0].dup2()) {
            Err(e) => Err(e),
            Ok(f2) => match intern_e_app(pers, st, base, f2) {
                Err(e) => Err(e),
                Ok(a1) => match intern_e_fvar(pers, st, 3, hyps[1].dup2()) {
                    Err(e) => Err(e),
                    Ok(f3) => intern_e_app(pers, st, a1, f3),
                },
            },
        }
    } else {
        Ok(base)
    }
}

/// con-leche: none — `hyps.map (Expr.substConst0 c annVal)`
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:490-497 substConst0List` — an
/// explicit list recursion (§3.4 forbids the closure).
pub fn subst_const0_list(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    r: &EIdx,
    hs: &Vec<EIdx>,
    i: usize,
    out: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    if i >= hs.len() {
        Ok(out)
    } else {
        match subst_const0(pers, st, n, r, CORE_WALK_FUEL, &hs[i]) {
            Err(e) => Err(e),
            Ok(h) => {
                let mut out2 = out;
                out2.push(h);
                subst_const0_list(pers, st, n, r, hs, i + 1, out2)
            }
        }
    }
}

/// con-leche: none — `(hyps.map …).all (fun h => h.constsResolveF fe)`
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:499-504 constsResolveAll` — an
/// explicit list recursion.
pub fn consts_resolve_all(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    hs: &Vec<EIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= hs.len() {
        Ok(true)
    } else {
        match consts_resolve_f_fast(pers, st, fe, &hs[i]) {
            Err(e) => Err(e),
            Ok(r) => {
                if r {
                    consts_resolve_all(pers, st, fe, hs, i + 1)
                } else {
                    Ok(false)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:276-287 divModCertGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:230-239 divModCertGuardF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:506-520 divModCertGuard` — the
/// syntactic guards of one certificate check: the substituted proof is closed,
/// level-monomorphic and resolving, and the substituted statement components
/// resolve.
pub fn div_mod_cert_guard(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
    ann_val: &EIdx,
    hyps: &Vec<EIdx>,
    eq_e: &EIdx,
    proof: &EIdx,
) -> Result<bool, CheckError> {
    match subst_const_all(pers, st, c, ann_val, CORE_WALK_FUEL, proof) {
        Err(e) => Err(e),
        Ok(p) => match ground_guards(pers, st, fe, &p) {
            Err(e) => Err(e),
            Ok(g) => {
                if !g {
                    Ok(false)
                } else {
                    div_mod_cert_guard_rest(pers, st, fe, c, ann_val, hyps, eq_e)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:276-287 divModCertGuard
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:506-520 divModCertGuard` — the
/// two statement-component guards, past the proof's four.
pub fn div_mod_cert_guard_rest(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
    ann_val: &EIdx,
    hyps: &Vec<EIdx>,
    eq_e: &EIdx,
) -> Result<bool, CheckError> {
    match subst_const0_list(pers, st, c, ann_val, hyps, 0, Vec::new()) {
        Err(e) => Err(e),
        Ok(hs) => match consts_resolve_all(pers, st, fe, &hs, 0) {
            Err(e) => Err(e),
            Ok(r) => {
                if !r {
                    Ok(false)
                } else {
                    match subst_const0(pers, st, c, ann_val, CORE_WALK_FUEL, eq_e) {
                        Err(e) => Err(e),
                        Ok(q) => consts_resolve_f_fast(pers, st, fe, &q),
                    }
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:314-327 divModEnvGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:219-228 divModEnvGuardF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:537-547 divModEnvGuard` —
/// environment prerequisites of a certified `Nat.div`/`Nat.mod`: dependency
/// guard, the operation's own pinned type, the pinned `Eq` basis, and the
/// `Bool` constructors stored at the type `Bool` itself.
pub fn div_mod_env_guard(
    pers: &PersTier,
    st: &mut AState,
    fe2: &IFEnv,
    c: &NIdx,
) -> Result<bool, CheckError> {
    match nat_op_guard(pers, st, fe2, c) {
        Err(e) => Err(e),
        Ok(g) => {
            if !g {
                Ok(false)
            } else {
                match nat_op_stored_ok(pers, st, fe2, c) {
                    Err(e) => Err(e),
                    Ok(d) => {
                        if !d {
                            Ok(false)
                        } else {
                            div_mod_env_guard_rest(pers, st, fe2)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:314-327 divModEnvGuard
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:537-547 divModEnvGuard` — the
/// pinned `Eq` basis and the two `Bool` constructors.
pub fn div_mod_env_guard_rest(
    pers: &PersTier,
    st: &mut AState,
    fe2: &IFEnv,
) -> Result<bool, CheckError>  {
    match eq_stored(pers, st, fe2) {
        Err(e) => Err(e),
        Ok(b) => {
            if !b {
                Ok(false)
            } else {
                match bool_true_name(st) {
                    Err(e) => Err(e),
                    Ok(btn) => match bool_ctor_typed(pers, st, fe2, &btn) {
                        Err(e) => Err(e),
                        Ok(t) => {
                            if !t {
                                Ok(false)
                            } else {
                                match bool_false_name(st) {
                                    Err(e) => Err(e),
                                    Ok(bfn) => bool_ctor_typed(pers, st, fe2, &bfn),
                                }
                            }
                        }
                    },
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:314-327 divModEnvGuard
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:537-547 divModEnvGuard` — the
/// twin's `(← ci.toConstantVal).type != boolTy`, which it spells twice: the
/// guards' `true`/`false` must inhabit the `Bool` value semantically.
pub fn bool_ctor_typed(
    pers: &PersTier,
    st: &mut AState,
    fe2: &IFEnv,
    n: &NIdx,
) -> Result<bool, CheckError> {
    match ifenv_find(pers, fe2, n) {
        Some(ci) => {
            let c = i_constant_info_dup(ci);
            {
                let cv: IConstantVal = i_constant_info_to_constant_val(&c);
                match bool_name(st) {
                    Err(e) => Err(e),
                    Ok(bn) => match const_e(pers, st, &bn) {
                        Err(e) => Err(e),
                        Ok(bool_ty) => Ok(cv.ty.eq2(&bool_ty)),
                    },
                }
            }
        }
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:329-339 divModPinGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:247-254 divModPinGuardF
/// con-leche: ConLeche/Cached/ParsedC.lean:153-160 divModPinGuardC
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:585-595 divModPinGuard` — syntactic
/// guards on one variant's pin (generated; checked once rather
/// than proven about the blob), and on its type pins: each type-pinned
/// constant stored with a closed type, each pinned type closed over constants
/// the stream declares.
pub fn div_mod_pin_guard(
    pers: &PersTier,
    st: &mut AState,
    ps: &INatOpPinSet,
    fe: &IFEnv,
    c: &NIdx,
) -> Result<bool, CheckError> {
    match div_mod_decl_pin(st, ps, c) {
        Err(e) => Err(e),
        Ok(p) => match ground_guards(pers, st, fe, &p) {
            Err(e) => Err(e),
            Ok(g) => {
                if g {
                    match div_mod_type_pins(st, ps, c) {
                        Err(e) => Err(e),
                        Ok(tps) => type_pins_guard(pers, st, fe, tps, 0),
                    }
                } else {
                    Ok(false)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:329-339 divModPinGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:247-254 divModPinGuardF
/// con-leche: ConLeche/Cached/ParsedC.lean:153-160 divModPinGuardC
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:574-583 typePinsGuard` — the cited
/// `(divModTypePins ps c).all fun p => …` as a cursor recursion (DESIGN.md
/// §3.4 forbids the closure `List.all` takes).
pub fn type_pins_guard(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    tps: &Vec<(NIdx, EIdx)>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= tps.len() {
        Ok(true)
    } else {
        match type_pin_guard(pers, st, fe, &tps[i].0, &tps[i].1) {
            Err(e) => Err(e),
            Ok(g) => {
                if g {
                    type_pins_guard(pers, st, fe, tps, i + 1)
                } else {
                    Ok(false)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:329-339 divModPinGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:247-254 divModPinGuardF
/// con-leche: ConLeche/Cached/ParsedC.lean:153-160 divModPinGuardC
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:560-572 typePinGuard` — one type
/// pin's guard, the `List.all` closure's body: the constant stored, its
/// stored type free of free variables, the pinned type closed, free of free
/// variables and resolving.
pub fn type_pin_guard(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    n: &NIdx,
    ty: &EIdx,
) -> Result<bool, CheckError> {
    if ifenv_find(pers, fe, n).is_some() {
        match type_pin_stored(pers, st, fe, n) {
            Err(e) => Err(e),
            Ok(stored) => match has_fvar_fast(pers, st, CORE_WALK_FUEL, &stored) {
                Err(e) => Err(e),
                Ok(f) => {
                    if f {
                        Ok(false)
                    } else {
                        match loose_bvars_bounded_fast(pers, st, CORE_WALK_FUEL, 0, ty) {
                            Err(e) => Err(e),
                            Ok(b) => {
                                if !b {
                                    Ok(false)
                                } else {
                                    match has_fvar_fast(pers, st, CORE_WALK_FUEL, ty) {
                                        Err(e) => Err(e),
                                        Ok(f2) => {
                                            if f2 {
                                                Ok(false)
                                            } else {
                                                consts_resolve_f_fast(pers, st, fe, ty)
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            },
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:341-348 divModCertsGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:256-260 divModCertsGuardF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:597-609 divModCertsGuardGo` —
/// all of one variant's certificates' syntactic guards at once, `zip`ped with
/// the statements.  A `zip` stops at the shorter list, which is why the bound
/// is the minimum (the twin's two `[]` clauses are both `true`).
pub fn div_mod_certs_guard_go(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
    ann_val: &EIdx,
    stmts: &Vec<(Vec<EIdx>, EIdx)>,
    proofs: &Vec<EIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= stmts.len() || i >= proofs.len() {
        Ok(true)
    } else {
        match div_mod_cert_guard(
            pers,
            st,
            fe,
            c,
            ann_val,
            &stmts[i].0,
            &stmts[i].1,
            &proofs[i],
        ) {
            Err(e) => Err(e),
            Ok(r) => {
                if r {
                    div_mod_certs_guard_go(pers, st, fe, c, ann_val, stmts, proofs, i + 1)
                } else {
                    Ok(false)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:341-348 divModCertsGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:256-260 divModCertsGuardF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:611-617 divModCertsGuard` —
/// the statements and the variant's proofs, zipped.
pub fn div_mod_certs_guard(
    pers: &PersTier,
    st: &mut AState,
    ps: &INatOpPinSet,
    fe: &IFEnv,
    c: &NIdx,
    ann_val: &EIdx,
) -> Result<bool, CheckError> {
    match div_mod_cert_stmts(pers, st, c) {
        Err(e) => Err(e),
        Ok(stmts) => match div_mod_cert_proofs(st, ps, c) {
            Err(e) => Err(e),
            Ok(proofs) => div_mod_certs_guard_go(pers, st, fe, c, ann_val, &stmts, &proofs, 0),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:289-312 checkDivModCerts
/// con-leche: ConLeche/Kernel/DeclCheck.lean:310-324 checkDivModCertsF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:619-640 checkDivModCerts` —
/// check the pinned certificates of op `c`: per certificate, the vendored
/// proof (with the op's self-references replaced by the stored value
/// — the checks run in the *pre-insertion* environment) is applied to free
/// variables typed by the pinned open statement, its type inferred, and
/// compared against the pinned characteristic equation.  The twin's
/// two-`List` recursion is one index recursion; its `_, _ => pure false` is
/// the length mismatch.
#[allow(clippy::too_many_arguments)]
pub fn check_div_mod_certs(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    ann_val: &EIdx,
    stmts: &Vec<(Vec<EIdx>, EIdx)>,
    proofs: &Vec<EIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= stmts.len() && i >= proofs.len() {
        Ok(true)
    } else if i >= stmts.len() || i >= proofs.len() {
        Ok(false)
    } else {
        match div_mod_cert_guard(pers, st, fe, c, ann_val, &stmts[i].0, &stmts[i].1, &proofs[i]) {
            Err(e) => Err(e),
            Ok(g) => {
                if !g {
                    Ok(false)
                } else {
                    check_div_mod_cert_at(pers, st, mode, fe, c, ann_val, stmts, proofs, i)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:289-312 checkDivModCerts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:619-640 checkDivModCerts` —
/// one certificate, past its guard: the substituted proof applied, then
/// inferred and compared.
#[allow(clippy::too_many_arguments)]
pub fn check_div_mod_cert_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    ann_val: &EIdx,
    stmts: &Vec<(Vec<EIdx>, EIdx)>,
    proofs: &Vec<EIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    match subst_const_all(pers, st, c, ann_val, CORE_WALK_FUEL, &proofs[i]) {
        Err(e) => Err(e),
        Ok(p) => match subst_const0_list(pers, st, c, ann_val, &stmts[i].0, 0, Vec::new()) {
            Err(e) => Err(e),
            Ok(hs) => match div_mod_cert_applied(pers, st, &p, &hs) {
                Err(e) => Err(e),
                Ok(applied) => {
                    check_div_mod_cert_tail(pers, st, mode, fe, c, ann_val, stmts, proofs, i, applied)
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:289-312 checkDivModCerts
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:619-640 checkDivModCerts` —
/// the inference and the comparison, then the next certificate.
#[allow(clippy::too_many_arguments)]
pub fn check_div_mod_cert_tail(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    ann_val: &EIdx,
    stmts: &Vec<(Vec<EIdx>, EIdx)>,
    proofs: &Vec<EIdx>,
    i: usize,
    applied_a: EIdx,
) -> Result<bool, CheckError> {
    match infer_type_core(pers, st, mode, fe, CHECK_FUEL, 4, &applied_a) {
        Err(e) => Err(e),
        Ok(tp) => match subst_const0(pers, st, c, ann_val, CORE_WALK_FUEL, &stmts[i].1) {
            Err(e) => Err(e),
            Ok(rhs) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 4, &tp, &rhs) {
                Err(e) => Err(e),
                Ok(ok) => {
                    if ok {
                        check_div_mod_certs(pers, st, mode, fe, c, ann_val, stmts, proofs, i + 1)
                    } else {
                        Ok(false)
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:350-358 checkTypePins
/// con-leche: ConLeche/Kernel/DeclCheck.lean:326-333 checkTypePinsF
/// con-leche: ConLeche/Cached/ParsedC.lean:162-168 checkTypePinsC
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_type_pins_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:642-652 checkTypePins` — the type
/// pins: each type-pinned constant's stored type against the variant's pinned
/// one, by definitional equality; the cited list recursion as a cursor.
#[allow(clippy::too_many_arguments)]
pub fn check_type_pins(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    tps: &Vec<(NIdx, EIdx)>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= tps.len() {
        Ok(true)
    } else {
        match type_pin_stored(pers, st, fe, &tps[i].0) {
            Err(e) => Err(e),
            Ok(stored) => {
                match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 0, &stored, &tps[i].1) {
                    Err(e) => Err(e),
                    Ok(ok) => {
                        if ok {
                            check_type_pins(pers, st, mode, fe, tps, i + 1)
                        } else {
                            Ok(false)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:360-387 checkDivModPinAt
/// con-leche: ConLeche/Kernel/DeclCheck.lean:509-519 checkDivModPinAtF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:667-678 checkDivModPinAt` — **one pin
/// variant's attempt**: the variant's type pins (`check_type_pins`), then the
/// stored value against the variant's pin by definitional equality, and on a
/// match the variant's certificates.  `true` = matched; `false` = a type pin
/// or the pin is not definitionally equal, or a certificate did not check.
/// Every outcome is a boolean; an error is the run's.
pub fn check_div_mod_pin_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    value2: &EIdx,
    ps: &INatOpPinSet,
) -> Result<bool, CheckError> {
    match div_mod_type_pins(st, ps, c) {
        Err(e) => Err(e),
        Ok(tps) => match check_type_pins(pers, st, mode, fe, tps, 0) {
            Err(e) => Err(e),
            Ok(ok_types) => {
                if ok_types {
                    check_div_mod_pin_value(pers, st, mode, fe, c, value2, ps)
                } else {
                    Ok(false)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:360-387 checkDivModPinAt
/// con-leche: ConLeche/Kernel/DeclCheck.lean:509-519 checkDivModPinAtF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:654-665 checkDivModPinValue` — the
/// attempt past its type pins: the value pin, and on a match the
/// certificates.
#[allow(clippy::too_many_arguments)]
pub fn check_div_mod_pin_value(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    value2: &EIdx,
    ps: &INatOpPinSet,
) -> Result<bool, CheckError> {
    match div_mod_decl_pin(st, ps, c) {
        Err(e) => Err(e),
        Ok(pin_a) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 0, value2, &pin_a) {
            Err(e) => Err(e),
            Ok(ok_pin) => {
                if ok_pin {
                    check_div_mod_pin_certs(pers, st, mode, fe, c, value2, ps)
                } else {
                    Ok(false)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:360-387 checkDivModPinAt
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:654-665 checkDivModPinValue`'s tail —
/// the certificates, past the pin comparison.
pub fn check_div_mod_pin_certs(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    value2: &EIdx,
    ps: &INatOpPinSet,
) -> Result<bool, CheckError> {
    match div_mod_cert_stmts(pers, st, c) {
        Err(e) => Err(e),
        Ok(stmts) => match div_mod_cert_proofs(st, ps, c) {
            Err(e) => Err(e),
            Ok(proofs) => {
                check_div_mod_certs(pers, st, mode, fe, c, value2, &stmts, &proofs, 0)
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:395-415 checkDivModPinLoop
/// con-leche: ConLeche/Kernel/DeclCheck.lean:521-536 checkDivModPinLoopF
/// con-leche: ConLeche/Kernel/Checker.lean:389-393 divModAttemptReason
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:686-714 checkDivModPinLoop` — **the
/// variant loop**: the first variant whose guards pass and whose attempt
/// succeeds enables the fast path; every other outcome moves on to the next
/// variant, and when none is left the stream DECLINES.  Every step is a
/// boolean decision — the guards, then the attempt's `true`/`false`
/// (`check_div_mod_pin_at`, in `check_div_mod_pin_try`) — and an error from
/// either is the run's.  The two guards short-circuit as the cited `&&` of
/// two pure `Bool`s does: a variant whose pin guard fails never walks its
/// certificates.
///
/// Deviation: the cited loop accumulates one reason per variant
/// (`divModAttemptReason`, the ground-constants text) for the decline
/// message; the port declines with one fixed message, `M_DIVMOD_NO_VARIANT`
/// (§3.1: a message need not match, and the theorem relates an error by its
/// kind).
#[allow(clippy::too_many_arguments)]
pub fn check_div_mod_pin_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    value2: &EIdx,
    variants: &Vec<INatOpPinSet>,
    i: usize,
) -> Result<(), CheckError> {
    if i >= variants.len() {
        fail(CheckError::NotImplemented(code_points(&M_DIVMOD_NO_VARIANT)))
    } else {
        match div_mod_pin_guard(pers, st, &variants[i], fe, c) {
            Err(e) => Err(e),
            Ok(g1) => {
                if g1 {
                    match div_mod_certs_guard(pers, st, &variants[i], fe, c, value2) {
                        Err(e) => Err(e),
                        Ok(g2) => {
                            if g2 {
                                check_div_mod_pin_try(pers, st, mode, fe, c, value2, variants, i)
                            } else {
                                check_div_mod_pin_loop(
                                    pers, st, mode, fe, c, value2, variants, i + 1,
                                )
                            }
                        }
                    }
                } else {
                    check_div_mod_pin_loop(pers, st, mode, fe, c, value2, variants, i + 1)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:395-415 checkDivModPinLoop
/// con-leche: ConLeche/Kernel/DeclCheck.lean:521-536 checkDivModPinLoopF
/// Lean twin: the inner `if` of `proof/ConRon/Arena/DeclCheck.lean:686-714
/// checkDivModPinLoop` — the loop's step at a variant whose guards passed:
/// the attempt, then the loop's tail call on `false`.
#[allow(clippy::too_many_arguments)]
pub fn check_div_mod_pin_try(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    value2: &EIdx,
    variants: &Vec<INatOpPinSet>,
    i: usize,
) -> Result<(), CheckError> {
    match check_div_mod_pin_at(pers, st, mode, fe, c, value2, &variants[i]) {
        Err(e) => Err(e),
        Ok(ok) => {
            if ok {
                Ok(())
            } else {
                check_div_mod_pin_loop(pers, st, mode, fe, c, value2, variants, i + 1)
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The UTF-8 certificates of the string literal (task #657), and the
// certificates of the old string-literal rule (task #662)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:624-638 charOfNatCertStmts
/// `Eq.{1} Bool (Nat.ble a b) Bool.true`, the statements' bound hypotheses.
pub fn ble_true(pers: &PersTier, st: &mut AState, a: &EIdx, b: &EIdx) -> Result<EIdx, CheckError> {
    match nat_ble_name(st) {
        Err(e) => Err(e),
        Ok(bl) => match nat_ap2(pers, st, &bl, a, b) {
            Err(e) => Err(e),
            Ok(x) => match bool_name(st) {
                Err(e) => Err(e),
                Ok(bn) => match const_e(pers, st, &bn) {
                    Err(e) => Err(e),
                    Ok(bty) => match bool_true_name(st) {
                        Err(e) => Err(e),
                        Ok(btn) => match const_e(pers, st, &btn) {
                            Err(e) => Err(e),
                            Ok(bt) => eq_at1(pers, st, &bty, &x, &bt),
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:624-638 charOfNatCertStmts
/// The numeral `lit k`, interned.
pub fn lit_k(pers: &PersTier, st: &mut AState, k: u64) -> Result<EIdx, CheckError> {
    intern_e_lit(pers, st, expr::literal_nat(nat::from_u64(k)))
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// `geq k`: `Nat.ble (lit k) n = true`.
pub fn utf8_geq(pers: &PersTier, st: &mut AState, n: &EIdx, k: u64) -> Result<EIdx, CheckError> {
    match lit_k(pers, st, k) {
        Err(e) => Err(e),
        Ok(lk) => ble_true(pers, st, &lk, n),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// `leq k`: `Nat.ble n (lit k) = true`.
pub fn utf8_leq(pers: &PersTier, st: &mut AState, n: &EIdx, k: u64) -> Result<EIdx, CheckError> {
    match lit_k(pers, st, k) {
        Err(e) => Err(e),
        Ok(lk) => ble_true(pers, st, n, &lk),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// One encoded byte, `UInt8.ofNat (Nat.add (Nat.mod (q) (lit m)) (lit k))`
/// with `q` the code point `n` itself (`d = 1`) or `Nat.div n (lit d)`: the
/// cited `tail` (`d = 1, m = 64, k = 128`), `mid d` (`m = 64, k = 128`) and
/// `lead d m k`.
pub fn utf8_byte(
    pers: &PersTier,
    st: &mut AState,
    n: &EIdx,
    d: u64,
    m: u64,
    k: u64,
) -> Result<EIdx, CheckError> {
    let q: Result<EIdx, CheckError> = if d == 1 {
        Ok(n.dup2())
    } else {
        match lit_k(pers, st, d) {
            Err(e) => Err(e),
            Ok(ld) => match nat_div_name(st) {
                Err(e) => Err(e),
                Ok(dv) => nat_ap2(pers, st, &dv, n, &ld),
            },
        }
    };
    match q {
        Err(e) => Err(e),
        Ok(q) => match lit_k(pers, st, m) {
            Err(e) => Err(e),
            Ok(lm) => match nat_mod_name(st) {
                Err(e) => Err(e),
                Ok(mo) => match nat_ap2(pers, st, &mo, &q, &lm) {
                    Err(e) => Err(e),
                    Ok(r) => match lit_k(pers, st, k) {
                        Err(e) => Err(e),
                        Ok(lk) => match nat_add_name(st) {
                            Err(e) => Err(e),
                            Ok(ad) => match nat_ap2(pers, st, &ad, &r, &lk) {
                                Err(e) => Err(e),
                                Ok(s) => utf8_u(pers, st, &s),
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// `u x`: `UInt8.ofNat x`.
pub fn utf8_u(pers: &PersTier, st: &mut AState, x: &EIdx) -> Result<EIdx, CheckError> {
    match pin_uint8_of_nat(st) {
        Err(e) => Err(e),
        Ok(on) => nat_ap1(pers, st, &on, x),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// **The five UTF-8 ranges over the code point `n`**, both statement lists'
/// shared part: per range its `Nat.ble` hypotheses and its bytes
/// (`String.utf8EncodeChar`'s formulas), in the cited order.
pub fn utf8_ranges(
    pers: &PersTier,
    st: &mut AState,
    n: &EIdx,
) -> Result<Vec<(Vec<EIdx>, Vec<EIdx>)>, CheckError> {
    match utf8_range_hyps(pers, st, n) {
        Err(e) => Err(e),
        Ok(hs) => match utf8_range_bytes(pers, st, n) {
            Err(e) => Err(e),
            Ok(bs) => {
                let mut out: Vec<(Vec<EIdx>, Vec<EIdx>)> = Vec::new();
                let mut i: usize = 0;
                loop {
                    if i >= hs.len() || i >= bs.len() {
                        return Ok(out);
                    }
                    out.push((env::eidx_vec_dup(&hs[i]), env::eidx_vec_dup(&bs[i])));
                    i = i + 1;
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// The five ranges' hypotheses: `[leq 127]`, `[geq 128, leq 2047]`, `[geq
/// 2048, leq 55295]`, `[geq 57344, leq 65535]`, `[geq 65536, leq 1114111]`.
pub fn utf8_range_hyps(pers: &PersTier, st: &mut AState, n: &EIdx) -> Result<Vec<Vec<EIdx>>, CheckError> {
    let los: [u64; 5] = [0, 128, 2048, 57344, 65536];
    let his: [u64; 5] = [127, 2047, 55295, 65535, 1114111];
    let mut out: Vec<Vec<EIdx>> = Vec::new();
    let mut i: usize = 0;
    loop {
        if i >= 5 {
            return Ok(out);
        }
        let mut hs: Vec<EIdx> = Vec::new();
        if i > 0 {
            match utf8_geq(pers, st, n, los[i]) {
                Err(e) => return Err(e),
                Ok(g) => hs.push(g),
            }
        }
        match utf8_leq(pers, st, n, his[i]) {
            Err(e) => return Err(e),
            Ok(l) => hs.push(l),
        }
        out.push(hs);
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// The five ranges' bytes: `[u n]`, `[lead 64 32 192, tail]`, `[lead 4096 16
/// 224, mid 64, tail]` twice, `[lead 262144 8 240, mid 4096, mid 64, tail]`.
pub fn utf8_range_bytes(pers: &PersTier, st: &mut AState, n: &EIdx) -> Result<Vec<Vec<EIdx>>, CheckError> {
    match utf8_u(pers, st, n) {
        Err(e) => Err(e),
        Ok(un) => match utf8_byte(pers, st, n, 1, 64, 128) {
            Err(e) => Err(e),
            Ok(tail) => match utf8_byte(pers, st, n, 64, 64, 128) {
                Err(e) => Err(e),
                Ok(mid64) => match utf8_byte(pers, st, n, 4096, 64, 128) {
                    Err(e) => Err(e),
                    Ok(mid4096) => match utf8_byte(pers, st, n, 64, 32, 192) {
                        Err(e) => Err(e),
                        Ok(lead2) => match utf8_byte(pers, st, n, 4096, 16, 224) {
                            Err(e) => Err(e),
                            Ok(lead3) => match utf8_byte(pers, st, n, 262144, 8, 240) {
                                Err(e) => Err(e),
                                Ok(lead4) => {
                                    let mut r1: Vec<EIdx> = Vec::new();
                                    r1.push(un);
                                    let mut r2: Vec<EIdx> = Vec::new();
                                    r2.push(lead2);
                                    r2.push(tail.dup2());
                                    let mut r3: Vec<EIdx> = Vec::new();
                                    r3.push(lead3.dup2());
                                    r3.push(mid64.dup2());
                                    r3.push(tail.dup2());
                                    let mut r4: Vec<EIdx> = Vec::new();
                                    r4.push(lead3);
                                    r4.push(mid64.dup2());
                                    r4.push(tail.dup2());
                                    let mut r5: Vec<EIdx> = Vec::new();
                                    r5.push(lead4);
                                    r5.push(mid4096);
                                    r5.push(mid64);
                                    r5.push(tail);
                                    let mut out: Vec<Vec<EIdx>> = Vec::new();
                                    out.push(r1);
                                    out.push(r2);
                                    out.push(r3);
                                    out.push(r4);
                                    out.push(r5);
                                    Ok(out)
                                }
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// `bs.foldr byteListCons t`: the bytes `bs` in front of the byte list `t`, a
/// loop from the last byte down.
pub fn bytes_onto(pers: &PersTier, st: &mut AState, bs: &Vec<EIdx>, t: &EIdx) -> Result<EIdx, CheckError> {
    let mut k: usize = bs.len();
    let mut acc: EIdx = t.dup2();
    loop {
        if k == 0 {
            return Ok(acc);
        }
        k = k - 1;
        match byte_list_cons(pers, st, &bs[k], &acc) {
            Err(e) => return Err(e),
            Ok(x) => acc = x,
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// `valid bs`: `ByteArray.IsValidUTF8 (ByteArray.mk (Array.mk.{0} UInt8 bs))`.
pub fn utf8_valid(pers: &PersTier, st: &mut AState, bs: &EIdx) -> Result<EIdx, CheckError> {
    match pin_byte_array_is_valid_utf8(st) {
        Err(e) => Err(e),
        Ok(vn) => match byte_array_of_list(pers, st, bs) {
            Err(e) => Err(e),
            Ok(ba) => nat_ap1(pers, st, &vn, &ba),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// `List.{0} UInt8`, interned.
pub fn list_u8_ty(pers: &PersTier, st: &mut AState) -> Result<EIdx, CheckError> {
    match pin_list(st) {
        Err(e) => Err(e),
        Ok(ln) => match const_e_zero(pers, st, &ln) {
            Err(e) => Err(e),
            Ok(lc) => match pin_uint8(st) {
                Err(e) => Err(e),
                Ok(un) => match const_e(pers, st, &un) {
                    Err(e) => Err(e),
                    Ok(uc) => intern_e_app(pers, st, lc, uc),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// **The pinned UTF-8 certificate statements**, open over `n := fvar 0 : Nat`,
/// `l := fvar 1 : List UInt8`: per certificate the number of variables it
/// quantifies (`0` for the empty list's, `2` otherwise), its `Nat.ble`
/// hypotheses, and its conclusion `IsValidUTF8 ⟨⟨l⟩⟩ → IsValidUTF8 ⟨⟨bytes ++
/// l⟩⟩`.
pub fn str_cert_stmts(pers: &PersTier, st: &mut AState) -> Result<Vec<(u64, Vec<EIdx>, EIdx)>, CheckError> {
    match nat_var(pers, st, 0) {
        Err(e) => Err(e),
        Ok(n) => match list_u8_ty(pers, st) {
            Err(e) => Err(e),
            Ok(lty) => match intern_e_fvar(pers, st, 1, lty) {
                Err(e) => Err(e),
                Ok(l) => match byte_list_nil(pers, st) {
                    Err(e) => Err(e),
                    Ok(nil_e) => match utf8_valid(pers, st, &nil_e) {
                        Err(e) => Err(e),
                        Ok(vnil) => match utf8_valid(pers, st, &l) {
                            Err(e) => Err(e),
                            Ok(vl) => match utf8_ranges(pers, st, &n) {
                                Err(e) => Err(e),
                                Ok(rs) => {
                                    let mut out: Vec<(u64, Vec<EIdx>, EIdx)> = Vec::new();
                                    out.push((0, Vec::new(), vnil));
                                    str_cert_steps(pers, st, &l, &vl, &rs, out)
                                }
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:433-464 strCertStmts
/// The five range statements, `step bs = ∀ (_ : valid l), valid (bs ++ l)`, a
/// loop over the ranges.
pub fn str_cert_steps(
    pers: &PersTier,
    st: &mut AState,
    l: &EIdx,
    vl: &EIdx,
    rs: &Vec<(Vec<EIdx>, Vec<EIdx>)>,
    out: Vec<(u64, Vec<EIdx>, EIdx)>,
) -> Result<Vec<(u64, Vec<EIdx>, EIdx)>, CheckError> {
    let mut out: Vec<(u64, Vec<EIdx>, EIdx)> = out;
    let mut i: usize = 0;
    loop {
        if i >= rs.len() {
            return Ok(out);
        }
        match bytes_onto(pers, st, &rs[i].1, l) {
            Err(e) => return Err(e),
            Ok(bl) => match utf8_valid(pers, st, &bl) {
                Err(e) => return Err(e),
                Ok(vb) => match intern_e_forall_e(pers, st, vl.dup2(), vb) {
                    Err(e) => return Err(e),
                    Ok(stp) => out.push((2, env::eidx_vec_dup(&rs[i].0), stp)),
                },
            },
        }
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:466-476 strCertApplied
/// The vendored proof applied to the statement's variables and hypotheses
/// (`fvar 0 : Nat`, `fvar 1 : List UInt8`, then one `fvar` per hypothesis,
/// carrying its type); a statement of no variables is its proof.
pub fn str_cert_applied(
    pers: &PersTier,
    st: &mut AState,
    proof: &EIdx,
    vars: u64,
    hyps: &Vec<EIdx>,
) -> Result<EIdx, CheckError> {
    if vars == 0 {
        Ok(proof.dup2())
    } else {
        match nat_var(pers, st, 0) {
            Err(e) => Err(e),
            Ok(n) => match list_u8_ty(pers, st) {
                Err(e) => Err(e),
                Ok(lty) => match intern_e_fvar(pers, st, 1, lty) {
                    Err(e) => Err(e),
                    Ok(l) => match intern_e_app(pers, st, proof.dup2(), n) {
                        Err(e) => Err(e),
                        Ok(b1) => match intern_e_app(pers, st, b1, l) {
                            Err(e) => Err(e),
                            Ok(base) => div_mod_cert_applied_hyps(pers, st, base, hyps),
                        },
                    },
                },
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:478-482 strCertGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:348-351 strCertGuardF
/// con-leche: ConLeche/Cached/ParsedC.lean:229-233 strCertGuardC
/// con-leche: ConLeche/Kernel/Checker.lean:658-662 teleCertGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:426-429 teleCertGuardF
/// con-leche: ConLeche/Cached/ParsedC.lean:291-295 teleCertGuardC
/// The syntactic guards of one certificate (the UTF-8 ones and the telescope
/// ones are spelled alike): the proof is closed, level-monomorphic and
/// resolving (`ground_guards`), and the statement's components resolve.
pub fn lit_cert_guard(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    hyps: &Vec<EIdx>,
    concl: &EIdx,
    proof: &EIdx,
) -> Result<bool, CheckError> {
    match ground_guards(pers, st, fe, proof) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match consts_resolve_all(pers, st, fe, hyps, 0) {
            Err(e) => Err(e),
            Ok(false) => Ok(false),
            Ok(true) => consts_resolve_f_fast(pers, st, fe, concl),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:484-496 checkStrCerts
/// con-leche: ConLeche/Kernel/DeclCheck.lean:353-363 checkStrCertsF
/// con-leche: ConLeche/Cached/ParsedC.lean:235-244 checkStrCertsC
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_str_certs_refines, then delete this line
/// Check the UTF-8 certificates: per certificate, the vendored proof applied
/// to the statement's variables, its type inferred and compared with the pinned
/// conclusion by definitional equality, at depth 4.  The cited two-list
/// recursion as a loop over a cursor; lists of different lengths are `false`.
pub fn check_str_certs(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    stmts: &Vec<(u64, Vec<EIdx>, EIdx)>,
    proofs: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    let mut i: usize = 0;
    loop {
        if i >= stmts.len() && i >= proofs.len() {
            return Ok(true);
        }
        if i >= stmts.len() || i >= proofs.len() {
            return Ok(false);
        }
        match lit_cert_guard(pers, st, fe, &stmts[i].1, &stmts[i].2, &proofs[i]) {
            Err(e) => return Err(e),
            Ok(false) => return Ok(false),
            Ok(true) => match str_cert_applied(pers, st, &proofs[i], stmts[i].0, &stmts[i].1) {
                Err(e) => return Err(e),
                Ok(a) => match infer_type_core(pers, st, mode, fe, CHECK_FUEL, 4, &a) {
                    Err(e) => return Err(e),
                    Ok(tp) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 4, &tp, &stmts[i].2) {
                        Err(e) => return Err(e),
                        Ok(false) => return Ok(false),
                        Ok(true) => {}
                    },
                },
            },
        }
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:498-509 strCertEnvGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:365-373 strCertEnvGuardF
/// The certificates' environment: the byte array literal's support constants
/// with their pinned types, the certified `Nat` operations the statements read,
/// the pinned `Eq`, `Bool` and its constructor `true`, `List.utf8Encode` a
/// level-free definition and `ByteArray.IsValidUTF8 : ByteArray → Prop`.
pub fn str_cert_env_guard(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match byte_lit_supported(pers, st, fe) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match str_cert_env_names(st) {
            Err(e) => Err(e),
            Ok(ns) => {
                if !names_stored(pers, fe, &ns) {
                    Ok(false)
                } else {
                    match pin_list_utf8_encode(st) {
                        Err(e) => Err(e),
                        Ok(ue) => {
                            if !defn_lp_free(ifenv_find(pers, fe, &ue)) {
                                Ok(false)
                            } else {
                                match pin_byte_array_is_valid_utf8(st) {
                                    Err(e) => Err(e),
                                    Ok(iv) => is_valid_utf8_ty_ok(pers, st, ifenv_find(pers, fe, &iv)),
                                }
                            }
                        }
                    }
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:498-509 strCertEnvGuard
/// `match env.find? listUtf8EncodeName with | some (.defnInfo cv _ _) =>
/// cv.levelParams.isEmpty | _ => false`: a stored level-free definition.
pub fn defn_lp_free(ci: Option<&IConstantInfo>) -> bool {
    match ci {
        Some(IConstantInfo::DefnInfo(cv, _, _)) => cv.level_params.len() == 0,
        Some(_) => false,
        None => false,
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:498-509 strCertEnvGuard
/// The cited name list `[natAddName, natDivName, natModName, natBleName,
/// eqName, boolName, boolTrueName]`.
pub fn str_cert_env_names(st: &mut AState) -> Result<Vec<NIdx>, CheckError> {
    match nat_add_name(st) {
        Err(e) => Err(e),
        Ok(a) => match nat_div_name(st) {
            Err(e) => Err(e),
            Ok(b) => match nat_mod_name(st) {
                Err(e) => Err(e),
                Ok(c) => match char_of_nat_env_names(st) {
                    Err(e) => Err(e),
                    Ok(rest) => {
                        let mut out: Vec<NIdx> = Vec::new();
                        out.push(a);
                        out.push(b);
                        out.push(c);
                        let k: usize = rest.len();
                        Ok(crate::arena::needs::nidx_append(out, &rest, 0, k))
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:498-509 strCertEnvGuard
/// con-leche: ConLeche/Kernel/Checker.lean:722-726 charOfNatEnvGuard
/// `ns.all (fun n => (env.find? n).isSome)`, a loop.
pub fn names_stored(pers: &PersTier, fe: &IFEnv, ns: &Vec<NIdx>) -> bool {
    let mut i: usize = 0;
    loop {
        if i >= ns.len() {
            return true;
        }
        if ifenv_find(pers, fe, &ns[i]).is_none() {
            return false;
        }
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:511-516 utf8EncodeStored
/// con-leche: ConLeche/Kernel/DeclCheck.lean:375-379 utf8EncodeStoredF
/// The stored value of `List.utf8Encode` (`Sort 0` where it is not a stored
/// definition, which the guard excludes).
pub fn utf8_encode_stored(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<EIdx, CheckError> {
    match pin_list_utf8_encode(st) {
        Err(e) => Err(e),
        Ok(ue) => match defn_value(pers, fe, &ue) {
            Some(v) => Ok(v),
            None => match zero_level(st) {
                Err(e) => Err(e),
                Ok(z) => intern_e_sort(pers, st, z),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:518-526 checkStrCertsAt
/// con-leche: ConLeche/Kernel/DeclCheck.lean:381-387 checkStrCertsAtF
/// con-leche: ConLeche/Cached/ParsedC.lean:246-252 checkStrCertsAtC
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_str_certs_at_refines, then delete this line
/// One variant's attempt at the UTF-8 certificates: its type pins, the stored
/// `List.utf8Encode` against its pin by definitional equality (a foreign
/// variant fails here by a boolean `false`, before any certificate is
/// inferred), then its proofs.
pub fn check_str_certs_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    stmts: &Vec<(u64, Vec<EIdx>, EIdx)>,
    ps: &INatOpPinSet,
) -> Result<bool, CheckError> {
    match check_type_pins(pers, st, mode, fe, &ps.string_type_pins, 0) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match utf8_encode_stored(pers, st, fe) {
            Err(e) => Err(e),
            Ok(ue) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 0, &ue, &ps.string_pin) {
                Err(e) => Err(e),
                Ok(false) => Ok(false),
                Ok(true) => check_str_certs(pers, st, mode, fe, stmts, &ps.string_proofs),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:528-534 strPinGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:389-395 strPinGuardF
/// con-leche: ConLeche/Cached/ParsedC.lean:254-260 strPinGuardC
/// A variant's ground guard: its certificates' syntactic guards (`zip`ped with
/// the statements, so the shorter list bounds them), its type pins' and its
/// pin's.
pub fn str_pin_guard(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    stmts: &Vec<(u64, Vec<EIdx>, EIdx)>,
    ps: &INatOpPinSet,
) -> Result<bool, CheckError> {
    let mut i: usize = 0;
    loop {
        if i >= stmts.len() || i >= ps.string_proofs.len() {
            break;
        }
        match lit_cert_guard(pers, st, fe, &stmts[i].1, &stmts[i].2, &ps.string_proofs[i]) {
            Err(e) => return Err(e),
            Ok(false) => return Ok(false),
            Ok(true) => {}
        }
        i = i + 1;
    }
    str_pin_guard_rest(pers, st, fe, ps)
}

/// con-leche: ConLeche/Kernel/Checker.lean:528-534 strPinGuard
/// The guard's tail: the type pins' guards and the pin's ground guards.
pub fn str_pin_guard_rest(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    ps: &INatOpPinSet,
) -> Result<bool, CheckError> {
    match type_pins_guard(pers, st, fe, &ps.string_type_pins, 0) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => ground_guards(pers, st, fe, &ps.string_pin),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:536-551 checkStrCertLoop
/// con-leche: ConLeche/Kernel/DeclCheck.lean:397-411 checkStrCertLoopF
/// con-leche: ConLeche/Cached/ParsedC.lean:262-275 checkStrCertLoopC
/// **The variant loop of the UTF-8 certificates**: the first variant whose
/// guards pass and whose certificates check admits `String`; none is a
/// decline.  Deviation (as `check_div_mod_pin_loop`): the cited loop
/// accumulates one reason per variant for the message; the port declines with
/// the message's fixed part, `M_STR_NO_VARIANT`.
pub fn check_str_cert_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    stmts: &Vec<(u64, Vec<EIdx>, EIdx)>,
    pins: &Vec<INatOpPinSet>,
) -> Result<(), CheckError> {
    let mut i: usize = 0;
    loop {
        if i >= pins.len() {
            return fail(CheckError::NotImplemented(code_points(&M_STR_NO_VARIANT)));
        }
        match str_pin_guard(pers, st, fe, stmts, &pins[i]) {
            Err(e) => return Err(e),
            Ok(false) => {}
            Ok(true) => match check_str_certs_at(pers, st, mode, fe, stmts, &pins[i]) {
                Err(e) => return Err(e),
                Ok(true) => return Ok(()),
                Ok(false) => {}
            },
        }
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:553-558 checkStrCertPin
/// con-leche: ConLeche/Kernel/DeclCheck.lean:413-417 checkStrCertPinF
/// con-leche: ConLeche/Cached/ParsedC.lean:277-281 checkStrCertPinC
/// **The UTF-8 certificates' gate** (task #657), run at the declaration that
/// stores `String`, in the environment before it: the certificates'
/// environment, then the variant loop.
pub fn check_str_cert_pin(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    pins: &Vec<INatOpPinSet>,
    fe: &IFEnv,
) -> Result<(), CheckError> {
    match str_cert_env_guard(pers, st, fe) {
        Err(e) => Err(e),
        Ok(false) => fail(CheckError::NotImplemented(code_points(&M_STR_ENV))),
        Ok(true) => match str_cert_stmts(pers, st) {
            Err(e) => Err(e),
            Ok(stmts) => check_str_cert_loop(pers, st, mode, fe, &stmts, pins),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// `String.ofByteArray ⟨⟨bs⟩⟩ h`, the statements' right-hand sides.
pub fn of_ba(pers: &PersTier, st: &mut AState, bs: &EIdx, h: &EIdx) -> Result<EIdx, CheckError> {
    match pin_string_of_byte_array(st) {
        Err(e) => Err(e),
        Ok(ob) => match byte_array_of_list(pers, st, bs) {
            Err(e) => Err(e),
            Ok(ba) => nat_ap2(pers, st, &ob, &ba, h),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// `Eq.{1} String a b`.
pub fn eq_str(pers: &PersTier, st: &mut AState, a: &EIdx, b: &EIdx) -> Result<EIdx, CheckError> {
    match pin_string(st) {
        Err(e) => Err(e),
        Ok(sn) => match const_e(pers, st, &sn) {
            Err(e) => Err(e),
            Ok(sty) => eq_at1(pers, st, &sty, a, b),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// The comparands the cited `let` block opens with: `c := fvar 0 : Char`, its
/// code point `n := charCode c`, `l := fvar 1 : List Char`, `t := fvar 2 :
/// List UInt8`, `List UInt8`, `valid t`, and `heq := String.ofList l =
/// String.ofByteArray ⟨⟨t⟩⟩ h'` (`h' := fvar 3 : valid t`).
pub struct OfListCtx {
    pub char_ty: EIdx,
    pub list_char: EIdx,
    pub list_u8: EIdx,
    pub c: EIdx,
    pub n: EIdx,
    pub l: EIdx,
    pub t: EIdx,
    pub valid_t: EIdx,
    pub heq: EIdx,
}

/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// The `let` prefix of `of_list_cert_stmts`, over the term `ofl` standing for
/// `String.ofList`.
pub fn of_list_ctx(pers: &PersTier, st: &mut AState, ofl: &EIdx) -> Result<OfListCtx, CheckError> {
    match pin_char(st) {
        Err(e) => Err(e),
        Ok(chn) => match const_e(pers, st, &chn) {
            Err(e) => Err(e),
            Ok(char_ty) => match intern_e_fvar(pers, st, 0, char_ty.dup2()) {
                Err(e) => Err(e),
                Ok(c) => match char_code(pers, st, &c) {
                    Err(e) => Err(e),
                    Ok(n) => match list_char_ty(pers, st) {
                        Err(e) => Err(e),
                        Ok(list_char) => match intern_e_fvar(pers, st, 1, list_char.dup2()) {
                            Err(e) => Err(e),
                            Ok(l) => match list_u8_ty(pers, st) {
                                Err(e) => Err(e),
                                Ok(list_u8) => match intern_e_fvar(pers, st, 2, list_u8.dup2()) {
                                    Err(e) => Err(e),
                                    Ok(t) => of_list_ctx_rest(pers, st, ofl, char_ty, list_char, list_u8, c, n, l, t),
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// The prefix's last two: `valid t` and `heq`.
pub fn of_list_ctx_rest(
    pers: &PersTier,
    st: &mut AState,
    ofl: &EIdx,
    char_ty: EIdx,
    list_char: EIdx,
    list_u8: EIdx,
    c: EIdx,
    n: EIdx,
    l: EIdx,
    t: EIdx,
) -> Result<OfListCtx, CheckError> {
    match utf8_valid(pers, st, &t) {
        Err(e) => Err(e),
        Ok(valid_t) => match intern_e_fvar(pers, st, 3, valid_t.dup2()) {
            Err(e) => Err(e),
            Ok(h1) => match intern_e_app(pers, st, ofl.dup2(), l.dup2()) {
                Err(e) => Err(e),
                Ok(ol) => match of_ba(pers, st, &t, &h1) {
                    Err(e) => Err(e),
                    Ok(rhs) => match eq_str(pers, st, &ol, &rhs) {
                        Err(e) => Err(e),
                        Ok(heq) => Ok(OfListCtx { char_ty, list_char, list_u8, c, n, l, t, valid_t, heq }),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// **The pinned `String.ofList` certificate statements**, over the term `ofl`
/// standing for `String.ofList`: per certificate its binders' types (binder `i`
/// is `fvar i`) and its conclusion.  The empty list's, then one per UTF-8 range
/// (`of_list_step`).
pub fn of_list_cert_stmts(pers: &PersTier, st: &mut AState, ofl: &EIdx) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    match of_list_ctx(pers, st, ofl) {
        Err(e) => Err(e),
        Ok(cx) => match byte_list_nil(pers, st) {
            Err(e) => Err(e),
            Ok(nil_e) => match utf8_valid(pers, st, &nil_e) {
                Err(e) => Err(e),
                Ok(vnil) => match intern_e_fvar(pers, st, 0, vnil.dup2()) {
                    Err(e) => Err(e),
                    Ok(h0) => match of_ba(pers, st, &nil_e, &h0) {
                        Err(e) => Err(e),
                        Ok(rhs) => match pin_list_nil(st) {
                            Err(e) => Err(e),
                            Ok(lnn) => match const_e_zero(pers, st, &lnn) {
                                Err(e) => Err(e),
                                Ok(lnc) => match intern_e_app(pers, st, lnc, cx.char_ty.dup2()) {
                                    Err(e) => Err(e),
                                    Ok(nil_c) => match intern_e_app(pers, st, ofl.dup2(), nil_c) {
                                        Err(e) => Err(e),
                                        Ok(lhs) => match eq_str(pers, st, &lhs, &rhs) {
                                            Err(e) => Err(e),
                                            Ok(c0) => {
                                                let mut tys: Vec<EIdx> = Vec::new();
                                                tys.push(vnil);
                                                let mut out: Vec<(Vec<EIdx>, EIdx)> = Vec::new();
                                                out.push((tys, c0));
                                                of_list_steps(pers, st, ofl, &cx, out)
                                            }
                                        },
                                    },
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// The five range statements, a loop over `utf8_ranges` of the code point.
pub fn of_list_steps(
    pers: &PersTier,
    st: &mut AState,
    ofl: &EIdx,
    cx: &OfListCtx,
    out: Vec<(Vec<EIdx>, EIdx)>,
) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    match utf8_ranges(pers, st, &cx.n) {
        Err(e) => Err(e),
        Ok(rs) => {
            let mut out: Vec<(Vec<EIdx>, EIdx)> = out;
            let mut i: usize = 0;
            loop {
                if i >= rs.len() {
                    return Ok(out);
                }
                match of_list_step(pers, st, ofl, cx, &rs[i].0, &rs[i].1) {
                    Err(e) => return Err(e),
                    Ok(s) => out.push(s),
                }
                i = i + 1;
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:575-622 ofListCertStmts
/// The cited `step hyps bs`: `bt := bs ++ t`, `h := fvar (5 + hyps.length) :
/// valid bt`; the binders `[Char, List Char, List UInt8, valid t, heq] ++
/// hyps ++ [valid bt]` and the conclusion `String.ofList (c :: l) =
/// String.ofByteArray ⟨⟨bt⟩⟩ h`.
pub fn of_list_step(
    pers: &PersTier,
    st: &mut AState,
    ofl: &EIdx,
    cx: &OfListCtx,
    hyps: &Vec<EIdx>,
    bs: &Vec<EIdx>,
) -> Result<(Vec<EIdx>, EIdx), CheckError> {
    match bytes_onto(pers, st, bs, &cx.t) {
        Err(e) => Err(e),
        Ok(bt) => match utf8_valid(pers, st, &bt) {
            Err(e) => Err(e),
            Ok(vbt) => match intern_e_fvar(pers, st, 5 + (hyps.len() as u64), vbt.dup2()) {
                Err(e) => Err(e),
                Ok(h) => match of_ba(pers, st, &bt, &h) {
                    Err(e) => Err(e),
                    Ok(rhs) => match pin_list_cons(st) {
                        Err(e) => Err(e),
                        Ok(lcn) => match const_e_zero(pers, st, &lcn) {
                            Err(e) => Err(e),
                            Ok(lcc) => match intern_e_app(pers, st, lcc, cx.char_ty.dup2()) {
                                Err(e) => Err(e),
                                Ok(f1) => match intern_e_app(pers, st, f1, cx.c.dup2()) {
                                    Err(e) => Err(e),
                                    Ok(f2) => match intern_e_app(pers, st, f2, cx.l.dup2()) {
                                        Err(e) => Err(e),
                                        Ok(cl) => match intern_e_app(pers, st, ofl.dup2(), cl) {
                                            Err(e) => Err(e),
                                            Ok(lhs) => match eq_str(pers, st, &lhs, &rhs) {
                                                Err(e) => Err(e),
                                                Ok(concl) => {
                                                    let mut tys: Vec<EIdx> = Vec::new();
                                                    tys.push(cx.char_ty.dup2());
                                                    tys.push(cx.list_char.dup2());
                                                    tys.push(cx.list_u8.dup2());
                                                    tys.push(cx.valid_t.dup2());
                                                    tys.push(cx.heq.dup2());
                                                    let mut tys = append_eidx(tys, hyps);
                                                    tys.push(vbt);
                                                    Ok((tys, concl))
                                                }
                                            },
                                        },
                                    },
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:624-638 charOfNatCertStmts
/// **The pinned `Char.ofNat` certificate statements**, over the term `ofn`
/// standing for `Char.ofNat`: `∀ n, Nat.ble n 55295 = true → charCode (ofn n)
/// = n` and `∀ n, Nat.ble 57344 n = true → Nat.ble n 1114111 = true →
/// charCode (ofn n) = n`.
pub fn char_of_nat_cert_stmts(pers: &PersTier, st: &mut AState, ofn: &EIdx) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(nn) => match const_e(pers, st, &nn) {
            Err(e) => Err(e),
            Ok(nat_ty) => match intern_e_fvar(pers, st, 0, nat_ty.dup2()) {
                Err(e) => Err(e),
                Ok(n) => match intern_e_app(pers, st, ofn.dup2(), n.dup2()) {
                    Err(e) => Err(e),
                    Ok(on) => match char_code(pers, st, &on) {
                        Err(e) => Err(e),
                        Ok(cc) => match eq_at1(pers, st, &nat_ty, &cc, &n) {
                            Err(e) => Err(e),
                            Ok(concl) => match utf8_leq(pers, st, &n, 55295) {
                                Err(e) => Err(e),
                                Ok(h1) => match utf8_geq(pers, st, &n, 57344) {
                                    Err(e) => Err(e),
                                    Ok(h2) => match utf8_leq(pers, st, &n, 1114111) {
                                        Err(e) => Err(e),
                                        Ok(h3) => {
                                            let mut t1: Vec<EIdx> = Vec::new();
                                            t1.push(nat_ty.dup2());
                                            t1.push(h1);
                                            let mut t2: Vec<EIdx> = Vec::new();
                                            t2.push(nat_ty);
                                            t2.push(h2);
                                            t2.push(h3);
                                            let mut out: Vec<(Vec<EIdx>, EIdx)> = Vec::new();
                                            out.push((t1, concl.dup2()));
                                            out.push((t2, concl));
                                            Ok(out)
                                        }
                                    },
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:640-643 ofListCertStmtsAt
/// The statements at the definition of `c` (`String.ofList` or `Char.ofNat`),
/// whose value `v` stands for it.
pub fn of_list_cert_stmts_at(pers: &PersTier, st: &mut AState, c: &NIdx, v: &EIdx) -> Result<Vec<(Vec<EIdx>, EIdx)>, CheckError> {
    match pin_string_of_list(st) {
        Err(e) => Err(e),
        Ok(sl) => {
            if c.eq2(&sl) {
                of_list_cert_stmts(pers, st, v)
            } else {
                char_of_nat_cert_stmts(pers, st, v)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:645-647 ofListProofsOf
/// A variant's proofs of `c`'s certificates.
pub fn of_list_proofs_of<'a>(ps: &'a INatOpPinSet, is_of_list: bool) -> &'a Vec<EIdx> {
    if is_of_list {
        &ps.of_list_proofs
    } else {
        &ps.char_of_nat_proofs
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:649-651 ofListTypePinsOf
/// A variant's type pins of `c`'s certificates.
pub fn of_list_type_pins_of<'a>(ps: &'a INatOpPinSet, is_of_list: bool) -> &'a Vec<(NIdx, EIdx)> {
    if is_of_list {
        &ps.of_list_type_pins
    } else {
        &ps.char_of_nat_type_pins
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:653-656 teleApplied
/// A proof applied to its statement's binders, `fvar i` carrying the binder
/// `i`'s type: the cited recursion over the list as a loop.
pub fn tele_applied(pers: &PersTier, st: &mut AState, e: &EIdx, tys: &Vec<EIdx>) -> Result<EIdx, CheckError> {
    let mut acc: EIdx = e.dup2();
    let mut i: usize = 0;
    loop {
        if i >= tys.len() {
            return Ok(acc);
        }
        match intern_e_fvar(pers, st, i as u64, tys[i].dup2()) {
            Err(er) => return Err(er),
            Ok(f) => match intern_e_app(pers, st, acc, f) {
                Err(er) => return Err(er),
                Ok(a) => acc = a,
            },
        }
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:664-675 checkTeleCerts
/// con-leche: ConLeche/Kernel/DeclCheck.lean:431-441 checkTeleCertsF
/// con-leche: ConLeche/Cached/ParsedC.lean:297-306 checkTeleCertsC
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_tele_certs_refines, then delete this line
/// Check telescope certificates: per certificate, the proof applied to its
/// binders, its type inferred and compared with the pinned conclusion by
/// definitional equality, at the depth of its binders.  Lists of different
/// lengths are `false`.
pub fn check_tele_certs(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    stmts: &Vec<(Vec<EIdx>, EIdx)>,
    proofs: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    let mut i: usize = 0;
    loop {
        if i >= stmts.len() && i >= proofs.len() {
            return Ok(true);
        }
        if i >= stmts.len() || i >= proofs.len() {
            return Ok(false);
        }
        match lit_cert_guard(pers, st, fe, &stmts[i].0, &stmts[i].1, &proofs[i]) {
            Err(e) => return Err(e),
            Ok(false) => return Ok(false),
            Ok(true) => {
                let d: u64 = stmts[i].0.len() as u64;
                match tele_applied(pers, st, &proofs[i], &stmts[i].0) {
                    Err(e) => return Err(e),
                    Ok(a) => match infer_type_core(pers, st, mode, fe, CHECK_FUEL, d, &a) {
                        Err(e) => return Err(e),
                        Ok(tp) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, d, &tp, &stmts[i].1) {
                            Err(e) => return Err(e),
                            Ok(false) => return Ok(false),
                            Ok(true) => {}
                        },
                    },
                }
            }
        }
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:677-679 ofListProofsAt
/// con-leche: ConLeche/Cached/ParsedC.lean:331-346 checkOfListLoopC
/// A variant's proofs of `c`'s certificates at the definition of `c` (value
/// `v`): each with `c` replaced by `v` (`subst_const_all`).  Run once per
/// variant, as the cached tier's loop does (`sps`), and fed to both the guard
/// and the check.
pub fn of_list_proofs_at(
    pers: &PersTier,
    st: &mut AState,
    proofs: &Vec<EIdx>,
    c: &NIdx,
    v: &EIdx,
) -> Result<Vec<EIdx>, CheckError> {
    let mut out: Vec<EIdx> = Vec::new();
    let mut i: usize = 0;
    loop {
        if i >= proofs.len() {
            return Ok(out);
        }
        match subst_const_all(pers, st, c, v, CORE_WALK_FUEL, &proofs[i]) {
            Err(e) => return Err(e),
            Ok(p) => out.push(p),
        }
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:681-691 checkOfListCertsAt
/// con-leche: ConLeche/Kernel/DeclCheck.lean:443-452 checkOfListCertsAtF
/// con-leche: ConLeche/Cached/ParsedC.lean:308-317 checkOfListCertsAtC
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_of_list_certs_at_refines, then delete this line
/// One variant's attempt at `c`'s certificates, at the substituted proofs
/// `sps`: its type pins, for `String.ofList` the stored `List.utf8Encode`
/// against its pin, its proofs.
pub fn check_of_list_certs_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    is_of_list: bool,
    stmts: &Vec<(Vec<EIdx>, EIdx)>,
    ps: &INatOpPinSet,
    sps: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    match check_type_pins(pers, st, mode, fe, of_list_type_pins_of(ps, is_of_list), 0) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => {
            if is_of_list {
                match utf8_encode_stored(pers, st, fe) {
                    Err(e) => Err(e),
                    Ok(ue) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 0, &ue, &ps.of_list_pin) {
                        Err(e) => Err(e),
                        Ok(false) => Ok(false),
                        Ok(true) => check_tele_certs(pers, st, mode, fe, stmts, sps),
                    },
                }
            } else {
                check_tele_certs(pers, st, mode, fe, stmts, sps)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:693-703 ofListPinGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:454-464 ofListPinGuardF
/// con-leche: ConLeche/Cached/ParsedC.lean:319-329 ofListPinGuardC
/// A variant's ground guard for `c`'s certificates, at the substituted proofs
/// `sps`: the certificates' guards (`zip`ped), the type pins', for
/// `String.ofList` its pin's.
pub fn of_list_pin_guard(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    is_of_list: bool,
    stmts: &Vec<(Vec<EIdx>, EIdx)>,
    ps: &INatOpPinSet,
    sps: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    let mut i: usize = 0;
    loop {
        if i >= stmts.len() || i >= sps.len() {
            break;
        }
        match lit_cert_guard(pers, st, fe, &stmts[i].0, &stmts[i].1, &sps[i]) {
            Err(e) => return Err(e),
            Ok(false) => return Ok(false),
            Ok(true) => {}
        }
        i = i + 1;
    }
    match type_pins_guard(pers, st, fe, of_list_type_pins_of(ps, is_of_list), 0) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => {
            if is_of_list {
                ground_guards(pers, st, fe, &ps.of_list_pin)
            } else {
                Ok(true)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:705-720 checkOfListLoop
/// con-leche: ConLeche/Kernel/DeclCheck.lean:466-480 checkOfListLoopF
/// con-leche: ConLeche/Cached/ParsedC.lean:331-346 checkOfListLoopC
/// **The variant loop of `c`'s certificates**: per variant its proofs
/// substituted once (the cached tier's `sps`), the first variant whose guards
/// pass and whose certificates check; none is a decline.  Deviation (as
/// `check_div_mod_pin_loop`): the message is the cited one's fixed part,
/// naming `c`, without the per-variant reasons.
pub fn check_of_list_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    v: &EIdx,
    is_of_list: bool,
    stmts: &Vec<(Vec<EIdx>, EIdx)>,
    pins: &Vec<INatOpPinSet>,
) -> Result<(), CheckError> {
    let mut i: usize = 0;
    loop {
        if i >= pins.len() {
            if is_of_list {
                return fail(CheckError::NotImplemented(code_points(&M_OFLIST_NO_VARIANT)));
            } else {
                return fail(CheckError::NotImplemented(code_points(&M_CHAROFNAT_NO_VARIANT)));
            }
        }
        match of_list_proofs_at(pers, st, of_list_proofs_of(&pins[i], is_of_list), c, v) {
            Err(e) => return Err(e),
            Ok(sps) => match of_list_pin_guard(pers, st, fe, is_of_list, stmts, &pins[i], &sps) {
                Err(e) => return Err(e),
                Ok(false) => {}
                Ok(true) => match check_of_list_certs_at(pers, st, mode, fe, is_of_list, stmts, &pins[i], &sps) {
                    Err(e) => return Err(e),
                    Ok(true) => return Ok(()),
                    Ok(false) => {}
                },
            },
        }
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:722-726 charOfNatEnvGuard
/// The cited name list `[natBleName, eqName, boolName, boolTrueName]`.
pub fn char_of_nat_env_names(st: &mut AState) -> Result<Vec<NIdx>, CheckError> {
    match nat_ble_name(st) {
        Err(e) => Err(e),
        Ok(a) => match pin_eq(st) {
            Err(e) => Err(e),
            Ok(b) => match bool_name(st) {
                Err(e) => Err(e),
                Ok(c) => match bool_true_name(st) {
                    Err(e) => Err(e),
                    Ok(d) => {
                        let mut out: Vec<NIdx> = Vec::new();
                        out.push(a);
                        out.push(b);
                        out.push(c);
                        out.push(d);
                        Ok(out)
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:722-726 charOfNatEnvGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:482-485 charOfNatEnvGuardF
/// The constants `Char.ofNat`'s certificate statements read beyond the code
/// point's projections: the `Nat` literal's support, `Nat.ble`, the pinned
/// `Eq`, `Bool` and `Bool.true`.
pub fn char_of_nat_env_guard(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match nat_lit_supported(pers, st, fe) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match char_of_nat_env_names(st) {
            Err(e) => Err(e),
            Ok(ns) => Ok(names_stored(pers, fe, &ns)),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:728-737 ofListEnvOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:487-492 ofListEnvOkF
/// **What `c`'s certificates need**, in the environment `fe` before its
/// definition: `Char : Type` and the code point's projections
/// (`char_tower_ok`); `c` stored at its type, a level-free definition (`ok2`,
/// read at `fe2` by the caller); for `String.ofList`, `String` the literal's
/// structure and the UTF-8 certificates' constants, for `Char.ofNat` its
/// statements'.  The cited `&&` chain, short-circuiting.
pub fn of_list_env_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    is_of_list: bool,
    ok2: bool,
) -> Result<bool, CheckError> {
    match pin_char(st) {
        Err(e) => Err(e),
        Ok(ch) => match char_ty_ok(st, ifenv_find(pers, fe, &ch)) {
            Err(e) => Err(e),
            Ok(false) => Ok(false),
            Ok(true) => match char_tower_ok(pers, st, fe) {
                Err(e) => Err(e),
                Ok(false) => Ok(false),
                Ok(true) => {
                    if !ok2 {
                        Ok(false)
                    } else if is_of_list {
                        match str_table_ok(pers, st, fe) {
                            Err(e) => Err(e),
                            Ok(false) => Ok(false),
                            Ok(true) => str_cert_env_guard(pers, st, fe),
                        }
                    } else {
                        char_of_nat_env_guard(pers, st, fe)
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:739-744 ofListBytesEq
/// `String.ofList`'s bytes are `List.utf8Encode`'s, at an open list `l` (`fvar
/// 0 : List Char`): `(v l).toByteArray` (field 0 of `String`) against
/// `List.utf8Encode l`.
pub fn of_list_bytes_eq(pers: &PersTier, st: &mut AState, v: &EIdx) -> Result<(EIdx, EIdx), CheckError> {
    match list_char_ty(pers, st) {
        Err(e) => Err(e),
        Ok(lct) => match intern_e_fvar(pers, st, 0, lct) {
            Err(e) => Err(e),
            Ok(l) => match intern_e_app(pers, st, v.dup2(), l.dup2()) {
                Err(e) => Err(e),
                Ok(vl) => match pin_string(st) {
                    Err(e) => Err(e),
                    Ok(sn) => match intern_e_proj(pers, st, sn, 0, vl) {
                        Err(e) => Err(e),
                        Ok(lhs) => match pin_list_utf8_encode(st) {
                            Err(e) => Err(e),
                            Ok(ue) => match nat_ap1(pers, st, &ue, &l) {
                                Err(e) => Err(e),
                                Ok(rhs) => Ok((lhs, rhs)),
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:746-762 checkOfListGate
/// con-leche: ConLeche/Kernel/DeclCheck.lean:494-507 checkOfListGateF
/// con-leche: ConLeche/Cached/ParsedC.lean:348-361 checkOfListGateC
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_of_list_gate_refines, then delete this line
/// **The old string-literal rule's gate at a definition** (task #662): at the
/// definition of `String.ofList` or `Char.ofNat`, its certificates at its
/// stored value, in the environment `fe` before it; what they need absent, the
/// value nonstandard, or no variant's certificates checking is a decline.
/// Any other name passes.
///
/// Deviation (as `check_structural_nat_pin`): the cited `fe2` is `fe.overlay
/// [ci]`, pushed in place for its two reads (`c`'s stored type and value) and
/// popped before the reads at `fe`.
pub fn check_of_list_gate(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    pins: &Vec<INatOpPinSet>,
    fe: &mut IFEnv,
    ci: &IConstantInfo,
    c: &NIdx,
) -> Result<(), CheckError> {
    match of_list_gate_names(st) {
        Err(e) => Err(e),
        Ok(gs) => {
            if !nidx_vec_contains(&gs, c) {
                Ok(())
            } else {
                match pin_string_of_list(st) {
                    Err(e) => Err(e),
                    Ok(sl) => {
                        let is_of_list: bool = c.eq2(&sl);
                        let nl: bool = fe.nat_lit;
                        let s_l: bool = fe.str_lit;
                        let prev: Option<u64> = ifenv_push_temp(pers, fe, i_constant_info_dup(ci));
                        let at_fe2: Result<(bool, Option<EIdx>), CheckError> =
                            check_of_list_gate_at_fe2(pers, st, fe, c, is_of_list);
                        ifenv_pop_temp(fe, c, prev);
                        ifenv_set_flags(fe, nl, s_l);
                        match at_fe2 {
                            Err(e) => Err(e),
                            Ok((ok2, value2)) => {
                                check_of_list_gate_at(pers, st, mode, pins, fe, c, is_of_list, ok2, value2)
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:746-762 checkOfListGate
/// con-leche: ConLeche/Kernel/DeclCheck.lean:494-507 checkOfListGateF
/// The two reads at `fe2`: `c` stored at its type, a level-free definition
/// (`stringOfListOk`/`charOfNatOk`), and its stored value.
pub fn check_of_list_gate_at_fe2(
    pers: &PersTier,
    st: &mut AState,
    fe2: &IFEnv,
    c: &NIdx,
    is_of_list: bool,
) -> Result<(bool, Option<EIdx>), CheckError> {
    let r: Result<bool, CheckError> = if is_of_list {
        string_of_list_ok(pers, st, ifenv_find(pers, fe2, c))
    } else {
        char_of_nat_ok(pers, st, ifenv_find(pers, fe2, c))
    };
    match r {
        Err(e) => Err(e),
        Ok(ok2) => Ok((ok2, defn_value(pers, fe2, c))),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:746-762 checkOfListGate
/// con-leche: ConLeche/Kernel/DeclCheck.lean:494-507 checkOfListGateF
/// con-leche: ConLeche/Cached/ParsedC.lean:348-361 checkOfListGateC
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_of_list_gate_at_refines, then delete this line
/// The gate past the reads at `fe2`: the environment (`of_list_env_ok`), the
/// stored value, for `String.ofList` its bytes (`of_list_bytes_eq`, at depth
/// 1), then the variant loop.
pub fn check_of_list_gate_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    pins: &Vec<INatOpPinSet>,
    fe: &IFEnv,
    c: &NIdx,
    is_of_list: bool,
    ok2: bool,
    value2: Option<EIdx>,
) -> Result<(), CheckError> {
    match of_list_env_ok(pers, st, fe, is_of_list, ok2) {
        Err(e) => Err(e),
        Ok(false) => {
            if is_of_list {
                fail(CheckError::NotImplemented(code_points(&M_OFLIST_ENV)))
            } else {
                fail(CheckError::NotImplemented(code_points(&M_CHAROFNAT_ENV)))
            }
        }
        Ok(true) => match value2 {
            None => fail(CheckError::Internal(code_points(&M_OFLIST_NOT_STORED))),
            Some(v) => {
                let bytes_ok: Result<bool, CheckError> = if is_of_list {
                    match of_list_bytes_eq(pers, st, &v) {
                        Err(e) => Err(e),
                        Ok((lhs, rhs)) => is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 1, &lhs, &rhs),
                    }
                } else {
                    Ok(true)
                };
                match bytes_ok {
                    Err(e) => Err(e),
                    Ok(false) => fail(CheckError::NotImplemented(code_points(&M_OFLIST_NONSTD))),
                    Ok(true) => match of_list_cert_stmts_at(pers, st, c, &v) {
                        Err(e) => Err(e),
                        Ok(stmts) => check_of_list_loop(pers, st, mode, fe, c, &v, is_of_list, &stmts, pins),
                    },
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:764-768 strTableError
/// What the declaration storing `String` reports when `String` is not the
/// structure a string literal is a value of (`str_table_ok`).
pub fn str_table_error() -> CheckError {
    CheckError::NotImplemented(code_points(&M_STR_TABLE))
}

/// con-leche: ConLeche/Kernel/Checker.lean:770-796 checkDivModPin
/// con-leche: ConLeche/Kernel/DeclCheck.lean:538-548 checkDivModPinF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1454-1471 checkDivModPin` — the
/// pin-certified operations' gate: the environment guards and the stored value
/// at `fe2`, the environment with the definition, then the variant loop at
/// `fe`, the one without it.  The variant list is its parameter (con-leche's
/// task #304).
///
/// Deviation: the cited `fe2` is `fe.overlay [ci]` (`checkDeclC`'s argument),
/// passed as `ci`: the port pushes it in place for the two reads at `fe2` and
/// pops it before the loop (`ifenv_push_temp`/`ifenv_pop_temp`, the port's
/// overlay), since `IFEnv` has no cheap copy.
pub fn check_div_mod_pin(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    pins: &Vec<INatOpPinSet>,
    fe: &mut IFEnv,
    ci: &IConstantInfo,
    c: &NIdx,
) -> Result<(), CheckError> {
    let nl: bool = fe.nat_lit;
    let sl: bool = fe.str_lit;
    let prev: Option<u64> = ifenv_push_temp(pers, fe, i_constant_info_dup(ci));
    let at_fe2: Result<EIdx, CheckError> = check_div_mod_pin_at_fe2(pers, st, fe, c);
    ifenv_pop_temp(fe, c, prev);
    ifenv_set_flags(fe, nl, sl);
    match at_fe2 {
        Err(e) => Err(e),
        Ok(value2) => check_div_mod_pin_loop(pers, st, mode, fe, c, &value2, pins, 0),
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:770-796 checkDivModPin
/// con-leche: ConLeche/Kernel/DeclCheck.lean:538-548 checkDivModPinF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1454-1471 checkDivModPin` — the two reads
/// at `fe2`: `divModEnvGuardF fe2 c`, then the stored definition's value.
pub fn check_div_mod_pin_at_fe2(
    pers: &PersTier,
    st: &mut AState,
    fe2: &IFEnv,
    c: &NIdx,
) -> Result<EIdx, CheckError> {
    match div_mod_env_guard(pers, st, fe2, c) {
        Err(e) => Err(e),
        Ok(g) => {
            if !g {
                fail(CheckError::NotImplemented(code_points(&M_DIVMOD_ENV)))
            } else {
                match defn_value(pers, fe2, c) {
                    None => fail(CheckError::Internal(code_points(&M_DIVMOD_NOT_STORED))),
                    Some(value2) => Ok(value2),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:770-796 checkDivModPin
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1454-1471 checkDivModPin` — the
/// twin's `match fe2.find? c with | some (.defnInfo _ value' _)`: the stored
/// definition's value, COPIED before the state is taken mutably (task #14's
/// rule).
pub fn defn_value(pers: &PersTier, fe: &IFEnv, c: &NIdx) -> Option<EIdx> {
    match ifenv_find(pers, fe, c) {
        Some(IConstantInfo::DefnInfo(_, v, _)) => Some(v.dup2()),
        _ => None,
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:798-833 checkReducePin
/// con-leche: ConLeche/Kernel/DeclCheck.lean:550-569 checkReducePinF
/// con-leche: ConLeche/Cached/ParsedC.lean:369-387 checkReducePinC
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_reduce_pin_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1500-1520 checkReducePin` — the
/// `Lean.reduceNat`/`Lean.reduceBool` gate, after the ordinary opaque check:
/// the stored constant carries the pinned type (at `fe2`, the environment with
/// it), the witness value is definitionally equal to the build-time pin, and
/// the *identity certificate* `value x ≡ x` over an opened `fvar` at the element
/// type holds (at `fe`).
///
/// Deviation: as `check_div_mod_pin`, `fe2` is `fe.overlay [ci]`, pushed in
/// place for its one read and popped.
pub fn check_reduce_pin(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &mut IFEnv,
    ci: &IConstantInfo,
    c: &NIdx,
    value: &EIdx,
) -> Result<(), CheckError> {
    let nl: bool = fe.nat_lit;
    let sl: bool = fe.str_lit;
    let prev: Option<u64> = ifenv_push_temp(pers, fe, i_constant_info_dup(ci));
    let stored: Result<bool, CheckError> = reduce_stored_ok(pers, st, fe, c);
    ifenv_pop_temp(fe, c, prev);
    ifenv_set_flags(fe, nl, sl);
    match stored {
        Err(e) => Err(e),
        Ok(s) => {
            if !s {
                fail(CheckError::NotImplemented(code_points(&M_REDUCE_DECL)))
            } else {
                check_reduce_pin_pre(pers, st, mode, fe, c, value)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:798-833 checkReducePin
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1500-1520 checkReducePin` — the
/// body at `fe`, the environment without the opaque: the element guard, the pin's own syntactic
/// guards, the definitional comparison of the witness against the pin, and the
/// identity certificate.
pub fn check_reduce_pin_pre(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    value: &EIdx,
) -> Result<(), CheckError> {
    match reduce_elem_ok(pers, st, fe, c) {
        Err(e) => Err(e),
        Ok(el) => {
            if !el {
                fail(CheckError::NotImplemented(code_points(&M_REDUCE_DECL)))
            } else {
                match reduce_pin_guard(pers, st, fe, c) {
                    Err(e) => Err(e),
                    Ok(g) => {
                        if !g {
                            fail(CheckError::NotImplemented(code_points(
                                &M_REDUCE_PIN_ABSENT,
                            )))
                        } else {
                            check_reduce_pin_value(pers, st, mode, fe, c, value)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:798-833 checkReducePin
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1500-1520 checkReducePin` — the
/// witness and the pin, compared.
pub fn check_reduce_pin_value(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    value: &EIdx,
) -> Result<(), CheckError> {
    match reduce_decl_pin(pers, st, c) {
        Err(e) => Err(e),
        Ok(pin_a) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 0, value, &pin_a) {
            Err(e) => Err(e),
            Ok(ok_pin) => {
                if ok_pin {
                    check_reduce_identity(pers, st, mode, fe, c, value)
                } else {
                    fail(CheckError::NotImplemented(code_points(&M_REDUCE_SPELLING)))
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:798-833 checkReducePin
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1500-1520 checkReducePin` — the
/// identity certificate: `valA x ≡ x` at depth 1 over `reduceCertVar`.
pub fn check_reduce_identity(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    val_a: &EIdx,
) -> Result<(), CheckError> {
    match reduce_cert_var(pers, st, c) {
        Err(e) => Err(e),
        Ok(x) => match intern_e_app(pers, st, val_a.dup2(), x.dup2()) {
            Err(e) => Err(e),
            Ok(ax) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 1, &ax, &x) {
                Err(e) => Err(e),
                Ok(ok) => {
                    if ok {
                        Ok(())
                    } else {
                        fail(CheckError::Internal(code_points(&M_REDUCE_NOT_ID)))
                    }
                }
            },
        },
    }
}

// ---------------------------------------------------------------------------
// The structural-`Nat` recurrence certification (`DeclCheck.lean:566-587`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Checker.lean:103-112 certifyEqs
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1524-1534 certifyEqs` —
/// certify a list of recurrence equations by definitional equality at depth
/// `d` (the equations' variables are `fvar 0` … `fvar (d - 1)`: two for the
/// structural `Nat` operations, three for the byte array operations).
pub fn certify_eqs(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    d: u64,
    eqs: &Vec<(EIdx, EIdx)>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= eqs.len() {
        Ok(true)
    } else {
        match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, d, &eqs[i].0, &eqs[i].1) {
            Err(e) => Err(e),
            Ok(ok) => {
                if ok {
                    certify_eqs(pers, st, mode, fe, d, eqs, i + 1)
                } else {
                    Ok(false)
                }
            }
        }
    }
}

/// con-leche: none — `(natOpEquations 0 c).map fun eq => (substConst0 …, substConst0 …)`
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1536-1544 substConst0Pairs` — an
/// explicit list recursion.
pub fn subst_const0_pairs(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    r: &EIdx,
    eqs: &Vec<(EIdx, EIdx)>,
    i: usize,
    out: Vec<(EIdx, EIdx)>,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    if i >= eqs.len() {
        Ok(out)
    } else {
        match subst_const0(pers, st, n, r, CORE_WALK_FUEL, &eqs[i].0) {
            Err(e) => Err(e),
            Ok(a) => match subst_const0(pers, st, n, r, CORE_WALK_FUEL, &eqs[i].1) {
                Err(e) => Err(e),
                Ok(b) => {
                    let mut out2 = out;
                    out2.push((a, b));
                    subst_const0_pairs(pers, st, n, r, eqs, i + 1, out2)
                }
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp
/// con-leche: ConLeche/Kernel/DeclCheck.lean:335-346 checkByteOpF
/// **A certified byte array operation's install check** (lean4#16917), in the
/// environment `fe` before it is stored and `fe2` after: the support constants
/// its recurrences read stored with their pinned types (`byte_op_guard`), the
/// operation's own type pinned (`byte_op_stored_ok`), the projections its
/// recurrences read the expected ones in `fe` (`byte_op_tower_ok`), and its
/// recurrences (`byte_op_equations`, three variables) holding by definitional
/// equality in `fe` with its self-references replaced by its value.  A
/// nonstandard definition is declined.
///
/// Deviation (as `check_structural_nat_pin`): the cited `fe2` is `fe.overlay
/// [ci]`, pushed in place for the reads at `fe2` and popped before the reads at
/// `fe`; the tower test, a pure read of `fe`, runs after the two at `fe2` it
/// follows in the cited `&&`.
pub fn check_byte_op(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &mut IFEnv,
    ci: &IConstantInfo,
    c: &NIdx,
) -> Result<(), CheckError> {
    let nl: bool = fe.nat_lit;
    let sl: bool = fe.str_lit;
    let prev: Option<u64> = ifenv_push_temp(pers, fe, i_constant_info_dup(ci));
    let at_fe2: Result<Option<EIdx>, CheckError> = check_byte_op_at_fe2(pers, st, fe, c);
    ifenv_pop_temp(fe, c, prev);
    ifenv_set_flags(fe, nl, sl);
    match at_fe2 {
        Err(e) => Err(e),
        Ok(None) => byte_op_env_fail(st, c),
        Ok(Some(value2)) => match byte_op_tower_ok(pers, st, fe, c) {
            Err(e) => Err(e),
            Ok(false) => byte_op_env_fail(st, c),
            Ok(true) => check_byte_op_eqs(pers, st, mode, fe, c, &value2),
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp
/// con-leche: ConLeche/Kernel/DeclCheck.lean:335-346 checkByteOpF
/// The reads at `fe2`: `byte_op_guard` and `byte_op_stored_ok`, then the
/// stored value (`None`: a guard failed, the decline).  A stored definition is
/// what `byte_op_stored_ok` passed, so the value is there; the cited
/// `byte array operation not stored` is the internal error otherwise.
pub fn check_byte_op_at_fe2(
    pers: &PersTier,
    st: &mut AState,
    fe2: &IFEnv,
    c: &NIdx,
) -> Result<Option<EIdx>, CheckError> {
    match byte_op_guard(pers, st, fe2, c) {
        Err(e) => Err(e),
        Ok(false) => Ok(None),
        Ok(true) => match byte_op_stored_ok(pers, st, fe2, c) {
            Err(e) => Err(e),
            Ok(false) => Ok(None),
            Ok(true) => match defn_value(pers, fe2, c) {
                None => fail(CheckError::Internal(code_points(&M_BYTE_NOT_STORED))),
                Some(v) => Ok(Some(v)),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp
/// The decline of a byte array operation's environment, naming the operation
/// as the cited message does (`({c})`, one of the three `byteOpNames`).
pub fn byte_op_env_fail(st: &AState, c: &NIdx) -> Result<(), CheckError> {
    match byte_array_size_name(st) {
        Err(e) => Err(e),
        Ok(sz) => match byte_array_get_as_nat_name(st) {
            Err(e) => Err(e),
            Ok(gt) => {
                if c.eq2(&sz) {
                    fail(CheckError::NotImplemented(code_points(&M_NONSTD_BYTE_ENV_SIZE)))
                } else if c.eq2(&gt) {
                    fail(CheckError::NotImplemented(code_points(&M_NONSTD_BYTE_ENV_GET)))
                } else {
                    fail(CheckError::NotImplemented(code_points(&M_NONSTD_BYTE_ENV_OFNAT)))
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:114-130 checkByteOp
/// con-leche: ConLeche/Kernel/DeclCheck.lean:335-346 checkByteOpF
/// The recurrences, substituted with the stored value, certified at `fe` at
/// depth 3 (`certify_eqs`); a failure is the decline naming the operation.
pub fn check_byte_op_eqs(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    c: &NIdx,
    value2: &EIdx,
) -> Result<(), CheckError> {
    match byte_op_equations(pers, st, 0, c) {
        Err(e) => Err(e),
        Ok(eqs) => match subst_const0_pairs(pers, st, c, value2, &eqs, 0, Vec::new()) {
            Err(e) => Err(e),
            Ok(seqs) => match certify_eqs(pers, st, mode, fe, 3, &seqs, 0) {
                Err(e) => Err(e),
                Ok(true) => Ok(()),
                Ok(false) => match byte_array_size_name(st) {
                    Err(e) => Err(e),
                    Ok(sz) => match byte_array_get_as_nat_name(st) {
                        Err(e) => Err(e),
                        Ok(gt) => {
                            if c.eq2(&sz) {
                                fail(CheckError::NotImplemented(code_points(&M_NONSTD_BYTE_SIZE)))
                            } else if c.eq2(&gt) {
                                fail(CheckError::NotImplemented(code_points(&M_NONSTD_BYTE_GET)))
                            } else {
                                fail(CheckError::NotImplemented(code_points(&M_NONSTD_BYTE_OFNAT)))
                            }
                        }
                    },
                },
            },
        },
    }
}

// ---------------------------------------------------------------------------
// The three value kinds' full checks
// ---------------------------------------------------------------------------

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"loose bound variable in value"`, as code points.
pub const M_LOOSE_VALUE: [u32; 29] = [
    108, 111, 111, 115, 101, 32, 98, 111, 117, 110, 100, 32, 118, 97, 114, 105, 97, 98, 108, 101, 32, 105, 110, 32, 118, 97, 108, 117, 101,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unexpected free variable in value"`, as code points.
pub const M_FVAR_VALUE: [u32; 33] = [
    117, 110, 101, 120, 112, 101, 99, 116, 101, 100, 32, 102, 114, 101, 101, 32, 118, 97, 114, 105, 97, 98, 108, 101, 32, 105, 110, 32, 118, 97, 108, 117, 101,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"undeclared universe parameter in value"`, as code points.
pub const M_UNDECL_VALUE: [u32; 38] = [
    117, 110, 100, 101, 99, 108, 97, 114, 101, 100, 32, 117, 110, 105, 118, 101, 114, 115, 101, 32, 112, 97, 114, 97, 109, 101, 116, 101, 114, 32, 105, 110, 32, 118, 97, 108, 117, 101,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"type of theorem is not a proposition"`, as code points.
pub const M_THM_NOT_PROP: [u32; 36] = [
    116, 121, 112, 101, 32, 111, 102, 32, 116, 104, 101, 111, 114, 101, 109, 32, 105, 115, 32, 110, 111, 116, 32, 97, 32, 112, 114, 111, 112, 111, 115, 105, 116, 105, 111, 110,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"type mismatch in definition"`, as code points.
pub const M_TYPE_MISMATCH_DEFN: [u32; 27] = [
    116, 121, 112, 101, 32, 109, 105, 115, 109, 97, 116, 99, 104, 32, 105, 110, 32, 100, 101, 102, 105, 110, 105, 116, 105, 111, 110,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"type mismatch in theorem"`, as code points.
pub const M_TYPE_MISMATCH_THM: [u32; 24] = [
    116, 121, 112, 101, 32, 109, 105, 115, 109, 97, 116, 99, 104, 32, 105, 110, 32, 116, 104, 101, 111, 114, 101, 109,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"type mismatch in opaque"`, as code points.
pub const M_TYPE_MISMATCH_OPAQUE: [u32; 23] = [
    116, 121, 112, 101, 32, 109, 105, 115, 109, 97, 116, 99, 104, 32, 105, 110, 32, 111, 112, 97, 113, 117, 101,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"quotient soundness axiom mismatch"`, as code points.
pub const M_QUOT_SOUND_MISMATCH: [u32; 33] = [
    113, 117, 111, 116, 105, 101, 110, 116, 32, 115, 111, 117, 110, 100, 110, 101, 115, 115, 32, 97, 120, 105, 111, 109, 32, 109, 105, 115, 109, 97, 116, 99, 104,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"quotient declaration mismatch"`, as code points.
pub const M_QUOT_DECL_MISMATCH: [u32; 29] = [
    113, 117, 111, 116, 105, 101, 110, 116, 32, 100, 101, 99, 108, 97, 114, 97, 116, 105, 111, 110, 32, 109, 105, 115, 109, 97, 116, 99, 104,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"quotient declaration before what it needs"`, as code points.
pub const M_QUOT_PREDS: [u32; 41] = [
    113, 117, 111, 116, 105, 101, 110, 116, 32, 100, 101, 99, 108, 97, 114, 97, 116, 105, 111, 110, 32, 98, 101, 102, 111, 114, 101, 32, 119, 104, 97, 116, 32, 105, 116, 32, 110, 101, 101, 100, 115,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"Quot.sound's equation is at another universe than the stored Quot's type"`, as code points.
pub const M_QUOT_FORM: [u32; 72] = [
    81, 117, 111, 116, 46, 115, 111, 117, 110, 100, 39, 115, 32, 101, 113, 117, 97, 116, 105, 111, 110, 32, 105, 115, 32, 97, 116, 32, 97, 110, 111, 116, 104, 101, 114, 32, 117, 110, 105, 118, 101, 114, 115, 101, 32, 116, 104, 97, 110, 32, 116, 104, 101, 32, 115, 116, 111, 114, 101, 100, 32, 81, 117, 111, 116, 39, 115, 32, 116, 121, 112, 101,
];

/// con-leche: ConLeche/Kernel/Checker.lean:30-47 checkDefnVal
/// con-leche: ConLeche/Kernel/Checker.lean:49-78 checkThmVal
/// con-leche: ConLeche/Kernel/Checker.lean:80-102 checkOpaqueVal
/// con-leche: ConLeche/Cached/ParsedC.lean:37-54 checkDefnValCI
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::value_guards_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1622-1638 valueGuards` — the value's
/// syntactic guards the three value checks spell alike (no loose bound
/// variable, no free variable, declared universe parameters, resolving
/// constants), spelled once here.
pub fn value_guards(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
    value: &EIdx,
) -> Result<(), CheckError> {
    match loose_bvars_bounded_fast(pers, st, CORE_WALK_FUEL, 0, value) {
        Err(e) => Err(e),
        Ok(b) => {
            if !b {
                fail(CheckError::Invalid(code_points(&M_LOOSE_VALUE)))
            } else {
                match has_fvar_fast(pers, st, CORE_WALK_FUEL, value) {
                    Err(e) => Err(e),
                    Ok(f) => {
                        if f {
                            fail(CheckError::Invalid(code_points(&M_FVAR_VALUE)))
                        } else {
                            value_guards_tail(pers, st, fe, cv, value)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:30-47 checkDefnVal
/// con-leche: ConLeche/Kernel/Checker.lean:49-78 checkThmVal
/// con-leche: ConLeche/Kernel/Checker.lean:80-102 checkOpaqueVal
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1622-1638 valueGuards` — the two guards
/// past the scope tests: the level-parameter and the resolution guard (else
/// `unresolvedConstsErrorL`'s verdict).
pub fn value_guards_tail(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    cv: &IConstantVal,
    value: &EIdx,
) -> Result<(), CheckError> {
    match all_level_params_defined(pers, st, &cv.level_params, value) {
        Err(e) => Err(e),
        Ok(d) => {
            if !d {
                fail(CheckError::Invalid(code_points(&M_UNDECL_VALUE)))
            } else {
                match consts_resolve_f_fast(pers, st, fe, value) {
                    Err(e) => Err(e),
                    Ok(r) => {
                        if !r {
                            match crate::arena::monad::read_name(pers, st, &cv.name) {
                                Err(e) => Err(e),
                                Ok(n) => {
                                    let w: Vec<u32> = crate::frontend::text::cat(
                                        code_points(&crate::arena::checker_base::M_W_VALUE_OF),
                                        &crate::kernel::name::render(&n),
                                    );
                                    unresolved_consts_fail(pers, st, fe, &w, value)
                                }
                            }
                        } else {
                            Ok(())
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:30-47 checkDefnVal
/// con-leche: ConLeche/Cached/ParsedC.lean:37-54 checkDefnValCI
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_defn_val_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1640-1653 checkDefnVal` — check a `def`
/// declaration's value against its checked constant, returning the record to
/// install, unpushed (the cached twin's shape: the caller certifies the pinned
/// operations against the environment with and without it, then pushes).  The
/// reducibility hint is stored untouched: it steers only the lazy delta
/// unfolding order, never a verdict.
pub fn check_defn_val(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    cv: &IConstantVal,
    value: &EIdx,
    hint: &ReducibilityHint,
) -> Result<IConstantInfo, CheckError> {
    match value_guards(pers, st, fe, cv, value) {
        Err(e) => Err(e),
        Ok(()) => match infer_type_core(pers, st, mode, fe, CHECK_FUEL, 0, value) {
            Err(e) => Err(e),
            Ok(vtype) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 0, &vtype, &cv.ty) {
                Err(e) => Err(e),
                Ok(ok) => {
                    if ok {
                        Ok(IConstantInfo::DefnInfo(
                            crate::arena::env::i_constant_val_dup(cv),
                            value.dup2(),
                            crate::kernel::env::reducibility_hint_dup(hint),
                        ))
                    } else {
                        fail(CheckError::Invalid(code_points(&M_TYPE_MISMATCH_DEFN)))
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:49-78 checkThmVal
/// con-leche: ConLeche/Cached/ParsedC.lean:56-76 checkThmValCI
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_thm_val_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1655-1673 checkThmVal` — check a
/// `theorem` declaration's value against its checked constant (whose type must
/// additionally be a proposition), returning the record to install, unpushed.
/// **A theorem is stored by its statement only** (`thmInfo` carries no value):
/// the checked value is a realizability witness, checked and then discarded.
pub fn check_thm_val(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    cv: &IConstantVal,
    value: &EIdx,
) -> Result<IConstantInfo, CheckError> {
    match infer_type_core(pers, st, mode, fe, CHECK_FUEL, 0, &cv.ty) {
        Err(e) => Err(e),
        Ok(stype) => match ensure_sort_core(pers, st, mode, fe, CHECK_FUEL, 0, &stype) {
            Err(e) => Err(e),
            Ok(u) => match zero_level(st) {
                Err(e) => Err(e),
                Ok(z) => match lvl_eq(pers, st, &u, &z) {
                    Err(e) => Err(e),
                    Ok(is_prop) => {
                        if is_prop {
                            check_thm_val_witness(pers, st, mode, fe, cv, value)
                        } else {
                            fail(CheckError::Invalid(code_points(&M_THM_NOT_PROP)))
                        }
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:49-78 checkThmVal
/// con-leche: ConLeche/Cached/ParsedC.lean:56-76 checkThmValCI
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_thm_val_witness_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1655-1673 checkThmVal` — the witness
/// half: the value's guards, its inferred type against the statement, and the
/// record `.thmInfo cv` — the statement only.
pub fn check_thm_val_witness(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    cv: &IConstantVal,
    value: &EIdx,
) -> Result<IConstantInfo, CheckError> {
    match value_guards(pers, st, fe, cv, value) {
        Err(e) => Err(e),
        Ok(()) => match infer_type_core(pers, st, mode, fe, CHECK_FUEL, 0, value) {
            Err(e) => Err(e),
            Ok(vtype) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 0, &vtype, &cv.ty) {
                Err(e) => Err(e),
                Ok(ok) => {
                    if ok {
                        Ok(IConstantInfo::ThmInfo(crate::arena::env::i_constant_val_dup(cv)))
                    } else {
                        fail(CheckError::Invalid(code_points(&M_TYPE_MISMATCH_THM)))
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:80-102 checkOpaqueVal
/// con-leche: ConLeche/Cached/ParsedC.lean:78-94 checkOpaqueValCI
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove decl_check::check_opaque_val_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1675-1687 checkOpaqueVal` — check an
/// `opaque` declaration's value against its checked constant: exactly the
/// theorem check without the is-a-proposition requirement, returning the record
/// to install, unpushed.  It is an `axiomInfo` — the checked value is a
/// realizability witness, consumed by the model extension and then discarded.
pub fn check_opaque_val(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    cv: &IConstantVal,
    value: &EIdx,
) -> Result<IConstantInfo, CheckError> {
    match value_guards(pers, st, fe, cv, value) {
        Err(e) => Err(e),
        Ok(()) => match infer_type_core(pers, st, mode, fe, CHECK_FUEL, 0, value) {
            Err(e) => Err(e),
            Ok(vtype) => match is_def_eq_core(pers, st, mode, fe, CHECK_FUEL, 0, &vtype, &cv.ty) {
                Err(e) => Err(e),
                Ok(ok) => {
                    if ok {
                        Ok(IConstantInfo::AxiomInfo(crate::arena::env::i_constant_val_dup(cv)))
                    } else {
                        fail(CheckError::Invalid(code_points(&M_TYPE_MISMATCH_OPAQUE)))
                    }
                }
            },
        },
    }
}

// ---------------------------------------------------------------------------
// The pinned blocks and the quotient records
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Checker.lean:24-28 installBasisDecl
/// con-leche: ConLeche/Kernel/DeclCheck.lean:304-308 installBasisDeclF
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1691-1698 installBasisDecl` — install one
/// pinned basis declaration (duplicate-checked), returning the pushed index.
pub fn install_basis_decl(
    pers: &PersTier,
    fe: IFEnv,
    ci: IConstantInfo,
) -> Result<IFEnv, CheckError> {
    if ifenv_find(pers, &fe, &crate::arena::env::i_constant_info_name(&ci)).is_some() {
        fail(CheckError::Invalid(code_points(&M_DUP_DECL)))
    } else {
        Ok(ifenv_push(pers, fe, ci))
    }
}

/// con-leche: ConLeche/Kernel/Checker.lean:835-850 checkQuotRecord
/// con-leche: ConLeche/Cached/ParsedC.lean:96-106 checkQuotRecordC
/// Lean twin: `proof/ConRon/Arena/DeclCheck.lean:1700-1717 checkQuotRecord` — **a quotient
/// record's check and install**: compared with its slot's pin in either form,
/// the slots it needs stored, `Quot.sound` in the stored `Quot`'s form, and
/// installed at its own names in the form it declares.  A `quot` record that
/// matches neither form, or comes before the slots it needs, is rejected; a
/// `Quot.sound` that matches neither is declined (official accepts the
/// soundness axiom, an ordinary `axiom`, at any type).
pub fn check_quot_record(
    pers: &PersTier,
    st: &mut AState,
    fe: IFEnv,
    k: &QuotKind,
    cv: &IConstantVal,
) -> Result<IFEnv, CheckError> {
    match quot_pin_hit(pers, st, k, cv) {
        Err(e) => Err(e),
        Ok(false) => match k {
            QuotKind::Sound => fail(CheckError::NotImplemented(code_points(&M_QUOT_SOUND_MISMATCH))),
            _ => fail(CheckError::Invalid(code_points(&M_QUOT_DECL_MISMATCH))),
        },
        Ok(true) => match quot_preds_ok(pers, st, &fe, k) {
            Err(e) => Err(e),
            Ok(false) => fail(CheckError::Invalid(code_points(&M_QUOT_PREDS))),
            Ok(true) => match quot_form_ok(pers, st, &fe, k, cv) {
                Err(e) => Err(e),
                Ok(false) => fail(CheckError::Invalid(code_points(&M_QUOT_FORM))),
                Ok(true) => match quot_at(pers, st, k, cv) {
                    Err(e) => Err(e),
                    Ok(ci) => install_basis_decl(pers, fe, ci),
                },
            },
        },
    }
}
