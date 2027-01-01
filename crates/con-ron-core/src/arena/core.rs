//! `arena::core` — the checker core of (C), over handles.
//!
//! The Rust twin of `proof/ConRon/Arena/Core.lean`, which is
//! `ConLeche/Kernel/Core.lean` clause for clause over handles: the five bodies
//! (`whnf_core`, `whnf`, `infer`, `infer_io`, `defeq`; task #119 deleted the
//! sixth, `annotate`, with con-leche's task #342), the
//! helpers they call, the knot that ties them at fuel,
//! `ConLeche/Kernel/TypeChecker.lean`'s seven fueled entry points, and the
//! per-declaration bracket.
//!
//! ## The six systematic deviations are the twin's
//!
//! They are written out at the top of `Core.lean` and summarised in
//! DESIGN.md's task #97c section; nothing here adds to them.  In one line
//! each: `env : Env` is `fe : &IFEnv` (one environment type, so every
//! `…Of`/`…F` pair of con-leche declarations collapses into one twin); every
//! structural match on a term is a `view` and every walk takes an explicit
//! fuel; reserved names are INTERNED and compared by handle; levels are read
//! back and only the VERDICT is cached; there is ONE knot, the memoized one;
//! and the memo probes are inline in the knot's slots, so the bodies stay
//! pure of memo logic.
//!
//! ## The two deviations this module adds, both forced by §3.4
//!
//! 1. **`r : CoreFnsA` is `(lane, fuel)`.**  The twin's knot is a *record of
//!    functions* passed to every body; §3.4 forbids closures, and a record of
//!    function fields is what `con_ron_core::cached::core_c` already refuses
//!    to port ("§3.1 ties the knot with a mutually recursive block of plain
//!    functions, so there is no record whose `infer` field can be rebound").
//!    So the knot is six plain mutually recursive functions — `knot_whnf_core`
//!    and its five siblings — and the *identity of the record* is the one
//!    thing a body still has to be told, because the arena has two knots:
//!    `coreKnot` (LANE_FULL, memoized) and `coreKnotIO` (LANE_IO,
//!    `arena::core_io`, no memo; con-leche's gated knot `coreKnotGated` went
//!    with the modeled route).  It is told as a `lane: u32`, threaded
//!    beside `mode` through every function whose twin takes `r`.  That is
//!    defunctionalization of the twin's one higher-order argument, and it is
//!    the same move §3.4 asks for at `kernel::expr_ops::rename_consts`'
//!    `f : Name → Name` (its `NameToName` bound).  The official kernel's
//!    `m_eager_reduce` flag travels the same way, `eager: bool` right after
//!    `mode`: con-leche's knot captures it in the record (`pureFns mode eager`), and
//!    with no record every body that reaches a slot passes it on.
//!
//!    `CoreFnsA.ioView` — `{ r with infer := r.inferIO }`, the *one* place
//!    the record is rebound — is the extra `io: bool` of `infer_body_io`,
//!    exactly as `con_ron_core::cached::core_c::infer_at_i` spells it ("this
//!    function *is* the `ioView` substitution in the port").  No other body
//!    or helper calls `r.infer`, so no other one carries it.
//! 2. **The loops' steps RETURN their continuation** (task #119, con-leche
//!    task #342 R2).  con-leche's `whnfCoreStep`/`whnfStep` return a
//!    `WhnfStep` (`.done e` / `.cont e`) to a loop that iterates in constant
//!    stack; the port's `whnf_core_loop` and `whnf_loop` are real `loop`s
//!    (DESIGN.md §3.4) over `WhnfStep`, because Rust has no
//!    guaranteed tail call and a recursive loop would grow the native stack per
//!    step — the very overflow R2 removed.  (The two lazy-delta loops,
//!    `lazyDeltaReduction` and `lazyDeltaProjReduction`, recurse on their
//!    budget directly and so do their ports.)
//!
//! `coreKnot`'s `wrap : CoreFnsA → CoreFnsA` parameter is dropped: `pureFnsA`
//! is `coreKnot mode fe id` and `id` is its only instantiation in the whole
//! twin.
//!
//! ## Three smaller shapes worth naming
//!
//! * **`defeqBody` and `lazyDeltaStep` are several functions here**
//!   (`defeq_body` → `defeq_ctor_right`/`defeq_ctor_left`; `defeq_lazy` →
//!   `defeq_after_whnf` → `defeq_after_lazy`;
//!   `lazy_delta_step` → `lazy_delta_side`/`lazy_delta_both` →
//!   `lazy_delta_one`/`lazy_delta_unfold_both`): inlined, each would nest
//!   twenty deep.  Every cited clause is still in the twin's order; the split
//!   points are the twin's own `let`- and `match`-boundaries, and a mirrored
//!   pair of arms (the two one-sided δ branches) is one function with a
//!   `flipped` flag.
//! * **The twin's `match ← view a, ← view b` is `match (va, vb)`**, arm for
//!   arm in the twin's order, with `defeqStuck`'s two `(lit, app)` arms merged
//!   into one (`defeq_str_app`) that dispatches on the literal's kind — the
//!   scrutinee pair is fixed, so merging two arms that differ only in the
//!   side the literal is on changes nothing.
//! * **Messages are `con_ron_core`'s**, code point for code point, with the
//!   twin's interpolation dropped (DESIGN.md §3.1: message strings need not
//!   match a theorem, and matching the *shipping port's* is what lets the
//!   differential test compare whole outcomes including error text).

use crate::arena::core_state::{
    eidx_pair, lidx_pair,
    lsidx_pair, nls_key, nlsn_key, nnls_key, EIdxPair, LIdxPair, LsIdxPair, ModeMemos, NLsKey, NLsNKey, NNLsKey,
    spec_key, SpecRec,
};
use crate::arena::loop_spec::{
    clamp_to, close_lams, ctor_params, enter_body, enter_loop, is_marker, known_as, mark_entry, mark_stored, push_bvars, fold_projs, get_spec, has_fired, has_specs, hyp_ctor, inst_rev_range_at, is_open, is_pending_lit_op, leave_body, lit_ops_ok,
    major_pos, mark_fired, mark_hyps, mentions_spec, mk_app_range, mk_projs, rule_c_probe, rule_c_set,
    rule_nat_var, set_eidx, spec_at, spec_ix_probe, spec_num, spec_rule_body, specialisable, specialise, unspec,
    BodySave,
};
use crate::arena::env;
use crate::arena::env::{
    IConstantInfo, IConstantVal, IDeclaration, IFEnv, IIndCaps, IProjEntry, IProjTable, IRecRule, IRecRuleFire,
};
use crate::arena::expr_ops::{
    abstract1_fast, abstract_range_fast, cons_eidx, drop_args, fold_prefix_fast, get_app_args, get_app_fn,
    eidx_copy_upto, has_fvar_fast, instantiate1_fast, instantiate_list_fast, instantiate_rev_range, lam_body, lams_upto, inst_lp_fast, inst_spine, binder_pair,
    leaf_guard, loose_bvars_bounded_fast, mk_app_n, mk_app_n_from, pi_result,
    snoc_eidx_of,
    instantiate_lift_fast, take_eidx, take_eidx_n, wscoped_b_fast,
};
use crate::arena::handle::{
    EIdx, LIdx, LsIdx, NIdx, ETAG_APP, ETAG_BVAR, ETAG_CONST, ETAG_FORALL_E, ETAG_FVAR, ETAG_LAM,
    ETAG_LET_E,
    ETAG_LIT, ETAG_PROJ, ETAG_SORT,
};
use crate::arena::monad::{
    AState, fail, fail_dangling_e, fail_dangling_ls, intern_e_app, intern_e_bvar, intern_e_const, intern_e_forall_e, intern_e_fvar, intern_e_lam, intern_e_let_e, intern_e_lit, intern_e_proj, intern_e_sort, intern_l_node, intern_level, intern_ls_node, read_level_m, read_levels_m, read_name_m, read_names_m, view, view_app, view_bind, view_bvar, view_const, view_const_name, view_lit, view_ls, view_ls_len, view_proj, view_sort,
};
use crate::arena::prop_read::{is_proof_fast, not_proof_fast, num_args, peel_pis};
use crate::arena::store::{ENodeView, LNodeView};
use crate::arena::pins::{pin_reserved, pin_bool, pin_bool_false, pin_bool_true, pin_char, pin_eager_reduce, pin_char_of_nat, pin_empty_levels, pin_list, pin_list_cons, pin_list_nil, pin_nat, pin_nat_add, pin_nat_beq, pin_nat_ble, pin_nat_div, pin_nat_gcd, pin_nat_land, pin_nat_lor, pin_nat_mod, pin_nat_mul, pin_nat_pow, pin_nat_pred, pin_nat_shift_left, pin_nat_shift_right, pin_nat_sub, pin_nat_succ, pin_nat_xor, pin_nat_zero, pin_sorry_ax, pin_sort_one, pin_string, pin_string_of_list, pin_string_of_byte_array, pin_byte_array, pin_byte_array_is_valid_utf8, pin_byte_array_mk, pin_array, pin_array_mk, pin_uint8, pin_uint8_of_nat, pin_bit_vec, pin_fin, pin_uint32, pin_byte_array_size, pin_byte_array_get_as_nat, pin_zero_level, max_nat_size};
use crate::kernel::core_types::{code_points, CheckError};
use crate::kernel::env::{verified_checks, CheckMode, ReducibilityHint};
use crate::kernel::expr;
use crate::kernel::expr::Literal;
use crate::kernel::expr_ops::sub_nat;
use crate::kernel::level;
use crate::kernel::level::Level;
use crate::kernel::name::Name;
use crate::kernel::prop_when;
use crate::kernel::prop_when::PropWhen;
use crate::arena::expr_ops;
use crate::arena::monad::{eidx_nat_key, EIdxNat};
use crate::ron::hashmap2::HashMap2 as HashMap;
use crate::ron::hashmap::{Dup, Eq2};
use crate::ron::nat;
use crate::ron::nat::Nat;
use crate::ron::ptr;
use crate::ron::ptr::P;
use std::vec::Vec;
use crate::arena::store::PersTier;

// ---------------------------------------------------------------------------
// The messages of this module's declines
// ---------------------------------------------------------------------------

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: resolveProjs"`, as code points.
pub const M_FUEL_RESOLVE_PROJS: [u32; 28] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 114, 101, 115,
    111, 108, 118, 101, 80, 114, 111, 106, 115,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"loopIota: the prefix is longer than the spine"`, as code points.
pub const M_LOOP_PREFIX: [u32; 45] = [
    108, 111, 111, 112, 73, 111, 116, 97, 58, 32, 116, 104, 101, 32, 112, 114, 101, 102, 105,
    120, 32, 105, 115, 32, 108, 111, 110, 103, 101, 114, 32, 116, 104, 97, 110, 32, 116, 104,
    101, 32, 115, 112, 105, 110, 101,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: getAppSpine"`, as code points.
pub const M_FUEL_WHNF_SPINE: [u32; 27] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 103, 101,
    116, 65, 112, 112, 83, 112, 105, 110, 101
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: constsResolve"`, as code points.
pub const M_FUEL_CONSTS_RESOLVE: [u32; 29] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 99, 111,
    110, 115, 116, 115, 82, 101, 115, 111, 108, 118, 101
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: substConst0"`, as code points.
pub const M_FUEL_SUBST_CONST0: [u32; 27] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 115, 117,
    98, 115, 116, 67, 111, 110, 115, 116, 48
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: substConstAll"`, as code points.
pub const M_FUEL_SUBST_CONST_ALL: [u32; 29] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 115, 117,
    98, 115, 116, 67, 111, 110, 115, 116, 65, 108, 108
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"use of the sorryAx axiom"`, as code points.
pub const M_SORRY: [u32; 24] = [
    117, 115, 101, 32, 111, 102, 32, 116, 104, 101, 32, 115, 111, 114, 114, 121, 65, 120,
    32, 97, 120, 105, 111, 109
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"unknown constant"`, as code points.
pub const M_UNKNOWN_CONST: [u32; 16] = [
    117, 110, 107, 110, 111, 119, 110, 32, 99, 111, 110, 115, 116, 97, 110, 116
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"whnf beyond the supported fragment"`, as code points.
pub const M_BVAR_WHNF: [u32; 34] = [
    119, 104, 110, 102, 32, 98, 101, 121, 111, 110, 100, 32, 116, 104, 101, 32, 115, 117,
    112, 112, 111, 114, 116, 101, 100, 32, 102, 114, 97, 103, 109, 101, 110, 116
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: whnfCore loop"`, as code points.
pub const M_FUEL_WHNF_CORE_LOOP: [u32; 29] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 119, 104, 110,
    102, 67, 111, 114, 101, 32, 108, 111, 111, 112,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: whnf loop"`, as code points.
pub const M_FUEL_WHNF_LOOP: [u32; 25] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 119, 104,
    110, 102, 32, 108, 111, 111, 112
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"expected a sort"`, as code points.
pub const M_SORT: [u32; 15] = [
    101, 120, 112, 101, 99, 116, 101, 100, 32, 97, 32, 115, 111, 114, 116
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"application type mismatch"`, as code points.
pub const M_APP_MISMATCH: [u32; 25] = [
    97, 112, 112, 108, 105, 99, 97, 116, 105, 111, 110, 32, 116, 121, 112, 101, 32, 109,
    105, 115, 109, 97, 116, 99, 104
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"function expected"`, as code points.
pub const M_FN: [u32; 17] = [
    102, 117, 110, 99, 116, 105, 111, 110, 32, 101, 120, 112, 101, 99, 116, 101, 100
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"incorrect number of universe levels"`, as code points.
pub const M_LEVELS: [u32; 35] = [
    105, 110, 99, 111, 114, 114, 101, 99, 116, 32, 110, 117, 109, 98, 101, 114, 32, 111,
    102, 32, 117, 110, 105, 118, 101, 114, 115, 101, 32, 108, 101, 118, 101, 108, 115
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"inferType beyond the supported fragment"`, as code points.
pub const M_BVAR_INFER: [u32; 39] = [
    105, 110, 102, 101, 114, 84, 121, 112, 101, 32, 98, 101, 121, 111, 110, 100, 32, 116,
    104, 101, 32, 115, 117, 112, 112, 111, 114, 116, 101, 100, 32, 102, 114, 97, 103, 109,
    101, 110, 116
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"projection without a native entry"`, as code points.
pub const M_NOENTRY: [u32; 33] = [
    112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 32, 119, 105, 116, 104, 111, 117, 116,
    32, 97, 32, 110, 97, 116, 105, 118, 101, 32, 101, 110, 116, 114, 121
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"projection from a structure whose type reaches no sort"`, as code points.
pub const M_PROJ_NO_SORT: [u32; 54] = [
    112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 32, 102, 114, 111, 109, 32, 97, 32, 115,
    116, 114, 117, 99, 116, 117, 114, 101, 32, 119, 104, 111, 115, 101, 32, 116, 121, 112, 101,
    32, 114, 101, 97, 99, 104, 101, 115, 32, 110, 111, 32, 115, 111, 114, 116
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"projection from a propositional structure must be a proposition"`, as code points.
pub const M_PROP: [u32; 63] = [
    112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 32, 102, 114, 111, 109, 32, 97, 32,
    112, 114, 111, 112, 111, 115, 105, 116, 105, 111, 110, 97, 108, 32, 115, 116, 114, 117,
    99, 116, 117, 114, 101, 32, 109, 117, 115, 116, 32, 98, 101, 32, 97, 32, 112, 114, 111,
    112, 111, 115, 105, 116, 105, 111, 110
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: defeq loop"`, as code points.
pub const M_FUEL_DEFEQ_LOOP: [u32; 26] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 100, 101,
    102, 101, 113, 32, 108, 111, 111, 112
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: lazy delta projection loop"`, as code points.
pub const M_FUEL_PROJ_LOOP: [u32; 42] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 108, 97, 122, 121, 32, 100, 101, 108, 116, 97, 32, 112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 32, 108, 111, 111, 112
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"free variable out of scope"`, as code points.
pub const M_FVAR: [u32; 26] = [
    102, 114, 101, 101, 32, 118, 97, 114, 105, 97, 98, 108, 101, 32, 111, 117, 116, 32,
    111, 102, 32, 115, 99, 111, 112, 101
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"Nat literal without the Nat basis declarations"`, as code points.
pub const M_NAT: [u32; 46] = [
    78, 97, 116, 32, 108, 105, 116, 101, 114, 97, 108, 32, 119, 105, 116, 104, 111, 117,
    116, 32, 116, 104, 101, 32, 78, 97, 116, 32, 98, 97, 115, 105, 115, 32, 100, 101, 99,
    108, 97, 114, 97, 116, 105, 111, 110, 115
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"string literals before the String support declarations"`, as code points.
pub const M_STR: [u32; 54] = [
    115, 116, 114, 105, 110, 103, 32, 108, 105, 116, 101, 114, 97, 108, 115, 32, 98, 101,
    102, 111, 114, 101, 32, 116, 104, 101, 32, 83, 116, 114, 105, 110, 103, 32, 115, 117,
    112, 112, 111, 114, 116, 32, 100, 101, 99, 108, 97, 114, 97, 116, 105, 111, 110, 115
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"byte array literals before the ByteArray support declarations, or with a ByteArray that is not the structure ByteArray.mk (data : Array UInt8)"`, as code points.
pub const M_BYTES: [u32; 142] = [
    98, 121, 116, 101, 32, 97, 114, 114, 97, 121, 32, 108, 105, 116, 101, 114, 97, 108, 115,
    32, 98, 101, 102, 111, 114, 101, 32, 116, 104, 101, 32, 66, 121, 116, 101, 65, 114, 114,
    97, 121, 32, 115, 117, 112, 112, 111, 114, 116, 32, 100, 101, 99, 108, 97, 114, 97, 116,
    105, 111, 110, 115, 44, 32, 111, 114, 32, 119, 105, 116, 104, 32, 97, 32, 66, 121, 116,
    101, 65, 114, 114, 97, 121, 32, 116, 104, 97, 116, 32, 105, 115, 32, 110, 111, 116, 32,
    116, 104, 101, 32, 115, 116, 114, 117, 99, 116, 117, 114, 101, 32, 66, 121, 116, 101,
    65, 114, 114, 97, 121, 46, 109, 107, 32, 40, 100, 97, 116, 97, 32, 58, 32, 65, 114, 114,
    97, 121, 32, 85, 73, 110, 116, 56, 41,
];

/// con-leche: ConLeche/Kernel/CoreDefs.lean:893-896 natNumeralTooBig
/// The port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3):
/// `"the kernel refused a `Nat` numeral because its size exceeds the maximum; raise it with --max-nat-size"`, as code points.
pub const M_NAT_NUMERAL_TOO_BIG: [u32; 101] = [
    116, 104, 101, 32, 107, 101, 114, 110, 101, 108, 32, 114, 101, 102, 117, 115, 101, 100,
    32, 97, 32, 96, 78, 97, 116, 96, 32, 110, 117, 109, 101, 114, 97, 108, 32, 98,
    101, 99, 97, 117, 115, 101, 32, 105, 116, 115, 32, 115, 105, 122, 101, 32, 101, 120,
    99, 101, 101, 100, 115, 32, 116, 104, 101, 32, 109, 97, 120, 105, 109, 117, 109, 59,
    32, 114, 97, 105, 115, 101, 32, 105, 116, 32, 119, 105, 116, 104, 32, 45, 45, 109,
    97, 120, 45, 110, 97, 116, 45, 115, 105, 122, 101
];

/// con-leche: ConLeche/Kernel/CoreDefs.lean:898-901 natCountTooBig
/// The port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3):
/// `"the kernel refused to evaluate `Nat.pow` because its second argument does not fit in a 32-bit unsigned integer"`, as code points.
pub const M_NAT_POW_COUNT: [u32; 110] = [
    116, 104, 101, 32, 107, 101, 114, 110, 101, 108, 32, 114, 101, 102, 117, 115, 101, 100,
    32, 116, 111, 32, 101, 118, 97, 108, 117, 97, 116, 101, 32, 96, 78, 97, 116, 46,
    112, 111, 119, 96, 32, 98, 101, 99, 97, 117, 115, 101, 32, 105, 116, 115, 32, 115,
    101, 99, 111, 110, 100, 32, 97, 114, 103, 117, 109, 101, 110, 116, 32, 100, 111, 101,
    115, 32, 110, 111, 116, 32, 102, 105, 116, 32, 105, 110, 32, 97, 32, 51, 50, 45,
    98, 105, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100, 32, 105, 110, 116, 101, 103,
    101, 114
];

/// con-leche: ConLeche/Kernel/CoreDefs.lean:898-901 natCountTooBig
/// The port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3):
/// `"the kernel refused to evaluate `Nat.shiftLeft` because its second argument does not fit in a 32-bit unsigned integer"`, as code points.
pub const M_NAT_SHIFT_COUNT: [u32; 116] = [
    116, 104, 101, 32, 107, 101, 114, 110, 101, 108, 32, 114, 101, 102, 117, 115, 101, 100,
    32, 116, 111, 32, 101, 118, 97, 108, 117, 97, 116, 101, 32, 96, 78, 97, 116, 46,
    115, 104, 105, 102, 116, 76, 101, 102, 116, 96, 32, 98, 101, 99, 97, 117, 115, 101,
    32, 105, 116, 115, 32, 115, 101, 99, 111, 110, 100, 32, 97, 114, 103, 117, 109, 101,
    110, 116, 32, 100, 111, 101, 115, 32, 110, 111, 116, 32, 102, 105, 116, 32, 105, 110,
    32, 97, 32, 51, 50, 45, 98, 105, 116, 32, 117, 110, 115, 105, 103, 110, 101, 100,
    32, 105, 110, 116, 101, 103, 101, 114
];

/// con-leche: ConLeche/Kernel/CoreDefs.lean:903-906 natPowTooBig
/// `"the kernel refused to evaluate `Nat.pow` because the result would exceed the maximum numeral size; raise it with --max-nat-size"`, as code points.
pub const M_NAT_POW_TOO_BIG: [u32; 127] = [
    116, 104, 101, 32, 107, 101, 114, 110, 101, 108, 32, 114, 101, 102, 117, 115, 101, 100,
    32, 116, 111, 32, 101, 118, 97, 108, 117, 97, 116, 101, 32, 96, 78, 97, 116, 46,
    112, 111, 119, 96, 32, 98, 101, 99, 97, 117, 115, 101, 32, 116, 104, 101, 32, 114,
    101, 115, 117, 108, 116, 32, 119, 111, 117, 108, 100, 32, 101, 120, 99, 101, 101, 100,
    32, 116, 104, 101, 32, 109, 97, 120, 105, 109, 117, 109, 32, 110, 117, 109, 101, 114,
    97, 108, 32, 115, 105, 122, 101, 59, 32, 114, 97, 105, 115, 101, 32, 105, 116, 32,
    119, 105, 116, 104, 32, 45, 45, 109, 97, 120, 45, 110, 97, 116, 45, 115, 105, 122,
    101
];


/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"let value type mismatch"`, as code points.
pub const M_LET_VALUE: [u32; 23] = [
    108, 101, 116, 32, 118, 97, 108, 117, 101, 32, 116, 121, 112, 101, 32, 109, 105, 115,
    109, 97, 116, 99, 104
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"invalid projection: the node names another structure"`, as code points.
pub const M_OTHER_STRUCT: [u32; 52] = [
    105, 110, 118, 97, 108, 105, 100, 32, 112, 114, 111, 106, 101, 99, 116, 105, 111, 110,
    58, 32, 116, 104, 101, 32, 110, 111, 100, 101, 32, 110, 97, 109, 101, 115, 32, 97, 110,
    111, 116, 104, 101, 114, 32, 115, 116, 114, 117, 99, 116, 117, 114, 101
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"projection parameter mismatch"`, as code points.
pub const M_PARAMS: [u32; 29] = [
    112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 32, 112, 97, 114, 97, 109, 101, 116,
    101, 114, 32, 109, 105, 115, 109, 97, 116, 99, 104
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"projection index out of range"`, as code points.
pub const M_RANGE: [u32; 29] = [
    112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 32, 105, 110, 100, 101, 120, 32, 111,
    117, 116, 32, 111, 102, 32, 114, 97, 110, 103, 101
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `projection on an indexed structure-like type`, as code points.
pub const M_INDEXED_PROJ: [u32; 44] = [
    112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 32, 111, 110, 32, 97, 110, 32, 105, 110, 100,
    101, 120, 101, 100, 32, 115, 116, 114, 117, 99, 116, 117, 114, 101, 45, 108, 105, 107, 101, 32,
    116, 121, 112, 101,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `invalid projection: not a structure-like type, or no such field`, as code points.
pub const M_INVALID_PROJ: [u32; 63] = [
    105, 110, 118, 97, 108, 105, 100, 32, 112, 114, 111, 106, 101, 99, 116, 105, 111, 110, 58, 32,
    110, 111, 116, 32, 97, 32, 115, 116, 114, 117, 99, 116, 117, 114, 101, 45, 108, 105, 107, 101,
    32, 116, 121, 112, 101, 44, 32, 111, 114, 32, 110, 111, 32, 115, 117, 99, 104, 32, 102, 105,
    101, 108, 100,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: whnfCore"`, as code points.
pub const M_FUEL_WHNF_CORE: [u32; 24] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 119, 104,
    110, 102, 67, 111, 114, 101
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: whnf"`, as code points.
pub const M_FUEL_WHNF: [u32; 20] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 119, 104,
    110, 102
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: infer"`, as code points.
pub const M_FUEL_INFER: [u32; 21] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 105, 110,
    102, 101, 114
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: defeq"`, as code points.
pub const M_FUEL_DEFEQ: [u32; 21] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 100, 101,
    102, 101, 113
];

// ---------------------------------------------------------------------------
// The lanes: the twin's `r : CoreFnsA`, defunctionalized (the module note)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/TypeChecker.lean:55-63 whnfCore
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — **the
/// executed knot**: the memoized one, `pureFnsA`'s (con-leche's knot is the
/// mutual block `whnfCore` … `isDefEqCore` heads).
pub const LANE_FULL: u32 = 0;

/// con-leche: ConLeche/Kernel/TypeChecker.lean:82-89 inferTypeIO
/// con-leche: ConLeche/Kernel/Core.lean:141-147 CoreFns.ioView
/// Lean twin: `proof/ConRon/Arena/CoreIO.lean:37-61 coreKnotIO` — the io knot
/// (the leaf lane): `infer` and `inferIO` are `inferBodyIO` tied to this knot,
/// unmemoized; every other slot is the full knot's.
pub const LANE_IO: u32 = 2;

// ---------------------------------------------------------------------------
// Fuel for the store walks (`Core.lean:74-86`)
// ---------------------------------------------------------------------------

/// con-leche: none — the fuel every store walk in this module runs at
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:34-36 coreWalkFuel`.  DESIGN.md §8.4
/// asks for fuel as an explicit `Nat`; the walks below are over the handle
/// DAG, so any bound above the store's node count is unreachable.
/// `4 000 000 000` is above the representable expression-node count (per
/// tier, 2^30 `app` nodes and 2^26 of each of the nine other constructors;
/// two tiers: 3 355 443 200) and below `2^63`, so it is one machine word.
pub const CORE_WALK_FUEL: u64 = 4000000000;

// ---------------------------------------------------------------------------
// Reserved names, interned (`Core.lean:88-130`)
// ---------------------------------------------------------------------------

/// con-leche: none — the empty universe-argument list, interned
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:57-59 emptyLevels` — `us ==
/// emptyLevels` is con-leche's pattern `.const _ []`.
///
/// **Task #97-P6-4a: read off `arena::pins`, not interned.**  The twin's
/// `internLs []` and this read hand back the same handle, because
/// `intern_reserved_pins` interned exactly this node at startup and `intern` is
/// idempotent on a hash-consed store.  `&AState`, not `&mut`: the state is
/// only read, which is what lets the callers below keep their borrow.
pub fn empty_levels(st: &AState) -> Result<LsIdx, CheckError> {
    pin_empty_levels(st)
}

/// con-leche: none — the level `0`, interned
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:100-102 zeroLevel` — the comparand of
/// every `Level.isEquiv u .zero` in this module.  Task #97-P6-4a: the pin.
pub fn zero_level(st: &AState) -> Result<LIdx, CheckError> {
    pin_zero_level(st)
}

/// con-leche: none — the expression `Sort 1`, interned
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:104-106 sortOne` — the pinned type
/// of `Nat`, `String`, `Char` and `Bool`.  Task #97-P6-4a: the pin, which
/// saves three interns (the level `0`, its successor and the `sort` node) on
/// every call.
pub fn sort_one(st: &AState) -> Result<EIdx, CheckError> {
    pin_sort_one(st)
}

/// con-leche: none — a level-monomorphic constant `.const n []`, interned
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:108-112 constE`.
pub fn const_e(pers: &PersTier, st: &mut AState, n: &NIdx) -> Result<EIdx, CheckError> {
    match empty_levels(st) {
        Err(e) => Err(e),
        Ok(us) => intern_e_const(pers, st, n.dup2(), us),
    }
}

// ---------------------------------------------------------------------------
// The level verdicts, cached (`Core.lean:132-176`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Level.lean:408-414 isEquiv
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:120-134 lvlEq?` — the verdict probe, as
/// its own function over a *shared* state borrow (task #97-P4a's rule, and
/// `con_ron_core::cached::core_c::whnf_core_probe`'s reason): the table's
/// borrow ends with the lookup, so the miss branch can take the state mutably
/// again.  Inlined, Aeneas cannot join the two arms' loan contexts ("Could
/// not match the contexts", `interp/Interp.ml:617`).
pub fn lvl_eq_probe(st: &AState, k: &LIdxPair) -> Option<bool> {
    match st.caches.lvl_eq_c.get(k) {
        Some(r) => Some(*r),
        None => None,
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:408-414 isEquiv
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:120-134 lvlEq?` — `Level.isEquiv`
/// at two level HANDLES, with the verdict cached on the pair.  The twin's
/// detach-before-update (lesson 14) has no Rust counterpart: `&mut` IS the
/// unique reference the detaching manufactures.
pub fn lvl_eq(
    pers: &PersTier,
    st: &mut AState,
    u: &LIdx,
    v: &LIdx,
) -> Result<bool, CheckError>  {
    let k: LIdxPair = lidx_pair(u, v);
    match lvl_eq_probe(st, &k) {
        Some(r) => Ok(r),
        None => match read_level_m(pers, st, u) {
            Err(e) => Err(e),
            Ok(lu) => match read_level_m(pers, st, v) {
                Err(e) => Err(e),
                Ok(lv) => {
                    let r: bool = level::is_equiv(&lu, &lv);
                    lvl_eq_set(st, k, r);
                    Ok(r)
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:408-414 isEquiv
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:120-134 lvlEq?` — the record half
/// of the probe.  No cap: con-leche's tables have none, and task #115
/// removed the port's (`arena::core_state`'s module note).
pub fn lvl_eq_set(st: &mut AState, k: LIdxPair, r: bool) {
    let _ = st.caches.lvl_eq_c.insert(k, r);
}

/// con-leche: ConLeche/Kernel/Level.lean:416-421 isEquivList
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:136-151 lvlsEq?` — the verdict probe, as
/// its own function over a *shared* state borrow (task #97-P4a's rule, and
/// `con_ron_core::cached::core_c::whnf_core_probe`'s reason): the table's
/// borrow ends with the lookup, so the miss branch can take the state mutably
/// again.  Inlined, Aeneas cannot join the two arms' loan contexts ("Could
/// not match the contexts", `interp/Interp.ml:617`).
pub fn lvls_eq_probe(st: &AState, k: &LsIdxPair) -> Option<bool> {
    match st.caches.lvls_eq_c.get(k) {
        Some(r) => Some(*r),
        None => None,
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:416-421 isEquivList
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:136-151 lvlsEq?` — pairwise
/// `Level.isEquiv` at two universe-argument LIST handles, cached on the pair.
pub fn lvls_eq(
    pers: &PersTier,
    st: &mut AState,
    us: &LsIdx,
    vs: &LsIdx,
) -> Result<bool, CheckError>  {
    let k: LsIdxPair = lsidx_pair(us, vs);
    match lvls_eq_probe(st, &k) {
        Some(r) => Ok(r),
        None => match read_levels_m(pers, st, us) {
            Err(e) => Err(e),
            Ok(lu) => match read_levels_m(pers, st, vs) {
                Err(e) => Err(e),
                Ok(lv) => {
                    let r: bool = level::is_equiv_list(&lu, &lv);
                    lvls_eq_set(st, k, r);
                    Ok(r)
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:416-421 isEquivList
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:136-151 lvlsEq?` — the record half.
pub fn lvls_eq_set(st: &mut AState, k: LsIdxPair, r: bool) {
    let _ = st.caches.lvls_eq_c.insert(k, r);
}

// ---------------------------------------------------------------------------
// The lazy instantiated-constant caches (`Core.lean:178-235`)
// ---------------------------------------------------------------------------

/// con-leche: none — DESIGN.md §8.3's instantiated-constant cache
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:161-174 constTyAt` — the probe, as its own
/// function over a *shared* state borrow (see `lvl_eq_probe`).
pub fn const_ty_probe(st: &AState, k: &NLsKey) -> Option<EIdx> {
    match st.caches.const_ty_c.get(k) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: none — DESIGN.md §8.3's instantiated-constant cache, `constTyAt`
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:161-174 constTyAt` — a stored
/// constant's TYPE at a universe instantiation, memoized on `(name, levels)`.
/// The key is never the instantiated term, which is the point: the
/// instantiation is what the cache avoids computing.
pub fn const_ty_at(
    pers: &PersTier,
    st: &mut AState,
    cv: &IConstantVal,
    us: &LsIdx,
) -> Result<EIdx, CheckError> {
    let k: NLsKey = nls_key(&cv.name, us);
    match const_ty_probe(st, &k) {
        Some(r) => Ok(r),
        None => match inst_lp_fast(pers, st, CORE_WALK_FUEL, &cv.level_params, us, &cv.ty) {
            Err(e) => Err(e),
            Ok(r) => {
                const_ty_set(st, k, &r);
                Ok(r)
            }
        },
    }
}

/// con-leche: none — DESIGN.md §8.3's instantiated-constant cache
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:161-174 constTyAt` — the record half.
pub fn const_ty_set(st: &mut AState, k: NLsKey, r: &EIdx) {
    let _ = st.caches.const_ty_c.insert(k, r.dup2());
}

/// con-leche: none — DESIGN.md §8.3's instantiated-constant cache
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:176-190 constValAt` — the probe, as its own
/// function over a *shared* state borrow (see `lvl_eq_probe`).
pub fn const_val_probe(st: &AState, k: &NLsKey) -> Option<EIdx> {
    match st.caches.const_val_c.get(k) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: none — DESIGN.md §8.3's `constValAt`
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:176-190 constValAt` — a stored
/// definition's VALUE at a universe instantiation, memoized on `(name,
/// levels)`.  The delta step's only expensive half.
pub fn const_val_at(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    lps: &Vec<NIdx>,
    value: &EIdx,
    us: &LsIdx,
) -> Result<EIdx, CheckError> {
    let k: NLsKey = nls_key(n, us);
    match const_val_probe(st, &k) {
        Some(r) => Ok(r),
        None => match inst_lp_fast(pers, st, CORE_WALK_FUEL, lps, us, value) {
            Err(e) => Err(e),
            Ok(r) => {
                const_val_set(st, k, &r);
                Ok(r)
            }
        },
    }
}

/// con-leche: none — DESIGN.md §8.3's `constValAt`
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:176-190 constValAt` — the record half.
pub fn const_val_set(st: &mut AState, k: NLsKey, r: &EIdx) {
    let _ = st.caches.const_val_c.insert(k, r.dup2());
}

/// con-leche: ConLeche/Cached/StateC.lean:574-589 constBodyAtM
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:192-209 constBodyAt` — the probe, as its own
/// function over a *shared* state borrow (see `lvl_eq_probe`).
pub fn const_body_probe(st: &AState, k: &NLsNKey) -> Option<EIdx> {
    match st.caches.const_body_c.get(k) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:574-589 constBodyAtM
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:192-209 constBodyAt` — a stored
/// definition's value's BODY under its first `j` leading λs at a universe
/// instantiation, memoized on `(name, levels, j)`: the levels are instantiated
/// in that body only, not in the domains the β steps discard (lean4#17725).
/// The record is passed in (`lps`, `value`) by the caller, which has already
/// looked it up, where con-leche's reads it off the environment again.
pub fn const_body_at(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    lps: &Vec<NIdx>,
    value: &EIdx,
    us: &LsIdx,
    j: u64,
) -> Result<EIdx, CheckError> {
    let k: NLsNKey = nlsn_key(n, us, j);
    match const_body_probe(st, &k) {
        Some(r) => Ok(r),
        None => match lam_body(pers, st, j, value) {
            Err(e) => Err(e),
            Ok(body) => match inst_lp_fast(pers, st, CORE_WALK_FUEL, lps, us, &body) {
                Err(e) => Err(e),
                Ok(r) => {
                    const_body_set(st, k, &r);
                    Ok(r)
                }
            },
        },
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:574-589 constBodyAtM
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:192-209 constBodyAt` — the record half.
pub fn const_body_set(st: &mut AState, k: NLsNKey, r: &EIdx) {
    let _ = st.caches.const_body_c.insert(k, r.dup2());
}

/// con-leche: ConLeche/Cached/StateC.lean:591-615 ruleBodyAtM
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:211-233 ruleBodyAt` — the probe, as its own
/// function over a *shared* state borrow (see `lvl_eq_probe`).
pub fn rule_body_probe(st: &AState, k: &NNLsKey) -> Option<EIdx> {
    match st.caches.rule_body_c.get(k) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:591-615 ruleBodyAtM
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:211-233 ruleBodyAt` — **the
/// rule read for its ι step**: the right-hand side's body under its `r_p +
/// nf` λs (`lam_body`; the install checks it has them), at the recursor's
/// universe instantiation, with its induction hypotheses' prefix
/// `rec_name.{us} #p₁ … #p_rP` folded into one variable bound outside the
/// prefix (`fold_prefix_fast`, con-leche task #670: the ι step substitutes the
/// redex's own prefix node there), memoized on `(recursor, rule constructor,
/// levels)` — the three data that determine it.  The record is passed in
/// (`lps`, `rhs`, `r_p`, `nf`) by the caller, which has already looked it up,
/// where con-leche's reads it off the environment again.
#[allow(clippy::too_many_arguments)]
pub fn rule_body_at(
    pers: &PersTier,
    st: &mut AState,
    rec_name: &NIdx,
    ctor: &NIdx,
    lps: &Vec<NIdx>,
    rhs: &EIdx,
    r_p: u64,
    nf: u64,
    us: &LsIdx,
) -> Result<EIdx, CheckError> {
    let key: NNLsKey = nnls_key(rec_name, ctor, us);
    match rule_body_probe(st, &key) {
        Some(r) => Ok(r),
        None => match lam_body(pers, st, r_p + nf, rhs) {
            Err(e) => Err(e),
            Ok(body) => match inst_lp_fast(pers, st, CORE_WALK_FUEL, lps, us, &body) {
                Err(e) => Err(e),
                Ok(b) => match fold_prefix_fast(pers, st, CORE_WALK_FUEL, rec_name, us, r_p, &b, nf) {
                    Err(e) => Err(e),
                    Ok(r) => {
                        rule_body_set(st, key, &r);
                        Ok(r)
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:591-615 ruleBodyAtM
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:211-233 ruleBodyAt` — the record half.
pub fn rule_body_set(st: &mut AState, k: NNLsKey, r: &EIdx) {
    let _ = st.caches.rule_body_c.insert(k, r.dup2());
}

// ---------------------------------------------------------------------------
// The error (`Core.lean:237-249`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Core.lean:51-71 unknownConstError
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:237-251 unknownConstError` — **the
/// verdict at a constant the environment does not know**: `sorryAx` is a
/// positively detected unsupported feature and DECLINES, every other
/// unresolved name is a malformed stream and REJECTS.  The twin reads the
/// name back for the message; the port drops the interpolation (§3.1), so the
/// readback is gone with it and the comparison is the handle equality
/// DESIGN.md §8.3 licenses.
pub fn unknown_const_error(st: &mut AState, n: &NIdx) -> Result<CheckError, CheckError> {
    match pin_sorry_ax(st) {
        Err(e) => Err(e),
        Ok(sa) => {
            if n.eq2(&sa) {
                Ok(CheckError::NotImplemented(code_points(&M_SORRY)))
            } else {
                Ok(CheckError::Invalid(code_points(&M_UNKNOWN_CONST)))
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:73-98 projIndexedStructLike
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:255-274 projIndexedStructLike` — **could
/// official's `infer_proj` type `.proj sn i _` at a subject of type `T a⃗`
/// where we store no projection table for `T`?**  Only at a
/// single-constructor inductive `T` named by the node, applied to MORE
/// arguments than its parameters, at a field index below the constructor's
/// field count: an INDEXED structure-like type.  The cited `&&` chain, left
/// to right.
#[allow(clippy::too_many_arguments)]
pub fn proj_indexed_struct_like(
    pers: &PersTier,
    fe: &IFEnv,
    t: &NIdx,
    sn: &NIdx,
    i: u64,
    n_args: u64,
) -> bool {
    if !t.eq2(sn) {
        false
    } else {
        match env::ifenv_find(pers, fe, t) {
            Some(IConstantInfo::IndInfo(_, caps)) => {
                if caps.ctors.len() == 1 && caps.nparams < n_args {
                    match env::ifenv_find(pers, fe, &caps.ctors[0]) {
                        Some(IConstantInfo::CtorInfo(_, _, n_f, _)) => i < *n_f,
                        _ => false,
                    }
                } else {
                    false
                }
            }
            _ => false,
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:100-113 projMissError
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:276-287 projMissError` — **the verdict at a
/// `.proj sn i _` whose subject type is headed by `T` (applied to `n_args`
/// arguments) with no table entry at field `i`**: an out-of-range index at a
/// table; a positively detected indexed structure-like type DECLINES
/// (`lean4#14977`); everything else is official's reject.  `has_table` is the
/// cited `(findTable? T).isSome`, read by the caller.
pub fn proj_miss_error(
    pers: &PersTier,
    fe: &IFEnv,
    has_table: bool,
    t: &NIdx,
    sn: &NIdx,
    i: u64,
    n_args: u64,
) -> CheckError {
    if has_table {
        CheckError::Invalid(code_points(&M_RANGE))
    } else if proj_indexed_struct_like(pers, fe, t, sn, i, n_args) {
        CheckError::NotImplemented(code_points(&M_INDEXED_PROJ))
    } else {
        CheckError::Invalid(code_points(&M_INVALID_PROJ))
    }
}

// ---------------------------------------------------------------------------
// The bodies' small helpers (`Core.lean:274-412`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/CoreDefs.lean:37-45 Expr.ioNeutral
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:289-298 ioNeutral` — is the
/// spine's head neither a λ nor a `let` (nor a loose bound variable)?  The io
/// grade's claim of such a term is a membership of its io-inferred type
/// (con-leche task #342 L18); `etaCert` asks it of the stuck side.
pub fn io_neutral(pers: &PersTier, st: &AState, e: &EIdx) -> Result<bool, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(h) => {
            let t: u32 = h.tag();
            Ok(t != ETAG_LAM && t != ETAG_LET_E && t != ETAG_BVAR)
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:48-56 Expr.isNatSuccApp
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:300-318 isNatSuccApp` — is `e`
/// `Nat.succ x`, an application of the level-free constant `Nat.succ`?  The
/// one constructor application whose whnf is not itself: the whnf folds it to
/// a literal when `x` reduces to one, so the ι step's major takes that whnf
/// (`prepare_major`).
pub fn is_nat_succ_app(pers: &PersTier, st: &AState, e: &EIdx) -> Result<bool, CheckError> {
    if e.tag() == ETAG_APP {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, _)) => if f.tag() == ETAG_CONST {
                match view_const(pers, st, &f) {
                    None => fail_dangling_e(),
                    Some((c, us)) => match empty_levels(st) {
                        Err(er) => Err(er),
                        Ok(el) => match pin_nat_succ(st) {
                            Err(er) => Err(er),
                            Ok(ns) => Ok(us.eq2(&el) && c.eq2(&ns)),
                        },
                    },
                }
            } else {
                Ok(false)
            },
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:241-248 MajorView
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:320-329 MajorView` — **a major premise
/// as the ι step reads it**: a spine headed by a stored constructor, with the
/// constructor's name, levels and record (its value, parameter and field
/// counts and family), found once where the major is classified and handed
/// down to the rule's firing; or any other term.
pub enum MajorView {
    Ctor(EIdx, NIdx, LsIdx, IConstantVal, u64, u64, NIdx),
    Stuck(EIdx),
}

/// con-leche: ConLeche/Cached/CoreC.lean:250-253 MajorView.expr
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:331-335 MajorView.expr` — the
/// classified term.
pub fn major_view_expr(v: &MajorView) -> EIdx {
    match v {
        MajorView::Ctor(e, _, _, _, _, _, _) => e.dup2(),
        MajorView::Stuck(e) => e.dup2(),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:255-258 MajorView.isCtor
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:337-341 MajorView.isCtor` — is the
/// term headed by a stored constructor?
pub fn major_view_is_ctor(v: &MajorView) -> bool {
    match v {
        MajorView::Ctor(_, _, _, _, _, _, _) => true,
        MajorView::Stuck(_) => false,
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:58-65 isCtorApp
/// con-leche: ConLeche/Cached/CoreC.lean:260-267 ctorViewC
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:343-355 ctorView` — `isCtorApp` through
/// the index, keeping what the lookup found: the head's stored constructor
/// record, copied into the view.
pub fn ctor_view(
    pers: &PersTier,
    st: &AState,
    fe: &IFEnv,
    e: &EIdx,
) -> Result<MajorView, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(h) => if h.tag() == ETAG_CONST {
            match view_const(pers, st, &h) {
                None => fail_dangling_e(),
                Some((cj, usj)) => match env::ifenv_find(pers, fe, &cj) {
                    Some(IConstantInfo::CtorInfo(cvj, n_p, n_f, induct)) => Ok(MajorView::Ctor(
                        e.dup2(),
                        cj,
                        usj,
                        env::i_constant_val_dup(cvj),
                        *n_p,
                        *n_f,
                        induct.dup2(),
                    )),
                    Some(_) => Ok(MajorView::Stuck(e.dup2())),
                    None => Ok(MajorView::Stuck(e.dup2())),
                },
            }
        } else {
            Ok(MajorView::Stuck(e.dup2()))
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:67-73 formerResSort
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:357-366 formerResSort` — **a stored
/// inductive's result sort, read where it is needed**: the sort its stored
/// type ends in, `none` where the type does not end in one.
pub fn former_res_sort(pers: &PersTier, st: &AState, ty: &EIdx) -> Result<Option<LIdx>, CheckError> {
    match pi_result(pers, st, CORE_WALK_FUEL, ty) {
        Err(er) => Err(er),
        Ok(pr) => if pr.tag() == ETAG_SORT {
            match view_sort(pers, st, &pr) {
                None => fail_dangling_e(),
                Some(s) => Ok(Some(s)),
            }
        } else {
            Ok(None)
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:75-77 formerDefHeaded
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:368-373 formerDefHeaded` — a stored former
/// that does not show its telescope.
pub fn former_def_headed(pers: &PersTier, st: &AState, cv: &IConstantVal) -> Result<bool, CheckError> {
    match former_res_sort(pers, st, &cv.ty) {
        Err(er) => Err(er),
        Ok(Some(_)) => Ok(false),
        Ok(None) => Ok(true),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:79-85 formerZ
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:375-383 formerZ` — **the family's
/// result-sort zero-ness datum**, read off its type (the level read back,
/// deviation 4); where the sort is not read, `ifAllZero []`.
pub fn former_z(pers: &PersTier, st: &mut AState, cvt: &IConstantVal) -> Result<PropWhen, CheckError> {
    match former_res_sort(pers, st, &cvt.ty) {
        Err(er) => Err(er),
        Ok(Some(s)) => match read_level_m(pers, st, &s) {
            Err(er) => Err(er),
            Ok(l) => Ok(level::zeroness_of(&l)),
        },
        Ok(None) => Ok(prop_when::if_all_zero(Vec::new())),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:87-95 formerNeverZero
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:385-393 formerNeverZero` — is a stored
/// inductive's result sort, at the level instantiation `us`, provably nonzero
/// (official `is_never_zero`)?  The instantiated zero-ness datum is
/// unsatisfiable exactly where the instantiated sort is never zero.
pub fn former_never_zero(
    pers: &PersTier,
    st: &mut AState,
    cvt: &IConstantVal,
    us: &LsIdx,
) -> Result<bool, CheckError> {
    match former_z(pers, st, cvt) {
        Err(er) => Err(er),
        Ok(z) => match read_names_m(pers, st, &cvt.level_params) {
            Err(er) => Err(er),
            Ok(ks) => match read_levels_m(pers, st, us) {
                Err(er) => Err(er),
                Ok(vs) => Ok(prop_when::is_never(&level::subst_pw(&ks, &vs, &z))),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:97-104 ctorFamily
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:395-402 ctorFamily` — **a
/// constructor's family**: the former and the capabilities stored at the
/// constructor's `induct`, `none` where no inductive is stored there.  One
/// lookup, no walk.  Read out of the environment and copied out, as every
/// reader of a stored record here does.
pub fn ctor_family(pers: &PersTier, fe: &IFEnv, induct: &NIdx) -> Option<(IConstantVal, IIndCaps)> {
    match env::ifenv_find(pers, fe, induct) {
        Some(IConstantInfo::IndInfo(cvt, caps)) => {
            Some((env::i_constant_val_dup(cvt), env::i_ind_caps_dup(caps)))
        }
        Some(_) => None,
        None => None,
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:106-126 rulesNeverZero
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:404-418 rulesNeverZero` — **a recursor's
/// majors are never proofs**: with two rules or more nothing is looked up (a type
/// with two constructors eliminates into every sort only where its own is never
/// zero); otherwise the family of the one rule's constructor records a sort that
/// is never zero (`IIndCaps.never_zero`).  `false` claims nothing.
pub fn rules_never_zero(pers: &PersTier, fe: &IFEnv, rules: &Vec<IRecRule>) -> bool {
    if rules.len() == 0 {
        false
    } else if rules.len() > 1 {
        true
    } else {
        match env::ifenv_find(pers, fe, &rules[0].ctor) {
            Some(IConstantInfo::CtorInfo(_, _, _, t)) => match ctor_family(pers, fe, t) {
                Some((_, caps)) => caps.never_zero,
                None => false,
            },
            _ => false,
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:42-48 headBetaC
/// Lean twin: `proof/ConRon/Arena/Core.lean:77-89 headBeta` — **the
/// application `e` with the leading λs of its head applied to its arguments**,
/// all at once, as many as there are arguments for; `e` itself where there is
/// none.
pub fn head_beta(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<EIdx, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(v) => match get_app_args(pers, st, CORE_WALK_FUEL, e) {
            Err(er) => Err(er),
            Ok(args) => match lams_upto(pers, st, args.len() as u64, &v) {
                Err(er) => Err(er),
                Ok(j) => {
                    if j == 0 {
                        Ok(e.dup2())
                    } else {
                        let q: usize = clamp_to(j, args.len());
                        match lam_body(pers, st, j, &v) {
                            Err(er) => Err(er),
                            Ok(b) => match instantiate_rev_range(pers, st, CORE_WALK_FUEL, &b, &args, 0, q, 0) {
                                Err(er) => Err(er),
                                Ok(r) => mk_app_range(pers, st, &r, &args, q, args.len()),
                            },
                        }
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:50-55 headRedexC
/// Lean twin: `proof/ConRon/Arena/Core.lean:91-98 headRedex` — `head_beta`
/// at `r`, a definition's value `v` applied to arguments where there are no β
/// steps at `v`'s own leading λs: `r`, but where `v` is itself a redex.  With
/// `opn` a redex is left as it is.
pub fn head_redex(pers: &PersTier, st: &mut AState, opn: bool, v: &EIdx, r: &EIdx) -> Result<EIdx, CheckError> {
    if v.tag() == ETAG_APP {
        if opn {
            Ok(r.dup2())
        } else {
            head_beta(pers, st, r)
        }
    } else {
        Ok(r.dup2())
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:64-90 unfoldDefinitionI
/// Lean twin: `proof/ConRon/Arena/Core.lean:100-107 prefixOpen` — with
/// `opn`, is the spine `e` with its last `k` arguments dropped open?  The
/// test `unfold_definition` leaves a loop rule's prefix unreduced at.
pub fn prefix_open(pers: &PersTier, st: &mut AState, opn: bool, k: u64, e: &EIdx) -> Result<bool, CheckError> {
    if opn {
        match drop_args(pers, st, k, e) {
            Err(er) => Err(er),
            Ok(p) => is_open(pers, st, &p),
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:64-90 unfoldDefinitionI
/// Lean twin: `proof/ConRon/Arena/Core.lean:137-162 unfoldDefinition` — unfold
/// the (application of a) definition at the head, one step, **with the β steps
/// at its value's leading λs taken at once**, as official's `unfold_app`
/// (lean4#17724): at `m` arguments and `k` leading λs, `j = min k m` of them
/// are substituted in one walk into the body under them (`const_body_at`,
/// cached by `(name, levels, j)`), applied to the other `m − j` arguments.
/// Without a β step the value is read through `const_val_at`, and where it is
/// itself a redex its head is β-reduced (`head_redex`).  `opn`: `e` may have
/// loose bound variables, as part of a loop's rule; then a prefix that has one
/// is left as the plain unfolding, since the bulk substitution takes closed
/// arguments.
pub fn unfold_definition(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    opn: bool,
    e: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(h) => if h.tag() == ETAG_CONST {
            match view_const(pers, st, &h) {
                None => fail_dangling_e(),
                Some((n, us)) => match env::ifenv_find(pers, fe, &n) {
                    Some(IConstantInfo::DefnInfo(cv, value, _)) => {
                        let lps: Vec<NIdx> = env::nidx_vec_dup(&cv.level_params);
                        let val: EIdx = value.dup2();
                        match view_ls_len(pers, st, &us) {
                            None => fail_dangling_ls(),
                            Some(usl) => {
                                if usl == lps.len() {
                                    unfold_definition_at(pers, st, opn, e, &n, &lps, &val, &us)
                                } else {
                                    Ok(None)
                                }
                            }
                        }
                    }
                    Some(_) => Ok(None),
                    None => Ok(None),
                },
            }
        } else {
            Ok(None)
        },
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:64-90 unfoldDefinitionI
/// Lean twin: `proof/ConRon/Arena/Core.lean:109-135 unfoldDefinitionAt` —
/// `unfold_definition`'s tail once the head is a stored definition `n` at
/// levels `us` of its arity: the three arms.
#[allow(clippy::too_many_arguments)]
pub fn unfold_definition_at(
    pers: &PersTier,
    st: &mut AState,
    opn: bool,
    e: &EIdx,
    n: &NIdx,
    lps: &Vec<NIdx>,
    val: &EIdx,
    us: &LsIdx,
) -> Result<Option<EIdx>, CheckError> {
    match num_args(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(m) => match lams_upto(pers, st, m, val) {
            Err(er) => Err(er),
            Ok(j) => {
                if j == 0 {
                    match const_val_at(pers, st, n, lps, val, us) {
                        Err(er) => Err(er),
                        Ok(v) => match get_app_args(pers, st, CORE_WALK_FUEL, e) {
                            Err(er) => Err(er),
                            Ok(args) => match mk_app_n(pers, st, &v, &args) {
                                Err(er) => Err(er),
                                Ok(r) => match head_redex(pers, st, opn, &v, &r) {
                                    Err(er) => Err(er),
                                    Ok(r2) => Ok(Some(r2)),
                                },
                            },
                        },
                    }
                } else {
                    match prefix_open(pers, st, opn, m - j, e) {
                        Err(er) => Err(er),
                        Ok(true) => match const_val_at(pers, st, n, lps, val, us) {
                            Err(er) => Err(er),
                            Ok(v) => match get_app_args(pers, st, CORE_WALK_FUEL, e) {
                                Err(er) => Err(er),
                                Ok(args) => match mk_app_n(pers, st, &v, &args) {
                                    Err(er) => Err(er),
                                    Ok(r) => Ok(Some(r)),
                                },
                            },
                        },
                        Ok(false) => match const_body_at(pers, st, n, lps, val, us, j) {
                            Err(er) => Err(er),
                            Ok(b) => match get_app_args(pers, st, CORE_WALK_FUEL, e) {
                                Err(er) => Err(er),
                                Ok(args) => {
                                    let q: usize = clamp_to(j, args.len());
                                    match instantiate_rev_range(pers, st, CORE_WALK_FUEL, &b, &args, 0, q, 0) {
                                        Err(er) => Err(er),
                                        Ok(r) => {
                                            if m == j {
                                                Ok(Some(r))
                                            } else {
                                                match mk_app_range(pers, st, &r, &args, q, clamp_to(m, args.len())) {
                                                    Err(er) => Err(er),
                                                    Ok(r2) => Ok(Some(r2)),
                                                }
                                            }
                                        }
                                    }
                                }
                            },
                        },
                    }
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:149-162 unfoldableHead
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:420-436 unfoldableHead` — may the
/// delta step unfold `e`'s head (the official kernel's `is_delta`)?  The
/// DECISION, taken before the unfolding is materialized.
pub fn unfoldable_head(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    e: &EIdx,
) -> Result<bool, CheckError>  {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(h) => if h.tag() == ETAG_CONST {
            match view_const(pers, st, &h) {
                None => fail_dangling_e(),
                Some((n, us)) => match env::ifenv_find(pers, fe, &n) {
                    Some(IConstantInfo::DefnInfo(cv, _, _)) => {
                        let k = cv.level_params.len();
                        match view_ls_len(pers, st, &us) {
                            None => fail_dangling_ls(),
                            Some(usl) => Ok(usl == k),
                        }
                    }
                    Some(_) => Ok(false),
                    None => Ok(false),
                },
            }
        } else {
            Ok(false)
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:164-173 headHint
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:438-449 headHint` — the
/// reducibility hint of the constant at the head of `e`.
pub fn head_hint(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    e: &EIdx,
) -> Result<ReducibilityHint, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(h) => if h.tag() == ETAG_CONST {
            match view_const_name(pers, st, &h) {
                None => fail_dangling_e(),
                Some(n) => match env::ifenv_find(pers, fe, &n) {
                    Some(IConstantInfo::DefnInfo(_, _, hint)) => {
                        Ok(crate::kernel::env::reducibility_hint_dup(hint))
                    }
                    Some(_) => Ok(ReducibilityHint::Opaque),
                    None => Ok(ReducibilityHint::Opaque),
                },
            }
        } else {
            Ok(ReducibilityHint::Opaque)
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:175-184 sameConstHeads
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:451-476 sameConstHeads` — are `a`
/// and `b` applications of the *same* constant (the lazy delta same-head
/// short-circuit)?  Both sides must actually be applications.
pub fn same_const_heads(
    pers: &PersTier,
    st: &mut AState,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    if a.tag() == ETAG_APP {
        match view_app(pers, st, a) {
            None => fail_dangling_e(),
            Some((f1, _)) => if b.tag() == ETAG_APP {
                match view_app(pers, st, b) {
                    None => fail_dangling_e(),
                    Some((f2, _)) => match get_app_fn(pers, st, CORE_WALK_FUEL, &f1) {
                        Err(e) => Err(e),
                        Ok(h1) => if h1.tag() == ETAG_CONST {
                            match view_const_name(pers, st, &h1) {
                                None => fail_dangling_e(),
                                Some(n1) => {
                                    match get_app_fn(pers, st, CORE_WALK_FUEL, &f2) {
                                        Err(e) => Err(e),
                                        Ok(h2) => if h2.tag() == ETAG_CONST {
                                            match view_const_name(pers, st, &h2) {
                                                None => fail_dangling_e(),
                                                Some(n2) => Ok(n1.eq2(&n2)),
                                            }
                                        } else {
                                            Ok(false)
                                        },
                                    }
                                },
                            }
                        } else {
                            Ok(false)
                        },
                    },
                }
            } else {
                Ok(false)
            },
        }
    } else {
        Ok(false)
    }
}

// ---------------------------------------------------------------------------
// `Nat` literals (`Core.lean:414-534`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/CoreDefs.lean:186-192 natLitToConstructor
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:478-489 natLitToConstructor` — the
/// constructor form of a `Nat` literal, one layer.  The cited `match n with |
/// 0 | k + 1` is `nat::is_zero` plus `nat::pred` on the bignum (§3.3), as
/// `con_ron_core::kernel::core_k::nat_lit_to_constructor` spells it.
pub fn nat_lit_to_constructor(
    pers: &PersTier,
    st: &mut AState,
    n: &Nat,
) -> Result<EIdx, CheckError>  {
    if nat::is_zero(n) {
        match pin_nat_zero(st) {
            Err(e) => Err(e),
            Ok(z) => const_e(pers, st, &z),
        }
    } else {
        match pin_nat_succ(st) {
            Err(e) => Err(e),
            Ok(s) => match const_e(pers, st, &s) {
                Err(e) => Err(e),
                Ok(sc) => {
                    match intern_e_lit(pers, st, expr::literal_nat(nat::pred(n))) {
                        Err(e) => Err(e),
                        Ok(l) => intern_e_app(pers, st, sc, l),
                    }
                }
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:194-198 natIndOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:491-497 natIndOk` — the stored
/// `Nat` declaration has the expected shape.
pub fn nat_ind_ok(
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match ci {
        Some(IConstantInfo::IndInfo(cv, _)) => {
            let lp0 = cv.level_params.len() == 0;
            let ty: EIdx = cv.ty.dup2();
            match sort_one(st) {
                Err(e) => Err(e),
                Ok(s1) => {
                    if lp0 {
                        Ok(ty.eq2(&s1))
                    } else {
                        Ok(false)
                    }
                }
            }
        }
        Some(_) => Ok(false),
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:200-204 natZeroOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:499-506 natZeroOk` — the stored
/// `Nat.zero` declaration has the expected shape.
pub fn nat_zero_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match ci {
        Some(IConstantInfo::CtorInfo(cv, _, _, _)) => {
            let lp0 = cv.level_params.len() == 0;
            let ty: EIdx = cv.ty.dup2();
            match pin_nat(st) {
                Err(e) => Err(e),
                Ok(nt) => match const_e(pers, st, &nt) {
                    Err(e) => Err(e),
                    Ok(nc) => {
                        if lp0 {
                            Ok(ty.eq2(&nc))
                        } else {
                            Ok(false)
                        }
                    }
                },
            }
        }
        Some(_) => Ok(false),
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:206-214 natSuccOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:508-520 natSuccOk` — the stored
/// `Nat.succ` declaration has the expected shape.
pub fn nat_succ_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match ci {
        Some(IConstantInfo::CtorInfo(cv, _, _, _)) => {
            if cv.level_params.len() != 0 {
                Ok(false)
            } else {
                let ty: EIdx = cv.ty.dup2();
                match pin_nat(st) {
                    Err(e) => Err(e),
                    Ok(nt) => match const_e(pers, st, &nt) {
                        Err(e) => Err(e),
                        Ok(nc) => if ty.tag() == ETAG_FORALL_E {
                            match view_bind(pers, st, &ty) {
                                None => fail_dangling_e(),
                                Some((dom, body)) => {
                                    if dom.eq2(&nc) {
                                        Ok(body.eq2(&nc))
                                    } else {
                                        Ok(false)
                                    }
                                },
                            }
                        } else {
                            Ok(false)
                        },
                    },
                }
            }
        }
        Some(_) => Ok(false),
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:216-221 natLitSupported
/// con-leche: ConLeche/Kernel/FEnv.lean:483-486 natLitSupportedF
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:522-532 natLitSupported` — whether
/// the environment supports `Nat` literals.  One twin for con-leche's two
/// spellings (deviation 1).
pub fn nat_lit_supported(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(nt) => match nat_ind_ok(st, env::ifenv_find(pers, fe, &nt)) {
            Err(e) => Err(e),
            Ok(false) => Ok(false),
            Ok(true) => match pin_nat_zero(st) {
                Err(e) => Err(e),
                Ok(nz) => match nat_zero_ok(pers, st, env::ifenv_find(pers, fe, &nz)) {
                    Err(e) => Err(e),
                    Ok(false) => Ok(false),
                    Ok(true) => match pin_nat_succ(st) {
                        Err(e) => Err(e),
                        Ok(ns) => nat_succ_ok(pers, st, env::ifenv_find(pers, fe, &ns)),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:276-301 Expr.constsResolve
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:534-571 constsResolve` — `(fe.find?
/// n).isSome`, as its own function so the two literal arms below read as the
/// twin's conjunctions do.
pub fn stored(pers: &PersTier, fe: &IFEnv, n: &NIdx) -> bool {
    match env::ifenv_find(pers, fe, n) {
        Some(_) => true,
        None => false,
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:276-301 Expr.constsResolve
/// con-leche: ConLeche/Kernel/CoreDefs.lean:223-226 natLitStored
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:534-571 constsResolve` — the
/// `.lit (.natVal _)` arm's three `find?`s, `natLitStored`'s conjunction, as its own function.
pub fn nat_trio_stored(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(nt) => match pin_nat_zero(st) {
            Err(e) => Err(e),
            Ok(nz) => match pin_nat_succ(st) {
                Err(e) => Err(e),
                Ok(ns) => Ok(stored(pers, fe, &nt) && stored(pers, fe, &nz) && stored(pers, fe, &ns)),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:276-301 Expr.constsResolve
/// con-leche: ConLeche/Kernel/DeclCheck.lean:30-47 Expr.constsResolveF
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:534-571 constsResolve` — do all
/// constants referenced in `e` (including inside `fvar` type annotations)
/// resolve in `fe`?  A full walk over the term, hence fuel; unlike the
/// checker's hot walks it is run once per declaration and carries no memo, as
/// con-leche's does not.
pub fn consts_resolve(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    fuel: u64,
    h: &EIdx,
) -> Result<bool, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_CONSTS_RESOLVE)))
    } else {
        match view(pers, st, h) {
            Err(e) => Err(e),
            Ok(ENodeView::BVar(_)) => Ok(true),
            Ok(ENodeView::Sort(_)) => Ok(true),
            Ok(ENodeView::Lit(Literal::NatVal(_))) => nat_trio_stored(pers, st, fe),
            // a string literal reads its meaning's constants: the byte array
            // literal's, `String` and `String.ofByteArray` (`strLitStored`,
            // read through the layer's lookups as `constsResolveF` does)
            Ok(ENodeView::Lit(Literal::StrVal(_))) => Ok(env::str_lit_stored_by(pers, fe)),
            // a byte array literal reads the `Nat` trio and its support constants
            Ok(ENodeView::Lit(Literal::ByteArrayVal(_))) => Ok(env::byte_lit_stored_by(pers, fe)),
            Ok(ENodeView::Const(n, _)) => Ok(stored(pers, fe, &n)),
            Ok(ENodeView::FVar(_, ty)) => consts_resolve(pers, st, fe, fuel - 1, &ty),
            Ok(ENodeView::App(f, a)) => match consts_resolve(pers, st, fe, fuel - 1, &f) {
                Err(e) => Err(e),
                Ok(true) => consts_resolve(pers, st, fe, fuel - 1, &a),
                Ok(false) => Ok(false),
            },
            Ok(ENodeView::Lam(ty, body)) => match consts_resolve(pers, st, fe, fuel - 1, &ty) {
                Err(e) => Err(e),
                Ok(true) => consts_resolve(pers, st, fe, fuel - 1, &body),
                Ok(false) => Ok(false),
            },
            Ok(ENodeView::ForallE(ty, body)) => {
                match consts_resolve(pers, st, fe, fuel - 1, &ty) {
                    Err(e) => Err(e),
                    Ok(true) => consts_resolve(pers, st, fe, fuel - 1, &body),
                    Ok(false) => Ok(false),
                }
            }
            Ok(ENodeView::LetE(ty, val, body)) => {
                match consts_resolve(pers, st, fe, fuel - 1, &ty) {
                    Err(e) => Err(e),
                    Ok(false) => Ok(false),
                    Ok(true) => match consts_resolve(pers, st, fe, fuel - 1, &val) {
                        Err(e) => Err(e),
                        Ok(true) => consts_resolve(pers, st, fe, fuel - 1, &body),
                        Ok(false) => Ok(false),
                    },
                }
            }
            Ok(ENodeView::Proj(s, _, sub)) => {
                if stored(pers, fe, &s) {
                    consts_resolve(pers, st, fe, fuel - 1, &sub)
                } else {
                    Ok(false)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:92-100 refuseBigMajorM
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:585-590 refuseBigNat` — **a numeral over the run's
/// maximum size is refused** as a major premise.
pub fn refuse_big_nat(st: &AState, n: &Nat) -> Result<(), CheckError> {
    if nat_size_refused(st, n) {
        fail(CheckError::Invalid(code_points(&M_NAT_NUMERAL_TOO_BIG)))
    } else {
        Ok(())
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:92-100 refuseBigMajorM
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:592-601 refuseBigMajor` — **the refusal of a `Nat`
/// literal over the maximum size as a major premise**: wherever one is taken for a constructor
/// application, in the plain path (`lit_to_ctor_if_nat`) and in the loops (`loop_rule_whnf`).
pub fn refuse_big_major(pers: &PersTier, st: &AState, fe: &IFEnv, h: &EIdx) -> Result<(), CheckError> {
    if h.tag() == ETAG_LIT {
        match view_lit(pers, st, h) {
            None => fail_dangling_e(),
            Some(Literal::NatVal(n)) => {
                if fe.nat_lit {
                    refuse_big_nat(st, &n)
                } else {
                    Ok(())
                }
            }
            Some(_) => Ok(()),
        }
    } else {
        Ok(())
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:303-308 litToCtorIfNat
/// con-leche: ConLeche/Kernel/Core.lean:722-731 natMajorToCtor
/// con-leche: ConLeche/Cached/CoreC.lean:102-107 litToCtorIfNatI
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:603-617 litToCtorIfNat` — convert a
/// `Nat`-literal major premise to constructor form, one layer; one over the maximum
/// size is refused.
pub fn lit_to_ctor_if_nat(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    h: &EIdx,
) -> Result<EIdx, CheckError> {
    if h.tag() == ETAG_LIT {
        match view_lit(pers, st, h) {
            None => fail_dangling_e(),
            Some(Literal::NatVal(n)) => {
                let m: Nat = nat::clone(&n);
                if fe.nat_lit {
                    match refuse_big_nat(st, &m) {
                        Err(er) => Err(er),
                        Ok(()) => nat_lit_to_constructor(pers, st, &m),
                    }
                } else {
                    Ok(h.dup2())
                }
            }
            Some(_) => Ok(h.dup2()),
        }
    } else {
        Ok(h.dup2())
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:310-315 rawNatLit?
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:619-629 rawNatLit?` — a `Nat`
/// literal reading of a whnf'd expression (the official kernel's
/// `rawNatLitExt?`).
pub fn raw_nat_lit(pers: &PersTier, st: &mut AState, h: &EIdx) -> Result<Option<Nat>, CheckError> {
    match view(pers, st, h) {
        Err(e) => Err(e),
        Ok(ENodeView::Lit(Literal::NatVal(n))) => Ok(Some(nat::clone(&n))),
        Ok(ENodeView::Const(c, us)) => match empty_levels(st) {
            Err(e) => Err(e),
            Ok(el) => match pin_nat_zero(st) {
                Err(e) => Err(e),
                Ok(nz) => {
                    if c.eq2(&nz) && us.eq2(&el) {
                        Ok(Some(nat::zero()))
                    } else {
                        Ok(None)
                    }
                }
            },
        },
        Ok(_) => Ok(None),
    }
}

// ---------------------------------------------------------------------------
// String and byte array literals (lean4#16917)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/CoreDefs.lean:337-343 stringTyOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:639-646 stringTyOk` — the stored
/// `String` declaration has the expected shape.
pub fn string_ty_ok(
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match ci {
        Some(c) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(c);
            match sort_one(st) {
                Err(e) => Err(e),
                Ok(s1) => {
                    if cv.level_params.len() == 0 {
                        Ok(cv.ty.eq2(&s1))
                    } else {
                        Ok(false)
                    }
                }
            }
        },
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:345-356 listTyOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:649-666 listTyOk` — the stored
/// `List` declaration has the expected shape `List.{p} : Type p →
/// Type p`.
pub fn list_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match ci {
        Some(c) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(c);
            if cv.level_params.len() != 1 {
                Ok(false)
            } else {
                let p: NIdx = cv.level_params[0].dup2();
                match intern_l_node(pers, st, LNodeView::Param(p)) {
                    Err(e) => Err(e),
                    Ok(pl) => match intern_l_node(pers, st, LNodeView::Succ(pl)) {
                        Err(e) => Err(e),
                        Ok(sp) => match intern_e_sort(pers, st, sp) {
                            Err(e) => Err(e),
                            Ok(sort) => if cv.ty.tag() == ETAG_FORALL_E {
                                match view_bind(pers, st, &cv.ty) {
                                    None => fail_dangling_e(),
                                    Some((d, b)) => {
                                        if d.eq2(&sort) {
                                            Ok(b.eq2(&sort))
                                        } else {
                                            Ok(false)
                                        }
                                    },
                                }
                            } else {
                                Ok(false)
                            },
                        },
                    },
                }
            }
        },
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:358-369 listNilTyOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:668-702 listNilTyOk` — the cited
/// `match ← view cv.type with | .forallE d b _mb => …` tail, split off so that
/// the `let` chain above does not nest six deep.
pub fn list_nil_ty_body(
    pers: &PersTier,
    st: &mut AState,
    ty: &EIdx,
    sort: &EIdx,
    ps: &LsIdx,
    li: &NIdx,
) -> Result<bool, CheckError> {
    if ty.tag() == ETAG_FORALL_E {
        match view_bind(pers, st, ty) {
            None => fail_dangling_e(),
            Some((d, b)) => {
                if !d.eq2(sort) {
                    Ok(false)
                } else {
                    if b.tag() == ETAG_APP {
                        match view_app(pers, st, &b) {
                            None => fail_dangling_e(),
                            Some((f, a)) => if f.tag() == ETAG_CONST {
                                match view_const(pers, st, &f) {
                                    None => fail_dangling_e(),
                                    Some((l1, us1)) => if a.tag() == ETAG_BVAR {
                                        match view_bvar(pers, st, &a) {
                                            None => fail_dangling_e(),
                                            Some(0) => {
                                                if l1.eq2(li) {
                                                    Ok(us1.eq2(ps))
                                                } else {
                                                    Ok(false)
                                                }
                                            }
                                            Some(_) => Ok(false),
                                        }
                                    } else {
                                        Ok(false)
                                    },
                                }
                            } else {
                                Ok(false)
                            },
                        }
                    } else {
                        Ok(false)
                    }
                }
            },
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:358-369 listNilTyOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:668-702 listNilTyOk` — the stored
/// `List.nil` declaration has the expected shape.
pub fn list_nil_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match ci {
        Some(c) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(c);
            if cv.level_params.len() != 1 {
                Ok(false)
            } else {
                let p: NIdx = cv.level_params[0].dup2();
                match intern_l_node(pers, st, LNodeView::Param(p)) {
                    Err(e) => Err(e),
                    Ok(pl) => match intern_l_node(pers, st, LNodeView::Succ(pl.dup2())) {
                        Err(e) => Err(e),
                        Ok(sp) => match intern_e_sort(pers, st, sp) {
                            Err(e) => Err(e),
                            Ok(sort) => {
                                let mut pv: Vec<LIdx> = Vec::new();
                                pv.push(pl);
                                match intern_ls_node(pers, st, pv) {
                                    Err(e) => Err(e),
                                    Ok(ps) => {
                                        match pin_list(st) {
                                            Err(e) => Err(e),
                                            Ok(li) => list_nil_ty_body(
                                                pers,
                                                st, &cv.ty, &sort, &ps, &li,
                                            ),
                                        }
                                    }
                                }
                            }
                        },
                    },
                }
            }
        },
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:371-387 listConsTyOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:704-740 listConsTyOk` — the three
/// nested ∀ tests, once the comparands are interned.
pub fn list_cons_ty_body(
    pers: &PersTier,
    st: &mut AState,
    ty: &EIdx,
    sort: &EIdx,
    b0: &EIdx,
    l1: &EIdx,
    b1: &EIdx,
    b2: &EIdx,
) -> Result<bool, CheckError> {
    match intern_e_app(pers, st, l1.dup2(), b1.dup2()) {
        Err(e) => Err(e),
        Ok(dom3) => match intern_e_app(pers, st, l1.dup2(), b2.dup2()) {
            Err(e) => Err(e),
            Ok(cod3) => if ty.tag() == ETAG_FORALL_E {
                match view_bind(pers, st, ty) {
                    None => fail_dangling_e(),
                    Some((d1, r1)) => {
                        if !d1.eq2(sort) {
                            Ok(false)
                        } else {
                            if r1.tag() == ETAG_FORALL_E {
                                match view_bind(pers, st, &r1) {
                                    None => fail_dangling_e(),
                                    Some((d2, r2)) => {
                                        if !d2.eq2(b0) {
                                            Ok(false)
                                        } else {
                                            if r2.tag() == ETAG_FORALL_E {
                                                match view_bind(pers, st, &r2) {
                                                    None => fail_dangling_e(),
                                                    Some((d3, c3)) => {
                                                        if d3.eq2(&dom3) {
                                                            Ok(c3.eq2(&cod3))
                                                        } else {
                                                            Ok(false)
                                                        }
                                                    },
                                                }
                                            } else {
                                                Ok(false)
                                            }
                                        }
                                    },
                                }
                            } else {
                                Ok(false)
                            }
                        }
                    },
                }
            } else {
                Ok(false)
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:371-387 listConsTyOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:704-740 listConsTyOk` — the cited
/// `[p]` arm: the eight comparands, then the three-deep ∀ match.
pub fn list_cons_ty_at(
    pers: &PersTier,
    st: &mut AState,
    ty: &EIdx,
    p: &NIdx,
) -> Result<bool, CheckError>  {
    match intern_l_node(pers, st, LNodeView::Param(p.dup2())) {
        Err(e) => Err(e),
        Ok(pl) => match intern_l_node(pers, st, LNodeView::Succ(pl.dup2())) {
            Err(e) => Err(e),
            Ok(sp) => match intern_e_sort(pers, st, sp) {
                Err(e) => Err(e),
                Ok(sort) => {
                    let mut pv: Vec<LIdx> = Vec::new();
                    pv.push(pl);
                    match intern_ls_node(pers, st, pv) {
                        Err(e) => Err(e),
                        Ok(ps) => match pin_list(st) {
                            Err(e) => Err(e),
                            Ok(li) => match intern_e_bvar(pers, st, 0) {
                                Err(e) => Err(e),
                                Ok(b0) => match intern_e_bvar(pers, st, 1) {
                                    Err(e) => Err(e),
                                    Ok(b1) => match intern_e_bvar(pers, st, 2) {
                                        Err(e) => Err(e),
                                        Ok(b2) => {
                                            match intern_e_const(pers, st, li, ps) {
                                                Err(e) => Err(e),
                                                Ok(l1) => list_cons_ty_body(
                                                    pers,
                                                    st, ty, &sort, &b0, &l1, &b1, &b2,
                                                ),
                                            }
                                        }
                                    },
                                },
                            },
                        },
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:371-387 listConsTyOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:704-740 listConsTyOk` — the stored
/// `List.cons` declaration has the expected shape.
pub fn list_cons_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match ci {
        Some(c) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(c);
            if cv.level_params.len() != 1 {
                Ok(false)
            } else {
                let p: NIdx = cv.level_params[0].dup2();
                list_cons_ty_at(pers, st, &cv.ty, &p)
            }
        },
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:389-395 isValidUTF8TyOk
/// con-leche: ConLeche/Kernel/CoreDefs.lean:397-405 stringOfByteArrayTyOk
/// con-leche: ConLeche/Kernel/CoreDefs.lean:589-598 byteArrayMkTyOk
/// con-leche: ConLeche/Kernel/CoreDefs.lean:600-608 uint8OfNatTyOk
/// The shape test of a level-free pinned name: `ci.levelParams.isEmpty &&
/// ci.type == t`, `t` interned by the caller (the arena compares terms by
/// handle).  `false` where nothing is stored.
pub fn lp_free_ty_is(ci: Option<&IConstantInfo>, t: &EIdx) -> bool {
    match ci {
        Some(c) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(c);
            cv.level_params.len() == 0 && cv.ty.eq2(t)
        }
        None => false,
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:460-465 charOfNatOk
/// con-leche: ConLeche/Kernel/CoreDefs.lean:467-472 stringOfListOk
/// con-leche: ConLeche/Kernel/CoreDefs.lean:1156-1160 byteOpStoredOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:140-144 byteOpStoredOkF
/// `lp_free_ty_is` of a stored DEFINITION: `some (.defnInfo cv _ _)` with
/// `cv.levelParams.isEmpty && cv.type == t`; any other kind is `false`.
pub fn defn_lp_free_ty_is(ci: Option<&IConstantInfo>, t: &EIdx) -> bool {
    match ci {
        Some(IConstantInfo::DefnInfo(cv, _, _)) => cv.level_params.len() == 0 && cv.ty.eq2(t),
        Some(_) => false,
        None => false,
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:600-608 uint8OfNatTyOk
/// con-leche: ConLeche/Kernel/CoreDefs.lean:460-465 charOfNatOk
/// con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1115 byteOpTy
/// `.forallE (.const a []) (.const b [])`, interned: the pinned types `Nat →
/// UInt8`, `Nat → Char`, `ByteArray → Nat`.
pub fn arrow_consts(pers: &PersTier, st: &mut AState, a: &NIdx, b: &NIdx) -> Result<EIdx, CheckError> {
    match const_e(pers, st, a) {
        Err(e) => Err(e),
        Ok(ac) => match const_e(pers, st, b) {
            Err(e) => Err(e),
            Ok(bc) => intern_e_forall_e(pers, st, ac, bc),
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:457-458 listCharTy
/// con-leche: ConLeche/Kernel/CoreDefs.lean:504-513 byteLitData
/// con-leche: ConLeche/Kernel/CoreDefs.lean:440-448 strLitOfList
/// `.const n [.zero]`, interned: the `List.{0}`, `List.nil.{0}`,
/// `List.cons.{0}` and `Array.mk.{0}` heads.
pub fn const_e_zero(pers: &PersTier, st: &mut AState, n: &NIdx) -> Result<EIdx, CheckError> {
    match zero_level(st) {
        Err(e) => Err(e),
        Ok(z) => {
            let mut zl: Vec<LIdx> = Vec::new();
            zl.push(z);
            match intern_ls_node(pers, st, zl) {
                Err(e) => Err(e),
                Ok(zs) => intern_e_const(pers, st, n.dup2(), zs),
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:389-395 isValidUTF8TyOk
/// The stored `ByteArray.IsValidUTF8` declaration has the expected shape
/// `ByteArray.IsValidUTF8 : ByteArray → Prop`.
pub fn is_valid_utf8_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match pin_byte_array(st) {
        Err(e) => Err(e),
        Ok(ba) => match const_e(pers, st, &ba) {
            Err(e) => Err(e),
            Ok(bc) => match zero_level(st) {
                Err(e) => Err(e),
                Ok(z) => match intern_e_sort(pers, st, z) {
                    Err(e) => Err(e),
                    Ok(p) => match intern_e_forall_e(pers, st, bc, p) {
                        Err(e) => Err(e),
                        Ok(t) => Ok(lp_free_ty_is(ci, &t)),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:397-405 stringOfByteArrayTyOk
/// The stored `String.ofByteArray` declaration has the expected shape
/// `String.ofByteArray : (b : ByteArray) → ByteArray.IsValidUTF8 b → String`.
pub fn string_of_byte_array_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match pin_byte_array(st) {
        Err(e) => Err(e),
        Ok(ba) => match const_e(pers, st, &ba) {
            Err(e) => Err(e),
            Ok(bc) => match pin_byte_array_is_valid_utf8(st) {
                Err(e) => Err(e),
                Ok(vn) => match const_e(pers, st, &vn) {
                    Err(e) => Err(e),
                    Ok(vc) => match intern_e_bvar(pers, st, 0) {
                        Err(e) => Err(e),
                        Ok(b0) => match intern_e_app(pers, st, vc, b0) {
                            Err(e) => Err(e),
                            Ok(valid) => match pin_string(st) {
                                Err(e) => Err(e),
                                Ok(sn) => match const_e(pers, st, &sn) {
                                    Err(e) => Err(e),
                                    Ok(sc) => match intern_e_forall_e(pers, st, valid, sc) {
                                        Err(e) => Err(e),
                                        Ok(inner) => match intern_e_forall_e(pers, st, bc, inner) {
                                            Err(e) => Err(e),
                                            Ok(t) => Ok(lp_free_ty_is(ci, &t)),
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

/// con-leche: ConLeche/Kernel/CoreDefs.lean:407-414 strTableOk
/// con-leche: ConLeche/Kernel/FEnv.lean:441-446 strTableOkF
/// con-leche: ConLeche/Kernel/CoreDefs.lean:521-528 byteTableOk
/// con-leche: ConLeche/Kernel/FEnv.lean:462-467 byteTableOkF
/// The projection table of `t` at field `i` names `ctor` as the level-free
/// constructor of `np` parameters and `nf` fields: the cited `match
/// env.findProj? t i with | some e => e.ctor == ctor && e.numParams == np &&
/// e.numFields == nf && e.levelParams.isEmpty | none => false`.
pub fn proj_table_ok(pers: &PersTier, fe: &IFEnv, t: &NIdx, i: u64, ctor: &NIdx, np: u64, nf: u64) -> bool {
    match env::ifenv_find_proj(pers, fe, t, i) {
        Some(e) => e.ctor.eq2(ctor) && e.num_params == np && e.num_fields == nf && e.level_params.len() == 0,
        None => false,
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:407-414 strTableOk
/// con-leche: ConLeche/Kernel/FEnv.lean:441-446 strTableOkF
/// **`String` is the structure a string literal is a value of**: the
/// projection table of `String` at field 1 names `String.ofByteArray` as the
/// level-free constructor of no parameters and two fields.  One port of the
/// two spellings.
pub fn str_table_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match pin_string(st) {
        Err(e) => Err(e),
        Ok(sn) => match pin_string_of_byte_array(st) {
            Err(e) => Err(e),
            Ok(ob) => Ok(proj_table_ok(pers, fe, &sn, 1, &ob, 0, 2)),
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:416-418 strGateOk
/// con-leche: ConLeche/Kernel/FEnv.lean:459-460 strGateOkF
/// **The check after the declaration storing `String`**: `String` is the
/// structure a string literal is a value of (`str_table_ok`), and the literal's
/// constants are stored (the layer's `str_lit` flag, `strGateOkF`'s `fe.strLit`).
pub fn str_gate_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match str_table_ok(pers, st, fe) {
        Err(e) => Err(e),
        Ok(t) => Ok(t && fe.str_lit),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:420-426 declStoresString
/// `block.any (·.name == n)`, a loop over the block's records.
pub fn block_has_name(block: &Vec<IConstantInfo>, n: &NIdx) -> bool {
    let mut i: usize = 0;
    loop {
        if i >= block.len() {
            return false;
        }
        if env::i_constant_info_name(&block[i]).eq2(n) {
            return true;
        }
        i = i + 1;
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:420-426 declStoresString
/// Does the declaration store a constant named `String`?  (The installer
/// stores a record under its own name; a quotient record stores a pinned
/// quotient name.)
pub fn decl_stores_string(st: &AState, d: &IDeclaration) -> Result<bool, CheckError> {
    match pin_string(st) {
        Err(e) => Err(e),
        Ok(sn) => match d {
            IDeclaration::IndDecl(block, _) => Ok(block_has_name(block, &sn)),
            IDeclaration::QuotDecl(_, _) => Ok(false),
            IDeclaration::AxiomDecl(cv) => Ok(cv.name.eq2(&sn)),
            IDeclaration::DefnDecl(cv, _, _) => Ok(cv.name.eq2(&sn)),
            IDeclaration::ThmDecl(cv, _) => Ok(cv.name.eq2(&sn)),
            IDeclaration::OpaqueDecl(cv, _) => Ok(cv.name.eq2(&sn)),
        },
    }
}

// The old string-literal rule (task #662)

/// con-leche: ConLeche/Kernel/CoreDefs.lean:440-448 strLitOfList
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:875-887 strLitConsSpine` — the
/// `List.cons` spine of a string literal's old constructor form, from cursor `i`.
/// con-leche writes `s.toList.foldr (init := nil) fun c e => …`; DESIGN.md §3.4
/// turns the closure into the twin's explicit recursion over the character
/// list.  Here the fold is a loop from the last code point down to `i`, one
/// iteration per character (a recursion would be one frame per character of
/// the literal): it interns what the twin's recursion does, in its order, the
/// innermost cell first.
pub fn str_lit_cons_spine(
    pers: &PersTier,
    st: &mut AState,
    cons: &EIdx,
    of_nat: &EIdx,
    nil_e: &EIdx,
    s: &Vec<u32>,
    i: usize,
) -> Result<EIdx, CheckError> {
    let mut k: usize = s.len();
    let mut acc: EIdx = nil_e.dup2();
    loop {
        if k <= i {
            return Ok(acc);
        }
        k = k - 1;
        let c: u64 = s[k] as u64;
        match intern_e_lit(pers, st, expr::literal_nat(nat::from_u64(c))) {
            Err(e) => return Err(e),
            Ok(lit) => match intern_e_app(pers, st, of_nat.dup2(), lit) {
                Err(e) => return Err(e),
                Ok(ch) => match intern_e_app(pers, st, cons.dup2(), ch) {
                    Err(e) => return Err(e),
                    Ok(f) => match intern_e_app(pers, st, f, acc) {
                        Err(e) => return Err(e),
                        Ok(cell) => acc = cell,
                    },
                },
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:440-448 strLitOfList
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:889-911 strLitOfList` — the
/// tail of the cited `do` block, from `let lcN ← pin listConsName` on.  Split
/// off so that the `let` chain does not nest fifteen `match`es deep; the
/// statements are the twin's, in the twin's order.
pub fn str_lit_of_list_rest(
    pers: &PersTier,
    st: &mut AState,
    s: &Vec<u32>,
    zs: &LsIdx,
    ch_c: &EIdx,
    nil_e: &EIdx,
) -> Result<EIdx, CheckError> {
    match pin_list_cons(st) {
        Err(e) => Err(e),
        Ok(lc_n) => match intern_e_const(pers, st, lc_n, zs.dup2()) {
            Err(e) => Err(e),
            Ok(lc) => match intern_e_app(pers, st, lc, ch_c.dup2()) {
                Err(e) => Err(e),
                Ok(cons) => match pin_char_of_nat(st) {
                    Err(e) => Err(e),
                    Ok(co_n) => match const_e(pers, st, &co_n) {
                        Err(e) => Err(e),
                        Ok(of_nat) => {
                            match str_lit_cons_spine(pers, st, &cons, &of_nat, nil_e, s, 0) {
                                Err(e) => Err(e),
                                Ok(spine) => {
                                    match pin_string_of_list(st) {
                                        Err(e) => Err(e),
                                        Ok(sl_n) => match const_e(pers, st, &sl_n) {
                                            Err(e) => Err(e),
                                            Ok(sl) => {
                                                intern_e_app(pers, st, sl, spine)
                                            }
                                        },
                                    }
                                }
                            }
                        }
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:440-448 strLitOfList
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:889-911 strLitOfList` — **the
/// literal's old constructor form** (task #662): `String.ofList (List.cons.{0}
/// Char (Char.ofNat (lit c₁)) (… (List.nil.{0} Char)))` — official v4.36's
/// `string_lit_to_constructor`, which the old string-literal rule
/// (`str_of_list_expand`) compares against.  (upstream's `strLitToConstructor`
/// is now the meaning's form, which nothing executed builds.)
pub fn str_lit_of_list(
    pers: &PersTier,
    st: &mut AState,
    s: &Vec<u32>,
) -> Result<EIdx, CheckError>  {
    match zero_level(st) {
        Err(e) => Err(e),
        Ok(z) => {
            let mut zl: Vec<LIdx> = Vec::new();
            zl.push(z);
            match intern_ls_node(pers, st, zl) {
                Err(e) => Err(e),
                Ok(zs) => match pin_char(st) {
                    Err(e) => Err(e),
                    Ok(ch_n) => match const_e(pers, st, &ch_n) {
                        Err(e) => Err(e),
                        Ok(ch_c) => match pin_list_nil(st) {
                            Err(e) => Err(e),
                            Ok(ln_n) => {
                                match intern_e_const(pers, st, ln_n, zs.dup2()) {
                                    Err(e) => Err(e),
                                    Ok(ln) => {
                                        match intern_e_app(pers, st, ln, ch_c.dup2())
                                        {
                                            Err(e) => Err(e),
                                            Ok(nil_e) => str_lit_of_list_rest(
                                                pers,
                                                st, s, &zs, &ch_c, &nil_e,
                                            ),
                                        }
                                    }
                                }
                            }
                        },
                    },
                },
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:450-455 charTyOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:913-916 charTyOk` — the stored
/// `Char` declaration has the expected shape (`Char : Type`, no level
/// parameters): `string_ty_ok`'s test.
pub fn char_ty_ok(
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    string_ty_ok(st, ci)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:457-458 listCharTy
/// `List.{0} Char`, interned.
pub fn list_char_ty(pers: &PersTier, st: &mut AState) -> Result<EIdx, CheckError> {
    match pin_list(st) {
        Err(e) => Err(e),
        Ok(ln) => match const_e_zero(pers, st, &ln) {
            Err(e) => Err(e),
            Ok(lc) => match pin_char(st) {
                Err(e) => Err(e),
                Ok(ch) => match const_e(pers, st, &ch) {
                    Err(e) => Err(e),
                    Ok(cc) => intern_e_app(pers, st, lc, cc),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:460-465 charOfNatOk
/// The stored `Char.ofNat` is a level-free definition `Char.ofNat : Nat →
/// Char` (its value is the certificates' business).
pub fn char_of_nat_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(nt) => match pin_char(st) {
            Err(e) => Err(e),
            Ok(ch) => match arrow_consts(pers, st, &nt, &ch) {
                Err(e) => Err(e),
                Ok(t) => Ok(defn_lp_free_ty_is(ci, &t)),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:467-472 stringOfListOk
/// The stored `String.ofList` is a level-free definition `String.ofList :
/// List.{0} Char → String` (its value is the certificates' business).
pub fn string_of_list_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match list_char_ty(pers, st) {
        Err(e) => Err(e),
        Ok(lct) => match pin_string(st) {
            Err(e) => Err(e),
            Ok(sn) => match const_e(pers, st, &sn) {
                Err(e) => Err(e),
                Ok(sc) => match intern_e_forall_e(pers, st, lct, sc) {
                    Err(e) => Err(e),
                    Ok(t) => Ok(defn_lp_free_ty_is(ci, &t)),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:474-479 ofListOn
/// con-leche: ConLeche/Kernel/FEnv.lean:448-451 ofListOnF
/// **The old string-literal rule's guard**: `String` is the literal's
/// structure, `String.ofList : List Char → String` and `Char.ofNat : Nat →
/// Char` definitions, `Char : Type`.  The cited `&&` chain, short-circuiting.
pub fn of_list_on(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match str_table_ok(pers, st, fe) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match pin_string_of_list(st) {
            Err(e) => Err(e),
            Ok(sl) => match string_of_list_ok(pers, st, env::ifenv_find(pers, fe, &sl)) {
                Err(e) => Err(e),
                Ok(false) => Ok(false),
                Ok(true) => match pin_char_of_nat(st) {
                    Err(e) => Err(e),
                    Ok(co) => match char_of_nat_ok(pers, st, env::ifenv_find(pers, fe, &co)) {
                        Err(e) => Err(e),
                        Ok(false) => Ok(false),
                        Ok(true) => match pin_char(st) {
                            Err(e) => Err(e),
                            Ok(ch) => char_ty_ok(st, env::ifenv_find(pers, fe, &ch)),
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:481-488 strOfListExpand
/// con-leche: ConLeche/Kernel/FEnv.lean:453-457 strOfListExpandF
/// **The old rule's expansion** (`lazyDeltaStep`): a string literal `a`
/// against an application `b` of the level-free constant `String.ofList`
/// expands to `str_lit_of_list`, where `of_list_on` holds; `None` otherwise.
pub fn str_of_list_expand(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    a: &EIdx,
    b: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if a.tag() == ETAG_LIT && b.tag() == ETAG_APP {
        match view_lit(pers, st, a) {
            None => fail_dangling_e(),
            Some(Literal::StrVal(s)) => match view_app(pers, st, b) {
                None => fail_dangling_e(),
                Some((f, _)) => {
                    if f.tag() == ETAG_CONST {
                        match view_const(pers, st, &f) {
                            None => fail_dangling_e(),
                            Some((c, us)) => match empty_levels(st) {
                                Err(e) => Err(e),
                                Ok(el) => match pin_string_of_list(st) {
                                    Err(e) => Err(e),
                                    Ok(sl) => {
                                        if us.eq2(&el) && c.eq2(&sl) {
                                            match of_list_on(pers, st, fe) {
                                                Err(e) => Err(e),
                                                Ok(true) => {
                                                    let cs: Vec<u32> = expr::str_copy(&s);
                                                    match str_lit_of_list(pers, st, &cs) {
                                                        Err(e) => Err(e),
                                                        Ok(x) => Ok(Some(x)),
                                                    }
                                                }
                                                Ok(false) => Ok(None),
                                            }
                                        } else {
                                            Ok(None)
                                        }
                                    }
                                },
                            },
                        }
                    } else {
                        Ok(None)
                    }
                }
            },
            Some(_) => Ok(None),
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:490-492 ofListGateNames
/// **The names certified for the old string-literal rule**: `String.ofList`
/// and `Char.ofNat`, off the pin table.
pub fn of_list_gate_names(st: &AState) -> Result<Vec<NIdx>, CheckError> {
    match pin_string_of_list(st) {
        Err(e) => Err(e),
        Ok(a) => match pin_char_of_nat(st) {
            Err(e) => Err(e),
            Ok(b) => {
                let out: Vec<NIdx> = Vec::new();
                let out = push_nidx(out, &a);
                Ok(push_nidx(out, &b))
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:504-513 byteLitData
/// The `List.cons` spine of a byte array literal's field, from the last byte
/// down: con-leche's `b.data.toList.foldr (init := nil) fun x e => …`, a loop
/// one iteration per byte (DESIGN.md §3.4), the innermost cell first, as
/// `str_lit_cons_spine`.
pub fn byte_lit_cons_spine(
    pers: &PersTier,
    st: &mut AState,
    cons: &EIdx,
    of_nat: &EIdx,
    nil_e: &EIdx,
    b: &Vec<u8>,
) -> Result<EIdx, CheckError> {
    let mut k: usize = b.len();
    let mut acc: EIdx = nil_e.dup2();
    loop {
        if k == 0 {
            return Ok(acc);
        }
        k = k - 1;
        let x: u64 = b[k] as u64;
        match intern_e_lit(pers, st, expr::literal_nat(nat::from_u64(x))) {
            Err(e) => return Err(e),
            Ok(lit) => match intern_e_app(pers, st, of_nat.dup2(), lit) {
                Err(e) => return Err(e),
                Ok(byte) => match intern_e_app(pers, st, cons.dup2(), byte) {
                    Err(e) => return Err(e),
                    Ok(f) => match intern_e_app(pers, st, f, acc) {
                        Err(e) => return Err(e),
                        Ok(cell) => acc = cell,
                    },
                },
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:504-513 byteLitData
/// The field of a byte array literal: `Array.mk.{0} UInt8 (List.cons.{0} UInt8
/// (UInt8.ofNat (lit b₁)) (… (List.nil.{0} UInt8)))` — official's
/// `byte_array_lit_data`, the reduct of the literal's projection at
/// `ByteArray`'s field 0.
pub fn byte_lit_data(pers: &PersTier, st: &mut AState, b: &Vec<u8>) -> Result<EIdx, CheckError> {
    match pin_uint8(st) {
        Err(e) => Err(e),
        Ok(un) => match const_e(pers, st, &un) {
            Err(e) => Err(e),
            Ok(uc) => match pin_list_nil(st) {
                Err(e) => Err(e),
                Ok(ln) => match const_e_zero(pers, st, &ln) {
                    Err(e) => Err(e),
                    Ok(lnc) => match intern_e_app(pers, st, lnc, uc.dup2()) {
                        Err(e) => Err(e),
                        Ok(nil_e) => match pin_list_cons(st) {
                            Err(e) => Err(e),
                            Ok(lcn) => match const_e_zero(pers, st, &lcn) {
                                Err(e) => Err(e),
                                Ok(lcc) => match intern_e_app(pers, st, lcc, uc.dup2()) {
                                    Err(e) => Err(e),
                                    Ok(cons) => byte_lit_data_rest(pers, st, &uc, &cons, &nil_e, b),
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:504-513 byteLitData
/// The tail of `byte_lit_data`, once `UInt8`, `List.nil.{0} UInt8` and
/// `List.cons.{0} UInt8` are interned: `UInt8.ofNat`, the spine, the
/// `Array.mk.{0} UInt8` head.
pub fn byte_lit_data_rest(
    pers: &PersTier,
    st: &mut AState,
    uc: &EIdx,
    cons: &EIdx,
    nil_e: &EIdx,
    b: &Vec<u8>,
) -> Result<EIdx, CheckError> {
    match pin_uint8_of_nat(st) {
        Err(e) => Err(e),
        Ok(on) => match const_e(pers, st, &on) {
            Err(e) => Err(e),
            Ok(of_nat) => match byte_lit_cons_spine(pers, st, cons, &of_nat, nil_e, b) {
                Err(e) => Err(e),
                Ok(spine) => match pin_array_mk(st) {
                    Err(e) => Err(e),
                    Ok(amn) => match const_e_zero(pers, st, &amn) {
                        Err(e) => Err(e),
                        Ok(amc) => match intern_e_app(pers, st, amc, uc.dup2()) {
                            Err(e) => Err(e),
                            Ok(am) => intern_e_app(pers, st, am, spine),
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:521-528 byteTableOk
/// con-leche: ConLeche/Kernel/FEnv.lean:462-467 byteTableOkF
/// **`ByteArray` is the structure a byte array literal's projection reads**:
/// the projection table of `ByteArray` at field 0 names `ByteArray.mk` as the
/// level-free constructor of no parameters and one field.
pub fn byte_table_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match pin_byte_array(st) {
        Err(e) => Err(e),
        Ok(ba) => match pin_byte_array_mk(st) {
            Err(e) => Err(e),
            Ok(mk) => Ok(proj_table_ok(pers, fe, &ba, 0, &mk, 0, 1)),
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:530-545 litProj?
/// con-leche: ConLeche/Kernel/FEnv.lean:469-479 litProjF?
/// **The projection of a literal** (lean4#16917, official's
/// `reduce_proj_core`): field 0 of `String` at a string literal is the byte
/// array literal of its UTF-8 bytes; field 0 of `ByteArray` at a byte array
/// literal is `byte_lit_data`.  Each where the literal's constants are stored
/// (the `str_lit` flag; `byte_lit_stored_by`) and its structure's table is the
/// expected one.  `None` everywhere else.  The cached spelling (`litProjF?`):
/// the flag and `byteLitStoredBy fe.find?`.
pub fn lit_proj(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    sn: &NIdx,
    i: u64,
    c: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if c.tag() == ETAG_LIT {
        match view_lit(pers, st, c) {
            None => fail_dangling_e(),
            Some(Literal::StrVal(s)) => match pin_string(st) {
                Err(e) => Err(e),
                Ok(stn) => {
                    if sn.eq2(&stn) && i == 0 && fe.str_lit {
                        match str_table_ok(pers, st, fe) {
                            Err(e) => Err(e),
                            Ok(true) => {
                                let bs: Vec<u8> = expr::str_to_utf8(&s);
                                match intern_e_lit(pers, st, expr::literal_bytes(bs)) {
                                    Err(e) => Err(e),
                                    Ok(x) => Ok(Some(x)),
                                }
                            }
                            Ok(false) => Ok(None),
                        }
                    } else {
                        Ok(None)
                    }
                }
            },
            Some(Literal::ByteArrayVal(b)) => match pin_byte_array(st) {
                Err(e) => Err(e),
                Ok(ban) => {
                    if sn.eq2(&ban) && i == 0 && env::byte_lit_stored_by(pers, fe) {
                        match byte_table_ok(pers, st, fe) {
                            Err(e) => Err(e),
                            Ok(true) => match byte_lit_data(pers, st, &b) {
                                Err(e) => Err(e),
                                Ok(x) => Ok(Some(x)),
                            },
                            Ok(false) => Ok(None),
                        }
                    } else {
                        Ok(None)
                    }
                }
            },
            Some(Literal::NatVal(_)) => Ok(None),
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:547-552 byteArrayTyOk
/// The stored `ByteArray` declaration has the expected shape (`ByteArray :
/// Type`): `string_ty_ok`'s test.
pub fn byte_array_ty_ok(st: &mut AState, ci: Option<&IConstantInfo>) -> Result<bool, CheckError> {
    string_ty_ok(st, ci)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:554-559 uint8TyOk
/// The stored `UInt8` declaration has the expected shape (`UInt8 : Type`):
/// `string_ty_ok`'s test.
pub fn uint8_ty_ok(st: &mut AState, ci: Option<&IConstantInfo>) -> Result<bool, CheckError> {
    string_ty_ok(st, ci)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:561-572 arrayTyOk
/// The stored `Array` declaration has the expected shape `Array.{p} : Type p →
/// Type p`: `list_ty_ok`'s test.
pub fn array_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    list_ty_ok(pers, st, ci)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:574-587 arrayMkTyOk
/// The `[p]` arm of `array_mk_ty_ok`: the expected type `∀ (α : Type p)
/// (toList : List.{p} α), Array.{p} α`, interned, against `ty`.
pub fn array_mk_ty_at(pers: &PersTier, st: &mut AState, ty: &EIdx, p: &NIdx) -> Result<bool, CheckError> {
    match intern_l_node(pers, st, LNodeView::Param(p.dup2())) {
        Err(e) => Err(e),
        Ok(pl) => match intern_l_node(pers, st, LNodeView::Succ(pl.dup2())) {
            Err(e) => Err(e),
            Ok(sp) => match intern_e_sort(pers, st, sp) {
                Err(e) => Err(e),
                Ok(sort) => {
                    let mut pv: Vec<LIdx> = Vec::new();
                    pv.push(pl);
                    match intern_ls_node(pers, st, pv) {
                        Err(e) => Err(e),
                        Ok(ps) => match pin_list(st) {
                            Err(e) => Err(e),
                            Ok(li) => match intern_e_const(pers, st, li, ps.dup2()) {
                                Err(e) => Err(e),
                                Ok(lc) => match pin_array(st) {
                                    Err(e) => Err(e),
                                    Ok(ai) => match intern_e_const(pers, st, ai, ps) {
                                        Err(e) => Err(e),
                                        Ok(ac) => array_mk_ty_body(pers, st, ty, sort, lc, ac),
                                    },
                                },
                            },
                        },
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:574-587 arrayMkTyOk
/// The expected type's three nodes over the interned heads, then the one
/// comparison.
pub fn array_mk_ty_body(
    pers: &PersTier,
    st: &mut AState,
    ty: &EIdx,
    sort: EIdx,
    lc: EIdx,
    ac: EIdx,
) -> Result<bool, CheckError> {
    match intern_e_bvar(pers, st, 0) {
        Err(e) => Err(e),
        Ok(b0) => match intern_e_bvar(pers, st, 1) {
            Err(e) => Err(e),
            Ok(b1) => match intern_e_app(pers, st, lc, b0) {
                Err(e) => Err(e),
                Ok(dom) => match intern_e_app(pers, st, ac, b1) {
                    Err(e) => Err(e),
                    Ok(cod) => match intern_e_forall_e(pers, st, dom, cod) {
                        Err(e) => Err(e),
                        Ok(inner) => match intern_e_forall_e(pers, st, sort, inner) {
                            Err(e) => Err(e),
                            Ok(t) => Ok(ty.eq2(&t)),
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:574-587 arrayMkTyOk
/// The stored `Array.mk` declaration has the expected shape `Array.mk.{p} : ∀
/// (α : Type p) (toList : List.{p} α), Array.{p} α`.  The cited pattern match
/// is an equality with the one term it accepts, so the port interns that term
/// and compares handles (as `list_cons_ty_ok`).
pub fn array_mk_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match ci {
        Some(c) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(c);
            if cv.level_params.len() != 1 {
                Ok(false)
            } else {
                let p: NIdx = cv.level_params[0].dup2();
                array_mk_ty_at(pers, st, &cv.ty, &p)
            }
        }
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:589-598 byteArrayMkTyOk
/// The stored `ByteArray.mk` declaration has the expected shape `ByteArray.mk
/// : Array.{0} UInt8 → ByteArray`.
pub fn byte_array_mk_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match pin_array(st) {
        Err(e) => Err(e),
        Ok(an) => match const_e_zero(pers, st, &an) {
            Err(e) => Err(e),
            Ok(ac) => match pin_uint8(st) {
                Err(e) => Err(e),
                Ok(un) => match const_e(pers, st, &un) {
                    Err(e) => Err(e),
                    Ok(uc) => match intern_e_app(pers, st, ac, uc) {
                        Err(e) => Err(e),
                        Ok(dom) => match pin_byte_array(st) {
                            Err(e) => Err(e),
                            Ok(bn) => match const_e(pers, st, &bn) {
                                Err(e) => Err(e),
                                Ok(bc) => match intern_e_forall_e(pers, st, dom, bc) {
                                    Err(e) => Err(e),
                                    Ok(t) => Ok(lp_free_ty_is(ci, &t)),
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:600-608 uint8OfNatTyOk
/// The stored `UInt8.ofNat` declaration has the expected shape `UInt8.ofNat :
/// Nat → UInt8`.
pub fn uint8_of_nat_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    ci: Option<&IConstantInfo>,
) -> Result<bool, CheckError> {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(nt) => match pin_uint8(st) {
            Err(e) => Err(e),
            Ok(un) => match arrow_consts(pers, st, &nt, &un) {
                Err(e) => Err(e),
                Ok(t) => Ok(lp_free_ty_is(ci, &t)),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:610-624 byteLitSupported
/// con-leche: ConLeche/Kernel/DeclCheck.lean:95-106 byteLitSupportedF
/// `nat_lit_supported` plus `ByteArray`, `ByteArray.mk`, `Array`, `Array.mk`,
/// `UInt8`, `UInt8.ofNat`, `List`, `List.nil` and `List.cons` stored with exactly
/// the expected level parameters and types.  Deviation (order of pure
/// conjuncts): `byte_array_supported`'s eight tests, then `UInt8.ofNat`'s,
/// where the cited chain tests `UInt8.ofNat` sixth; every test is a pure
/// lookup and comparison, so the answer is the same.
pub fn byte_lit_supported(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match byte_array_supported(pers, st, fe) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match pin_uint8_of_nat(st) {
            Err(e) => Err(e),
            Ok(un) => uint8_of_nat_ty_ok(pers, st, env::ifenv_find(pers, fe, &un)),
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:634-654 litShapeOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1141-1165 litShapeOk` — **the shape a
/// declaration at a literal's name must have**, its level parameters and type,
/// checked at the declaration; any other name passes.  A declaration check
/// cannot show a kind, so the three `Nat` names are read at the kinds their
/// guards ask for (an inductive at no capabilities, two constructors).  The
/// cited `if`-chain, each name interned only when the chain reaches it.
pub fn lit_shape_ok(
    pers: &PersTier,
    st: &mut AState,
    c: &IConstantInfo,
) -> Result<bool, CheckError> {
    let n: NIdx = env::i_constant_info_name(c);
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(a0) => if n.eq2(&a0) {
            let ci: IConstantInfo =
                IConstantInfo::IndInfo(env::i_constant_info_to_constant_val(c), env::i_ind_caps_default());
            nat_ind_ok(st, Some(&ci))
        } else {
            match pin_nat_zero(st) {
                Err(e) => Err(e),
                Ok(a1) => if n.eq2(&a1) {
                    let ci: IConstantInfo =
                        IConstantInfo::CtorInfo(env::i_constant_info_to_constant_val(c), 0, 0, a0.dup2());
                    nat_zero_ok(pers, st, Some(&ci))
                } else {
                    match pin_nat_succ(st) {
                        Err(e) => Err(e),
                        Ok(a2) => if n.eq2(&a2) {
                            let ci: IConstantInfo =
                                IConstantInfo::CtorInfo(env::i_constant_info_to_constant_val(c), 0, 1, a0.dup2());
                            nat_succ_ok(pers, st, Some(&ci))
                        } else {
                            lit_shape_ok_str(pers, st, &n, c)
                        },
                    }
                },
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:634-654 litShapeOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1141-1165 litShapeOk` — the chain's
/// `String`, `String.ofByteArray` and `List` rungs, split off so the nesting
/// stays readable.
pub fn lit_shape_ok_str(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    c: &IConstantInfo,
) -> Result<bool, CheckError> {
    match pin_string(st) {
        Err(e) => Err(e),
        Ok(a3) => if n.eq2(&a3) {
            string_ty_ok(st, Some(c))
        } else {
            match pin_string_of_byte_array(st) {
                Err(e) => Err(e),
                Ok(a4) => if n.eq2(&a4) {
                    string_of_byte_array_ty_ok(pers, st, Some(c))
                } else {
                    match pin_list(st) {
                        Err(e) => Err(e),
                        Ok(a5) => if n.eq2(&a5) {
                            list_ty_ok(pers, st, Some(c))
                        } else {
                            lit_shape_ok_rest(pers, st, n, c)
                        },
                    }
                },
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:634-654 litShapeOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1141-1165 litShapeOk` — the chain's
/// `List.nil`, `List.cons` and `ByteArray` rungs.
pub fn lit_shape_ok_rest(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    c: &IConstantInfo,
) -> Result<bool, CheckError> {
    match pin_list_nil(st) {
        Err(e) => Err(e),
        Ok(a6) => if n.eq2(&a6) {
            list_nil_ty_ok(pers, st, Some(c))
        } else {
            match pin_list_cons(st) {
                Err(e) => Err(e),
                Ok(a7) => if n.eq2(&a7) {
                    list_cons_ty_ok(pers, st, Some(c))
                } else {
                    match pin_byte_array(st) {
                        Err(e) => Err(e),
                        Ok(a8) => if n.eq2(&a8) {
                            byte_array_ty_ok(st, Some(c))
                        } else {
                            lit_shape_ok_bytes(pers, st, n, c)
                        },
                    }
                },
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:634-654 litShapeOk
/// The chain's last five rungs (`ByteArray.mk`, `Array`, `Array.mk`, `UInt8`,
/// `UInt8.ofNat`) and its `true`.
pub fn lit_shape_ok_bytes(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    c: &IConstantInfo,
) -> Result<bool, CheckError> {
    match pin_byte_array_mk(st) {
        Err(e) => Err(e),
        Ok(a9) => if n.eq2(&a9) {
            byte_array_mk_ty_ok(pers, st, Some(c))
        } else {
            match pin_array(st) {
                Err(e) => Err(e),
                Ok(a10) => if n.eq2(&a10) {
                    array_ty_ok(pers, st, Some(c))
                } else {
                    match pin_array_mk(st) {
                        Err(e) => Err(e),
                        Ok(a11) => if n.eq2(&a11) {
                            array_mk_ty_ok(pers, st, Some(c))
                        } else {
                            match pin_uint8(st) {
                                Err(e) => Err(e),
                                Ok(a12) => if n.eq2(&a12) {
                                    uint8_ty_ok(st, Some(c))
                                } else {
                                    match pin_uint8_of_nat(st) {
                                        Err(e) => Err(e),
                                        Ok(a13) => if n.eq2(&a13) {
                                            uint8_of_nat_ty_ok(pers, st, Some(c))
                                        } else {
                                            Ok(true)
                                        },
                                    }
                                },
                            }
                        },
                    }
                },
            }
        },
    }
}

// ---------------------------------------------------------------------------
// Structural-`Nat` literal acceleration (`Core.lean:726-1172`)
//
// con-leche's certified fast path: an operation participates only when its
// defining recurrence equations hold by definitional equality — checked once,
// at its check, so *presence in the store is the certificate*.  The nineteen
// reserved names are interned here exactly as the literal guards' are; the
// `ConLeche.Name` values are `con_ron_core::kernel::core_k`'s own, so the two
// crates cannot spell a reserved name differently.
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/CoreDefs.lean:686 natPredName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1175-1176 natPredName`.
pub fn nat_pred_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_pred(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:687 natAddName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1177-1178 natAddName`.
pub fn nat_add_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_add(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:688 natSubName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1179-1180 natSubName`.
pub fn nat_sub_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_sub(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:689 natMulName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1181-1182 natMulName`.
pub fn nat_mul_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_mul(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:690 natPowName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1183-1184 natPowName`.
pub fn nat_pow_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_pow(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:691 natBeqName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1185-1186 natBeqName`.
pub fn nat_beq_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_beq(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:692 natBleName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1187-1188 natBleName`.
pub fn nat_ble_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_ble(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:693 natDivName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1189-1190 natDivName`.
pub fn nat_div_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_div(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:694 natModName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1191-1192 natModName`.
pub fn nat_mod_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_mod(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:695 natGcdName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1193-1194 natGcdName`.
pub fn nat_gcd_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_gcd(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:696 natLandName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1195-1196 natLandName`.
pub fn nat_land_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_land(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:697 natLorName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1197-1198 natLorName`.
pub fn nat_lor_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_lor(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:698 natXorName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1199-1200 natXorName`.
pub fn nat_xor_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_xor(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:699 natShiftLeftName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1201-1202 natShiftLeftName`.
pub fn nat_shift_left_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_shift_left(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:700 natShiftRightName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1203-1204 natShiftRightName`.
pub fn nat_shift_right_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_nat_shift_right(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:701 boolName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1205-1206 boolName`.
pub fn bool_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_bool(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:713 boolTrueName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1207-1208 boolTrueName`.
pub fn bool_true_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_bool_true(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:714 boolFalseName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1209-1210 boolFalseName`.
pub fn bool_false_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_bool_false(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:703-705 eagerReduceName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1211-1212 eagerReduceName`.
pub fn eager_reduce_name(st: &mut AState) -> Result<NIdx, CheckError> {
    pin_eager_reduce(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:707-712 Expr.isEagerReduce
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1214-1234 isEagerReduce` — is `e` of the
/// form `eagerReduce _ _` (official `is_eager_reduce`): the head constant
/// `eagerReduce`, exactly two arguments, any universe levels.
pub fn is_eager_reduce(pers: &PersTier, st: &mut AState, h: &EIdx) -> Result<bool, CheckError> {
    if h.tag() == ETAG_APP {
        match view_app(pers, st, h) {
            None => fail_dangling_e(),
            Some((f, _y)) => if f.tag() == ETAG_APP {
                match view_app(pers, st, &f) {
                    None => fail_dangling_e(),
                    Some((g, _x)) => if g.tag() == ETAG_CONST {
                        match view_const(pers, st, &g) {
                            None => fail_dangling_e(),
                            Some((c, _us)) => match eager_reduce_name(st) {
                                Err(e) => Err(e),
                                Ok(er) => Ok(c.eq2(&er)),
                            },
                        }
                    } else {
                        Ok(false)
                    },
                }
            } else {
                Ok(false)
            },
        }
    } else {
        Ok(false)
    }
}

/// con-leche: none — the `List NIdx` accumulator Lean's list literal hides
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1236-1242 natOpNames` — push one
/// interned name onto a `Vec`, so the name lists below read as the twin's
/// bracket literals do.
pub fn push_nidx(out: Vec<NIdx>, n: &NIdx) -> Vec<NIdx> {
    let mut out = out;
    out.push(n.dup2());
    out
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:717-725 natOpNames
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1236-1242 natOpNames` — the certified
/// structural-`Nat` operations.
pub fn nat_op_names(st: &mut AState) -> Result<Vec<NIdx>, CheckError> {
    match nat_pred_name(st) {
        Err(e) => Err(e),
        Ok(a) => match nat_add_name(st) {
            Err(e) => Err(e),
            Ok(b) => match nat_sub_name(st) {
                Err(e) => Err(e),
                Ok(c) => match nat_mul_name(st) {
                    Err(e) => Err(e),
                    Ok(d) => match nat_pow_name(st) {
                        Err(e) => Err(e),
                        Ok(f) => match nat_beq_name(st) {
                            Err(e) => Err(e),
                            Ok(g) => match nat_ble_name(st) {
                                Err(e) => Err(e),
                                Ok(h) => {
                                    let out: Vec<NIdx> = Vec::new();
                                    let out = push_nidx(out, &a);
                                    let out = push_nidx(out, &b);
                                    let out = push_nidx(out, &c);
                                    let out = push_nidx(out, &d);
                                    let out = push_nidx(out, &f);
                                    let out = push_nidx(out, &g);
                                    Ok(push_nidx(out, &h))
                                }
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:727-740 natDivModNames
/// con-leche: ConLeche/Kernel/CoreDefs.lean:792-807 reservedRecName
/// Lean twin: `proof/ConRon/Arena/Core.lean:590-600 reservedRecBool` — the last three
/// disjuncts: `n == boolName || n == boolTrueName || n == boolFalseName`.
pub fn reserved_rec_bool(st: &AState, n: &NIdx) -> Result<bool, CheckError> {
    match pin_bool(st) {
        Err(e) => Err(e),
        Ok(b) => {
            if n.eq2(&b) {
                Ok(true)
            } else {
                match pin_bool_true(st) {
                    Err(e) => Err(e),
                    Ok(t) => {
                        if n.eq2(&t) {
                            Ok(true)
                        } else {
                            match pin_bool_false(st) {
                                Err(e) => Err(e),
                                Ok(f) => Ok(n.eq2(&f)),
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:727-740 natDivModNames
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1244-1250 natDivModNames` — the
/// WF-recursive operations with a *pinned-declaration* certified fast path.
pub fn nat_div_mod_names(st: &mut AState) -> Result<Vec<NIdx>, CheckError> {
    match nat_div_name(st) {
        Err(e) => Err(e),
        Ok(a) => match nat_mod_name(st) {
            Err(e) => Err(e),
            Ok(b) => match nat_gcd_name(st) {
                Err(e) => Err(e),
                Ok(c) => match nat_land_name(st) {
                    Err(e) => Err(e),
                    Ok(d) => match nat_lor_name(st) {
                        Err(e) => Err(e),
                        Ok(f) => match nat_xor_name(st) {
                            Err(e) => Err(e),
                            Ok(g) => match nat_shift_left_name(st) {
                                Err(e) => Err(e),
                                Ok(h) => match nat_shift_right_name(st) {
                                    Err(e) => Err(e),
                                    Ok(i) => {
                                        let out: Vec<NIdx> = Vec::new();
                                        let out = push_nidx(out, &a);
                                        let out = push_nidx(out, &b);
                                        let out = push_nidx(out, &c);
                                        let out = push_nidx(out, &d);
                                        let out = push_nidx(out, &f);
                                        let out = push_nidx(out, &g);
                                        let out = push_nidx(out, &h);
                                        Ok(push_nidx(out, &i))
                                    }
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:742-743 byteArraySizeName
/// `ByteArray.size`, off the pin table.
pub fn byte_array_size_name(st: &AState) -> Result<NIdx, CheckError> {
    pin_byte_array_size(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:745-746 byteArrayGetAsNatName
/// `ByteArray.getAsNat!`, off the pin table.
pub fn byte_array_get_as_nat_name(st: &AState) -> Result<NIdx, CheckError> {
    pin_byte_array_get_as_nat(st)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:748-753 byteOpNames
/// **The certified byte array operations** (lean4#16917): `ByteArray.size`,
/// `ByteArray.getAsNat!` and `UInt8.ofNat`.
pub fn byte_op_names(st: &AState) -> Result<Vec<NIdx>, CheckError> {
    match byte_array_size_name(st) {
        Err(e) => Err(e),
        Ok(a) => match byte_array_get_as_nat_name(st) {
            Err(e) => Err(e),
            Ok(b) => match pin_uint8_of_nat(st) {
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

/// con-leche: ConLeche/Kernel/CoreDefs.lean:755-760 natOpName
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1269-1282 natOpName` — **the certified
/// operations' names**: the fast path fires on them by name, so only a
/// definition may take one (`checkConstantVal`, `reservedRecName`): the
/// structural `Nat` operations, the WF-recursive ones, the byte array
/// operations and the old string-literal rule's two names.
pub fn nat_op_name(st: &mut AState, n: &NIdx) -> Result<bool, CheckError> {
    match nat_op_names(st) {
        Err(e) => Err(e),
        Ok(ops) => if env::nidx_vec_contains(&ops, n) {
            Ok(true)
        } else {
            match nat_div_mod_names(st) {
                Err(e) => Err(e),
                Ok(dms) => if env::nidx_vec_contains(&dms, n) {
                    Ok(true)
                } else {
                    match byte_op_names(st) {
                        Err(e) => Err(e),
                        Ok(bs) => if env::nidx_vec_contains(&bs, n) {
                            Ok(true)
                        } else {
                            match of_list_gate_names(st) {
                                Err(e) => Err(e),
                                Ok(gs) => Ok(env::nidx_vec_contains(&gs, n)),
                            }
                        },
                    }
                },
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:785-790 litGuardNames
/// Lean twin: `proof/ConRon/Arena/Core.lean:566-588 litGuardNames` — the names
/// whose declarations `litShapeOk` pins: the `Nat` guard's three, `String`,
/// `String.ofByteArray`, the `List` trio and the byte array literal's six, off
/// the pin table (every one is pinned).
pub fn lit_guard_names(st: &AState) -> Result<Vec<NIdx>, CheckError> {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(a) => match pin_nat_zero(st) {
            Err(e) => Err(e),
            Ok(b) => match pin_nat_succ(st) {
                Err(e) => Err(e),
                Ok(c) => match pin_string(st) {
                    Err(e) => Err(e),
                    Ok(d) => match pin_string_of_byte_array(st) {
                        Err(e) => Err(e),
                        Ok(f) => match pin_list(st) {
                            Err(e) => Err(e),
                            Ok(g) => match pin_list_nil(st) {
                                Err(e) => Err(e),
                                Ok(h) => match pin_list_cons(st) {
                                    Err(e) => Err(e),
                                    Ok(i) => {
                                        let out: Vec<NIdx> = Vec::new();
                                        let out = push_nidx(out, &a);
                                        let out = push_nidx(out, &b);
                                        let out = push_nidx(out, &c);
                                        let out = push_nidx(out, &d);
                                        let out = push_nidx(out, &f);
                                        let out = push_nidx(out, &g);
                                        let out = push_nidx(out, &h);
                                        lit_guard_names_bytes(st, push_nidx(out, &i))
                                    }
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:785-790 litGuardNames
/// The list's last six: the byte array literal's `ByteArray`, `ByteArray.mk`,
/// `Array`, `Array.mk`, `UInt8`, `UInt8.ofNat`.
pub fn lit_guard_names_bytes(st: &AState, out: Vec<NIdx>) -> Result<Vec<NIdx>, CheckError> {
    match pin_byte_array(st) {
        Err(e) => Err(e),
        Ok(a) => match pin_byte_array_mk(st) {
            Err(e) => Err(e),
            Ok(b) => match pin_array(st) {
                Err(e) => Err(e),
                Ok(c) => match pin_array_mk(st) {
                    Err(e) => Err(e),
                    Ok(d) => match pin_uint8(st) {
                        Err(e) => Err(e),
                        Ok(f) => match pin_uint8_of_nat(st) {
                            Err(e) => Err(e),
                            Ok(g) => {
                                let out = push_nidx(out, &a);
                                let out = push_nidx(out, &b);
                                let out = push_nidx(out, &c);
                                let out = push_nidx(out, &d);
                                let out = push_nidx(out, &f);
                                Ok(push_nidx(out, &g))
                            }
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:792-807 reservedRecName
/// Lean twin: `proof/ConRon/Arena/Core.lean:602-625 reservedRecName` — **a name no
/// block RECURSOR may take**: one a literal guard looks up, one of the
/// certified `Nat` or byte array operations, one of the old string-literal
/// rule's two names, or `Bool` and its two constructors, whose stored entries
/// the certified operations' guards read.  The basis names are
/// `basisNamesOk`'s (a pinned block's own recursor carries one).  The cited
/// `||` chain, each list read off the pin table (handle equality).
pub fn reserved_rec_name(st: &mut AState, n: &NIdx) -> Result<bool, CheckError> {
    match lit_guard_names(st) {
        Err(e) => Err(e),
        Ok(ls) => {
            if env::nidx_vec_contains(&ls, n) {
                Ok(true)
            } else {
                match nat_op_names(st) {
                    Err(e) => Err(e),
                    Ok(os) => {
                        if env::nidx_vec_contains(&os, n) {
                            Ok(true)
                        } else {
                            match nat_div_mod_names(st) {
                                Err(e) => Err(e),
                                Ok(ds) => {
                                    if env::nidx_vec_contains(&ds, n) {
                                        Ok(true)
                                    } else {
                                        reserved_rec_rest(st, n)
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

/// con-leche: ConLeche/Kernel/CoreDefs.lean:792-807 reservedRecName
/// The chain's tail: `byteOpNames.contains n || ofListGateNames.contains n`,
/// then the `Bool` trio (`reserved_rec_bool`).
pub fn reserved_rec_rest(st: &mut AState, n: &NIdx) -> Result<bool, CheckError> {
    match byte_op_names(st) {
        Err(e) => Err(e),
        Ok(bs) => {
            if env::nidx_vec_contains(&bs, n) {
                Ok(true)
            } else {
                match of_list_gate_names(st) {
                    Err(e) => Err(e),
                    Ok(gs) => {
                        if env::nidx_vec_contains(&gs, n) {
                            Ok(true)
                        } else {
                            reserved_rec_bool(st, n)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: none — the fifteen reserved `Nat`-operation handles, interned once
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1284-1307 natOpDeps` — the twin
/// opens `natOpDeps`, `natOpEquations` and `natBinOpOfName?` with the same
/// `let`s (the last without `pred`); the port interns them once into a record
/// so the functions read as the twin's `if` chains do and the pin cost is paid
/// once per call rather than per name.
pub struct NatOpPins {
    pub pr: NIdx,
    pub ad: NIdx,
    pub su: NIdx,
    pub mu: NIdx,
    pub po: NIdx,
    pub be: NIdx,
    pub bl: NIdx,
    pub di: NIdx,
    pub mo: NIdx,
    pub gc: NIdx,
    pub la: NIdx,
    pub lo: NIdx,
    pub xo: NIdx,
    pub sl: NIdx,
    pub sr: NIdx,
}

/// con-leche: none — the fifteen reserved `Nat`-operation handles, interned once
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1284-1307 natOpDeps` — the `let`
/// prefix, once.
pub fn nat_op_pins(st: &mut AState) -> Result<NatOpPins, CheckError> {
    match nat_pred_name(st) {
        Err(e) => Err(e),
        Ok(pr) => match nat_add_name(st) {
            Err(e) => Err(e),
            Ok(ad) => match nat_sub_name(st) {
                Err(e) => Err(e),
                Ok(su) => match nat_mul_name(st) {
                    Err(e) => Err(e),
                    Ok(mu) => match nat_pow_name(st) {
                        Err(e) => Err(e),
                        Ok(po) => match nat_beq_name(st) {
                            Err(e) => Err(e),
                            Ok(be) => match nat_ble_name(st) {
                                Err(e) => Err(e),
                                Ok(bl) => nat_op_pins_rest(st, pr, ad, su, mu, po, be, bl),
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: none — the fifteen reserved `Nat`-operation handles, interned once
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1284-1307 natOpDeps` — the last eight
/// of the `let` prefix.
pub fn nat_op_pins_rest(
    st: &mut AState,
    pr: NIdx,
    ad: NIdx,
    su: NIdx,
    mu: NIdx,
    po: NIdx,
    be: NIdx,
    bl: NIdx,
) -> Result<NatOpPins, CheckError> {
    match nat_div_name(st) {
        Err(e) => Err(e),
        Ok(di) => match nat_mod_name(st) {
            Err(e) => Err(e),
            Ok(mo) => match nat_gcd_name(st) {
                Err(e) => Err(e),
                Ok(gc) => match nat_land_name(st) {
                    Err(e) => Err(e),
                    Ok(la) => match nat_lor_name(st) {
                        Err(e) => Err(e),
                        Ok(lo) => match nat_xor_name(st) {
                            Err(e) => Err(e),
                            Ok(xo) => match nat_shift_left_name(st) {
                                Err(e) => Err(e),
                                Ok(sl) => match nat_shift_right_name(st) {
                                    Err(e) => Err(e),
                                    Ok(sr) => Ok(NatOpPins {
                                        pr,
                                        ad,
                                        su,
                                        mu,
                                        po,
                                        be,
                                        bl,
                                        di,
                                        mo,
                                        gc,
                                        la,
                                        lo,
                                        xo,
                                        sl,
                                        sr,
                                    }),
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:809-832 natOpDeps
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1284-1307 natOpDeps` — the operations
/// (transitively) involved in `c`'s recurrences.  The cited `if … else if …`
/// chain, arm for arm; the empty tail is `[]`.
pub fn nat_op_deps(st: &mut AState, c: &NIdx) -> Result<Vec<NIdx>, CheckError> {
    match nat_op_pins(st) {
        Err(e) => Err(e),
        Ok(p) => {
            let out: Vec<NIdx> = Vec::new();
            if c.eq2(&p.pr) {
                Ok(push_nidx(out, &p.pr))
            } else if c.eq2(&p.ad) {
                Ok(push_nidx(out, &p.ad))
            } else if c.eq2(&p.su) {
                let out = push_nidx(out, &p.pr);
                Ok(push_nidx(out, &p.su))
            } else if c.eq2(&p.mu) {
                let out = push_nidx(out, &p.ad);
                Ok(push_nidx(out, &p.mu))
            } else if c.eq2(&p.po) {
                let out = push_nidx(out, &p.ad);
                let out = push_nidx(out, &p.mu);
                Ok(push_nidx(out, &p.po))
            } else if c.eq2(&p.be) {
                Ok(push_nidx(out, &p.be))
            } else if c.eq2(&p.bl) {
                Ok(push_nidx(out, &p.bl))
            } else if c.eq2(&p.di) {
                let out = push_nidx(out, &p.pr);
                let out = push_nidx(out, &p.su);
                let out = push_nidx(out, &p.bl);
                Ok(push_nidx(out, &p.di))
            } else if c.eq2(&p.mo) {
                let out = push_nidx(out, &p.pr);
                let out = push_nidx(out, &p.su);
                let out = push_nidx(out, &p.bl);
                Ok(push_nidx(out, &p.mo))
            } else if c.eq2(&p.gc) {
                let out = push_nidx(out, &p.bl);
                let out = push_nidx(out, &p.mo);
                Ok(push_nidx(out, &p.gc))
            } else if c.eq2(&p.la) {
                let out = push_nidx(out, &p.ad);
                let out = push_nidx(out, &p.mu);
                let out = push_nidx(out, &p.bl);
                let out = push_nidx(out, &p.di);
                let out = push_nidx(out, &p.mo);
                Ok(push_nidx(out, &p.la))
            } else if c.eq2(&p.lo) {
                let out = push_nidx(out, &p.ad);
                let out = push_nidx(out, &p.su);
                let out = push_nidx(out, &p.mu);
                let out = push_nidx(out, &p.bl);
                let out = push_nidx(out, &p.di);
                let out = push_nidx(out, &p.mo);
                Ok(push_nidx(out, &p.lo))
            } else if c.eq2(&p.xo) {
                let out = push_nidx(out, &p.ad);
                let out = push_nidx(out, &p.mu);
                let out = push_nidx(out, &p.bl);
                let out = push_nidx(out, &p.di);
                let out = push_nidx(out, &p.mo);
                Ok(push_nidx(out, &p.xo))
            } else if c.eq2(&p.sl) {
                let out = push_nidx(out, &p.su);
                let out = push_nidx(out, &p.mu);
                let out = push_nidx(out, &p.bl);
                Ok(push_nidx(out, &p.sl))
            } else if c.eq2(&p.sr) {
                let out = push_nidx(out, &p.su);
                let out = push_nidx(out, &p.bl);
                let out = push_nidx(out, &p.di);
                Ok(push_nidx(out, &p.sr))
            } else {
                Ok(out)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1309-1314 natAp1` — `ap1 n a`, one of
/// the equation builder's three local lambdas.  DESIGN.md §3.4 forbids the
/// closure, so each is a named function.
pub fn nat_ap1(pers: &PersTier, st: &mut AState, n: &NIdx, a: &EIdx) -> Result<EIdx, CheckError> {
    match const_e(pers, st, n) {
        Err(e) => Err(e),
        Ok(f) => intern_e_app(pers, st, f, a.dup2()),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1316-1319 natAp2` — `ap2 n a b`.
pub fn nat_ap2(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    a: &EIdx,
    b: &EIdx,
) -> Result<EIdx, CheckError> {
    match nat_ap1(pers, st, n, a) {
        Err(e) => Err(e),
        Ok(f) => intern_e_app(pers, st, f, b.dup2()),
    }
}

/// con-leche: none — the `List (Expr × Expr)` accumulator Lean's list literal hides
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1321-1384 natOpEquations` — push one
/// equation onto the result `Vec`.
pub fn push_eq(out: Vec<(EIdx, EIdx)>, l: &EIdx, r: &EIdx) -> Vec<(EIdx, EIdx)> {
    let mut out = out;
    out.push((l.dup2(), r.dup2()));
    out
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1321-1384 natOpEquations` — the
/// comparands the cited `let` block opens with: the two free variables, `0`,
/// the two successors and the two `Bool` constructors.
pub struct NatEqCtx {
    pub x: EIdx,
    pub y: EIdx,
    pub z: EIdx,
    pub s_n: NIdx,
    pub sx: EIdx,
    pub sy: EIdx,
    pub b_t: EIdx,
    pub b_f: EIdx,
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1321-1384 natOpEquations` — the `let`
/// prefix, as its own function.
pub fn nat_eq_ctx(pers: &PersTier, st: &mut AState, d: u64) -> Result<NatEqCtx, CheckError> {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(n_n) => match const_e(pers, st, &n_n) {
            Err(e) => Err(e),
            Ok(nat_ty) => match intern_e_fvar(pers, st, d, nat_ty.dup2()) {
                Err(e) => Err(e),
                Ok(x) => match intern_e_fvar(pers, st, d + 1, nat_ty) {
                    Err(e) => Err(e),
                    Ok(y) => match pin_nat_zero(st) {
                        Err(e) => Err(e),
                        Ok(z_n) => match const_e(pers, st, &z_n) {
                            Err(e) => Err(e),
                            Ok(z) => match pin_nat_succ(st) {
                                Err(e) => Err(e),
                                Ok(s_n) => nat_eq_ctx_rest(pers, st, x, y, z, s_n),
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1321-1384 natOpEquations` — the last
/// four `let`s of the prefix.
pub fn nat_eq_ctx_rest(
    pers: &PersTier,
    st: &mut AState,
    x: EIdx,
    y: EIdx,
    z: EIdx,
    s_n: NIdx,
) -> Result<NatEqCtx, CheckError> {
    match nat_ap1(pers, st, &s_n, &x) {
        Err(e) => Err(e),
        Ok(sx) => match nat_ap1(pers, st, &s_n, &y) {
            Err(e) => Err(e),
            Ok(sy) => match bool_true_name(st) {
                Err(e) => Err(e),
                Ok(bt_n) => match const_e(pers, st, &bt_n) {
                    Err(e) => Err(e),
                    Ok(b_t) => match bool_false_name(st) {
                        Err(e) => Err(e),
                        Ok(bf_n) => match const_e(pers, st, &bf_n) {
                            Err(e) => Err(e),
                            Ok(b_f) => Ok(NatEqCtx {
                                x,
                                y,
                                z,
                                s_n,
                                sx,
                                sy,
                                b_t,
                                b_f,
                            }),
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1321-1384 natOpEquations` — the
/// defining recurrence equations of a structural-`Nat` operation, over
/// constructor forms with free variables `d`, `d + 1` (binder-free, so the
/// equation sides carry no annotations).  Run by the install, never by
/// reduction.
pub fn nat_op_equations(
    pers: &PersTier,
    st: &mut AState,
    d: u64,
    c: &NIdx,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    match nat_eq_ctx(pers, st, d) {
        Err(e) => Err(e),
        Ok(cx) => match nat_op_pins(st) {
            Err(e) => Err(e),
            Ok(p) => nat_op_equations_at(pers, st, &cx, &p, c),
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1321-1384 natOpEquations` — the cited
/// seven-way `if` chain, once the comparands are interned.
pub fn nat_op_equations_at(
    pers: &PersTier,
    st: &mut AState,
    cx: &NatEqCtx,
    p: &NatOpPins,
    c: &NIdx,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    let out: Vec<(EIdx, EIdx)> = Vec::new();
    if c.eq2(&p.pr) {
        match nat_ap1(pers, st, c, &cx.z) {
            Err(e) => Err(e),
            Ok(l1) => match nat_ap1(pers, st, c, &cx.sx) {
                Err(e) => Err(e),
                Ok(l2) => {
                    let out = push_eq(out, &l1, &cx.z);
                    Ok(push_eq(out, &l2, &cx.x))
                }
            },
        }
    } else if c.eq2(&p.ad) {
        match nat_ap2(pers, st, c, &cx.x, &cx.z) {
            Err(e) => Err(e),
            Ok(l1) => match nat_ap2(pers, st, c, &cx.x, &cx.sy) {
                Err(e) => Err(e),
                Ok(l2) => match nat_ap2(pers, st, c, &cx.x, &cx.y) {
                    Err(e) => Err(e),
                    Ok(inner) => match nat_ap1(pers, st, &cx.s_n, &inner) {
                        Err(e) => Err(e),
                        Ok(r2) => {
                            let out = push_eq(out, &l1, &cx.x);
                            Ok(push_eq(out, &l2, &r2))
                        }
                    },
                },
            },
        }
    } else if c.eq2(&p.su) {
        match nat_ap2(pers, st, c, &cx.x, &cx.z) {
            Err(e) => Err(e),
            Ok(l1) => match nat_ap2(pers, st, c, &cx.x, &cx.sy) {
                Err(e) => Err(e),
                Ok(l2) => match nat_ap2(pers, st, c, &cx.x, &cx.y) {
                    Err(e) => Err(e),
                    Ok(inner) => match nat_ap1(pers, st, &p.pr, &inner) {
                        Err(e) => Err(e),
                        Ok(r2) => {
                            let out = push_eq(out, &l1, &cx.x);
                            Ok(push_eq(out, &l2, &r2))
                        }
                    },
                },
            },
        }
    } else if c.eq2(&p.mu) {
        match nat_ap2(pers, st, c, &cx.x, &cx.z) {
            Err(e) => Err(e),
            Ok(l1) => match nat_ap2(pers, st, c, &cx.x, &cx.sy) {
                Err(e) => Err(e),
                Ok(l2) => match nat_ap2(pers, st, c, &cx.x, &cx.y) {
                    Err(e) => Err(e),
                    Ok(inner) => match nat_ap2(pers, st, &p.ad, &inner, &cx.x) {
                        Err(e) => Err(e),
                        Ok(r2) => {
                            let out = push_eq(out, &l1, &cx.z);
                            Ok(push_eq(out, &l2, &r2))
                        }
                    },
                },
            },
        }
    } else if c.eq2(&p.po) {
        nat_op_equations_pow(pers, st, cx, p, c, out)
    } else if c.eq2(&p.be) {
        nat_op_equations_beq(pers, st, cx, c, out)
    } else if c.eq2(&p.bl) {
        nat_op_equations_ble(pers, st, cx, c, out)
    } else {
        Ok(out)
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1321-1384 natOpEquations` — the `pow`
/// arm, whose first right-hand side is `Nat.succ Nat.zero`.
pub fn nat_op_equations_pow(
    pers: &PersTier,
    st: &mut AState,
    cx: &NatEqCtx,
    p: &NatOpPins,
    c: &NIdx,
    out: Vec<(EIdx, EIdx)>,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    match nat_ap2(pers, st, c, &cx.x, &cx.z) {
        Err(e) => Err(e),
        Ok(l1) => match nat_ap1(pers, st, &cx.s_n, &cx.z) {
            Err(e) => Err(e),
            Ok(sz) => match nat_ap2(pers, st, c, &cx.x, &cx.sy) {
                Err(e) => Err(e),
                Ok(l2) => match nat_ap2(pers, st, c, &cx.x, &cx.y) {
                    Err(e) => Err(e),
                    Ok(inner) => match nat_ap2(pers, st, &p.mu, &inner, &cx.x) {
                        Err(e) => Err(e),
                        Ok(r2) => {
                            let out = push_eq(out, &l1, &sz);
                            Ok(push_eq(out, &l2, &r2))
                        }
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1321-1384 natOpEquations` — the `beq`
/// arm's four equations.
pub fn nat_op_equations_beq(
    pers: &PersTier,
    st: &mut AState,
    cx: &NatEqCtx,
    c: &NIdx,
    out: Vec<(EIdx, EIdx)>,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    match nat_ap2(pers, st, c, &cx.z, &cx.z) {
        Err(e) => Err(e),
        Ok(l1) => match nat_ap2(pers, st, c, &cx.z, &cx.sy) {
            Err(e) => Err(e),
            Ok(l2) => match nat_ap2(pers, st, c, &cx.sx, &cx.z) {
                Err(e) => Err(e),
                Ok(l3) => match nat_ap2(pers, st, c, &cx.sx, &cx.sy) {
                    Err(e) => Err(e),
                    Ok(l4) => match nat_ap2(pers, st, c, &cx.x, &cx.y) {
                        Err(e) => Err(e),
                        Ok(r4) => {
                            let out = push_eq(out, &l1, &cx.b_t);
                            let out = push_eq(out, &l2, &cx.b_f);
                            let out = push_eq(out, &l3, &cx.b_f);
                            Ok(push_eq(out, &l4, &r4))
                        }
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:834-863 natOpEquations
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1321-1384 natOpEquations` — the `ble`
/// arm's three equations.
pub fn nat_op_equations_ble(
    pers: &PersTier,
    st: &mut AState,
    cx: &NatEqCtx,
    c: &NIdx,
    out: Vec<(EIdx, EIdx)>,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    match nat_ap2(pers, st, c, &cx.z, &cx.y) {
        Err(e) => Err(e),
        Ok(l1) => match nat_ap2(pers, st, c, &cx.sx, &cx.z) {
            Err(e) => Err(e),
            Ok(l2) => match nat_ap2(pers, st, c, &cx.sx, &cx.sy) {
                Err(e) => Err(e),
                Ok(l3) => match nat_ap2(pers, st, c, &cx.x, &cx.y) {
                    Err(e) => Err(e),
                    Ok(r3) => {
                        let out = push_eq(out, &l1, &cx.b_t);
                        let out = push_eq(out, &l2, &cx.b_f);
                        Ok(push_eq(out, &l3, &r3))
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:270-274 NatBinOp
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1437-1443 NatBinOp` — the fourteen
/// binary `Nat` operations the kernel computes on literals, in the order of
/// `reduceNat`'s name test.  `reduce_nat_bin` finds the operation once
/// (`nat_bin_op_of_name`) and dispatches on it (`nat_bin_op_result`).
pub enum NatBinOp {
    Add,
    Sub,
    Mul,
    Pow,
    Beq,
    Ble,
    Div,
    Mod,
    Gcd,
    Land,
    Lor,
    Xor,
    ShiftLeft,
    ShiftRight,
}

/// con-leche: ConLeche/Cached/StateC.lean:304-319 NatBinOp.result
/// con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal
/// con-leche: ConLeche/Cached/StateC.lean:339-348 natResultRefused
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1445-1478 natBinOpResult` — the
/// reduct of `op` on literal arguments.  `ron::Nat` is con-leche's `Nat` here,
/// and a literal is a `Literal` value in a `lit` node.  The refusals are by
/// operation, in the operation's arm: `pow` and `shiftLeft` are refused before
/// computing (`pow_guard`, `shift_left_guard`: the cited `natOpRefusal`), an
/// `add`, `sub` or `mul` result after it (`lit_nat_sized`: `natResultRefused`).
/// Each refusal throws, so where con-leche reads the computed result back the
/// port is already in the arm and holds the number.
pub fn nat_bin_op_result(
    pers: &PersTier,
    st: &mut AState,
    op: NatBinOp,
    a: &Nat,
    b: &Nat,
) -> Result<Option<EIdx>, CheckError> {
    match op {
        NatBinOp::Add => lit_nat_sized(pers, st, nat::add(a, b)),
        NatBinOp::Sub => lit_nat_sized(pers, st, nat::sub(a, b)),
        NatBinOp::Mul => lit_nat_sized(pers, st, nat::mul(a, b)),
        NatBinOp::Pow => match pow_guard(st, a, b) {
            Err(e) => Err(e),
            Ok(()) => lit_nat(pers, st, nat::pow_nat(a, b)),
        },
        NatBinOp::Beq => bool_const(pers, st, nat::beq(a, b)),
        NatBinOp::Ble => bool_const(pers, st, nat::ble(a, b)),
        NatBinOp::Div => lit_nat(pers, st, nat::div(a, b)),
        NatBinOp::Mod => lit_nat(pers, st, nat::modulo(a, b)),
        NatBinOp::Gcd => lit_nat(pers, st, nat::gcd(a, b)),
        NatBinOp::Land => lit_nat(pers, st, nat::land(a, b)),
        NatBinOp::Lor => lit_nat(pers, st, nat::lor(a, b)),
        NatBinOp::Xor => lit_nat(pers, st, nat::xor(a, b)),
        NatBinOp::ShiftLeft => match shift_left_guard(st, a, b) {
            Err(e) => Err(e),
            Ok(()) => lit_nat(pers, st, nat::shift_left_nat(a, b)),
        },
        NatBinOp::ShiftRight => lit_nat(pers, st, nat::shift_right_nat(a, b)),
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:339-348 natResultRefused
/// con-leche: ConLeche/Cached/CoreC.lean:649-720 reduceNatI
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1386-1396 litNatSized` — a computed
/// numeral, refused above the run's maximum `Nat` size (the cited
/// `natNumeralTooBig`), otherwise interned like `lit_nat`.
pub fn lit_nat_sized(pers: &PersTier, st: &mut AState, n: Nat) -> Result<Option<EIdx>, CheckError> {
    if nat_size_refused(st, &n) {
        fail(CheckError::Invalid(code_points(&M_NAT_NUMERAL_TOO_BIG)))
    } else {
        lit_nat(pers, st, n)
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:884-887 natSizeBytes
/// con-leche: ConLeche/Cached/StateC.lean:419-423 maxNatSizeM
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:578-583 natSizeRefused` — whether the
/// numeral `n` is above the run's maximum `Nat` size,
/// `natSizeBytes n > maxNatSize`.
pub fn nat_size_refused(st: &AState, n: &Nat) -> bool {
    nat::size_bytes_gt(n, max_nat_size(st))
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:889-891 natCountMax
/// con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1407-1417 powGuard` — the cited `Nat.pow`
/// clause: an exponent above `natCountMax` is refused whatever the base, and
/// `a > 1`, `b ≠ 0`, `natSizeBytes a > maxNatSize / b` (`pow_refused`) is.
pub fn pow_guard(st: &AState, a: &Nat, b: &Nat) -> Result<(), CheckError> {
    if nat::blt(&nat::from_u64(4294967295), b) {
        fail(CheckError::Invalid(code_points(&M_NAT_POW_COUNT)))
    } else if pow_refused(st, a, b) {
        fail(CheckError::Invalid(code_points(&M_NAT_POW_TOO_BIG)))
    } else {
        Ok(())
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1398-1405 powRefused` — `a ^ b` has at most
/// `natSizeBytes a * b` bytes, and a base `≤ 1` gives `0` or `1`.
pub fn pow_refused(st: &AState, a: &Nat, b: &Nat) -> bool {
    if nat::ble(a, &nat::one()) {
        false
    } else if nat::is_zero(b) {
        false
    } else {
        nat::size_bytes_gt(a, &nat::div(max_nat_size(st), b))
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1425-1435 shiftLeftGuard` — the cited
/// `Nat.shiftLeft` clause: `0 <<< b = 0` computes; otherwise an amount above
/// `natCountMax` is refused, and so is a result of about
/// `natSizeBytes a + b / 8` bytes above the maximum (`shift_left_refused`).
pub fn shift_left_guard(st: &AState, a: &Nat, b: &Nat) -> Result<(), CheckError> {
    if nat::is_zero(a) {
        Ok(())
    } else if nat::blt(&nat::from_u64(4294967295), b) {
        fail(CheckError::Invalid(code_points(&M_NAT_SHIFT_COUNT)))
    } else if shift_left_refused(st, a, b) {
        fail(CheckError::Invalid(code_points(&M_NAT_NUMERAL_TOO_BIG)))
    } else {
        Ok(())
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:321-337 natOpRefusal
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1419-1423 shiftLeftRefused` —
/// `natSizeBytes a + b / 8 + 1 > maxNatSize`.
pub fn shift_left_refused(st: &AState, a: &Nat, b: &Nat) -> bool {
    let s = nat::add(&nat::add(&nat::size_bytes(a), &nat::shift_right(b, 3)), &nat::one());
    nat::blt(max_nat_size(st), &s)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:935-959 natOpResult
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1445-1478 natBinOpResult` — `internE (.lit
/// (.natVal …))` wrapped in `some`, which every arithmetic arm above ends in.
pub fn lit_nat(pers: &PersTier, st: &mut AState, n: Nat) -> Result<Option<EIdx>, CheckError> {
    match intern_e_lit(pers, st, expr::literal_nat(n)) {
        Err(e) => Err(e),
        Ok(x) => Ok(Some(x)),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:935-959 natOpResult
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1445-1478 natBinOpResult` — the two
/// comparison arms' `Bool` constructor, interned.
pub fn bool_const(pers: &PersTier, st: &mut AState, b: bool) -> Result<Option<EIdx>, CheckError> {
    let r = if b {
        bool_true_name(st)
    } else {
        bool_false_name(st)
    };
    match r {
        Err(e) => Err(e),
        Ok(n) => match const_e(pers, st, &n) {
            Err(e) => Err(e),
            Ok(x) => Ok(Some(x)),
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:961-988 natOpGuard
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1480-1489 natOpDepsStored` — every
/// dependency stored, of any kind.  con-leche writes `(natOpDeps c).all (fun n =>
/// (env.find? n).isSome)`; DESIGN.md §3.4's rule for
/// a `List` walk is a named helper, and the `Vec` turns the twin's cons
/// recursion into a cursor.
pub fn nat_op_deps_stored(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    ns: &Vec<NIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= ns.len() {
        Ok(true)
    } else {
        match env::ifenv_find(pers, fe, &ns[i]) {
            Some(_) => nat_op_deps_stored(pers, st, fe, ns, i + 1),
            None => Ok(false),
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:961-988 natOpGuard
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1503-1527 natOpGuard` — the two
/// `Bool` constructors stored level-free at the type `Bool` itself, the
/// guard's tail.  (Task #119, con-leche task #342: was
/// `bool_ctors_lp_empty`, which checked the level parameters only.)
pub fn bool_ctors_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<bool, CheckError>  {
    match bool_true_name(st) {
        Err(e) => Err(e),
        Ok(bt) => match bool_ctor_ok(pers, st, fe, &bt) {
            Err(e) => Err(e),
            Ok(false) => Ok(false),
            Ok(true) => match bool_false_name(st) {
                Err(e) => Err(e),
                Ok(bf) => bool_ctor_ok(pers, st, fe, &bf),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:961-988 natOpGuard
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1491-1501 boolCtorOk` — `match
/// fe.find? n with | some ci => ci.levelParams.isEmpty && ci.type == .const
/// boolName [] | none => false`, at one name.  (Task #119: was `lp_empty`.)
pub fn bool_ctor_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    n: &NIdx,
) -> Result<bool, CheckError>  {
    match env::ifenv_find(pers, fe, n) {
        Some(ci) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(ci);
            if cv.level_params.len() == 0 {
                match bool_name(st) {
                    Err(e) => Err(e),
                    Ok(bn) => match const_e(pers, st, &bn) {
                        Err(e) => Err(e),
                        Ok(b) => Ok(cv.ty.eq2(&b)),
                    },
                }
            } else {
                Ok(false)
            }
        },
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:961-988 natOpGuard
/// con-leche: ConLeche/Kernel/FEnv.lean:488-501 natOpGuardF
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1503-1527 natOpGuard` —
/// stored-constant guards for op `c`: the `Nat` basis, every dependency stored,
/// and (for the `Bool`-valued ops and the `ble`-guarded
/// `div`/`mod`) the `Bool` constructors stored, level-free, at the type `Bool`
/// itself (`bool_ctor_ok`).
pub fn nat_op_guard(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
) -> Result<bool, CheckError>  {
    match nat_lit_supported(pers, st, fe) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match nat_op_deps(st, c) {
            Err(e) => Err(e),
            Ok(deps) => match nat_op_deps_stored(pers, st, fe, &deps, 0) {
                Err(e) => Err(e),
                Ok(false) => Ok(false),
                Ok(true) => match nat_beq_name(st) {
                    Err(e) => Err(e),
                    Ok(be) => match nat_ble_name(st) {
                        Err(e) => Err(e),
                        Ok(bl) => match nat_div_mod_names(st) {
                            Err(e) => Err(e),
                            Ok(dm) => {
                                if c.eq2(&be) || c.eq2(&bl) || env::nidx_vec_contains(&dm, c)
                                {
                                    bool_ctors_ok(pers, st, fe)
                                } else {
                                    Ok(true)
                                }
                            }
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:990-997 Expr.substConst0
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1529-1547 substConst0` — substitute
/// the level-monomorphic constant `n` by `r` through an application spine and
/// projections (the equation sides are binder-free, so only `app` and `proj`
/// recurse).
pub fn subst_const0(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    r: &EIdx,
    fuel: u64,
    h: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_SUBST_CONST0)))
    } else {
        match view(pers, st, h) {
            Err(e) => Err(e),
            Ok(ENodeView::Const(c, us)) => match empty_levels(st) {
                Err(e) => Err(e),
                Ok(el) => {
                    if c.eq2(n) && us.eq2(&el) {
                        Ok(r.dup2())
                    } else {
                        Ok(h.dup2())
                    }
                }
            },
            Ok(ENodeView::App(f, a)) => match subst_const0(pers, st, n, r, fuel - 1, &f) {
                Err(e) => Err(e),
                Ok(f2) => match subst_const0(pers, st, n, r, fuel - 1, &a) {
                    Err(e) => Err(e),
                    Ok(a2) => intern_e_app(pers, st, f2, a2),
                },
            },
            Ok(ENodeView::Proj(sn, i, e2)) => match subst_const0(pers, st, n, r, fuel - 1, &e2) {
                Err(er) => Err(er),
                Ok(x) => intern_e_proj(pers, st, sn, i, x),
            },
            Ok(_) => Ok(h.dup2()),
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:999-1015 Expr.substConstAll
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1549-1579 substConstAll` —
/// substitute the level-monomorphic constant `n` by the *closed* term `r`
/// everywhere, including under binders.  `fvar` annotations are not entered.
pub fn subst_const_all(
    pers: &PersTier,
    st: &mut AState,
    n: &NIdx,
    r: &EIdx,
    fuel: u64,
    h: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_SUBST_CONST_ALL)))
    } else {
        match view(pers, st, h) {
            Err(e) => Err(e),
            Ok(ENodeView::Const(c, us)) => match empty_levels(st) {
                Err(e) => Err(e),
                Ok(el) => {
                    if c.eq2(n) && us.eq2(&el) {
                        Ok(r.dup2())
                    } else {
                        Ok(h.dup2())
                    }
                }
            },
            Ok(ENodeView::App(f, a)) => match subst_const_all(pers, st, n, r, fuel - 1, &f) {
                Err(e) => Err(e),
                Ok(f2) => match subst_const_all(pers, st, n, r, fuel - 1, &a) {
                    Err(e) => Err(e),
                    Ok(a2) => intern_e_app(pers, st, f2, a2),
                },
            },
            Ok(ENodeView::Lam(ty, b)) => match subst_const_all(pers, st, n, r, fuel - 1, &ty) {
                Err(e) => Err(e),
                Ok(t2) => match subst_const_all(pers, st, n, r, fuel - 1, &b) {
                    Err(e) => Err(e),
                    Ok(b2) => intern_e_lam(pers, st, t2, b2),
                },
            },
            Ok(ENodeView::ForallE(ty, b)) => {
                match subst_const_all(pers, st, n, r, fuel - 1, &ty) {
                    Err(e) => Err(e),
                    Ok(t2) => match subst_const_all(pers, st, n, r, fuel - 1, &b) {
                        Err(e) => Err(e),
                        Ok(b2) => intern_e_forall_e(pers, st, t2, b2),
                    },
                }
            }
            Ok(ENodeView::LetE(ty, v, b)) => match subst_const_all(pers, st, n, r, fuel - 1, &ty) {
                Err(e) => Err(e),
                Ok(t2) => match subst_const_all(pers, st, n, r, fuel - 1, &v) {
                    Err(e) => Err(e),
                    Ok(v2) => match subst_const_all(pers, st, n, r, fuel - 1, &b) {
                        Err(e) => Err(e),
                        Ok(b2) => intern_e_let_e(pers, st, t2, v2, b2),
                    },
                },
            },
            Ok(ENodeView::Proj(s, i, e2)) => match subst_const_all(pers, st, n, r, fuel - 1, &e2) {
                Err(er) => Err(er),
                Ok(x) => intern_e_proj(pers, st, s, i, x),
            },
            Ok(_) => Ok(h.dup2()),
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1017-1027 natOpCod
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1581-1600 natOpCod` — the pinned
/// codomain of a structural-`Nat` operation: `Bool` for the comparisons, `Nat`
/// otherwise.
pub fn nat_op_cod(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
    e: &EIdx,
) -> Result<bool, CheckError> {
    match nat_beq_name(st) {
        Err(er) => Err(er),
        Ok(be) => match nat_ble_name(st) {
            Err(er) => Err(er),
            Ok(bl) => {
                if c.eq2(&be) || c.eq2(&bl) {
                    match bool_name(st) {
                        Err(er) => Err(er),
                        Ok(bn) => match const_e(pers, st, &bn) {
                            Err(er) => Err(er),
                            Ok(bc) => {
                                if !e.eq2(&bc) {
                                    Ok(false)
                                } else {
                                    bool_ty_ok(pers, st, fe, &bn)
                                }
                            }
                        },
                    }
                } else {
                    match pin_nat(st) {
                        Err(er) => Err(er),
                        Ok(nn) => match const_e(pers, st, &nn) {
                            Err(er) => Err(er),
                            Ok(nc) => Ok(e.eq2(&nc)),
                        },
                    }
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1017-1027 natOpCod
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1581-1600 natOpCod` — the stored
/// `Bool` declaration at no level parameters and type `Sort 1`.
pub fn bool_ty_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    bn: &NIdx,
) -> Result<bool, CheckError>  {
    match env::ifenv_find(pers, fe, bn) {
        Some(ci) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(ci);
            match sort_one(st) {
                Err(e) => Err(e),
                Ok(s1) => {
                    if cv.level_params.len() == 0 {
                        Ok(cv.ty.eq2(&s1))
                    } else {
                        Ok(false)
                    }
                }
            }
        },
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1029-1044 natOpTyPinned
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1602-1628 natOpTyPinned` — the
/// pinned type of a certified `Nat` operation: `Nat → Nat` for the unary
/// `pred`, `Nat → Nat → Nat` for the arithmetic operations, `Nat → Nat → Bool`
/// for the comparisons.
pub fn nat_op_ty_pinned(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
    ty: &EIdx,
) -> Result<bool, CheckError> {
    match pin_nat(st) {
        Err(er) => Err(er),
        Ok(nn) => match const_e(pers, st, &nn) {
            Err(er) => Err(er),
            Ok(nc) => match nat_pred_name(st) {
                Err(er) => Err(er),
                Ok(pr) => {
                    if c.eq2(&pr) {
                        if ty.tag() == ETAG_FORALL_E {
                            match view_bind(pers, st, ty) {
                                None => fail_dangling_e(),
                                Some((dom, body)) => {
                                    if dom.eq2(&nc) {
                                        nat_op_cod(pers, st, fe, c, &body)
                                    } else {
                                        Ok(false)
                                    }
                                },
                            }
                        } else {
                            Ok(false)
                        }
                    } else {
                        if ty.tag() == ETAG_FORALL_E {
                            match view_bind(pers, st, ty) {
                                None => fail_dangling_e(),
                                Some((dom, rest)) => if rest.tag() == ETAG_FORALL_E {
                                    match view_bind(pers, st, &rest) {
                                        None => fail_dangling_e(),
                                        Some((dom2, body)) => {
                                            if dom.eq2(&nc) && dom2.eq2(&nc) {
                                                nat_op_cod(pers, st, fe, c, &body)
                                            } else {
                                                Ok(false)
                                            }
                                        },
                                    }
                                } else {
                                    Ok(false)
                                },
                            }
                        } else {
                            Ok(false)
                        }
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1046-1052 natOpStoredOk
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1630-1636 natOpStoredOk` — op `n`
/// is stored as a level-monomorphic definition with the pinned type.
pub fn nat_op_stored_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    n: &NIdx,
) -> Result<bool, CheckError> {
    match env::ifenv_find(pers, fe, n) {
        Some(IConstantInfo::DefnInfo(cv, _, _)) => {
            if cv.level_params.len() == 0 {
                let ty: EIdx = cv.ty.dup2();
                nat_op_ty_pinned(pers, st, fe, n, &ty)
            } else {
                Ok(false)
            }
        }
        Some(_) => Ok(false),
        None => Ok(false),
    }
}

// ---------------------------------------------------------------------------
// The certified byte array operations (lean4#16917)
//
// `ByteArray.size`, `ByteArray.getAsNat!` and `UInt8.ofNat` are certified as
// the structural `Nat` operations are: at the definition's check, in the
// environment before it is stored, its recurrences hold by definitional
// equality, its self-references replaced by its value, and its type is pinned.
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1067-1070 byteArrayOfList
/// The constructor form of a byte array over the byte list `l`:
/// `ByteArray.mk (Array.mk.{0} UInt8 l)`.
pub fn byte_array_of_list(pers: &PersTier, st: &mut AState, l: &EIdx) -> Result<EIdx, CheckError> {
    match pin_array_mk(st) {
        Err(e) => Err(e),
        Ok(amn) => match const_e_zero(pers, st, &amn) {
            Err(e) => Err(e),
            Ok(amc) => match pin_uint8(st) {
                Err(e) => Err(e),
                Ok(un) => match const_e(pers, st, &un) {
                    Err(e) => Err(e),
                    Ok(uc) => match intern_e_app(pers, st, amc, uc) {
                        Err(e) => Err(e),
                        Ok(am) => match intern_e_app(pers, st, am, l.dup2()) {
                            Err(e) => Err(e),
                            Ok(arr) => match pin_byte_array_mk(st) {
                                Err(e) => Err(e),
                                Ok(bmn) => match const_e(pers, st, &bmn) {
                                    Err(e) => Err(e),
                                    Ok(bmc) => intern_e_app(pers, st, bmc, arr),
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1072-1074 byteListCons
/// `List.cons.{0} UInt8 x l`.
pub fn byte_list_cons(pers: &PersTier, st: &mut AState, x: &EIdx, l: &EIdx) -> Result<EIdx, CheckError> {
    match pin_list_cons(st) {
        Err(e) => Err(e),
        Ok(lcn) => match const_e_zero(pers, st, &lcn) {
            Err(e) => Err(e),
            Ok(lcc) => match pin_uint8(st) {
                Err(e) => Err(e),
                Ok(un) => match const_e(pers, st, &un) {
                    Err(e) => Err(e),
                    Ok(uc) => match intern_e_app(pers, st, lcc, uc) {
                        Err(e) => Err(e),
                        Ok(f1) => match intern_e_app(pers, st, f1, x.dup2()) {
                            Err(e) => Err(e),
                            Ok(f2) => intern_e_app(pers, st, f2, l.dup2()),
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1076-1077 byteListNil
/// `List.nil.{0} UInt8`.
pub fn byte_list_nil(pers: &PersTier, st: &mut AState) -> Result<EIdx, CheckError> {
    match pin_list_nil(st) {
        Err(e) => Err(e),
        Ok(lnn) => match const_e_zero(pers, st, &lnn) {
            Err(e) => Err(e),
            Ok(lnc) => match pin_uint8(st) {
                Err(e) => Err(e),
                Ok(un) => match const_e(pers, st, &un) {
                    Err(e) => Err(e),
                    Ok(uc) => intern_e_app(pers, st, lnc, uc),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1079-1082 byteNat
/// A byte's number, `x.toBitVec.toFin.val`, as three projections (field 0 of
/// `UInt8`, of `BitVec`, of `Fin`).
pub fn byte_nat(pers: &PersTier, st: &mut AState, x: &EIdx) -> Result<EIdx, CheckError> {
    match pin_uint8(st) {
        Err(e) => Err(e),
        Ok(un) => match intern_e_proj(pers, st, un, 0, x.dup2()) {
            Err(e) => Err(e),
            Ok(p1) => match pin_bit_vec(st) {
                Err(e) => Err(e),
                Ok(bv) => match intern_e_proj(pers, st, bv, 0, p1) {
                    Err(e) => Err(e),
                    Ok(p2) => match pin_fin(st) {
                        Err(e) => Err(e),
                        Ok(fi) => intern_e_proj(pers, st, fi, 0, p2),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1084-1106 byteOpEquations
/// The comparands the cited `let` block opens with: the free variables `x :
/// UInt8` (`d`), `l : List UInt8` (`d + 1`), `i : Nat` (`d + 2`), `Nat.zero`,
/// and the two byte lists `[]` and `x :: l` under `ByteArray.mk (Array.mk …)`
/// with `⟨⟨l⟩⟩`.
pub struct ByteEqCtx {
    pub x: EIdx,
    pub i: EIdx,
    pub z: EIdx,
    pub s_n: NIdx,
    pub ba_nil: EIdx,
    pub ba_cons: EIdx,
    pub ba_l: EIdx,
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1084-1106 byteOpEquations
/// The `let` prefix of `byte_op_equations`, as its own function.
pub fn byte_eq_ctx(pers: &PersTier, st: &mut AState, d: u64) -> Result<ByteEqCtx, CheckError> {
    match pin_uint8(st) {
        Err(e) => Err(e),
        Ok(un) => match const_e(pers, st, &un) {
            Err(e) => Err(e),
            Ok(uc) => match intern_e_fvar(pers, st, d, uc.dup2()) {
                Err(e) => Err(e),
                Ok(x) => match pin_list(st) {
                    Err(e) => Err(e),
                    Ok(ln) => match const_e_zero(pers, st, &ln) {
                        Err(e) => Err(e),
                        Ok(lc) => match intern_e_app(pers, st, lc, uc) {
                            Err(e) => Err(e),
                            Ok(lty) => match intern_e_fvar(pers, st, d + 1, lty) {
                                Err(e) => Err(e),
                                Ok(l) => byte_eq_ctx_rest(pers, st, d, x, l),
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1084-1106 byteOpEquations
/// The prefix's rest: `i`, `0`, `Nat.succ` and the three byte arrays.
pub fn byte_eq_ctx_rest(
    pers: &PersTier,
    st: &mut AState,
    d: u64,
    x: EIdx,
    l: EIdx,
) -> Result<ByteEqCtx, CheckError> {
    match pin_nat(st) {
        Err(e) => Err(e),
        Ok(nn) => match const_e(pers, st, &nn) {
            Err(e) => Err(e),
            Ok(nat_ty) => match intern_e_fvar(pers, st, d + 2, nat_ty) {
                Err(e) => Err(e),
                Ok(i) => match pin_nat_zero(st) {
                    Err(e) => Err(e),
                    Ok(zn) => match const_e(pers, st, &zn) {
                        Err(e) => Err(e),
                        Ok(z) => match pin_nat_succ(st) {
                            Err(e) => Err(e),
                            Ok(s_n) => match byte_list_nil(pers, st) {
                                Err(e) => Err(e),
                                Ok(nil_e) => match byte_array_of_list(pers, st, &nil_e) {
                                    Err(e) => Err(e),
                                    Ok(ba_nil) => match byte_list_cons(pers, st, &x, &l) {
                                        Err(e) => Err(e),
                                        Ok(cons_e) => match byte_array_of_list(pers, st, &cons_e) {
                                            Err(e) => Err(e),
                                            Ok(ba_cons) => match byte_array_of_list(pers, st, &l) {
                                                Err(e) => Err(e),
                                                Ok(ba_l) => Ok(ByteEqCtx { x, i, z, s_n, ba_nil, ba_cons, ba_l }),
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

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1084-1106 byteOpEquations
/// The defining recurrences of a certified byte array operation, over
/// constructor forms with the free variables `x : UInt8` (`d`), `l : List
/// UInt8` (`d + 1`) and `i : Nat` (`d + 2`) (binder-free).  The cited
/// three-way `if` chain, once the comparands are interned.
pub fn byte_op_equations(
    pers: &PersTier,
    st: &mut AState,
    d: u64,
    c: &NIdx,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    match byte_eq_ctx(pers, st, d) {
        Err(e) => Err(e),
        Ok(cx) => match pin_byte_array_size(st) {
            Err(e) => Err(e),
            Ok(sz) => match pin_byte_array_get_as_nat(st) {
                Err(e) => Err(e),
                Ok(gt) => match pin_uint8_of_nat(st) {
                    Err(e) => Err(e),
                    Ok(on) => {
                        if c.eq2(&sz) {
                            byte_op_equations_size(pers, st, &cx, c)
                        } else if c.eq2(&gt) {
                            byte_op_equations_get(pers, st, &cx, c)
                        } else if c.eq2(&on) {
                            byte_op_equations_of_nat(pers, st, &cx, c)
                        } else {
                            Ok(Vec::new())
                        }
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1084-1106 byteOpEquations
/// The `ByteArray.size` arm: `size ⟨⟨[]⟩⟩ ≡ 0`, `size ⟨⟨x :: l⟩⟩ ≡ succ (size
/// ⟨⟨l⟩⟩)`.
pub fn byte_op_equations_size(
    pers: &PersTier,
    st: &mut AState,
    cx: &ByteEqCtx,
    c: &NIdx,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    match nat_ap1(pers, st, c, &cx.ba_nil) {
        Err(e) => Err(e),
        Ok(l1) => match nat_ap1(pers, st, c, &cx.ba_cons) {
            Err(e) => Err(e),
            Ok(l2) => match nat_ap1(pers, st, c, &cx.ba_l) {
                Err(e) => Err(e),
                Ok(inner) => match nat_ap1(pers, st, &cx.s_n, &inner) {
                    Err(e) => Err(e),
                    Ok(r2) => {
                        let out: Vec<(EIdx, EIdx)> = Vec::new();
                        let out = push_eq(out, &l1, &cx.z);
                        Ok(push_eq(out, &l2, &r2))
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1084-1106 byteOpEquations
/// The `ByteArray.getAsNat!` arm: `get ⟨⟨[]⟩⟩ i ≡ 0`, `get ⟨⟨x :: l⟩⟩ (succ i)
/// ≡ get ⟨⟨l⟩⟩ i`, `get ⟨⟨x :: l⟩⟩ 0 ≡ byteNat x`.
pub fn byte_op_equations_get(
    pers: &PersTier,
    st: &mut AState,
    cx: &ByteEqCtx,
    c: &NIdx,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    match nat_ap2(pers, st, c, &cx.ba_nil, &cx.i) {
        Err(e) => Err(e),
        Ok(l1) => match nat_ap1(pers, st, &cx.s_n, &cx.i) {
            Err(e) => Err(e),
            Ok(si) => match nat_ap2(pers, st, c, &cx.ba_cons, &si) {
                Err(e) => Err(e),
                Ok(l2) => match nat_ap2(pers, st, c, &cx.ba_l, &cx.i) {
                    Err(e) => Err(e),
                    Ok(r2) => match nat_ap2(pers, st, c, &cx.ba_cons, &cx.z) {
                        Err(e) => Err(e),
                        Ok(l3) => match byte_nat(pers, st, &cx.x) {
                            Err(e) => Err(e),
                            Ok(r3) => {
                                let out: Vec<(EIdx, EIdx)> = Vec::new();
                                let out = push_eq(out, &l1, &cx.z);
                                let out = push_eq(out, &l2, &r2);
                                Ok(push_eq(out, &l3, &r3))
                            }
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1084-1106 byteOpEquations
/// The `UInt8.ofNat` arm: `byteNat (UInt8.ofNat i) ≡ Nat.mod i 256`.
pub fn byte_op_equations_of_nat(
    pers: &PersTier,
    st: &mut AState,
    cx: &ByteEqCtx,
    c: &NIdx,
) -> Result<Vec<(EIdx, EIdx)>, CheckError> {
    match nat_ap1(pers, st, c, &cx.i) {
        Err(e) => Err(e),
        Ok(oi) => match byte_nat(pers, st, &oi) {
            Err(e) => Err(e),
            Ok(l1) => match intern_e_lit(pers, st, expr::literal_nat(nat::from_u64(256))) {
                Err(e) => Err(e),
                Ok(k) => match nat_mod_name(st) {
                    Err(e) => Err(e),
                    Ok(mo) => match nat_ap2(pers, st, &mo, &cx.i, &k) {
                        Err(e) => Err(e),
                        Ok(r1) => {
                            let out: Vec<(EIdx, EIdx)> = Vec::new();
                            Ok(push_eq(out, &l1, &r1))
                        }
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1108-1115 byteOpTy
/// The pinned type of a certified byte array operation: `ByteArray → Nat` for
/// `size`, `ByteArray → Nat → Nat` for `getAsNat!`, `Nat → UInt8` for
/// `UInt8.ofNat`.
pub fn byte_op_ty(pers: &PersTier, st: &mut AState, c: &NIdx) -> Result<EIdx, CheckError> {
    match pin_byte_array_size(st) {
        Err(e) => Err(e),
        Ok(sz) => match pin_byte_array_get_as_nat(st) {
            Err(e) => Err(e),
            Ok(gt) => match pin_byte_array(st) {
                Err(e) => Err(e),
                Ok(ba) => match pin_nat(st) {
                    Err(e) => Err(e),
                    Ok(nt) => {
                        if c.eq2(&sz) {
                            arrow_consts(pers, st, &ba, &nt)
                        } else if c.eq2(&gt) {
                            match const_e(pers, st, &ba) {
                                Err(e) => Err(e),
                                Ok(bc) => match arrow_consts(pers, st, &nt, &nt) {
                                    Err(e) => Err(e),
                                    Ok(nn) => intern_e_forall_e(pers, st, bc, nn),
                                },
                            }
                        } else {
                            match pin_uint8(st) {
                                Err(e) => Err(e),
                                Ok(un) => arrow_consts(pers, st, &nt, &un),
                            }
                        }
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1120-1131 byteArraySupported
/// con-leche: ConLeche/Kernel/DeclCheck.lean:83-93 byteArraySupportedF
/// `byte_lit_supported` but for `UInt8.ofNat`: the support constants the array
/// operations' recurrences read.  The cited `&&` chain, short-circuiting.
pub fn byte_array_supported(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match nat_lit_supported(pers, st, fe) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match pin_byte_array(st) {
            Err(e) => Err(e),
            Ok(ba) => match byte_array_ty_ok(st, env::ifenv_find(pers, fe, &ba)) {
                Err(e) => Err(e),
                Ok(false) => Ok(false),
                Ok(true) => match pin_byte_array_mk(st) {
                    Err(e) => Err(e),
                    Ok(bm) => match byte_array_mk_ty_ok(pers, st, env::ifenv_find(pers, fe, &bm)) {
                        Err(e) => Err(e),
                        Ok(false) => Ok(false),
                        Ok(true) => match pin_array(st) {
                            Err(e) => Err(e),
                            Ok(an) => match array_ty_ok(pers, st, env::ifenv_find(pers, fe, &an)) {
                                Err(e) => Err(e),
                                Ok(false) => Ok(false),
                                Ok(true) => byte_array_supported_rest(pers, st, fe),
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1120-1131 byteArraySupported
/// con-leche: ConLeche/Kernel/DeclCheck.lean:83-93 byteArraySupportedF
/// The chain's last five tests: `Array.mk`, `UInt8`, `List`, `List.nil`,
/// `List.cons`.
pub fn byte_array_supported_rest(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match pin_array_mk(st) {
        Err(e) => Err(e),
        Ok(am) => match array_mk_ty_ok(pers, st, env::ifenv_find(pers, fe, &am)) {
            Err(e) => Err(e),
            Ok(false) => Ok(false),
            Ok(true) => match pin_uint8(st) {
                Err(e) => Err(e),
                Ok(un) => match uint8_ty_ok(st, env::ifenv_find(pers, fe, &un)) {
                    Err(e) => Err(e),
                    Ok(false) => Ok(false),
                    Ok(true) => match pin_list(st) {
                        Err(e) => Err(e),
                        Ok(ln) => match list_ty_ok(pers, st, env::ifenv_find(pers, fe, &ln)) {
                            Err(e) => Err(e),
                            Ok(false) => Ok(false),
                            Ok(true) => match pin_list_nil(st) {
                                Err(e) => Err(e),
                                Ok(nn) => match list_nil_ty_ok(pers, st, env::ifenv_find(pers, fe, &nn)) {
                                    Err(e) => Err(e),
                                    Ok(false) => Ok(false),
                                    Ok(true) => match pin_list_cons(st) {
                                        Err(e) => Err(e),
                                        Ok(cn) => list_cons_ty_ok(pers, st, env::ifenv_find(pers, fe, &cn)),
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

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1133-1144 byteOpGuard
/// con-leche: ConLeche/Kernel/DeclCheck.lean:108-115 byteOpGuardF
/// **A certified byte array operation's install guard**, read after it is
/// stored: the byte array's support for `ByteArray.size`; that, `BitVec` and
/// `Fin` for `ByteArray.getAsNat!`; the `Nat` literal's support, `UInt8`,
/// `BitVec`, `Fin` and `Nat.mod` for `UInt8.ofNat`.
pub fn byte_op_guard(pers: &PersTier, st: &mut AState, fe: &IFEnv, c: &NIdx) -> Result<bool, CheckError> {
    match pin_byte_array_size(st) {
        Err(e) => Err(e),
        Ok(sz) => match pin_byte_array_get_as_nat(st) {
            Err(e) => Err(e),
            Ok(gt) => match pin_bit_vec(st) {
                Err(e) => Err(e),
                Ok(bv) => match pin_fin(st) {
                    Err(e) => Err(e),
                    Ok(fi) => {
                        if c.eq2(&sz) {
                            byte_array_supported(pers, st, fe)
                        } else if c.eq2(&gt) {
                            match byte_array_supported(pers, st, fe) {
                                Err(e) => Err(e),
                                Ok(b) => Ok(b && stored(pers, fe, &bv) && stored(pers, fe, &fi)),
                            }
                        } else {
                            match nat_lit_supported(pers, st, fe) {
                                Err(e) => Err(e),
                                Ok(false) => Ok(false),
                                Ok(true) => match pin_uint8(st) {
                                    Err(e) => Err(e),
                                    Ok(un) => match uint8_ty_ok(st, env::ifenv_find(pers, fe, &un)) {
                                        Err(e) => Err(e),
                                        Ok(u) => match nat_mod_name(st) {
                                            Err(e) => Err(e),
                                            Ok(mo) => Ok(u
                                                && stored(pers, fe, &bv)
                                                && stored(pers, fe, &fi)
                                                && stored(pers, fe, &mo)),
                                        },
                                    },
                                },
                            }
                        }
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1146-1154 byteOpReads
/// The names a byte array operation's install guard reads (`byte_op_guard`),
/// in the cited order.
pub fn byte_op_reads(st: &mut AState, c: &NIdx) -> Result<Vec<NIdx>, CheckError> {
    match pin_byte_array_size(st) {
        Err(e) => Err(e),
        Ok(sz) => match pin_byte_array_get_as_nat(st) {
            Err(e) => Err(e),
            Ok(gt) => match env::nat_lit_names(st) {
                Err(e) => Err(e),
                Ok(out) => {
                    if c.eq2(&sz) || c.eq2(&gt) {
                        match byte_op_reads_array(st, out) {
                            Err(e) => Err(e),
                            Ok(out) => {
                                if c.eq2(&gt) {
                                    match pin_bit_vec(st) {
                                        Err(e) => Err(e),
                                        Ok(bv) => match pin_fin(st) {
                                            Err(e) => Err(e),
                                            Ok(fi) => {
                                                let out = push_nidx(out, &bv);
                                                Ok(push_nidx(out, &fi))
                                            }
                                        },
                                    }
                                } else {
                                    Ok(out)
                                }
                            }
                        }
                    } else {
                        match pin_uint8(st) {
                            Err(e) => Err(e),
                            Ok(un) => match pin_bit_vec(st) {
                                Err(e) => Err(e),
                                Ok(bv) => match pin_fin(st) {
                                    Err(e) => Err(e),
                                    Ok(fi) => match nat_mod_name(st) {
                                        Err(e) => Err(e),
                                        Ok(mo) => {
                                            let out = push_nidx(out, &un);
                                            let out = push_nidx(out, &bv);
                                            let out = push_nidx(out, &fi);
                                            Ok(push_nidx(out, &mo))
                                        }
                                    },
                                },
                            },
                        }
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1146-1154 byteOpReads
/// The array operations' common eight after the `Nat` trio: `ByteArray`,
/// `ByteArray.mk`, `Array`, `Array.mk`, `UInt8`, `List`, `List.nil`,
/// `List.cons`.
pub fn byte_op_reads_array(st: &mut AState, out: Vec<NIdx>) -> Result<Vec<NIdx>, CheckError> {
    match pin_byte_array(st) {
        Err(e) => Err(e),
        Ok(a) => match pin_byte_array_mk(st) {
            Err(e) => Err(e),
            Ok(b) => match pin_array(st) {
                Err(e) => Err(e),
                Ok(c) => match pin_array_mk(st) {
                    Err(e) => Err(e),
                    Ok(d) => match pin_uint8(st) {
                        Err(e) => Err(e),
                        Ok(f) => match pin_list(st) {
                            Err(e) => Err(e),
                            Ok(g) => match pin_list_nil(st) {
                                Err(e) => Err(e),
                                Ok(h) => match pin_list_cons(st) {
                                    Err(e) => Err(e),
                                    Ok(i) => {
                                        let out = push_nidx(out, &a);
                                        let out = push_nidx(out, &b);
                                        let out = push_nidx(out, &c);
                                        let out = push_nidx(out, &d);
                                        let out = push_nidx(out, &f);
                                        let out = push_nidx(out, &g);
                                        let out = push_nidx(out, &h);
                                        Ok(push_nidx(out, &i))
                                    }
                                },
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1156-1160 byteOpStoredOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:140-144 byteOpStoredOkF
/// con-leche: ConLeche/Kernel/CoreDefs.lean:1117-1118 byteOpTyPinned
/// Byte operation `n` is stored as a level-monomorphic definition with the
/// pinned type (`byteOpTyPinned`'s comparison inlined here, its one caller).
pub fn byte_op_stored_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv, n: &NIdx) -> Result<bool, CheckError> {
    match byte_op_ty(pers, st, n) {
        Err(e) => Err(e),
        Ok(t) => Ok(defn_lp_free_ty_is(env::ifenv_find(pers, fe, n), &t)),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1162-1165 appOfConst
/// An application of the level-free constant `n`, read off a projection's
/// result type.
pub fn app_of_const(pers: &PersTier, st: &mut AState, n: &NIdx, e: &EIdx) -> Result<bool, CheckError> {
    if e.tag() == ETAG_APP {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, _)) => {
                if f.tag() == ETAG_CONST {
                    match view_const(pers, st, &f) {
                        None => fail_dangling_e(),
                        Some((h, us)) => match empty_levels(st) {
                            Err(er) => Err(er),
                            Ok(el) => Ok(us.eq2(&el) && h.eq2(n)),
                        },
                    }
                } else {
                    Ok(false)
                }
            }
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1167-1175 structTypeValued
/// con-leche: ConLeche/Kernel/DeclCheck.lean:117-124 structTypeValuedF
/// The stored structure `t` is a type, not a proposition: its stored type ends
/// in a sort that is not zero at every valuation.
pub fn struct_type_valued(pers: &PersTier, st: &mut AState, fe: &IFEnv, t: &NIdx) -> Result<bool, CheckError> {
    match env::ifenv_find(pers, fe, t) {
        Some(IConstantInfo::IndInfo(cvt, _)) => {
            let ty: EIdx = cvt.ty.dup2();
            match former_res_sort(pers, st, &ty) {
                Err(e) => Err(e),
                Ok(Some(s)) => match read_level_m(pers, st, &s) {
                    Err(e) => Err(e),
                    Ok(l) => Ok(!level::is_always_zero(&l)),
                },
                Ok(None) => Ok(false),
            }
        }
        Some(_) => Ok(false),
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1177-1183 byteFieldOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:126-131 byteFieldOkF
/// The test `byte_field_ok` applies to the field's type: the cited `body : Expr
/// → Bool` argument, which is always one of the two lambdas `appOfConst n` or
/// `(· == .const n [])`.  Deviation (DESIGN.md §3.4, no closures): an enum of
/// the two.
pub enum FieldBody {
    AppOf(NIdx),
    IsConst(NIdx),
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1177-1183 byteFieldOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:126-131 byteFieldOkF
/// Apply a `FieldBody` to a field's type.
pub fn field_body_ok(pers: &PersTier, st: &mut AState, body: &FieldBody, e: &EIdx) -> Result<bool, CheckError> {
    match body {
        FieldBody::AppOf(n) => app_of_const(pers, st, n, e),
        FieldBody::IsConst(n) => match const_e(pers, st, n) {
            Err(er) => Err(er),
            Ok(c) => Ok(e.eq2(&c)),
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1177-1183 byteFieldOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:126-131 byteFieldOkF
/// Field 0 of the structure `t`: a level-free table of `np` parameters, the
/// field's type satisfying `body`, and `t` a type.
pub fn byte_field_ok(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    t: &NIdx,
    np: u64,
    body: &FieldBody,
) -> Result<bool, CheckError> {
    match env::ifenv_find_proj(pers, fe, t, 0) {
        Some(e) => {
            if e.num_params == np && e.level_params.len() == 0 {
                match field_body_ok(pers, st, body, &e.body) {
                    Err(er) => Err(er),
                    Ok(false) => Ok(false),
                    Ok(true) => struct_type_valued(pers, st, fe, t),
                }
            } else {
                Ok(false)
            }
        }
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1185-1192 byteTowerOk
/// **The projections `byteNat` reads** (`x.toBitVec.toFin.val`): field 0 of
/// `UInt8` is a `BitVec`, field 0 of `BitVec w` (one parameter) a `Fin`, field 0
/// of `Fin n` (one parameter) a `Nat`; all three type-valued structures.
pub fn byte_tower_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match pin_uint8(st) {
        Err(e) => Err(e),
        Ok(un) => match pin_bit_vec(st) {
            Err(e) => Err(e),
            Ok(bv) => match byte_field_ok(pers, st, fe, &un, 0, &FieldBody::AppOf(bv.dup2())) {
                Err(e) => Err(e),
                Ok(false) => Ok(false),
                Ok(true) => bit_vec_fin_ok(pers, st, fe),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1185-1192 byteTowerOk
/// con-leche: ConLeche/Kernel/CoreDefs.lean:1194-1202 charTowerOk
/// The towers' common last two steps: field 0 of `BitVec` (one parameter) a
/// `Fin`, field 0 of `Fin` (one parameter) the type `Nat`.
pub fn bit_vec_fin_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match pin_bit_vec(st) {
        Err(e) => Err(e),
        Ok(bv) => match pin_fin(st) {
            Err(e) => Err(e),
            Ok(fi) => match byte_field_ok(pers, st, fe, &bv, 1, &FieldBody::AppOf(fi.dup2())) {
                Err(e) => Err(e),
                Ok(false) => Ok(false),
                Ok(true) => match pin_nat(st) {
                    Err(e) => Err(e),
                    Ok(nt) => byte_field_ok(pers, st, fe, &fi, 1, &FieldBody::IsConst(nt)),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1194-1202 charTowerOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:419-424 charTowerOkF
/// **The projections a character's code point is read through** (task #662,
/// `c.val.toBitVec.toFin.val`): field 0 of `Char` is a `UInt32`, field 0 of
/// `UInt32` a `BitVec`, then `byte_tower_ok`'s two steps.
pub fn char_tower_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    match pin_char(st) {
        Err(e) => Err(e),
        Ok(ch) => match pin_uint32(st) {
            Err(e) => Err(e),
            Ok(u32n) => match byte_field_ok(pers, st, fe, &ch, 0, &FieldBody::IsConst(u32n.dup2())) {
                Err(e) => Err(e),
                Ok(false) => Ok(false),
                Ok(true) => match pin_bit_vec(st) {
                    Err(e) => Err(e),
                    Ok(bv) => match byte_field_ok(pers, st, fe, &u32n, 0, &FieldBody::AppOf(bv)) {
                        Err(e) => Err(e),
                        Ok(false) => Ok(false),
                        Ok(true) => bit_vec_fin_ok(pers, st, fe),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1204-1206 charCode
/// A character's code point, `c.val.toBitVec.toFin.val`, as four projections
/// (task #662).
pub fn char_code(pers: &PersTier, st: &mut AState, c: &EIdx) -> Result<EIdx, CheckError> {
    match pin_char(st) {
        Err(e) => Err(e),
        Ok(ch) => match intern_e_proj(pers, st, ch, 0, c.dup2()) {
            Err(e) => Err(e),
            Ok(p1) => match pin_uint32(st) {
                Err(e) => Err(e),
                Ok(u32n) => match intern_e_proj(pers, st, u32n, 0, p1) {
                    Err(e) => Err(e),
                    Ok(p2) => match pin_bit_vec(st) {
                        Err(e) => Err(e),
                        Ok(bv) => match intern_e_proj(pers, st, bv, 0, p2) {
                            Err(e) => Err(e),
                            Ok(p3) => match pin_fin(st) {
                                Err(e) => Err(e),
                                Ok(fi) => intern_e_proj(pers, st, fi, 0, p3),
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1208-1210 byteOpTowerOk
/// con-leche: ConLeche/Kernel/DeclCheck.lean:133-138 byteOpTowerOkF
/// The projections an operation's recurrences read: all but `ByteArray.size`'s.
pub fn byte_op_tower_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv, c: &NIdx) -> Result<bool, CheckError> {
    match pin_byte_array_size(st) {
        Err(e) => Err(e),
        Ok(sz) => {
            if c.eq2(&sz) {
                Ok(true)
            } else {
                byte_tower_ok(pers, st, fe)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1212-1215 rawByteLit?
/// A byte array literal, as `reduceNat` reads its argument (official
/// `is_byte_array_lit`): its bytes, behind their handle.
pub fn raw_byte_lit(pers: &PersTier, st: &mut AState, h: &EIdx) -> Result<Option<P<Vec<u8>>>, CheckError> {
    if h.tag() == ETAG_LIT {
        match view_lit(pers, st, h) {
            None => fail_dangling_e(),
            Some(Literal::ByteArrayVal(b)) => Ok(Some(b)),
            Some(_) => Ok(None),
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1217-1220 byteGetAsNat
/// `ByteArray.getAsNat!` on a literal: the byte at `i` as a number, `0` out of
/// bounds (official `reduce_byte_array_get_as_nat`).  An index past `u64` is
/// out of bounds.
pub fn byte_get_as_nat(b: &Vec<u8>, i: &Nat) -> Nat {
    match nat::to_u64(i) {
        Some(k) => {
            if k < (b.len() as u64) {
                nat::from_u64(b[k as usize] as u64)
            } else {
                nat::zero()
            }
        }
        None => nat::zero(),
    }
}


/// con-leche: ConLeche/Cached/StateC.lean:286-302 NatBinOp.ofName?
/// con-leche: ConLeche/Cached/StateC.lean:276-281 NatBinOp.name
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:1991-2009 natBinOpOfName?` — the
/// operation named `c`, if any: fourteen handle comparisons against the
/// interned pins, in `reduceNat`'s order.  con-leche compares the cached hashes
/// first (`nameIsC`); a name here is an interned handle, so each comparison is
/// already one word.
pub fn nat_bin_op_of_name(st: &mut AState, c: &NIdx) -> Result<Option<NatBinOp>, CheckError> {
    match nat_op_pins(st) {
        Err(e) => Err(e),
        Ok(p) => Ok(if c.eq2(&p.ad) {
            Some(NatBinOp::Add)
        } else if c.eq2(&p.su) {
            Some(NatBinOp::Sub)
        } else if c.eq2(&p.mu) {
            Some(NatBinOp::Mul)
        } else if c.eq2(&p.po) {
            Some(NatBinOp::Pow)
        } else if c.eq2(&p.be) {
            Some(NatBinOp::Beq)
        } else if c.eq2(&p.bl) {
            Some(NatBinOp::Ble)
        } else if c.eq2(&p.di) {
            Some(NatBinOp::Div)
        } else if c.eq2(&p.mo) {
            Some(NatBinOp::Mod)
        } else if c.eq2(&p.gc) {
            Some(NatBinOp::Gcd)
        } else if c.eq2(&p.la) {
            Some(NatBinOp::Land)
        } else if c.eq2(&p.lo) {
            Some(NatBinOp::Lor)
        } else if c.eq2(&p.xo) {
            Some(NatBinOp::Xor)
        } else if c.eq2(&p.sl) {
            Some(NatBinOp::ShiftLeft)
        } else if c.eq2(&p.sr) {
            Some(NatBinOp::ShiftRight)
        } else {
            None
        }),
    }
}

// ---------------------------------------------------------------------------
// `Vec` helpers for the `List` operations the twin gets for free
//
// `expr_ops` already has `take_eidx`, `cons_eidx` and `eidx_copy_upto`; the
// four below are the rest of what `Core.lean`'s spine arithmetic uses, and
// each is `con_ron_core::kernel::core_k`'s same function over handles.
// ---------------------------------------------------------------------------

/// con-leche: none — `List.drop` on a `Vec`; Lean's list tail is shared
/// Lean twin: `proof/ConRon/Arena/Core.lean:472-482 iotaIndexOk` — `args.drop k`,
/// as a fresh `Vec` of handle words.
pub fn drop_eidx(xs: &Vec<EIdx>, k: usize) -> Vec<EIdx> {
    drop_eidx_from(xs, k, Vec::new())
}

/// con-leche: none — `List.drop` on a `Vec`; Lean's list tail is shared
/// Lean twin: `proof/ConRon/Arena/Core.lean:472-482 iotaIndexOk` — the cursor
/// recursion behind `drop_eidx`.
pub fn drop_eidx_from(xs: &Vec<EIdx>, k: usize, out: Vec<EIdx>) -> Vec<EIdx> {
    if k >= xs.len() {
        out
    } else {
        let mut out = out;
        out.push(xs[k].dup2());
        drop_eidx_from(xs, k + 1, out)
    }
}

/// con-leche: none — `List.drop` on a `Vec` at a `u64` count, without a `usize` cast
/// `xs.drop n` where the count is a machine word of the checker's own
/// arithmetic: task #61's `kernel::core_k::drop_exprs_n` over handles (task
/// #97-P5-Usize).  `drop_eidx_n(xs, n)` is a *truncating* cast under
/// Aeneas, so on a 32-bit target a count past `u32::MAX` would keep entries
/// the twin's `List.drop` drops.  The count is consumed by the recursion
/// instead: `i` walks the `Vec` and `n` counts down.
/// Lean twin: `proof/ConRon/Arena/Core.lean:472-482 iotaIndexOk` — `args.drop k`.
pub fn drop_eidx_n(xs: &Vec<EIdx>, n: u64) -> Vec<EIdx> {
    drop_eidx_n_from(xs, n, 0)
}

/// con-leche: none — `List.drop` on a `Vec` at a `u64` count
/// The index recursion behind `drop_eidx_n`: it walks the prefix without
/// copying and hands the rest to `drop_eidx_from`.
/// Lean twin: `proof/ConRon/Arena/Core.lean:472-482 iotaIndexOk` — the
/// cursor recursion behind `drop_eidx_n`.
pub fn drop_eidx_n_from(xs: &Vec<EIdx>, n: u64, i: usize) -> Vec<EIdx> {
    if n == 0 {
        drop_eidx_from(xs, i, Vec::new())
    } else if i >= xs.len() {
        Vec::new()
    } else {
        drop_eidx_n_from(xs, n - 1, i + 1)
    }
}

/// con-leche: none — `List.append` on a `Vec`; Lean's `++` shares the tail
/// Lean twin: `proof/ConRon/Arena/Core.lean:627-676 structEtaCertWith` — `xs ++
/// ys`, consuming `xs` and copying `ys`' spine.
pub fn append_eidx(xs: Vec<EIdx>, ys: &Vec<EIdx>) -> Vec<EIdx> {
    append_eidx_from(xs, ys, 0)
}

/// con-leche: none — `List.append` on a `Vec`; Lean's `++` shares the tail
/// Lean twin: `proof/ConRon/Arena/Core.lean:627-676 structEtaCertWith` — the
/// cursor recursion behind `append_eidx`.
pub fn append_eidx_from(xs: Vec<EIdx>, ys: &Vec<EIdx>, i: usize) -> Vec<EIdx> {
    if i >= ys.len() {
        xs
    } else {
        let mut xs = xs;
        xs.push(ys[i].dup2());
        append_eidx_from(xs, ys, i + 1)
    }
}

/// con-leche: none — `xs ++ ys` on a `Vec`, at a borrowed `xs`
/// Lean twin: `proof/ConRon/Arena/Core.lean:627-676 structEtaCertWith` — the
/// same `++` sized once (task #97-P6-13); see `snoc_eidx_of`.
pub fn append_eidx_of(xs: &Vec<EIdx>, ys: &Vec<EIdx>) -> Vec<EIdx> {
    let out: Vec<EIdx> = Vec::with_capacity(xs.len() + ys.len());
    let out2 = crate::arena::expr_ops::eidx_copy_upto(xs, xs.len(), 0, out);
    append_eidx_from(out2, ys, 0)
}

/// con-leche: none — `List.reverse` on a `Vec`
/// Lean twin: `proof/ConRon/Arena/Core.lean:3790-3815 defeqSpine` — `aa.reverse`: pushes
/// `xs[i-1], …, xs[0]` onto `out` (`rec_check::nfs_reverse`'s pattern).
pub fn eidx_rev(xs: &Vec<EIdx>, i: usize, out: Vec<EIdx>) -> Vec<EIdx> {
    if i == 0 {
        out
    } else if i > xs.len() {
        out
    } else {
        let mut o: Vec<EIdx> = out;
        o.push(xs[i - 1].dup2());
        eidx_rev(xs, i - 1, o)
    }
}

/// con-leche: none — `List.getD` on a `Vec`
/// Lean twin: `proof/ConRon/Arena/Core.lean:1400-1475 iotaRecAt` — `args.getD i b0`,
/// the out-of-range guard the cited `.bvar 0` default stands for.
pub fn get_d_eidx(xs: &Vec<EIdx>, i: u64, dflt: &EIdx) -> EIdx {
    if i < xs.len() as u64 {
        xs[i as usize].dup2()
    } else {
        dflt.dup2()
    }
}

// ---------------------------------------------------------------------------
// Loops: reading a major premise (con-leche's `Cached/CoreC.lean`, "Loops")
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/CoreC.lean:269-284 headNormalisedFirst
/// Lean twin: `proof/ConRon/Arena/Core.lean:215-222 headNormalisedFirst` — **the major premises that are
/// head-normalised first**: those of a family that is never a proposition and no structure.
pub fn head_normalised_first(pers: &PersTier, fe: &IFEnv, rules: &Vec<IRecRule>) -> bool {
    if rules_never_zero(pers, fe, rules) {
        if rules.len() == 1 {
            head_normalised_one(pers, fe, &rules[0].ctor)
        } else {
            true
        }
    } else {
        false
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:269-284 headNormalisedFirst
/// Lean twin: `proof/ConRon/Arena/Core.lean:205-213 headNormalisedOne` — at a single rule, of the
/// constructor `ctor`: its family is no structure.
pub fn head_normalised_one(pers: &PersTier, fe: &IFEnv, ctor: &NIdx) -> bool {
    match env::ifenv_find(pers, fe, ctor) {
        Some(IConstantInfo::CtorInfo(cvj, _, _, t)) => match env::ifenv_find(pers, fe, t) {
            Some(IConstantInfo::IndInfo(cvt, caps)) => {
                match eta_rescue_table(env::ifenv_find_table(pers, fe, t), ctor, cvj, cvt, caps) {
                    Some(_) => false,
                    None => true,
                }
            }
            Some(_) => true,
            None => true,
        },
        Some(_) => true,
        None => true,
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:285-294 isAppliedLit
/// Lean twin: `proof/ConRon/Arena/Core.lean:224-238 isAppliedLit` — a literal or a truth value, applied to
/// arguments.
pub fn is_applied_lit(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<bool, CheckError> {
    if e.tag() == ETAG_APP {
        match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
            Err(er) => Err(er),
            Ok(h) => {
                let t: u32 = h.tag();
                if t == ETAG_LIT {
                    Ok(true)
                } else if t == ETAG_CONST {
                    match view_const_name(pers, st, &h) {
                        None => fail_dangling_e(),
                        Some(c) => {
                            match bool_true_name(st) {
                                Err(er) => Err(er),
                                Ok(tn) => {
                                    match bool_false_name(st) {
                                        Err(er) => Err(er),
                                        Ok(fnm) => Ok(c.eq2(&tn) || c.eq2(&fnm)),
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
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:296-306 isOpenCtor
/// Lean twin: `proof/ConRon/Arena/Core.lean:240-259 isOpenCtor` — **can an open constructor application
/// `e` be a major premise as it stands?**  `Nat.succ t` only where `t` is a literal, or the
/// variable `nv`, known to be a field.
pub fn is_open_ctor(
    pers: &PersTier,
    st: &mut AState,
    nv: Option<u64>,
    e: &EIdx,
) -> Result<bool, CheckError> {
    match is_nat_succ_app(pers, st, e) {
        Err(er) => Err(er),
        Ok(true) => {
            match view_app(pers, st, e) {
                None => fail_dangling_e(),
                Some((_, a)) => {
                    let t: u32 = a.tag();
                    if t == ETAG_LIT {
                        Ok(true)
                    } else if t == ETAG_BVAR {
                        match view_bvar(pers, st, &a) {
                            None => fail_dangling_e(),
                            Some(i) => {
                                match nv {
                                    None => Ok(false),
                                    Some(n) => Ok(n == i),
                                }
                            }
                        }
                    } else {
                        Ok(false)
                    }
                }
            }
        },
        Ok(false) => {
            match is_applied_lit(pers, st, e) {
                Err(er) => Err(er),
                Ok(b) => Ok(!b),
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:308-310 openMajorView
/// Lean twin: `proof/ConRon/Arena/Core.lean:261-265 openMajorView` — the view of an open major premise.
pub fn open_major_view(pers: &PersTier, st: &mut AState, v: MajorView) -> Result<MajorView, CheckError> {
    let nv: Option<u64> = st.caches.loops.nat_var;
    let x: EIdx = major_view_expr(&v);
    match is_open_ctor(pers, st, nv, &x) {
        Err(er) => Err(er),
        Ok(true) => Ok(v),
        Ok(false) => Ok(MajorView::Stuck(x)),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:312-314 SpecRec.natVar
/// Lean twin: `proof/ConRon/Arena/Core.lean:267-270 specNatVar` — the variable of `open_major_view` in
/// the rule `rl` of a specialised recursor.
pub fn spec_nat_var(
    pers: &PersTier,
    st: &AState,
    fe: &IFEnv,
    sr: &SpecRec,
    rl: &IRecRule,
) -> Result<Option<u64>, CheckError> {
    rule_nat_var(st, !sr.is_k && head_normalised_first(pers, fe, &sr.rules), &rl.ctor)
}

/// con-leche: ConLeche/Cached/CoreC.lean:316-330 isWhnfAnswer
/// Lean twin: `proof/ConRon/Arena/Core.lean:272-292 isWhnfAnswer` — is `e`, an answer of `whnf`'s loop,
/// `whnf`'s answer?
pub fn is_whnf_answer(pers: &PersTier, st: &mut AState, fe: &IFEnv, e: &EIdx) -> Result<bool, CheckError> {
    match is_applied_lit(pers, st, e) {
        Err(er) => Err(er),
        Ok(true) => Ok(false),
        Ok(false) => {
            match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
                Err(er) => Err(er),
                Ok(h) => {
                    let t: u32 = h.tag();
                    if t == ETAG_CONST {
                        match view_const_name(pers, st, &h) {
                            None => fail_dangling_e(),
                            Some(c) => {
                                match env::ifenv_find(pers, fe, &c) {
                                    None => Ok(false),
                                    Some(IConstantInfo::RecInfo(_, _, _, _, _)) => Ok(false),
                                    Some(IConstantInfo::DefnInfo(_, _, _)) => Ok(false),
                                    Some(_) => Ok(true),
                                }
                            }
                        }
                    } else if t == ETAG_FVAR {
                        match spec_num(pers, st, &h) {
                            Err(er) => Err(er),
                            Ok(None) => Ok(true),
                            Ok(Some(_)) => Ok(false),
                        }
                    } else if t == ETAG_LAM {
                        Ok(e.tag() == ETAG_LAM)
                    } else {
                        Ok(t == ETAG_SORT || t == ETAG_FORALL_E || t == ETAG_LIT)
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:636-647 whnfArgI
/// Lean twin: `proof/ConRon/Arena/Core.lean:308-311 whnfArg` — `whnf` of an argument of an operation
/// computed on literals.  Inside `whnf`'s loop (`spd`), where the loop's answer for a closed
/// argument is not `whnf`'s, `whnf` is asked, on the term it stands for.
pub fn whnf_arg(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    spd: bool,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if spd {
        whnf_arg_in(pers, st, mode, eager, lane, fuel, fe, depth, e)
    } else {
        knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, e)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:636-647 whnfArgI
/// Lean twin: `proof/ConRon/Arena/Core.lean:294-306 whnfArgIn` — inside `whnf`'s loop.
pub fn whnf_arg_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    match knot_whnf_in(pers, st, mode, eager, lane, fuel, fe, depth, e) {
        Err(er) => Err(er),
        Ok(w) => {
            if w.tag() == ETAG_LIT {
                Ok(w)
            } else {
                match is_open(pers, st, e) {
                    Err(er) => Err(er),
                    Ok(true) => Ok(w),
                    Ok(false) => {
                        match is_whnf_answer(pers, st, fe, &w) {
                            Err(er) => Err(er),
                            Ok(true) => Ok(w),
                            Ok(false) => {
                                match unspec(pers, st, e) {
                                    Err(er) => Err(er),
                                    Ok(out) => {
                                        let b: BodySave = enter_body(st, None);
                                        match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &out) {
                                            Err(er) => Err(er),
                                            Ok(x) => {
                                                leave_body(st, b);
                                                Ok(x)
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

// ---------------------------------------------------------------------------
// `reduceNat` (`Core.lean:1122-1172`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Core.lean:157-227 reduceNat
/// Lean twin: `proof/ConRon/Arena/Core.lean:352-401 reduceNat` — literal
/// acceleration (the official kernel's `reduceNat`, run in the `whnf` loop
/// *before* delta-unfolding).  The divergence audit's D15 is preserved: the
/// FIRST argument is head-normalised and, unless it is a literal, the step
/// fails WITHOUT touching the second.
pub fn reduce_nat(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    spd: bool,
    depth: u64,
    e: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if e.tag() == ETAG_APP {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, b)) => match view(pers, st, &f) {
                Err(er) => Err(er),
                Ok(ENodeView::Const(c, us)) => {
                    reduce_nat_succ(pers, st, mode, eager, lane, fuel, fe, spd, depth, &c, &us, &b)
                }
                Ok(ENodeView::App(g, a)) => if g.tag() == ETAG_CONST {
                    match view_const(pers, st, &g) {
                        None => fail_dangling_e(),
                        Some((c, us)) => {
                            reduce_nat_bin(pers, st, mode, eager, lane, fuel, fe, spd, depth, &c, &us, &a, &b)
                        },
                    }
                } else {
                    Ok(None)
                },
                Ok(_) => Ok(None),
            },
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:157-227 reduceNat
/// Lean twin: `proof/ConRon/Arena/Core.lean:352-401 reduceNat` — the cited
/// `.app (.const c []) a` arm: `Nat.succ` at a literal argument, and
/// `ByteArray.size` at a byte array literal (lean4#16917,
/// `reduce_nat_byte_size`).
pub fn reduce_nat_succ(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    spd: bool,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    b: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    match empty_levels(st) {
        Err(er) => Err(er),
        Ok(el) => {
            if !us.eq2(&el) {
                Ok(None)
            } else {
                match pin_nat_succ(st) {
                    Err(er) => Err(er),
                    Ok(ns) => {
                        if c.eq2(&ns) && fe.nat_lit {
                            match whnf_arg(pers, st, mode, eager, lane, fuel, fe, spd, depth, b) {
                                Err(er) => Err(er),
                                Ok(w) => match raw_nat_lit(pers, st, &w) {
                                    Err(er) => Err(er),
                                    Ok(Some(n)) => {
                                        lit_nat_sized(pers, st, nat::add(&n, &nat::one()))
                                    }
                                    Ok(None) => Ok(None),
                                },
                            }
                        } else {
                            match byte_array_size_name(st) {
                                Err(er) => Err(er),
                                Ok(sz) => {
                                    if c.eq2(&sz) {
                                        reduce_nat_byte_size(pers, st, mode, eager, lane, fuel, fe, spd, depth, b)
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
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:157-227 reduceNat
/// con-leche: ConLeche/Cached/CoreC.lean:649-720 reduceNatI
/// Lean twin: `proof/ConRon/Arena/Core.lean:352-401 reduceNat` — the cited
/// `.app (.app (.const c []) a) b` arm: a certified binary operation at two
/// literal arguments.  The operation is found once (`nat_bin_op_of_name`, the
/// cached `reduceNatI`'s `NatBinOp.ofName?`) and the result and its refusals
/// are by operation (`nat_bin_op_result`); the specification's name test is
/// the same fourteen names in the same order.  Else `ByteArray.getAsNat!`
/// (`reduce_nat_byte_get`).
pub fn reduce_nat_bin(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    spd: bool,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    a: &EIdx,
    b: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    match empty_levels(st) {
        Err(er) => Err(er),
        Ok(el) => {
            if !us.eq2(&el) {
                Ok(None)
            } else {
                match nat_bin_op_of_name(st, c) {
                    Err(er) => Err(er),
                    Ok(None) => match byte_array_get_as_nat_name(st) {
                        Err(er) => Err(er),
                        Ok(gt) => {
                            if c.eq2(&gt) {
                                reduce_nat_byte_get(pers, st, mode, eager, lane, fuel, fe, spd, depth, a, b)
                            } else {
                                Ok(None)
                            }
                        }
                    },
                    Ok(Some(op)) => {
                        match whnf_arg(pers, st, mode, eager, lane, fuel, fe, spd, depth, a) {
                            Err(er) => Err(er),
                            Ok(wa) => match raw_nat_lit(pers, st, &wa) {
                                Err(er) => Err(er),
                                Ok(None) => Ok(None),
                                Ok(Some(n1)) => {
                                    match whnf_arg(pers, st, mode, eager, lane, fuel, fe, spd, depth, b) {
                                        Err(er) => Err(er),
                                        Ok(wb) => match raw_nat_lit(pers, st, &wb) {
                                            Err(er) => Err(er),
                                            Ok(None) => Ok(None),
                                            Ok(Some(n2)) => nat_bin_op_result(pers, st, op, &n1, &n2),
                                        },
                                    }
                                }
                            },
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:157-227 reduceNat
/// con-leche: ConLeche/Cached/CoreC.lean:649-720 reduceNatI
/// `ByteArray.size` on a byte array literal (official
/// `reduce_byte_array_size`): the argument head-normalised, then, at a byte
/// array literal, its size where its support is stored (`byteLitStoredBy`,
/// read after the literal test).  No size refusal, as upstream's (a literal's
/// length is below any bound).
pub fn reduce_nat_byte_size(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    spd: bool,
    depth: u64,
    b: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    match whnf_arg(pers, st, mode, eager, lane, fuel, fe, spd, depth, b) {
        Err(er) => Err(er),
        Ok(w) => match raw_byte_lit(pers, st, &w) {
            Err(er) => Err(er),
            Ok(Some(ba)) => {
                if env::byte_lit_stored_by(pers, fe) {
                    lit_nat(pers, st, nat::from_u64(ba.len() as u64))
                } else {
                    Ok(None)
                }
            }
            Ok(None) => Ok(None),
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:157-227 reduceNat
/// con-leche: ConLeche/Cached/CoreC.lean:649-720 reduceNatI
/// `ByteArray.getAsNat!` on a byte array literal and a `Nat` literal (official
/// `reduce_byte_array_get_as_nat`): the byte array first, the index only behind
/// a literal, the guard read after both literal tests.
pub fn reduce_nat_byte_get(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    spd: bool,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    match whnf_arg(pers, st, mode, eager, lane, fuel, fe, spd, depth, a) {
        Err(er) => Err(er),
        Ok(wa) => match raw_byte_lit(pers, st, &wa) {
            Err(er) => Err(er),
            Ok(None) => Ok(None),
            Ok(Some(ba)) => match whnf_arg(pers, st, mode, eager, lane, fuel, fe, spd, depth, b) {
                Err(er) => Err(er),
                Ok(wb) => match raw_nat_lit(pers, st, &wb) {
                    Err(er) => Err(er),
                    Ok(None) => Ok(None),
                    Ok(Some(i)) => {
                        if env::byte_lit_stored_by(pers, fe) {
                            lit_nat(pers, st, byte_get_as_nat(&ba, &i))
                        } else {
                            Ok(None)
                        }
                    }
                },
            },
        },
    }
}

// ---------------------------------------------------------------------------
// The certification helpers (`Core.lean:1175-1581`)
//
// con-leche's `Core.lean`:865-1310.  Every one of these recurses structurally
// on a LIST (an argument spine, a slot index list), so none of them takes
// fuel; what they call into the store does.
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Core.lean:230-245 iotaCertsFull
/// con-leche: ConLeche/Cached/CoreC.lean:748-751 iotaCertsFullI
/// Lean twin: `proof/ConRon/Arena/Core.lean:443-448 iotaCertsFull` — **the
/// full-grade telescope certificate** (ι's case 3): every argument is inferred
/// at the FULL grade and its type compared with its (instantiated) domain; no
/// slot is skipped.  The cached tier's bulk form at the empty accumulator.
/// (Task #119: was `iotaCerts`, with the ι-slot licence and the io grade.)
pub fn iota_certs_full(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    h: &EIdx,
    args: &Vec<EIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    let acc: Vec<EIdx> = Vec::new();
    iota_certs_full_aux(pers, st, mode, eager, lane, fuel, fe, depth, h, acc, args, i)
}

/// con-leche: ConLeche/Cached/CoreC.lean:722-746 iotaCertsFullIAux
/// Lean twin: `proof/ConRon/Arena/Core.lean:409-441 iotaCertsFullAux` — the
/// cached tier's bulk form of `iotaCertsFull`.
///
/// **The batched instantiation lever** (task #97-P6-9): peel the RAW telescope
/// while the certified arguments accumulate, and substitute only each
/// binder's DOMAIN instead of copying the whole residual telescope per
/// argument.  `acc` is the list `instantiate_list` takes at cursor 0, built in
/// PUSH order on an OWNED vector (task #97-P6-15).  A raw `bvar` body
/// substitutes the accumulator and re-enters at the same argument, exactly as
/// the cited function does; every other non-`forallE` view is `false`.
pub fn iota_certs_full_aux(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    h: &EIdx,
    acc: Vec<EIdx>,
    args: &Vec<EIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= args.len() {
        Ok(true)
    } else {
        match view(pers, st, h) {
            Err(e) => Err(e),
            Ok(ENodeView::ForallE(ty, body)) => {
                let arg: EIdx = args[i].dup2();
                match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &ty, &acc, 0) {
                    Err(e) => Err(e),
                    Ok(ty2) => match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, &arg) {
                        Err(e) => Err(e),
                        Ok(ta) => match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &ta, &ty2) {
                            Err(e) => Err(e),
                            Ok(false) => Ok(false),
                            Ok(true) => {
                                let mut acc2: Vec<EIdx> = acc;
                                acc2.push(arg);
                                iota_certs_full_aux(
                                    pers, st, mode, eager, lane, fuel, fe, depth, &body, acc2, args,
                                    i + 1,
                                )
                            }
                        },
                    },
                }
            }
            Ok(ENodeView::BVar(_)) => {
                if acc.len() == 0 {
                    Ok(false)
                } else {
                    match instantiate_list_fast(pers, st, CORE_WALK_FUEL, h, &acc, 0) {
                        Err(e) => Err(e),
                        Ok(ty2) => {
                            let acc2: Vec<EIdx> = Vec::new();
                            iota_certs_full_aux(
                                pers, st, mode, eager, lane, fuel, fe, depth, &ty2, acc2, args, i,
                            )
                        }
                    }
                }
            }
            Ok(_) => Ok(false),
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1222-1227 piResidual
/// Lean twin: `proof/ConRon/Arena/Core.lean:450-461 piResidual` — peel a
/// ∀-telescope along an argument list.
pub fn pi_residual(
    pers: &PersTier,
    st: &mut AState,
    e: &EIdx,
    args: &Vec<EIdx>,
    i: usize,
) -> Result<Option<EIdx>, CheckError> {
    if i >= args.len() {
        Ok(Some(e.dup2()))
    } else {
        if e.tag() == ETAG_FORALL_E {
            match view_bind(pers, st, e) {
                None => fail_dangling_e(),
                Some((_, b)) => {
                    let a: EIdx = args[i].dup2();
                    match instantiate1_fast(pers, st, CORE_WALK_FUEL, &b, &a, 0) {
                        Err(er) => Err(er),
                        Ok(b2) => pi_residual(pers, st, &b2, args, i + 1),
                    }
                },
            }
        } else {
            Ok(None)
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:247-256 defEqList
/// con-leche: ConLeche/Cached/CoreC.lean:753-761 defEqListI
/// Lean twin: `proof/ConRon/Arena/Core.lean:463-470 defEqList` — pairwise
/// definitional equality of two spines.  The twin's `| _, _ => false`
/// catch-all is the length test.
pub fn def_eq_list(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    xs: &Vec<EIdx>,
    ys: &Vec<EIdx>,
    i: usize,
) -> Result<bool, CheckError> {
    if i >= xs.len() {
        if i >= ys.len() {
            Ok(true)
        } else {
            Ok(false)
        }
    } else if i >= ys.len() {
        Ok(false)
    } else {
        let a: EIdx = xs[i].dup2();
        let b: EIdx = ys[i].dup2();
        match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &a, &b) {
            Err(e) => Err(e),
            Ok(true) => def_eq_list(pers, st, mode, eager, lane, fuel, fe, depth, xs, ys, i + 1),
            Ok(false) => Ok(false),
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:258-272 iotaIndexOk
/// Lean twin: `proof/ConRon/Arena/Core.lean:472-482 iotaIndexOk` — the
/// canonical-index comparison of a firing ι redex.
pub fn iota_index_ok(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    m_i: u64,
    r_p: u64,
    cn_p: u64,
    ty_ctor: &EIdx,
    margs: &Vec<EIdx>,
    idx: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    if m_i == r_p {
        Ok(true)
    } else {
        match pi_residual(pers, st, ty_ctor, margs, 0) {
            Err(e) => Err(e),
            Ok(Some(residual)) => match get_app_args(pers, st, CORE_WALK_FUEL, &residual) {
                Err(e) => Err(e),
                Ok(args) => {
                    let rest: Vec<EIdx> = drop_eidx_n(&args, cn_p);
                    def_eq_list(pers, st, mode, eager, lane, fuel, fe, depth, &rest, idx, 0)
                }
            },
            Ok(None) => Ok(false),
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:274-296 proofIrrel
/// Lean twin: `proof/ConRon/Arena/Core.lean:484-509 proofIrrel` — proof
/// irrelevance certification: both sides' types' *sorts* are `Prop`.
/// con-leche's task #172 B4: every inference here is at the io grade.  The
/// unit-type branch went with the pinned `PUnit` (con-leche's lane PUNIT).
/// `fe` stays a parameter although con-leche's lost its `env`: the arena's
/// knot reads the environment it is handed.
pub fn proof_irrel(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, a) {
        Err(e) => Err(e),
        Ok(ta) => prop_sorts_zero(pers, st, mode, eager, lane, fuel, fe, depth, &ta, b),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:274-296 proofIrrel
/// con-leche: ConLeche/Kernel/Core.lean:298-340 propIrrel
/// Lean twin: `proof/ConRon/Arena/Core.lean:484-509 proofIrrel`
/// Lean twin: `proof/ConRon/Arena/Core.lean:511-542 propIrrel`
/// The `Prop` branch both certifications end in: the *sort* of the type of `a`
/// and the sort of the type of `b` are both `Prop`.  `proofIrrel` reaches it
/// with `ta` already inferred, `propIrrel` with `ta` inferred after its two
/// fast arms have declined, so the twin writes the same eleven lines twice and
/// the port writes them once.
pub fn prop_sorts_zero(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ta: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, ta) {
        Err(e) => Err(e),
        Ok(tta) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tta) {
            Err(e) => Err(e),
            Ok(wa) => if wa.tag() == ETAG_SORT {
                match view_sort(pers, st, &wa) {
                    None => fail_dangling_e(),
                    Some(u_t) => match zero_level(st) {
                        Err(e) => Err(e),
                        Ok(z) => match lvl_eq(pers, st, &u_t, &z) {
                            Err(e) => Err(e),
                            Ok(ok_a) => {
                                match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, b) {
                                    Err(e) => Err(e),
                                    Ok(tb) => prop_sorts_zero_right(
                                        pers,
                                        st, mode, eager, lane, fuel, fe, depth, ok_a, &tb,
                                    ),
                                }
                            }
                        },
                    },
                }
            } else {
                Ok(false)
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:274-296 proofIrrel
/// Lean twin: `proof/ConRon/Arena/Core.lean:484-509 proofIrrel` — the right
/// side of `prop_sorts_zero`.
pub fn prop_sorts_zero_right(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ok_a: bool,
    tb: &EIdx,
) -> Result<bool, CheckError> {
    match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, tb) {
        Err(e) => Err(e),
        Ok(ttb) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &ttb) {
            Err(e) => Err(e),
            Ok(wb) => if wb.tag() == ETAG_SORT {
                match view_sort(pers, st, &wb) {
                    None => fail_dangling_e(),
                    Some(v_t) => match zero_level(st) {
                        Err(e) => Err(e),
                        Ok(z) => match lvl_eq(pers, st, &v_t, &z) {
                            Err(e) => Err(e),
                            Ok(ok_b) => Ok(ok_a && ok_b),
                        },
                    },
                }
            } else {
                Ok(false)
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:298-340 propIrrel
/// Lean twin: `proof/ConRon/Arena/Core.lean:511-542 propIrrel` — **the
/// hoisted proof-irrelevance test** (con-leche's task #168, Option U): the
/// `Prop` branch of `proofIrrel` alone, with the head-symbol readers deciding
/// both fast arms before any inference.
pub fn prop_irrel(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    // **Both `notProofFast` calls run**, and so do both `isProofFast` calls:
    // Lean's `do` lifts every `(← …)` out of `if (← f a) || (← f b) then`, and
    // the readers touch the state (a stored constant's `toConstantVal` may
    // intern), so short-circuiting either pair would leave the store behind the
    // twin's.
    match not_proof_fast(pers, st, fe, CORE_WALK_FUEL, a) {
        Err(e) => Err(e),
        Ok(na) => match not_proof_fast(pers, st, fe, CORE_WALK_FUEL, b) {
            Err(e) => Err(e),
            Ok(nb) => {
                if na || nb {
                    Ok(false)
                } else {
                    match is_proof_fast(pers, st, fe, CORE_WALK_FUEL, a) {
                        Err(e) => Err(e),
                        Ok(pa) => match is_proof_fast(pers, st, fe, CORE_WALK_FUEL, b) {
                            Err(e) => Err(e),
                            Ok(pb) => {
                                if pa && pb {
                                    Ok(true)
                                } else {
                                    match knot_infer_io(
                                        pers,
                                        st, mode, eager, lane, fuel, fe, depth, a,
                                    ) {
                                        Err(e) => Err(e),
                                        Ok(ta) => prop_sorts_zero(
                                            pers,
                                            st, mode, eager, lane, fuel, fe, depth, &ta, b,
                                        ),
                                    }
                                }
                            }
                        },
                    }
                }
            }
        },
    }
}

/// con-leche: none — `List NIdx` equality; Lean's `deriving DecidableEq` on the level-parameter list
/// Lean twin: `proof/ConRon/Arena/Core.lean:627-676 structEtaCertWith` — a
/// level-parameter list comparison (`structEtaCertWith`'s `cvc.levelParams =
/// cvT.levelParams`, `recRuleEtaOf`'s), over the `Vec` the port stores it in.
pub fn nidx_vec_beq(a: &Vec<NIdx>, b: &Vec<NIdx>) -> bool {
    if a.len() == b.len() {
        nidx_vec_beq_from(a, b, 0)
    } else {
        false
    }
}

/// con-leche: none — `List NIdx` equality; Lean's `deriving DecidableEq` on the level-parameter list
/// Lean twin: `proof/ConRon/Arena/Core.lean:627-676 structEtaCertWith` — the
/// cursor recursion behind `nidx_vec_beq`.
pub fn nidx_vec_beq_from(a: &Vec<NIdx>, b: &Vec<NIdx>, i: usize) -> bool {
    if i >= a.len() {
        true
    } else if a[i].eq2(&b[i]) {
        nidx_vec_beq_from(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1229-1233 etaProjs
/// con-leche: ConLeche/Cached/CoreC.lean:137-144 projNodesI
/// Lean twin: `proof/ConRon/Arena/Core.lean:544-551 projNodesGo` — the
/// `.proj T j b` spine, as a counted recursion over `List.range nF`.
pub fn proj_nodes_go(
    pers: &PersTier,
    st: &mut AState,
    t: &NIdx,
    b: &EIdx,
    n: u64,
    j: u64,
) -> Result<Vec<EIdx>, CheckError> {
    if n == 0 {
        Ok(Vec::new())
    } else {
        match intern_e_proj(pers, st, t.dup2(), j, b.dup2()) {
            Err(e) => Err(e),
            Ok(p) => match proj_nodes_go(pers, st, t, b, n - 1, j + 1) {
                Err(e) => Err(e),
                Ok(rest) => Ok(cons_eidx(&p, &rest)),
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1229-1233 etaProjs
/// Lean twin: `proof/ConRon/Arena/Core.lean:553-558 etaProjs` — the
/// fabricated projections of a structure-eta spine: the `.proj T j b` nodes
/// (one per field of the family's projection table: the node is what the
/// table types and reduces).
pub fn eta_projs(
    pers: &PersTier,
    st: &mut AState,
    t: &NIdx,
    b: &EIdx,
    n_f: u64,
) -> Result<Vec<EIdx>, CheckError> {
    proj_nodes_go(pers, st, t, b, n_f, 0)
}

/// con-leche: ConLeche/Kernel/Basis/Names.lean:133-140 reservedBasisNames
/// Lean twin: `proof/ConRon/Arena/Core.lean:560-564 reservedBasisNames` — the
/// names reserved for the pinned basis blocks, interned.  `contains` is then
/// handle equality, as everywhere else in this module.  The nineteen
/// `ConLeche.Name` values are `con_ron_core::kernel::basis_names`' own list, in
/// the cited order.
///
/// **Task #97-P6-4a: read off `arena::pins`, not interned.**  Every caller is
/// on a per-declaration path (`check_constant_val_guards` is one of them), and
/// building the nineteen `Name` values alone was 1.1 % of `Init`'s cycles
/// before the interning walk that followed it.  The handles are the same
/// handles: `intern_reserved_pins` interned this very list at startup.  The
/// twin's `reservedBasisNamesFrom` cursor goes with it — that walk now runs
/// once, at the driver, as `arena::intern::intern_name_list`, which is the
/// same recursion.
pub fn reserved_basis_names(st: &AState) -> Result<Vec<NIdx>, CheckError> {
    pin_reserved(st)
}

/// con-leche: ConLeche/Kernel/Core.lean:342-381 structEtaCertWith
/// con-leche: ConLeche/Cached/CoreC.lean:842-878 structEtaCertWithI
/// Lean twin: `proof/ConRon/Arena/Core.lean:627-676 structEtaCertWith` — the
/// certificate's tail, from the level comparison on: the constructor's levels
/// against the type's, `defEqList (aargs.take tbl.numParams) targs` and the
/// field comparison against the `.proj` nodes.  No type-application
/// certificate and no per-slot one (con-leche task #342 L11b, L-DEAD: `wtb` is
/// the reduced type of `b`, so its spine fits the former's telescope).
pub fn struct_eta_cert_tail(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    us: &LsIdx,
    t: &NIdx,
    us2: &LsIdx,
    targs: &Vec<EIdx>,
    b: &EIdx,
    aargs: &Vec<EIdx>,
    n_p: u64,
    n_f: u64,
) -> Result<bool, CheckError> {
    match lvls_eq(pers, st, us, us2) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => {
            let head: Vec<EIdx> = take_eidx_n(aargs, n_p);
            match def_eq_list(pers, st, mode, eager, lane, fuel, fe, depth, &head, targs, 0) {
                Err(e) => Err(e),
                Ok(false) => Ok(false),
                Ok(true) => match eta_projs(pers, st, t, b, n_f) {
                    Err(e) => Err(e),
                    Ok(projs) => {
                        let rest: Vec<EIdx> = drop_eidx_n(aargs, n_p);
                        def_eq_list(pers, st, mode, eager, lane, fuel, fe, depth, &rest, &projs, 0)
                    }
                },
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:342-381 structEtaCertWith
/// con-leche: ConLeche/Cached/CoreC.lean:842-878 structEtaCertWithI
/// Lean twin: `proof/ConRon/Arena/Core.lean:627-676 structEtaCertWith` — the
/// certificate's head: the stuck side's whnf'd type must be a stored,
/// eta-capable inductive whose projection table's constructor is the
/// candidate's own, at the table's parameter count and the former's level
/// parameters.  The constructor and the counts are the table's, at every
/// field count (official: the family's constructor list).
pub fn struct_eta_cert_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    cvc: &IConstantVal,
    c: &NIdx,
    us: &LsIdx,
    b: &EIdx,
    wtb: &EIdx,
    aargs: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, wtb) {
        Err(e) => Err(e),
        Ok(hd) => if hd.tag() == ETAG_CONST {
            match view_const(pers, st, &hd) {
                None => fail_dangling_e(),
                Some((t, us2)) => match env::ifenv_find(pers, fe, &t) {
                    Some(IConstantInfo::IndInfo(cvt0, caps0)) => {
                        let cvt: IConstantVal = env::i_constant_val_dup(cvt0);
                        let eta: bool = caps0.eta;
                        match env::ifenv_find_table(pers, fe, &t) {
                            None => Ok(false),
                            Some(tbl) => {
                                let tctor: NIdx = tbl.ctor.dup2();
                                let n_p: u64 = tbl.num_params;
                                let n_f: u64 = tbl.num_fields;
                                match get_app_args(pers, st, CORE_WALK_FUEL, wtb) {
                                    Err(e) => Err(e),
                                    Ok(targs) => match view_ls(pers, st, &us2) {
                                        Err(e) => Err(e),
                                        Ok(uslen) => {
                                            if eta
                                                && tctor.eq2(c)
                                                && targs.len() as u64 == n_p
                                                && uslen.len() == cvt.level_params.len()
                                                && nidx_vec_beq(
                                                    &cvc.level_params,
                                                    &cvt.level_params,
                                                )
                                            {
                                                struct_eta_cert_tail(
                                                    pers, st, mode, eager, lane, fuel, fe, depth,
                                                    us, &t, &us2, &targs, b, aargs, n_p, n_f,
                                                )
                                            } else {
                                                Ok(false)
                                            }
                                        }
                                    },
                                }
                            }
                        }
                    }
                    Some(_) => Ok(false),
                    None => Ok(false),
                },
            }
        } else {
            Ok(false)
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:342-381 structEtaCertWith
/// con-leche: ConLeche/Cached/CoreC.lean:842-878 structEtaCertWithI
/// Lean twin: `proof/ConRon/Arena/Core.lean:627-676 structEtaCertWith` — the
/// structure-eta certificate against the weak-head-normal type `wtb` of the
/// stuck side `b`.
pub fn struct_eta_cert_with(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
    wtb: &EIdx,
) -> Result<bool, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, a) {
        Err(e) => Err(e),
        Ok(hd) => if hd.tag() == ETAG_CONST {
            match view_const(pers, st, &hd) {
                None => fail_dangling_e(),
                Some((c, us)) => match env::ifenv_find(pers, fe, &c) {
                    Some(IConstantInfo::CtorInfo(cvc0, cn_p, cn_f, _)) => {
                        let cvc: IConstantVal = env::i_constant_val_dup(cvc0);
                        let want: u64 = *cn_p + *cn_f;
                        match get_app_args(pers, st, CORE_WALK_FUEL, a) {
                            Err(e) => Err(e),
                            Ok(aargs) => {
                                if aargs.len() as u64 == want {
                                    struct_eta_cert_at(
                                        pers,
                                        st, mode, eager, lane, fuel, fe, depth, &cvc, &c, &us, b,
                                        wtb, &aargs,
                                    )
                                } else {
                                    Ok(false)
                                }
                            }
                        }
                    }
                    Some(_) => Ok(false),
                    None => Ok(false),
                },
            }
        } else {
            Ok(false)
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1235-1246 etaCtorShape
/// Lean twin: `proof/ConRon/Arena/Core.lean:678-693 etaCtorShape` — the
/// constructor shape official's `try_eta_struct_core` tests before inferring
/// anything: the candidate's head is a stored constructor applied to exactly
/// its parameters and fields.
pub fn eta_ctor_shape(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    a: &EIdx,
) -> Result<bool, CheckError>  {
    match get_app_fn(pers, st, CORE_WALK_FUEL, a) {
        Err(e) => Err(e),
        Ok(hd) => if hd.tag() == ETAG_CONST {
            match view_const_name(pers, st, &hd) {
                None => fail_dangling_e(),
                Some(c) => match env::ifenv_find(pers, fe, &c) {
                    Some(IConstantInfo::CtorInfo(_, cn_p, cn_f, _)) => {
                        let want: u64 = *cn_p + *cn_f;
                        match get_app_args(pers, st, CORE_WALK_FUEL, a) {
                            Err(e) => Err(e),
                            Ok(args) => Ok(args.len() as u64 == want),
                        }
                    }
                    Some(_) => Ok(false),
                    None => Ok(false),
                },
            }
        } else {
            Ok(false)
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1248-1271 etaCtorPartial
/// con-leche: ConLeche/Cached/StateC.lean:89-107 etaCtorPartialC
/// Lean twin: `proof/ConRon/Arena/Core.lean:695-706 etaCtorPartialFam` — the
/// family half of `etaCtorPartial`: the constructor's family (its record's
/// `induct`, `t`) is a stored η family whose projection table's constructor
/// is `c`.  One lookup, no walk.
pub fn eta_ctor_partial_fam(pers: &PersTier, fe: &IFEnv, c: &NIdx, t: &NIdx) -> bool {
    match env::ifenv_find(pers, fe, t) {
        Some(IConstantInfo::IndInfo(_, caps)) => {
            let eta: bool = caps.eta;
            match env::ifenv_find_table(pers, fe, t) {
                Some(tbl) => eta && tbl.ctor.eq2(c),
                None => false,
            }
        }
        Some(_) => false,
        None => false,
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1248-1271 etaCtorPartial
/// con-leche: ConLeche/Cached/StateC.lean:89-107 etaCtorPartialC
/// Lean twin: `proof/ConRon/Arena/Core.lean:708-729 etaCtorPartial` — **a
/// partially applied η constructor** (official's `try_eta_struct_core` since
/// lean4#15373): the candidate's head is a stored constructor applied to fewer
/// than its parameters and fields, of a stored η family whose projection
/// table's constructor it is.  `Some(k)`, `k > 0` the arguments it lacks.
/// Read off the stored records alone, before any inference.
pub fn eta_ctor_partial(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    a: &EIdx,
) -> Result<Option<u64>, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, a) {
        Err(e) => Err(e),
        Ok(hd) => if hd.tag() == ETAG_CONST {
            match view_const_name(pers, st, &hd) {
                None => fail_dangling_e(),
                Some(c) => match env::ifenv_find(pers, fe, &c) {
                    Some(IConstantInfo::CtorInfo(_, cn_p, cn_f, t0)) => {
                        let t: NIdx = t0.dup2();
                        let want: u64 = *cn_p + *cn_f;
                        match get_app_args(pers, st, CORE_WALK_FUEL, a) {
                            Err(e) => Err(e),
                            Ok(args) => {
                                let n: u64 = args.len() as u64;
                                if n < want {
                                    if eta_ctor_partial_fam(pers, fe, &c, &t) {
                                        Ok(Some(want - n))
                                    } else {
                                        Ok(None)
                                    }
                                } else {
                                    Ok(None)
                                }
                            }
                        }
                    }
                    Some(_) => Ok(None),
                    None => Ok(None),
                },
            }
        } else {
            Ok(None)
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1273-1287 recMajorEta
/// Lean twin: `proof/ConRon/Arena/Core.lean:731-744 recMajorEta` — **does a
/// recursor's major premise range over an η family?**  The single rule's
/// constructor's family carries the η flag (`IIndCaps.eta`).  Official reads
/// the recursor's major inductive; an η family has exactly one constructor, so
/// its recursor has exactly one rule, whose constructor's family is that
/// inductive.  Two lookups, no walk.
pub fn rec_major_eta(pers: &PersTier, fe: &IFEnv, rules: &Vec<IRecRule>) -> bool {
    if rules.len() == 1 {
        match env::ifenv_find(pers, fe, &rules[0].ctor) {
            Some(IConstantInfo::CtorInfo(_, _, _, t)) => match env::ifenv_find(pers, fe, t) {
                Some(IConstantInfo::IndInfo(_, caps)) => caps.eta,
                Some(_) => false,
                None => false,
            },
            Some(_) => false,
            None => false,
        }
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1289-1305 recEtaPartial
/// con-leche: ConLeche/Cached/StateC.lean:109-119 recEtaPartialC
/// Lean twin: `proof/ConRon/Arena/Core.lean:746-769 recEtaPartial` — **a
/// partially applied recursor that η-expands** (official's
/// `eta_expand_iota_reduce_recursor` gate since lean4#15374): the candidate's
/// head is a stored recursor applied to at most `m_i` arguments, whose
/// recursor is K or whose major ranges over an η family (`rec_major_eta`).
/// `Some(k)`, `k > 0` the arguments it lacks up to the major.  Read off the
/// stored records alone, before any inference; the spine is counted
/// (`num_args`), not listed.
pub fn rec_eta_partial(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    e: &EIdx,
) -> Result<Option<u64>, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(hd) => if hd.tag() == ETAG_CONST {
            match view_const_name(pers, st, &hd) {
                None => fail_dangling_e(),
                Some(c) => match env::ifenv_find(pers, fe, &c) {
                    Some(IConstantInfo::RecInfo(_, m_i0, _, is_k0, rules)) => {
                        let m_i: u64 = *m_i0;
                        let is_k: bool = *is_k0;
                        match num_args(pers, st, CORE_WALK_FUEL, e) {
                            Err(er) => Err(er),
                            Ok(n) => {
                                if n <= m_i && (is_k || rec_major_eta(pers, fe, rules)) {
                                    Ok(Some(m_i + 1 - n))
                                } else {
                                    Ok(None)
                                }
                            }
                        }
                    }
                    Some(_) => Ok(None),
                    None => Ok(None),
                },
            }
        } else {
            Ok(None)
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1307-1325 ctorTarget
/// con-leche: ConLeche/Cached/CoreC.lean:181-194 ctorTargetC
/// Lean twin: `proof/ConRon/Arena/Core.lean:771-797 ctorTarget` — **the constructor
/// shortcut's target** (`defeq_body`): `Some(c)` when `e` is a closed
/// application of the stored constructor `c` to exactly its parameters and
/// fields, whose family is never a proposition (`IIndCaps.never_zero`), has
/// no η law (`IIndCaps.eta`) and is not `Nat`.  The spine is counted
/// (`num_args`), not listed, as the cached twin counts it.
pub fn ctor_target(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    e: &EIdx,
) -> Result<Option<NIdx>, CheckError> {
    match has_fvar_fast(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(true) => Ok(None),
        Ok(false) => match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
            Err(er) => Err(er),
            Ok(hd) => if hd.tag() == ETAG_CONST {
                match view_const_name(pers, st, &hd) {
                    None => fail_dangling_e(),
                    Some(c) => match env::ifenv_find(pers, fe, &c) {
                        Some(IConstantInfo::CtorInfo(_, cn_p, cn_f, t)) => match pin_nat(st) {
                            Err(er) => Err(er),
                            Ok(nn) => {
                                if t.eq2(&nn) {
                                    Ok(None)
                                } else {
                                    match num_args(pers, st, CORE_WALK_FUEL, e) {
                                        Err(er) => Err(er),
                                        Ok(n) => {
                                            if n == *cn_p + *cn_f {
                                                match env::ifenv_find(pers, fe, t) {
                                                    Some(IConstantInfo::IndInfo(_, caps)) => {
                                                        if caps.never_zero && !caps.eta {
                                                            Ok(Some(c))
                                                        } else {
                                                            Ok(None)
                                                        }
                                                    }
                                                    Some(_) => Ok(None),
                                                    None => Ok(None),
                                                }
                                            } else {
                                                Ok(None)
                                            }
                                        }
                                    }
                                }
                            }
                        },
                        Some(_) => Ok(None),
                        None => Ok(None),
                    },
                }
            } else {
                Ok(None)
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1327-1332 ctorTargetFor
/// con-leche: ConLeche/Cached/CoreC.lean:196-198 ctorTargetForC
/// Lean twin: `proof/ConRon/Arena/Core.lean:799-807 ctorTargetFor` — **the
/// constructor shortcut's gate**: the target `e` (`ctor_target`) when the
/// other side `o`, the one to be head-normalised, is fvar-free or the eager
/// flag is set (official's `!has_fvar(t) || m_eager_reduce`).
pub fn ctor_target_for(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    eager: bool,
    o: &EIdx,
    e: &EIdx,
) -> Result<Option<NIdx>, CheckError> {
    if eager {
        ctor_target(pers, st, fe, e)
    } else {
        match has_fvar_fast(pers, st, CORE_WALK_FUEL, o) {
            Err(er) => Err(er),
            Ok(true) => Ok(None),
            Ok(false) => ctor_target(pers, st, fe, e),
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1334-1344 ctorHeadAgainst
/// con-leche: ConLeche/Cached/CoreC.lean:200-208 ctorHeadAgainstC
/// Lean twin: `proof/ConRon/Arena/Core.lean:809-823 ctorHeadAgainst` — **a head
/// normal form against the constructor `c`**: `Some(true)` when its head is
/// `c`, `Some(false)` when it is another stored constructor, `None`
/// otherwise.
pub fn ctor_head_against(
    pers: &PersTier,
    st: &AState,
    fe: &IFEnv,
    c: &NIdx,
    w: &EIdx,
) -> Result<Option<bool>, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, w) {
        Err(er) => Err(er),
        Ok(hd) => if hd.tag() == ETAG_CONST {
            match view_const_name(pers, st, &hd) {
                None => fail_dangling_e(),
                Some(d) => {
                    if d.eq2(c) {
                        Ok(Some(true))
                    } else {
                        match env::ifenv_find(pers, fe, &d) {
                            Some(IConstantInfo::CtorInfo(_, _, _, _)) => Ok(Some(false)),
                            Some(_) => Ok(None),
                            None => Ok(None),
                        }
                    }
                }
            }
        } else {
            Ok(None)
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:383-404 structEtaFull
/// con-leche: ConLeche/Cached/CoreC.lean:880-889 structEtaFullI
/// Lean twin: `proof/ConRon/Arena/Core.lean:825-834 structEtaFullAt` — the body
/// of **structure η at a fully applied constructor**, past the
/// constructor-shape gate: `b`'s io-inferred type, head-normalised, and the
/// certificate against it.
pub fn struct_eta_full_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, b) {
        Err(e) => Err(e),
        Ok(tb) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tb) {
            Err(e) => Err(e),
            Ok(wtb) => {
                struct_eta_cert_with(pers, st, mode, eager, lane, fuel, fe, depth, a, b, &wtb)
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:383-404 structEtaFull
/// con-leche: ConLeche/Cached/CoreC.lean:880-889 structEtaFullI
/// Lean twin: `proof/ConRon/Arena/Core.lean:836-843 structEtaFull` — **structure
/// η at a fully applied constructor**.  The constructor-shape test comes FIRST
/// (the divergence audit's D13).
pub fn struct_eta_full(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match eta_ctor_shape(pers, st, fe, a) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => struct_eta_full_at(pers, st, mode, eager, lane, fuel, fe, depth, a, b),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:406-418 structEtaExpand
/// con-leche: ConLeche/Cached/CoreC.lean:891-899 structEtaExpandI
/// Lean twin: `proof/ConRon/Arena/Core.lean:845-863 structEtaExpand` — **the
/// η-expansion of a partially applied constructor**: both sides applied to
/// fresh variables along the constructor side's type `ta`, one binder per
/// missing argument, read syntactically; at the full application,
/// `struct_eta_full`.
pub fn struct_eta_expand(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    k: u64,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
    ta: &EIdx,
) -> Result<bool, CheckError> {
    if k == 0 {
        struct_eta_full(pers, st, mode, eager, lane, fuel, fe, depth, a, b)
    } else if ta.tag() == ETAG_FORALL_E {
        match view_bind(pers, st, ta) {
            None => fail_dangling_e(),
            Some((dom, body)) => match intern_e_fvar(pers, st, depth, dom) {
                Err(e) => Err(e),
                Ok(fv) => match intern_e_app(pers, st, a.dup2(), fv.dup2()) {
                    Err(e) => Err(e),
                    Ok(a2) => match intern_e_app(pers, st, b.dup2(), fv.dup2()) {
                        Err(e) => Err(e),
                        Ok(b2) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, &body, &fv, 0) {
                            Err(e) => Err(e),
                            Ok(body2) => struct_eta_expand(
                                pers, st, mode, eager, lane, fuel, fe, k - 1, depth + 1, &a2, &b2,
                                &body2,
                            ),
                        },
                    },
                },
            },
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:420-438 structEtaCert
/// con-leche: ConLeche/Cached/CoreC.lean:901-913 structEtaCertI
/// Lean twin: `proof/ConRon/Arena/Core.lean:865-877 structEtaCertPartial` — the
/// partial-constructor arm of `structEtaCert`, at `k` missing arguments: the
/// other side neutral, the two io-inferred types compared (official's
/// `is_def_eq(t_type, s_type)`), then both sides η-expanded.
pub fn struct_eta_cert_partial(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    k: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match io_neutral(pers, st, b) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, a) {
            Err(e) => Err(e),
            Ok(ta) => match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, b) {
                Err(e) => Err(e),
                Ok(tb) => match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &tb, &ta) {
                    Err(e) => Err(e),
                    Ok(false) => Ok(false),
                    Ok(true) => {
                        struct_eta_expand(pers, st, mode, eager, lane, fuel, fe, k, depth, a, b, &ta)
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:420-438 structEtaCert
/// con-leche: ConLeche/Cached/CoreC.lean:901-913 structEtaCertI
/// Lean twin: `proof/ConRon/Arena/Core.lean:879-890 structEtaCert` — structural
/// eta certification (official's `try_eta_struct_core`): `a` is a constructor
/// application of a stored η family, fully applied (`struct_eta_full`'s body;
/// the shape gate is read once) or partially (`eta_ctor_partial`).
pub fn struct_eta_cert(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match eta_ctor_shape(pers, st, fe, a) {
        Err(e) => Err(e),
        Ok(true) => struct_eta_full_at(pers, st, mode, eager, lane, fuel, fe, depth, a, b),
        Ok(false) => match eta_ctor_partial(pers, st, fe, a) {
            Err(e) => Err(e),
            Ok(None) => Ok(false),
            Ok(Some(k)) => {
                struct_eta_cert_partial(pers, st, mode, eager, lane, fuel, fe, depth, k, a, b)
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:440-445 isPropType
/// con-leche: ConLeche/Cached/CoreC.lean:915-923 isPropTypeI
/// Lean twin: `proof/ConRon/Arena/Core.lean:892-905 isPropType` — **is a
/// proposition** (official's `is_prop`): `t`'s io-inferred type head-normalises
/// to a sort equivalent to `Prop`.
pub fn is_prop_type(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    t: &EIdx,
) -> Result<bool, CheckError> {
    match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, t) {
        Err(e) => Err(e),
        Ok(tt) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tt) {
            Err(e) => Err(e),
            Ok(w) => if w.tag() == ETAG_SORT {
                match view_sort(pers, st, &w) {
                    None => fail_dangling_e(),
                    Some(u) => match zero_level(st) {
                        Err(e) => Err(e),
                        Ok(z) => lvl_eq(pers, st, &u, &z),
                    },
                }
            } else {
                Ok(false)
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:447-460 majorIsProof
/// con-leche: ConLeche/Cached/CoreC.lean:925-934 majorIsProofI
/// Lean twin: `proof/ConRon/Arena/Core.lean:907-917 majorIsProof` — **is a recursor's
/// major premise a proof?** (official's `is_prop(infer_type(major))` in
/// `inductive_reduce_rec`, lean4#15371): the rules first
/// (`rules_never_zero`), then the head-symbol readers (`not_proof_fast`,
/// `is_proof_fast`), then `is_prop_type` of the major's io-inferred type.
/// The answer only decides whether the major is head-normalized.
pub fn major_is_proof(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rules: &Vec<IRecRule>,
    m: &EIdx,
) -> Result<bool, CheckError> {
    if rules_never_zero(pers, fe, rules) {
        Ok(false)
    } else {
        match not_proof_fast(pers, st, fe, CORE_WALK_FUEL, m) {
            Err(e) => Err(e),
            Ok(true) => Ok(false),
            Ok(false) => match is_proof_fast(pers, st, fe, CORE_WALK_FUEL, m) {
                Err(e) => Err(e),
                Ok(true) => Ok(true),
                Ok(false) => match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, m) { Err(e) => Err(e), Ok(t) => is_prop_type(pers, st, mode, eager, lane, fuel, fe, depth, &t) },
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:462-477 unitLikeFields
/// con-leche: ConLeche/Cached/CoreC.lean:936-949 unitLikeFieldsI
/// Lean twin: `proof/ConRon/Arena/Core.lean:919-942 unitLikeFields` — one field
/// accepted: the field opened at a fresh variable, then the rest of the loop.
/// Both arms of the cited loop call it.
pub fn unit_like_fields_next(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    ul_fuel: u64,
    n: u64,
    depth: u64,
    dom: &EIdx,
    body: &EIdx,
) -> Result<bool, CheckError> {
    match intern_e_fvar(pers, st, depth, dom.dup2()) {
        Err(e) => Err(e),
        Ok(fv) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, body, &fv, 0) {
            Err(e) => Err(e),
            Ok(body2) => {
                unit_like_fields(pers, st, mode, eager, lane, fuel, fe, ul_fuel, n, depth + 1, &body2)
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:462-477 unitLikeFields
/// con-leche: ConLeche/Cached/CoreC.lean:936-949 unitLikeFieldsI
/// Lean twin: `proof/ConRon/Arena/Core.lean:919-942 unitLikeFields` — **the field
/// loop of official's `is_unit_like`**: each of the `n` field binders of an η
/// family's instance telescope has a proposition or a unit-like type
/// (`unit_like_loop` at `ul_fuel`, the cited loop's `ul`), the field opened at
/// a fresh variable before the next.  The binders are syntactic.
pub fn unit_like_fields(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    ul_fuel: u64,
    n: u64,
    depth: u64,
    tele: &EIdx,
) -> Result<bool, CheckError> {
    if n == 0 {
        Ok(true)
    } else if tele.tag() == ETAG_FORALL_E {
        match view_bind(pers, st, tele) {
            None => fail_dangling_e(),
            Some((dom, body)) => match is_prop_type(pers, st, mode, eager, lane, fuel, fe, depth, &dom) {
                Err(e) => Err(e),
                Ok(true) => unit_like_fields_next(
                    pers, st, mode, eager, lane, fuel, fe, ul_fuel, n - 1, depth, &dom, &body,
                ),
                Ok(false) => match unit_like_loop(pers, st, mode, eager, lane, fuel, fe, ul_fuel, depth, &dom) {
                    Err(e) => Err(e),
                    Ok(true) => unit_like_fields_next(
                        pers, st, mode, eager, lane, fuel, fe, ul_fuel, n - 1, depth, &dom, &body,
                    ),
                    Ok(false) => Ok(false),
                },
            },
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:479-482 unitLikeFuel
/// Lean twin: `proof/ConRon/Arena/Core.lean:944-947 unitLikeFuel` — recursion
/// budget of the unit-like test (`unit_like_loop`).  Exhaustion is "not
/// unit-like", which is always sound.
pub const UNIT_LIKE_FUEL: u64 = 4611686018427387904; // 2^62

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1354-1381 unitLikeShape
/// con-leche: ConLeche/Kernel/CoreDefs.lean:1346-1352 unitFieldTele
/// con-leche: ConLeche/Cached/CoreC.lean:146-167 unitLikeShapeF
/// Lean twin: `proof/ConRon/Arena/Core.lean:949-965 unitLikeShapeAt` — the
/// field telescope of an instance at its family's table: the table's
/// constructor, stored, its type at the instance's levels `us`, the table's
/// `n_p` parameter binders dropped and instantiated with the instance's
/// arguments in one pass.
pub fn unit_like_shape_at(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    us: &LsIdx,
    targs: &Vec<EIdx>,
    tctor: &NIdx,
    n_p: u64,
    n_f: u64,
) -> Result<Option<(EIdx, u64)>, CheckError> {
    match env::ifenv_find(pers, fe, tctor) {
        Some(IConstantInfo::CtorInfo(cvc0, _, _, _)) => {
            let cvc: IConstantVal = env::i_constant_val_dup(cvc0);
            match inst_lp_fast(pers, st, CORE_WALK_FUEL, &cvc.level_params, us, &cvc.ty) {
                Err(e) => Err(e),
                Ok(cty) => match peel_pis(pers, st, n_p, &cty) {
                    Err(e) => Err(e),
                    Ok(None) => Ok(None),
                    Ok(Some(body)) => {
                        match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &body, targs, 0) {
                            Err(e) => Err(e),
                            Ok(tele) => Ok(Some((tele, n_f))),
                        }
                    }
                },
            }
        }
        Some(_) => Ok(None),
        None => Ok(None),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1354-1381 unitLikeShape
/// con-leche: ConLeche/Cached/CoreC.lean:146-167 unitLikeShapeF
/// Lean twin: `proof/ConRon/Arena/Core.lean:967-994 unitLikeShape` — **the shape
/// of an instance in official's `is_unit_like`**, read off the stored records:
/// `w` is an instance of a stored η family at its parameters (the table's
/// count), whose constructor's field telescope at the instance's parameters is
/// `tele` with `n` fields to check (`Some((tele, n))`), or not (`None`).
pub fn unit_like_shape(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    w: &EIdx,
) -> Result<Option<(EIdx, u64)>, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, w) {
        Err(e) => Err(e),
        Ok(hd) => if hd.tag() == ETAG_CONST {
            match view_const(pers, st, &hd) {
                None => fail_dangling_e(),
                Some((s, us)) => match env::ifenv_find(pers, fe, &s) {
                    Some(IConstantInfo::IndInfo(cvs0, caps0)) => {
                        let nlp: usize = cvs0.level_params.len();
                        let eta: bool = caps0.eta;
                        match view_ls(pers, st, &us) {
                            Err(e) => Err(e),
                            Ok(usl) => {
                                if eta && usl.len() == nlp {
                                    match env::ifenv_find_table(pers, fe, &s) {
                                        None => Ok(None),
                                        Some(tbl) => {
                                            let tctor: NIdx = tbl.ctor.dup2();
                                            let n_p: u64 = tbl.num_params;
                                            let n_f: u64 = tbl.num_fields;
                                            match get_app_args(pers, st, CORE_WALK_FUEL, w) {
                                                Err(e) => Err(e),
                                                Ok(targs) => {
                                                    if targs.len() as u64 == n_p {
                                                        unit_like_shape_at(
                                                            pers, st, fe, &us, &targs, &tctor, n_p,
                                                            n_f,
                                                        )
                                                    } else {
                                                        Ok(None)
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
                    Some(_) => Ok(None),
                    None => Ok(None),
                },
            }
        } else {
            Ok(None)
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:484-494 unitLikeStruct
/// con-leche: ConLeche/Cached/CoreC.lean:951-956 unitLikeStructI
/// Lean twin: `proof/ConRon/Arena/Core.lean:996-1005 unitLikeStruct` — **the
/// structure arm of official's `is_unit_like`**: `w`, a head normal form that
/// is no ∀, is an instance of a stored η family every field of whose
/// constructor, at the instance's parameters, has a proposition or a unit-like
/// type (a fieldless family has none to check).
pub fn unit_like_struct(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    ul_fuel: u64,
    depth: u64,
    w: &EIdx,
) -> Result<bool, CheckError> {
    match unit_like_shape(pers, st, fe, w) {
        Err(e) => Err(e),
        Ok(None) => Ok(false),
        Ok(Some((tele, n))) => {
            unit_like_fields(pers, st, mode, eager, lane, fuel, fe, ul_fuel, n, depth, &tele)
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:496-508 unitLikeLoop
/// con-leche: ConLeche/Cached/CoreC.lean:958-967 unitLikeLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1007-1024 unitLikeLoop` — **is a type
/// unit-like** (official's `is_unit_like`, lean4#15372): its head normal form
/// is a ∀ whose codomain, opened at a fresh variable, is unit-like, or an
/// instance of a stored η family every field of whose constructor is a
/// proposition or unit-like.  Structural on `ul_fuel`.
pub fn unit_like_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    ul_fuel: u64,
    depth: u64,
    t: &EIdx,
) -> Result<bool, CheckError> {
    if ul_fuel == 0 {
        Ok(false)
    } else {
        match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, t) {
            Err(e) => Err(e),
            Ok(w) => if w.tag() == ETAG_FORALL_E {
                match view_bind(pers, st, &w) {
                    None => fail_dangling_e(),
                    Some((dom, body)) => match intern_e_fvar(pers, st, depth, dom) {
                        Err(e) => Err(e),
                        Ok(fv) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, &body, &fv, 0) {
                            Err(e) => Err(e),
                            Ok(body2) => unit_like_loop(
                                pers, st, mode, eager, lane, fuel, fe, ul_fuel - 1, depth + 1, &body2,
                            ),
                        },
                    },
                }
            } else {
                unit_like_struct(pers, st, mode, eager, lane, fuel, fe, ul_fuel - 1, depth, &w)
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:510-527 structUnitCert
/// con-leche: ConLeche/Cached/CoreC.lean:969-980 structUnitCertI
/// con-leche: ConLeche/Kernel/ExprOps.lean:836-839 isForallE
/// Lean twin: `proof/ConRon/Arena/Core.lean:1026-1044 structUnitCert` — the
/// certificate's tail, once `a`'s type is unit-like: `b`'s whnf'd type, which
/// must not be a `∀` unless `b` is neutral (con-leche task #342 L18), is
/// defeq to `a`'s.  No type-application certificate (task #342 L11b), as
/// official's `is_def_eq_unit_like`.
pub fn struct_unit_cert_tail(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    wta: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, b) {
        Err(e) => Err(e),
        Ok(tb) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tb) {
            Err(e) => Err(e),
            Ok(wtb) => {
                let guard: Result<bool, CheckError> = if wtb.tag() == ETAG_FORALL_E {
                    io_neutral(pers, st, b)
                } else {
                    Ok(true)
                };
                match guard {
                    Err(e) => Err(e),
                    Ok(false) => Ok(false),
                    Ok(true) => knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, wta, &wtb),
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:510-527 structUnitCert
/// con-leche: ConLeche/Cached/CoreC.lean:969-980 structUnitCertI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1026-1044 structUnitCert` —
/// **unit-likeness** (official's `is_def_eq_unit_like`): `a`'s io-inferred
/// type, head-normalised, is unit-like (`unit_like_loop`), and `b`'s type is
/// definitionally equal to it.  A side whose type is a ∀ must be neutral.
pub fn struct_unit_cert(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, a) {
        Err(e) => Err(e),
        Ok(ta) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &ta) {
            Err(e) => Err(e),
            Ok(wta) => {
                let guard: Result<bool, CheckError> = if wta.tag() == ETAG_FORALL_E {
                    io_neutral(pers, st, a)
                } else {
                    Ok(true)
                };
                match guard {
                    Err(e) => Err(e),
                    Ok(false) => Ok(false),
                    Ok(true) => match unit_like_loop(
                        pers, st, mode, eager, lane, fuel, fe, UNIT_LIKE_FUEL, depth, &wta,
                    ) {
                        Err(e) => Err(e),
                        Ok(false) => Ok(false),
                        Ok(true) => struct_unit_cert_tail(
                            pers, st, mode, eager, lane, fuel, fe, depth, &wta, b,
                        ),
                    },
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:529-555 etaCert
/// con-leche: ConLeche/Cached/CoreC.lean:982-1005 etaCertI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1046-1072 etaCert` — eta
/// certification for a one-sided λ against a stuck term `b`: `b`'s head is no
/// λ and no `let` (`Expr.ioNeutral`, con-leche task #342 L18), its whnf'd
/// type is a `∀` whose domain is defeq to the λ's, and (`eta_cert_body`) the
/// λ's body is pointwise the application of `b`.
pub fn eta_cert(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty1: &EIdx,
    body1: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match io_neutral(pers, st, b) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, b) {
            Err(e) => Err(e),
            Ok(tb) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tb) {
                Err(e) => Err(e),
                Ok(w) => if w.tag() == ETAG_FORALL_E {
                    match view_bind(pers, st, &w) {
                        None => fail_dangling_e(),
                        Some((ty2, cod2)) => {
                            match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &ty2, ty1) {
                                Err(e) => Err(e),
                                Ok(false) => Ok(false),
                                Ok(true) => eta_cert_body(
                                    pers, st, mode, eager, lane, fuel, fe, depth, ty1, body1, &cod2, b,
                                ),
                            }
                        }
                    }
                } else {
                    Ok(false)
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:529-555 etaCert
/// con-leche: ConLeche/Cached/CoreC.lean:982-1005 etaCertI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1046-1072 etaCert` — the cited
/// certificate's body, once the domains agree: open the λ at a fresh free
/// variable and compare against `b` applied to it; then, at the verified mode
/// only, **the η check** (con-leche task #342, T2): the λ body's FULL-grade
/// type against the `∀`'s codomain at the variable.
pub fn eta_cert_body(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty1: &EIdx,
    body1: &EIdx,
    cod2: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match intern_e_fvar(pers, st, depth, ty1.dup2()) {
        Err(e) => Err(e),
        Ok(fv) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, body1, &fv, 0) {
            Err(e) => Err(e),
            Ok(b1) => match intern_e_app(pers, st, b.dup2(), fv.dup2()) {
                Err(e) => Err(e),
                Ok(ba) => {
                    match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth + 1, &b1, &ba) {
                        Err(e) => Err(e),
                        Ok(false) => Ok(false),
                        Ok(true) => {
                            if verified_checks(mode) {
                                match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth + 1, &b1) {
                                    Err(e) => Err(e),
                                    Ok(t1) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, cod2, &fv, 0) {
                                        Err(e) => Err(e),
                                        Ok(t2) => knot_defeq(
                                            pers, st, mode, eager, lane, fuel, fe, depth + 1, &t1, &t2,
                                        ),
                                    },
                                }
                            } else {
                                Ok(true)
                            }
                        }
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:557-568 formerSortLoop
/// con-leche: ConLeche/Cached/CoreC.lean:1007-1020 formerSortLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1074-1098 formerSortLoop` — **official's
/// walk to a family's sort** (the loop of `check_inductive_types` at the use):
/// `n` binders down, each reached by head normalization (the knot's `whnf`),
/// then a sort; `none` where the type does not get there.  Structural on `n`;
/// the body is instantiated through the memoized `instantiate1`, as the cached
/// twin's `inst1M`.
pub fn former_sort_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    d: u64,
    n: u64,
    e: &EIdx,
) -> Result<Option<LIdx>, CheckError> {
    match knot_whnf(pers, st, mode, eager, lane, fuel, fe, d, e) {
        Err(er) => Err(er),
        Ok(w) => if n == 0 {
            if w.tag() == ETAG_SORT {
                match view_sort(pers, st, &w) {
                    None => fail_dangling_e(),
                    Some(s) => Ok(Some(s)),
                }
            } else {
                Ok(None)
            }
        } else if w.tag() == ETAG_FORALL_E {
            match view_bind(pers, st, &w) {
                None => fail_dangling_e(),
                Some((dom, b)) => match intern_e_fvar(pers, st, d, dom) {
                    Err(er) => Err(er),
                    Ok(fv) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, &b, &fv, 0) {
                        Err(er) => Err(er),
                        Ok(b2) => former_sort_loop(pers, st, mode, eager, lane, fuel, fe, d + 1, n - 1, &b2),
                    },
                },
            }
        } else {
            Ok(None)
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:570-583 formerNeverZeroAt
/// con-leche: ConLeche/Cached/CoreC.lean:1022-1032 formerNeverZeroI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1100-1117 formerNeverZeroAt` — **is a
/// family's sort never zero at the levels `us`** (official `is_never_zero`),
/// computed where it is asked.  A stored type that ends in a sort is read off
/// directly (`former_never_zero`); any other is walked by `former_sort_loop` at
/// the use's levels, and where the walk reaches no sort the answer is the
/// conservative `false`.
pub fn former_never_zero_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    cvt: &IConstantVal,
    caps: &IIndCaps,
    us: &LsIdx,
) -> Result<bool, CheckError> {
    match former_res_sort(pers, st, &cvt.ty) {
        Err(er) => Err(er),
        Ok(Some(_)) => former_never_zero(pers, st, cvt, us),
        Ok(None) => match inst_lp_fast(pers, st, CORE_WALK_FUEL, &cvt.level_params, us, &cvt.ty) {
            Err(er) => Err(er),
            Ok(ty) => {
                match former_sort_loop(pers, st, mode, eager, lane, fuel, fe, 0, caps.nparams + caps.n_idx, &ty) {
                    Err(er) => Err(er),
                    Ok(Some(s)) => match read_level_m(pers, st, &s) {
                        Err(er) => Err(er),
                        Ok(l) => Ok(prop_when::is_never(&level::zeroness_of(&l))),
                    },
                    Ok(None) => Ok(false),
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:585-606 iotaCase3At
/// con-leche: ConLeche/Cached/CoreC.lean:1034-1044 iotaCase3I
/// Lean twin: `proof/ConRon/Arena/Core.lean:1119-1138 iotaCase3At` — **case 3 of the ι
/// case split** (con-leche task #342 L10, S5c): a rule that is not K (the
/// record's `isK`) whose constructor's family (stored at its `induct`) may be
/// `Prop` at the comparand levels `us`.  The family is not read at a K
/// recursor.
pub fn iota_case3_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    is_k: bool,
    induct: &NIdx,
    us: &LsIdx,
) -> Result<bool, CheckError> {
    if is_k {
        Ok(false)
    } else {
        match ctor_family(pers, fe, induct) {
            Some((cvt, caps)) => match view_ls_len(pers, st, us) {
                None => fail_dangling_ls(),
                Some(usl) => {
                    if cvt.level_params.len() == usl {
                        match former_never_zero_at(pers, st, mode, eager, lane, fuel, fe, &cvt, &caps, us) {
                            Err(er) => Err(er),
                            Ok(nz) => Ok(!nz),
                        }
                    } else {
                        Ok(true)
                    }
                }
            },
            None => Ok(true),
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1579-1589 iotaNoCert
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:2020-2031 iotaNoCert` — **a rule fires with
/// no certificate, by the stored facts** (the ι case split's case 2 read off
/// the records): at a K recursor, or where the constructor's family (stored
/// at its `induct`) records a sort that is never zero (`IIndCaps::never_zero`)
/// and has `n` level parameters, the comparand levels' count.  The cited
/// `ctorFamily` lookup reads the stored record in place, with no copy.
pub fn iota_no_cert(pers: &PersTier, fe: &IFEnv, is_k: bool, induct: &NIdx, n: u64) -> bool {
    if is_k {
        true
    } else {
        match env::ifenv_find(pers, fe, induct) {
            Some(IConstantInfo::IndInfo(cvt, caps)) => caps.never_zero && cvt.level_params.len() as u64 == n,
            Some(_) => false,
            None => false,
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1565-1571 recFireLevelCount
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:2033-2040 recFireLevelCount` — **how many
/// comparand levels a rule has** (`rec_fire_levels`' length, read without
/// substituting).
pub fn rec_fire_level_count(rl: &IRecRule, cvj_lps: &Vec<NIdx>) -> u64 {
    match &rl.fire {
        IRecRuleFire::Nested(lvls, _) => lvls.len() as u64,
        IRecRuleFire::Plain => cvj_lps.len() as u64,
        IRecRuleFire::Levels(lvls) => lvls.len() as u64,
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1383-1387 etaFabArgsE
/// Lean twin: `proof/ConRon/Arena/Core.lean:1140-1146 etaFabArgsE` — the
/// eta-rescue fabrication's argument spine: the major's type's arguments, then
/// the major's projections (`etaProjs`).
pub fn eta_fab_args_e(
    pers: &PersTier,
    st: &mut AState,
    t: &NIdx,
    targs: &Vec<EIdx>,
    major: &EIdx,
    n_f: u64,
) -> Result<Vec<EIdx>, CheckError> {
    match eta_projs(pers, st, t, major, n_f) {
        Err(e) => Err(e),
        Ok(ps) => Ok(append_eidx_of(targs, &ps)),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1495-1511 etaRescueTable?
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:2042-2054 etaRescueTable?` — **the
/// structure-η rescue's standing condition, at use**: the single rule's
/// constructor `ctor` (stored as `cvj`) is the constructor of its family's
/// projection table `tbl` (the family `cvt` structure-like, `IIndCaps.eta`),
/// and carries the family's level parameters; the table, for the
/// fabrication's counts.
pub fn eta_rescue_table<'a>(
    tbl: Option<&'a IProjTable>,
    ctor: &NIdx,
    cvj: &IConstantVal,
    cvt: &IConstantVal,
    caps: &IIndCaps,
) -> Option<&'a IProjTable> {
    match tbl {
        None => None,
        Some(t) => {
            if caps.eta && t.ctor.eq2(ctor) && nidx_vec_beq(&cvj.level_params, &cvt.level_params) {
                Some(t)
            } else {
                None
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The stuck-major rescue and the ι step (`Core.lean:1584-1936`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
/// con-leche: ConLeche/Cached/CoreC.lean:1046-1117 majorToCtorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1152-1169 fabScopeOk` — the scope
/// guard the two rescue branches share: the fabricated major is well-scoped,
/// closed under loose bvars, and mentions no free variable the stuck major
/// does not.
///
/// **The three tests are the EXECUTED tier's** (task #97g item 5).
/// `Kernel/Core.lean` spells the last one `fab.fvarLeaves.all (fun l =>
/// major.fvarLeaves.contains l)`, and task #97-P4d ported that literally: two
/// unmemoized DAG walks and a quadratic list containment, which on
/// `core.ndjson`'s first 27 920 declarations was 43.9 % of the whole run's
/// cycles.  `Cached/CoreC.lean` runs `wscopedBC`, `looseBVarsBounded` off the
/// packed field and `leafGuard` — the same predicate, one memoized walk each —
/// and those are what runs here. The test module of `arena::expr_ops`
/// checks `leaf_guard` against the literal containment.
pub fn fab_scope_ok(
    pers: &PersTier,
    st: &mut AState,
    depth: u64,
    fab: &EIdx,
    major: &EIdx,
) -> Result<bool, CheckError> {
    match wscoped_b_fast(pers, st, CORE_WALK_FUEL, depth, fab) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match loose_bvars_bounded_fast(pers, st, CORE_WALK_FUEL, 0, fab) {
            Err(e) => Err(e),
            Ok(false) => Ok(false),
            Ok(true) => leaf_guard(pers, st, CORE_WALK_FUEL, fab, major),
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
/// con-leche: ConLeche/Cached/CoreC.lean:1046-1117 majorToCtorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1248-1262 majorToCtor` — the
/// K rescue's checks, once the fabricated major is built: the scope
/// guard, the official `to_cnstr_when_K` type check (both modes) and proof
/// irrelevance, a certificate family off at the trusted mode
/// (`certAtI mode (proofIrrelI …)`).  Task #119: the synthetic-spine
/// telescope certificate that stood between the guard and the type check is
/// gone (con-leche task #342 L-DEAD), and so are its arguments.
pub fn major_to_ctor_certs(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    fab: &EIdx,
    tmaj: &EIdx,
    major: &EIdx,
) -> Result<EIdx, CheckError> {
    match fab_scope_ok(pers, st, depth, fab, major) {
        Err(e) => Err(e),
        Ok(false) => Ok(major.dup2()),
        Ok(true) => match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, fab) {
            Err(e) => Err(e),
            Ok(tfab) => match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, tmaj, &tfab) {
                Err(e) => Err(e),
                Ok(false) => Ok(major.dup2()),
                Ok(true) => {
                    let ir = if !verified_checks(mode) {
                        Ok(true)
                    } else {
                        proof_irrel(pers, st, mode, eager, lane, fuel, fe, depth, fab, major)
                    };
                    match ir {
                        Err(e) => Err(e),
                        Ok(true) => Ok(fab.dup2()),
                        Ok(false) => Ok(major.dup2()),
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
/// Lean twin: `proof/ConRon/Arena/Core.lean:1248-1262 majorToCtor` — the
/// K-flagged branch (`to_cnstr_when_K`): the major's whnf'd type is the rule's
/// own inductive, and the fabricated major is its constructor at the type's
/// leading parameters.
pub fn major_to_ctor_k(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    cvj: &IConstantVal,
    cn_p: u64,
    ctor: &NIdx,
    t: &NIdx,
    major: &EIdx,
) -> Result<EIdx, CheckError> {
    match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, major) {
        Err(e) => Err(e),
        Ok(tm) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tm) {
            Err(e) => Err(e),
            Ok(tmaj) => match get_app_fn(pers, st, CORE_WALK_FUEL, &tmaj) {
                Err(e) => Err(e),
                Ok(hd0) => if hd0.tag() == ETAG_CONST {
                    match view_const(pers, st, &hd0) {
                        None => fail_dangling_e(),
                        Some((t2, ust)) => match view_ls(pers, st, &ust) {
                            Err(e) => Err(e),
                            Ok(ustl) => {
                                if t2.eq2(t) && cvj.level_params.len() == ustl.len() {
                                    match get_app_args(pers, st, CORE_WALK_FUEL, &tmaj) {
                                        Err(e) => Err(e),
                                        Ok(targs) => {
                                            if cn_p <= targs.len() as u64 {
                                                let spine: Vec<EIdx> =
                                                    take_eidx(&targs, cn_p as usize);
                                                match intern_e_const(pers, st, ctor.dup2(), ust.dup2()) {
                                                    Err(e) => Err(e),
                                                    Ok(hd) => {
                                                        match mk_app_n(pers, st, &hd, &spine) {
                                                            Err(e) => Err(e),
                                                            Ok(fab) => major_to_ctor_certs(
                                                                pers, st, mode, eager, lane, fuel,
                                                                fe, depth, &fab, &tmaj, major,
                                                            ),
                                                        }
                                                    }
                                                }
                                            } else {
                                                Ok(major.dup2())
                                            }
                                        }
                                    }
                                } else {
                                    Ok(major.dup2())
                                }
                            }
                        },
                    }
                } else {
                    Ok(major.dup2())
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
/// con-leche: ConLeche/Cached/CoreC.lean:1046-1117 majorToCtorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1248-1262 majorToCtor` — the
/// η-capable branch: the fabricated major is the table's constructor at the
/// type's parameters and the `.proj` nodes of the stuck major, the counts the
/// family's projection table's, at every field count.  The major's type is the
/// family at any instance, a proposition included: no sort test (con-leche task
/// #669, official's `to_cnstr_when_structure`).
pub fn major_to_ctor_eta(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    cvt: &IConstantVal,
    tbl: &IProjTable,
    t: &NIdx,
    major: &EIdx,
) -> Result<EIdx, CheckError> {
    match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, major) {
        Err(e) => Err(e),
        Ok(tm) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tm) {
            Err(e) => Err(e),
            Ok(tmaj) => match get_app_fn(pers, st, CORE_WALK_FUEL, &tmaj) {
                Err(e) => Err(e),
                Ok(hd0) => if hd0.tag() == ETAG_CONST {
                    match view_const(pers, st, &hd0) {
                        None => fail_dangling_e(),
                        Some((t2, ust)) => match view_ls(pers, st, &ust) {
                            Err(e) => Err(e),
                            Ok(ustl) => match get_app_args(pers, st, CORE_WALK_FUEL, &tmaj) {
                                Err(e) => Err(e),
                                Ok(targs) => {
                                    if t2.eq2(t)
                                        && targs.len() as u64 == tbl.num_params
                                        && ustl.len() == cvt.level_params.len()
                                    {
                                        major_to_ctor_eta_build(
                                            pers, st, depth, &tbl.ctor, tbl.num_fields, t, &ust,
                                            &targs, major,
                                        )
                                    } else {
                                        Ok(major.dup2())
                                    }
                                }
                            },
                        },
                    }
                } else {
                    Ok(major.dup2())
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
/// con-leche: ConLeche/Cached/CoreC.lean:1046-1117 majorToCtorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1248-1262 majorToCtor` — the η
/// branch's fabrication: the argument spine, the table's constructor `ctor`
/// at `n_f` projections, and the scope guard.  No certificate on the
/// fabricated spine (con-leche task #342 L11b): the major is the fabrication
/// by the family's η law.
pub fn major_to_ctor_eta_build(
    pers: &PersTier,
    st: &mut AState,
    depth: u64,
    ctor: &NIdx,
    n_f: u64,
    t: &NIdx,
    ust: &LsIdx,
    targs: &Vec<EIdx>,
    major: &EIdx,
) -> Result<EIdx, CheckError> {
    match eta_fab_args_e(pers, st, t, targs, major, n_f) {
        Err(e) => Err(e),
        Ok(fab_args) => match intern_e_const(pers, st, ctor.dup2(), ust.dup2()) {
            Err(e) => Err(e),
            Ok(hd) => match mk_app_n(pers, st, &hd, &fab_args) {
                Err(e) => Err(e),
                Ok(fab) => match fab_scope_ok(pers, st, depth, &fab, major) {
                    Err(e) => Err(e),
                    Ok(true) => Ok(fab),
                    Ok(false) => Ok(major.dup2()),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
/// Lean twin: `proof/ConRon/Arena/Core.lean:1248-1262 majorToCtor` — the
/// two-way branch, once the rule's constructor and its inductive have been
/// found: the record's K flag, else the η family (`etaRescueTable?` at the
/// family's projection table, decided here) at any instance, a proposition
/// included (lean4#16595's `to_cnstr_when_structure`: the flag alone decides).
pub fn major_to_ctor_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    cvj: &IConstantVal,
    cn_p: u64,
    ctor: &NIdx,
    is_k: bool,
    cvt: &IConstantVal,
    caps: &IIndCaps,
    t: &NIdx,
    major: &EIdx,
) -> Result<EIdx, CheckError> {
    if is_k {
        major_to_ctor_k(pers, st, mode, eager, lane, fuel, fe, depth, cvj, cn_p, ctor, t, major)
    } else {
        match eta_rescue_table(env::ifenv_find_table(pers, fe, t), ctor, cvj, cvt, caps) {
            Some(tbl) => {
                major_to_ctor_eta(pers, st, mode, eager, lane, fuel, fe, depth, cvt, tbl, t, major)
            }
            None => Ok(major.dup2()),
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
/// con-leche: ConLeche/Cached/CoreC.lean:1046-1117 majorToCtorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1171-1246 majorToCtorRescue` — **the
/// stuck-major rescue** (`to_cnstr_when_K` and `to_cnstr_when_structure`) at a
/// major that is no constructor application: it may still be *replaced* by
/// one — K-flagged (the record's `isK`) or η-capable.  The
/// rule's constructor's family is the one stored at its `induct`, looked up
/// with no walk.  The answer is the fabricated major, or the major itself
/// where no rescue fires.
pub fn major_to_ctor_rescue(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    _rec_name: &NIdx,
    is_k: bool,
    rules: &Vec<IRecRule>,
    major: &EIdx,
) -> Result<EIdx, CheckError> {
    if rules.len() != 1 {
        Ok(major.dup2())
    } else {
        let ctor: NIdx = rules[0].ctor.dup2();
        match env::ifenv_find(pers, fe, &ctor) {
            Some(IConstantInfo::CtorInfo(cvj0, cn_p0, _, t0)) => {
                let cvj: IConstantVal = env::i_constant_val_dup(cvj0);
                let cn_p: u64 = *cn_p0;
                let t: NIdx = t0.dup2();
                match env::ifenv_find(pers, fe, &t) {
                    Some(IConstantInfo::IndInfo(cvt0, caps0)) => {
                        let cvt: IConstantVal = env::i_constant_val_dup(cvt0);
                        let caps: IIndCaps = env::i_ind_caps_dup(caps0);
                        major_to_ctor_at(
                            pers, st, mode, eager, lane, fuel, fe, depth, &cvj, cn_p, &ctor,
                            is_k, &cvt, &caps, &t, major,
                        )
                    }
                    Some(_) => Ok(major.dup2()),
                    None => Ok(major.dup2()),
                }
            }
            Some(_) => Ok(major.dup2()),
            None => Ok(major.dup2()),
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:617-720 majorToCtor
/// con-leche: ConLeche/Cached/CoreC.lean:1046-1117 majorToCtorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1248-1262 majorToCtor` — the
/// rescue, answering with the result classified (`MajorView`): the major's
/// own classification where it is a constructor application; otherwise
/// `major_to_ctor_rescue`, whose answer is the stuck major itself where no
/// rescue fires (`Stuck`, no lookup: a rescue's fabrication is a constructor
/// application, so it is never the major) and the fabricated spine's
/// classification where one does.
pub fn major_to_ctor(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rec_name: &NIdx,
    is_k: bool,
    rules: &Vec<IRecRule>,
    major: &EIdx,
) -> Result<MajorView, CheckError> {
    match ctor_view(pers, st, fe, major) {
        Err(e) => Err(e),
        Ok(v) => {
            if major_view_is_ctor(&v) {
                Ok(v)
            } else {
                match major_to_ctor_rescue(
                    pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, major,
                ) {
                    Err(e) => Err(e),
                    Ok(r) => {
                        if r.eq2(major) {
                            Ok(MajorView::Stuck(r))
                        } else {
                            ctor_view(pers, st, fe, &r)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:741-825 prepareMajor
/// con-leche: ConLeche/Cached/CoreC.lean:1119-1140 prepareMajorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1287-1309 prepareMajor` — the major
/// premise's preparation before a rule fires, answering with the result
/// classified (`MajorView`).  At a K-flagged recursor (the record's `isK`) the
/// K rescue runs on the **raw** major and its answer is final (con-leche task
/// #334; the spec's literal conversion of a constructor application is the
/// identity).  Elsewhere the order of lean4#15351 (con-leche task #342 R2): the
/// structure rescues run on the major **as found** (a `String` or byte array
/// literal too: lean4#16917 sends it to `to_cnstr_when_structure` like any
/// value of an η structure), and only if they produce no constructor is the
/// major head-normalized, a `Nat` literal converted one layer
/// (`lit_to_ctor_if_nat`) and the rescue tried once more on the reduct — so a structure major whose head normalization does not
/// terminate is rescued off its type — unless it is a proof
/// (`prepare_major_proof`, con-leche task #658, lean4#15371): a proof major
/// is never head-normalized, and the redex is stuck.  A `Nat.succ x` major
/// (`is_nat_succ_app`), though a constructor application, takes that path
/// too: its whnf folds it to a literal, so a counter that forces its index
/// through `Nat.succ` holds a literal, not a unary tower.
pub fn prepare_major(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rec_name: &NIdx,
    is_k: bool,
    rules: &Vec<IRecRule>,
    major: &EIdx,
) -> Result<MajorView, CheckError> {
    if is_k {
        major_to_ctor(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, major)
    } else {
        match major_to_ctor(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, major) {
            Err(e) => Err(e),
            Ok(v_e) => {
                if major_view_is_ctor(&v_e) {
                    match is_nat_succ_app(pers, st, &major_view_expr(&v_e)) {
                        Err(e) => Err(e),
                        Ok(false) => Ok(v_e),
                        Ok(true) => prepare_major_proof(
                            pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, v_e,
                        ),
                    }
                } else {
                    prepare_major_proof(
                        pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, v_e,
                    )
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:741-825 prepareMajor
/// con-leche: ConLeche/Cached/CoreC.lean:1119-1140 prepareMajorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1276-1285 prepareMajorProof` — the non-K
/// path past a rescue that produced no constructor (or `Nat.succ x`): a major
/// that is a proof (`major_is_proof`, con-leche task #658) is left as found and
/// the redex is stuck; any other is head-normalized (`prepare_major_whnf`).
pub fn prepare_major_proof(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rec_name: &NIdx,
    is_k: bool,
    rules: &Vec<IRecRule>,
    v_e: MajorView,
) -> Result<MajorView, CheckError> {
    match major_is_proof(pers, st, mode, eager, lane, fuel, fe, depth, rules, &major_view_expr(&v_e)) {
        Err(e) => Err(e),
        Ok(true) => Ok(v_e),
        Ok(false) => prepare_major_whnf(
            pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules,
            &major_view_expr(&v_e),
        ),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:741-825 prepareMajor
/// con-leche: ConLeche/Cached/CoreC.lean:1119-1140 prepareMajorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1264-1274 prepareMajorWhnf` — the
/// non-K path past a rescue that produced no constructor: head-normalize the
/// major, convert a `Nat` literal one layer (`lit_to_ctor_if_nat`), try the
/// rescue once more on the reduct.
pub fn prepare_major_whnf(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rec_name: &NIdx,
    is_k: bool,
    rules: &Vec<IRecRule>,
    major: &EIdx,
) -> Result<MajorView, CheckError> {
    match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, major) {
        Err(e) => Err(e),
        Ok(major0) => match lit_to_ctor_if_nat(pers, st, fe, &major0) {
            Err(e) => Err(e),
            Ok(major1) => {
                major_to_ctor(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, &major1)
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands
/// Lean twin: `proof/ConRon/Arena/Core.lean:1311-1321 substLevelsAt` — the
/// nested rule's stored level comparands, substituted and re-interned
/// (`lvls.map (Level.subst lps us)` as a named recursion).
pub fn subst_levels_at(
    pers: &PersTier,
    st: &mut AState,
    ks: &Vec<Name>,
    vs: &Vec<Level>,
    us: &Vec<LIdx>,
    i: usize,
    out: Vec<LIdx>,
) -> Result<Vec<LIdx>, CheckError> {
    if i >= us.len() {
        Ok(out)
    } else {
        match read_level_m(pers, st, &us[i]) {
            Err(e) => Err(e),
            Ok(l) => {
                let s = level::subst(ks, vs, &l);
                match intern_level(pers, st, &s) {
                    Err(e) => Err(e),
                    Ok(h) => {
                        let mut out2 = out;
                        out2.push(h);
                        subst_levels_at(pers, st, ks, vs, us, i + 1, out2)
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands
/// Lean twin: `proof/ConRon/Arena/Core.lean:1323-1333 substParamLevels` — the
/// canonical rule's level comparands, `cvjLps.map fun p => Level.subst lps us
/// (.param p)`, as a named recursion.
pub fn subst_param_levels(
    pers: &PersTier,
    st: &mut AState,
    ks: &Vec<Name>,
    vs: &Vec<Level>,
    ps: &Vec<NIdx>,
    i: usize,
    out: Vec<LIdx>,
) -> Result<Vec<LIdx>, CheckError> {
    if i >= ps.len() {
        Ok(out)
    } else {
        match read_name_m(pers, st, &ps[i]) {
            Err(e) => Err(e),
            Ok(pn) => {
                let s = level::subst(ks, vs, &level::param(pn));
                match intern_level(pers, st, &s) {
                    Err(e) => Err(e),
                    Ok(h) => {
                        let mut out2 = out;
                        out2.push(h);
                        subst_param_levels(pers, st, ks, vs, ps, i + 1, out2)
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands
/// Lean twin: `proof/ConRon/Arena/Core.lean:1335-1345 instSpinePins` — the
/// nested rule's stored parameter pins, level-instantiated and instantiated at
/// the recursor's leading-argument spine, as a named recursion.  `rP - 1` is
/// Lean's truncating subtraction, hence `sub_nat`.
pub fn inst_spine_pins(
    pers: &PersTier,
    st: &mut AState,
    lps: &Vec<NIdx>,
    us: &LsIdx,
    args: &Vec<EIdx>,
    r_p: u64,
    pins: &Vec<EIdx>,
    i: usize,
    out: Vec<EIdx>,
) -> Result<Vec<EIdx>, CheckError> {
    if i >= pins.len() {
        Ok(out)
    } else {
        let p: EIdx = pins[i].dup2();
        match inst_lp_fast(pers, st, CORE_WALK_FUEL, lps, us, &p) {
            Err(e) => Err(e),
            Ok(q) => {
                let head: Vec<EIdx> = take_eidx_n(args, r_p);
                match inst_spine(pers, st, CORE_WALK_FUEL, &head, sub_nat(r_p, 1), &q) {
                    Err(e) => Err(e),
                    Ok(s) => {
                        let mut out2 = out;
                        out2.push(s);
                        inst_spine_pins(pers, st, lps, us, args, r_p, pins, i + 1, out2)
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands
/// con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1347-1370 recFireLevels` — the
/// LEVEL comparands of a firing rule (`(recFireComparands …).1`): the
/// recursor's own instantiation of the constructor's level parameters at a
/// `.plain` rule, the stored instantiation at a `.nested` or `.levels` one.  The
/// ι case split is decided at these levels.  Task #119: `recFireComparands`'
/// two halves are two functions, as the cached `iotaRecI` computes them —
/// the levels inside the case-3 block, the parameters only past its level
/// comparison.
pub fn rec_fire_levels(
    pers: &PersTier,
    st: &mut AState,
    rl: &IRecRule,
    lps: &Vec<NIdx>,
    us: &LsIdx,
    cvj_lps: &Vec<NIdx>,
) -> Result<LsIdx, CheckError> {
    match read_names_m(pers, st, lps) {
        Err(e) => Err(e),
        Ok(ks) => match read_levels_m(pers, st, us) {
            Err(e) => Err(e),
            Ok(vs) => {
                let ls = match &rl.fire {
                    IRecRuleFire::Nested(lvls, _) => {
                        let lvls2: Vec<LIdx> = env::lidx_vec_dup(lvls);
                        subst_levels_at(pers, st, &ks, &vs, &lvls2, 0, Vec::new())
                    }
                    IRecRuleFire::Plain => subst_param_levels(pers, st, &ks, &vs, cvj_lps, 0, Vec::new()),
                    IRecRuleFire::Levels(lvls) => {
                        let lvls2: Vec<LIdx> = env::lidx_vec_dup(lvls);
                        subst_levels_at(pers, st, &ks, &vs, &lvls2, 0, Vec::new())
                    }
                };
                match ls {
                    Err(e) => Err(e),
                    Ok(ls) => intern_ls_node(pers, st, ls),
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1529-1551 recFireComparands
/// con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1372-1382 recFireArgs` — the
/// PARAMETER comparands of a firing rule (`(recFireComparands …).2`): the
/// recursor's leading `cn_p` arguments (the stored constructor's parameter
/// count) at a `.plain` or `.levels` rule, the stored pins at the recursor's
/// levels and leading arguments at a `.nested` one.
pub fn rec_fire_args(
    pers: &PersTier,
    st: &mut AState,
    rl: &IRecRule,
    cn_p: u64,
    lps: &Vec<NIdx>,
    us: &LsIdx,
    args: &Vec<EIdx>,
    r_p: u64,
) -> Result<Vec<EIdx>, CheckError> {
    match &rl.fire {
        IRecRuleFire::Nested(_, pins) => {
            let pins2: Vec<EIdx> = env::eidx_vec_dup(pins);
            inst_spine_pins(pers, st, lps, us, args, r_p, &pins2, 0, Vec::new())
        }
        IRecRuleFire::Plain => Ok(take_eidx_n(args, cn_p)),
        IRecRuleFire::Levels(_) => Ok(take_eidx_n(args, cn_p)),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:2013-2018 findRule` — the rule
/// lookup `rules.find? (fun r' => r'.ctor == cj)`, as a named recursion
/// (DESIGN.md §3.4).  The index is returned rather than the rule, so that the
/// caller reads the record out of the `Vec` it is stored in.
pub fn find_rule(rules: &Vec<IRecRule>, c: &NIdx, i: usize) -> Option<usize> {
    if i >= rules.len() {
        None
    } else if rules[i].ctor.eq2(c) {
        Some(i)
    } else {
        find_rule(rules, c, i + 1)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
/// con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1400-1475 iotaRecAt` — a matched
/// rule fires: **the ι case split** (con-leche task #342 L10, S5c) decides
/// whether the constructor application is checked at all (`iota_rec_cert`, ONE
/// certificate family, off at the trusted mode), then the reduct.
pub fn iota_rec_fire(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    cv: &IConstantVal,
    is_k: bool,
    cvj: &IConstantVal,
    cn_p: u64,
    induct: &NIdx,
    rl: &IRecRule,
    rec_c: &NIdx,
    us: &LsIdx,
    usj: &LsIdx,
    m_i: u64,
    r_p: u64,
    e: &EIdx,
    ne: u64,
    args: &Vec<EIdx>,
    margs: &Vec<EIdx>,
) -> Result<Option<EIdx>, CheckError> {
    match iota_rec_cert(
        pers, st, mode, eager, lane, fuel, fe, depth, cv, is_k, cvj, cn_p, induct, rl, us, usj,
        m_i, r_p, args, margs,
    ) {
        Err(er) => Err(er),
        Ok(false) => Ok(None),
        Ok(true) => iota_rec_reduct(pers, st, cv, cn_p, rl, rec_c, us, r_p, e, ne, args, margs),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
/// con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI
/// con-leche: ConLeche/Cached/CoreC.lean:127-130 certAtI
/// con-leche: ConLeche/Kernel/Core.lean:608-615 iotaCaseAt
/// Lean twin: `proof/ConRon/Arena/Core.lean:1400-1475 iotaRecAt` — **the
/// whole case-3 decision, one certificate family** (`certAtI mode (…)`):
/// at the trusted mode `true` without running; at the verified mode the
/// stored facts are read first (`iota_no_cert`: a K recursor, or a family that
/// records a never-zero sort at the comparand levels' count, fires with no
/// comparand computed), else the level comparands are computed and, at a
/// case-3 redex (`iotaCase3At`: not K, the constructor's family may be `Prop`
/// at the comparand levels), the constructor application is checked
/// (`iota_rec_case3`).  Cases 1 and 2 fire with no check, as official's
/// `inductive_reduce_rec`.  The split is the cached twin's: the spec's
/// `iotaCaseAt` asks `iotaNoCert` at the computed levels' length, which
/// `recFireLevelCount` is.
pub fn iota_rec_cert(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    cv: &IConstantVal,
    is_k: bool,
    cvj: &IConstantVal,
    cn_p: u64,
    induct: &NIdx,
    rl: &IRecRule,
    us: &LsIdx,
    usj: &LsIdx,
    m_i: u64,
    r_p: u64,
    args: &Vec<EIdx>,
    margs: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    if !verified_checks(mode) {
        Ok(true)
    } else if iota_no_cert(pers, fe, is_k, induct, rec_fire_level_count(rl, &cvj.level_params)) {
        Ok(true)
    } else {
        match rec_fire_levels(pers, st, rl, &cv.level_params, us, &cvj.level_params) {
            Err(e) => Err(e),
            Ok(cmp_lvls) => {
                match iota_case3_at(pers, st, mode, eager, lane, fuel, fe, is_k, induct, &cmp_lvls) {
                    Err(e) => Err(e),
                    Ok(false) => Ok(true),
                    Ok(true) => iota_rec_case3(
                        pers, st, mode, eager, lane, fuel, fe, depth, cv, cvj, cn_p, rl, us, usj,
                        &cmp_lvls, m_i, r_p, args, margs,
                    ),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
/// con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1400-1475 iotaRecAt` — a case-3
/// redex's checks: the constructor's levels against the comparand levels,
/// its parameters against the parameter comparands, then the telescope and
/// index certificates (`iota_rec_fam`).
pub fn iota_rec_case3(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    cv: &IConstantVal,
    cvj: &IConstantVal,
    cn_p: u64,
    rl: &IRecRule,
    us: &LsIdx,
    usj: &LsIdx,
    cmp_lvls: &LsIdx,
    m_i: u64,
    r_p: u64,
    args: &Vec<EIdx>,
    margs: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    match lvls_eq(pers, st, usj, cmp_lvls) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => match rec_fire_args(pers, st, rl, cn_p, &cv.level_params, us, args, r_p) {
            Err(e) => Err(e),
            Ok(cmp_args) => {
                let head: Vec<EIdx> = take_eidx_n(margs, cn_p);
                match def_eq_list(pers, st, mode, eager, lane, fuel, fe, depth, &head, &cmp_args, 0) {
                    Err(e) => Err(e),
                    Ok(false) => Ok(false),
                    Ok(true) => iota_rec_fam(
                        pers, st, mode, eager, lane, fuel, fe, depth, cvj, cn_p, usj, m_i, r_p,
                        args, margs,
                    ),
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
/// con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1400-1475 iotaRecAt` — the
/// constructor telescope at the FULL grade (`iotaCertsFull`) and the
/// canonical-index comparison (`iotaIndexOk`).  The constructor's type is
/// looked up only here, where the certificates consume it.  (Task #119: the
/// recursor's own telescope run is gone — con-leche task #349 — and so is the
/// ι-slot licence.)
pub fn iota_rec_fam(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    cvj: &IConstantVal,
    cn_p: u64,
    usj: &LsIdx,
    m_i: u64,
    r_p: u64,
    args: &Vec<EIdx>,
    margs: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    match const_ty_at(pers, st, cvj, usj) {
        Err(e) => Err(e),
        Ok(ty_c) => match iota_certs_full(pers, st, mode, eager, lane, fuel, fe, depth, &ty_c, margs, 0) {
            Err(e) => Err(e),
            Ok(false) => Ok(false),
            Ok(true) => {
                let idx: Vec<EIdx> = drop_eidx_n(&take_eidx_n(args, m_i), r_p);
                iota_index_ok(
                    pers, st, mode, eager, lane, fuel, fe, depth, m_i, r_p, cn_p, &ty_c,
                    margs, &idx,
                )
            }
        },
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:215-222 iotaVals
/// Lean twin: `proof/ConRon/Arena/Core.lean:1384-1390 iotaVals` — **the values
/// an ι reduct substitutes for the rule's binders**: the recursor's leading
/// arguments `args[0:p]`, then the constructor's fields `margs[q:]`, in one
/// vector of exactly that capacity, in push order (`instantiate_list_fast`'s
/// order: the last field is substituted for `bvar 0`).  `eidx_copy_upto` is
/// con-leche's `pushRange`.
pub fn iota_vals(args: &Vec<EIdx>, p: usize, margs: &Vec<EIdx>, q: usize) -> Vec<EIdx> {
    let nf: usize = if q < margs.len() { margs.len() - q } else { 0 };
    let acc: Vec<EIdx> = crate::arena::expr_ops::eidx_copy_upto(args, p, 0, Vec::with_capacity(p + nf));
    crate::arena::expr_ops::eidx_copy_upto(margs, margs.len(), q, acc)
}

/// con-leche: ConLeche/Cached/CoreC.lean:230-233 iotaValsAt
/// Lean twin: `proof/ConRon/Arena/Core.lean:1392-1398 iotaValsAt` — **the values an
/// ι reduct substitutes for the FOLDED rule body's binders** (`rule_body_at`,
/// con-leche task #670): the redex's prefix node `pn` for the variable bound
/// outside the prefix, then `iota_vals`' two ranges.
pub fn iota_vals_at(pn: &EIdx, args: &Vec<EIdx>, p: usize, margs: &Vec<EIdx>, q: usize) -> Vec<EIdx> {
    let nf: usize = if q < margs.len() { margs.len() - q } else { 0 };
    let mut acc0: Vec<EIdx> = Vec::with_capacity(p + 1 + nf);
    acc0.push(pn.dup2());
    let acc: Vec<EIdx> = crate::arena::expr_ops::eidx_copy_upto(args, p, 0, acc0);
    crate::arena::expr_ops::eidx_copy_upto(margs, margs.len(), q, acc)
}

/// con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
/// con-leche: ConLeche/Kernel/CoreDefs.lean:1553-1563 RecRule.iotaReduct
/// con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1400-1475 iotaRecAt` — the ι
/// reduct, lean4 PR #10565's peel: the rule's body under its `r_p + nfields`
/// λs at the recursor's levels, the recursor's leading arguments and the
/// constructor's fields substituted at once, so no β-redex is built.  The
/// induction hypotheses' prefix is the redex's own prefix node (con-leche task
/// #670): `pn`, read off the spine `e` (`ne` arguments) by dropping all but
/// its first `r_p` arguments, nothing rebuilt; the memoized body
/// (`rule_body_at`) has that prefix folded into one variable, which
/// `iota_vals_at` binds to `pn`.  A prefix with a loose bound variable (no
/// term the checker builds has one; the substitution would reach into the
/// values) instantiates the rule's own body, unmemoized, with `iota_vals`.
#[allow(clippy::too_many_arguments)]
pub fn iota_rec_reduct(
    pers: &PersTier,
    st: &mut AState,
    cv: &IConstantVal,
    cn_p: u64,
    rl: &IRecRule,
    rec_c: &NIdx,
    us: &LsIdx,
    r_p: u64,
    e: &EIdx,
    ne: u64,
    args: &Vec<EIdx>,
    margs: &Vec<EIdx>,
) -> Result<Option<EIdx>, CheckError> {
    match drop_args(pers, st, sub_nat(ne, r_p), e) {
        Err(er) => Err(er),
        Ok(pn) => match loose_bvars_bounded_fast(pers, st, CORE_WALK_FUEL, 0, &pn) {
            Err(er) => Err(er),
            Ok(true) => {
                match rule_body_at(pers, st, rec_c, &rl.ctor, &cv.level_params, &rl.rhs, r_p, rl.nfields, us) {
                    Err(er) => Err(er),
                    Ok(body) => {
                        // `rP` and the fields' start, clamped to their vectors
                        // without a truncating cast (a range past the end is
                        // empty).
                        let p: usize = if r_p < args.len() as u64 { r_p as usize } else { args.len() };
                        let q: usize = if cn_p < margs.len() as u64 { cn_p as usize } else { margs.len() };
                        let vals: Vec<EIdx> = iota_vals_at(&pn, args, p, margs, q);
                        match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &body, &vals, 0) {
                            Err(er) => Err(er),
                            Ok(x) => match mark_hyps(pers, st, rec_c, &rl.ctor, &x) {
                                Err(er) => Err(er),
                                Ok(()) => Ok(Some(x)),
                            },
                        }
                    }
                }
            }
            Ok(false) => match lam_body(pers, st, r_p + rl.nfields, &rl.rhs) {
                Err(er) => Err(er),
                Ok(b) => match inst_lp_fast(pers, st, CORE_WALK_FUEL, &cv.level_params, us, &b) {
                    Err(er) => Err(er),
                    Ok(body) => {
                        let p: usize = if r_p < args.len() as u64 { r_p as usize } else { args.len() };
                        let q: usize = if cn_p < margs.len() as u64 { cn_p as usize } else { margs.len() };
                        let vals: Vec<EIdx> = iota_vals(args, p, margs, q);
                        match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &body, &vals, 0) {
                            Err(er) => Err(er),
                            Ok(x) => Ok(Some(x)),
                        }
                    }
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
/// con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1400-1475 iotaRecAt` — the
/// major's side of the step, read off its classification (`MajorView`): a
/// fully applied constructor with a matching rule.  The constructor's record
/// is the view's, found where the major was classified; the parameter count
/// is the stored constructor's, the field count the rule's.
pub fn iota_rec_major(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    cv: &IConstantVal,
    is_k: bool,
    rules: &Vec<IRecRule>,
    rec_c: &NIdx,
    us: &LsIdx,
    m_i: u64,
    r_p: u64,
    e: &EIdx,
    ne: u64,
    args: &Vec<EIdx>,
    v: &MajorView,
) -> Result<Option<EIdx>, CheckError> {
    match v {
        MajorView::Ctor(major, cj, usj, cvj, cn_p, _, induct) => match find_rule(rules, cj, 0) {
            None => Ok(None),
            Some(k) => {
                let rl: IRecRule = env::i_rec_rule_dup(&rules[k]);
                match get_app_args(pers, st, CORE_WALK_FUEL, major) {
                    Err(e) => Err(e),
                    Ok(margs) => {
                        if margs.len() as u64 != *cn_p + rl.nfields {
                            Ok(None)
                        } else {
                            iota_rec_fire(
                                pers, st, mode, eager, lane, fuel, fe, depth, cv, is_k, cvj, *cn_p,
                                induct, &rl, rec_c, us, usj, m_i, r_p, e, ne, args, &margs,
                            )
                        }
                    }
                }
            }
        },
        MajorView::Stuck(_) => Ok(None),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
/// con-leche: ConLeche/Cached/CoreC.lean:1142-1233 iotaRecI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1400-1475 iotaRecAt` — **the ι
/// step at the stored recursor `c`**, its record (`cv`, `m_i`, `r_p`, `is_k`,
/// `rules`) found by the caller, at the levels `us`, which the caller has
/// checked against the record, on the redex's arguments `args`, exactly
/// `m_i + 1` of them (the caller cuts the spine; con-leche's `iotaRecI` takes
/// the longer spine and reads its prefix): the redex is `c.{us} args`.  The
/// recursor's stored type's
/// syntactic arity (con-leche task #342 L18) is what the uncertified
/// recursor spine is read against; then the major is prepared and classified
/// once (`prepare_major`) and the rule fires off the classification.
pub fn iota_rec_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    e: &EIdx,
    ne: u64,
    args: &Vec<EIdx>,
) -> Result<Option<EIdx>, CheckError> {
    match peel_pis(pers, st, m_i + 1, &cv.ty) {
        Err(er) => Err(er),
        Ok(None) => Ok(None),
        Ok(Some(_)) => match intern_e_bvar(pers, st, 0) {
            Err(er) => Err(er),
            Ok(b0) => {
                let maj0: EIdx = get_d_eidx(args, m_i, &b0);
                match prepare_major(pers, st, mode, eager, lane, fuel, fe, depth, c, is_k, rules, &maj0) {
                    Err(er) => Err(er),
                    Ok(v) => iota_rec_major(
                        pers, st, mode, eager, lane, fuel, fe, depth, cv, is_k, rules, c, us, m_i, r_p,
                        e, ne, args, &v,
                    ),
                }
            }
        },
    }
}

// ---------------------------------------------------------------------------
// The projection certificate and the reduction bodies (`Core.lean:1939-2087`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1591-1600 ProjEntry.typeAt
/// Lean twin: `proof/ConRon/Arena/Core.lean:1782-1793 IProjEntry.typeAt` —
/// **the type of a `.proj` node at a tower-backed entry**: the stored body,
/// level-instantiated at the subject type's levels, with the subject type's
/// arguments and the subject substituted for its `numParams + 1` loose
/// variables in ONE traversal.
pub fn proj_entry_type_at(
    pers: &PersTier,
    st: &mut AState,
    entry: &IProjEntry,
    us: &LsIdx,
    targs: &Vec<EIdx>,
    pe: &EIdx,
) -> Result<EIdx, CheckError> {
    match inst_lp_fast(pers, st, CORE_WALK_FUEL, &entry.level_params, us, &entry.body) {
        Err(e) => Err(e),
        Ok(b) => {
            // `instantiate_list`'s vector is in PUSH order (task #97-P6-15),
            // and the twin's list here is `pe :: targs.reverse` — so the
            // vector is `targs ++ [pe]`, which is one sized `push` where the
            // reverse-then-cons was two copies of the whole argument vector.
            let vs: Vec<EIdx> = snoc_eidx_of(targs, pe);
            instantiate_list_fast(pers, st, CORE_WALK_FUEL, &b, &vs, 0)
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1389-1397 teleArityOk
/// Lean twin: `proof/ConRon/Arena/Core.lean:1795-1800 teleArityOk` — **the
/// telescope check of a spine** (con-leche task #342 L18): the telescope's
/// syntactic arity, nothing else.
pub fn tele_arity_ok(pers: &PersTier, st: &AState, ty: &EIdx, args: &Vec<EIdx>) -> Result<bool, CheckError> {
    match peel_pis(pers, st, args.len() as u64, ty) {
        Err(e) => Err(e),
        Ok(r) => Ok(r.is_some()),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:989-1001 projCert
/// con-leche: ConLeche/Cached/CoreC.lean:337-341 projCertF
/// Lean twin: `proof/ConRon/Arena/Core.lean:1802-1809 projCert` — **the
/// structural projection's check** (con-leche task #175 W6, #342 L18): the
/// redex `proj_i (C p⃗ x⃗)` fires only where `C`'s stored type has the spine's
/// arity (`teleArityOk`; level instantiation keeps the arity, so the stored
/// type is read uninstantiated).  Task #119: was a telescope certificate run.
pub fn proj_cert(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    c: &NIdx,
    args: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    match env::ifenv_find(pers, fe, c) {
        Some(IConstantInfo::CtorInfo(cvc0, _, _, _)) => {
            let ty: EIdx = cvc0.ty.dup2();
            tele_arity_ok(pers, st, &ty, args)
        }
        Some(_) => Ok(false),
        None => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1003-1010 projCertAt
/// con-leche: ConLeche/Cached/CoreC.lean:343-346 projCertAtF
/// Lean twin: `proof/ConRon/Arena/Core.lean:1811-1817 projCertAt` — **the fire
/// check as the mode runs it**: the verified core checks the constructor
/// telescope's arity; the trusted core is the official kernel's, which checks
/// nothing.
pub fn proj_cert_at(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    verified: bool,
    c: &NIdx,
    args: &Vec<EIdx>,
) -> Result<bool, CheckError> {
    if verified {
        proj_cert(pers, st, fe, c, args)
    } else {
        Ok(true)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1012-1040 reduceProjCore
/// con-leche: ConLeche/Cached/CoreC.lean:348-369 reduceProjCoreF
/// Lean twin: `proof/ConRon/Arena/Core.lean:1819-1854 reduceProjCore` — **the
/// projection rule on a reduced scrutinee** (the official kernel's
/// `reduce_proj_core`): a literal scrutinee's own projection (`lit_proj`,
/// lean4#16917), else the table entry.  Outside the knot, as upstream's (no
/// fuel, no depth; the cached tier's `reduceProjCoreF`).  `None` when the rule
/// does not fire.  Callers: the `.proj` clause of `whnfCoreBody`
/// (`whnf_core_step_proj`) and `lazy_delta_proj_reduction`.
pub fn reduce_proj_core(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    sn: &NIdx,
    i: u64,
    c: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    match lit_proj(pers, st, fe, sn, i, c) {
        Err(e) => Err(e),
        Ok(Some(x)) => Ok(Some(x)),
        Ok(None) => match env::ifenv_find_proj(pers, fe, sn, i) {
            Some(entry) => reduce_proj_core_at(pers, st, mode, fe, i, c, &entry),
            None => Ok(None),
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1012-1040 reduceProjCore
/// Lean twin: `proof/ConRon/Arena/Core.lean:1819-1854 reduceProjCore` — the
/// projection rule at a tower entry: the scrutinee's head must be the entry's
/// constructor at the right arities; the rule fires unguarded.
pub fn reduce_proj_core_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    i: u64,
    ep: &EIdx,
    entry: &IProjEntry,
) -> Result<Option<EIdx>, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, ep) {
        Err(e) => Err(e),
        Ok(hd) => if hd.tag() == ETAG_CONST {
            match view_const(pers, st, &hd) {
                None => fail_dangling_e(),
                Some((c, us)) => match get_app_args(pers, st, CORE_WALK_FUEL, ep) {
                    Err(e) => Err(e),
                    Ok(args) => match view_ls_len(pers, st, &us) {
                        None => fail_dangling_ls(),
                        Some(usl) => {
                            if c.eq2(&entry.ctor)
                                && i < entry.num_fields
                                && args.len() as u64 == entry.num_params + entry.num_fields
                                && usl == entry.level_params.len()
                            {
                                reduce_proj_core_fire(pers, st, mode, fe, i, entry, &c, &args)
                            } else {
                                Ok(None)
                            }
                        }
                    },
                },
            }
        } else {
            Ok(None)
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1012-1040 reduceProjCore
/// Lean twin: `proof/ConRon/Arena/Core.lean:1819-1854 reduceProjCore` — the
/// fire itself: the selected field, behind the mode's certificate.
pub fn reduce_proj_core_fire(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    i: u64,
    entry: &IProjEntry,
    c: &NIdx,
    args: &Vec<EIdx>,
) -> Result<Option<EIdx>, CheckError> {
    match intern_e_bvar(pers, st, 0) {
        Err(e) => Err(e),
        Ok(b0) => {
            let arg: EIdx = get_d_eidx(args, entry.num_params + i, &b0);
            let verified: bool = verified_checks(mode);
            match proj_cert_at(pers, st, fe, verified, c, args) {
                Err(e) => Err(e),
                Ok(true) => Ok(Some(arg)),
                Ok(false) => Ok(None),
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:371-376 ctorField?
/// Lean twin: `proof/ConRon/Arena/Core.lean:1856-1863 ctorField` — the field that the projection
/// `(sn, i)` of the application `e` is, where `e` is a constructor application; not of `Nat.succ`,
/// which may stand for a literal.
pub fn ctor_field(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    sn: &NIdx,
    i: u64,
    e: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if e.tag() == ETAG_APP {
        match is_nat_succ_app(pers, st, e) {
            Err(er) => Err(er),
            Ok(true) => Ok(None),
            Ok(false) => reduce_proj_core(pers, st, mode, fe, sn, i, e),
        }
    } else {
        Ok(None)
    }
}

/// con-leche: none — a push on a stack `stk[..h]`, the top at `stk[h - 1]`: the Aeneas subset has no
/// `Vec::pop`, so a slot past the height is used again.
pub fn projs_push(stk: Vec<(NIdx, u64)>, h: usize, sn: NIdx, j: u64) -> Vec<(NIdx, u64)> {
    let mut stk: Vec<(NIdx, u64)> = stk;
    if h < stk.len() {
        stk[h] = (sn, j);
        stk
    } else {
        stk.push((sn, j));
        stk
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:392-412 resolveProjsM
/// Lean twin: `proof/ConRon/Arena/Core.lean:1865-1884 resolveProjs` — **the projections `stk[..h]`
/// (innermost on top) of `e`, where the syntax alone resolves them**: of a constructor application
/// the field, of a specialised recursor its projection (`fold_projs`).
pub fn resolve_projs(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    fuel: u64,
    e: &EIdx,
    stk: Vec<(NIdx, u64)>,
    h: usize,
) -> Result<Option<EIdx>, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_RESOLVE_PROJS)))
    } else if e.tag() == ETAG_PROJ {
        match view_proj(pers, st, e) {
            None => fail_dangling_e(),
            Some((sn, j, b)) => {
                let stk2: Vec<(NIdx, u64)> = projs_push(stk, h, sn, j);
                resolve_projs(pers, st, mode, fe, fuel - 1, &b, stk2, h + 1)
            }
        }
    } else if h == 0 {
        Ok(Some(e.dup2()))
    } else {
        match fold_projs(pers, st, e, &stk[h - 1].0, stk[h - 1].1, &stk, h - 1) {
            Err(er) => Err(er),
            Ok(Some(f)) => Ok(Some(f)),
            Ok(None) => {
                match ctor_field(pers, st, mode, fe, &stk[h - 1].0, stk[h - 1].1, e) {
                    Err(er) => Err(er),
                    Ok(None) => Ok(None),
                    Ok(Some(m)) => resolve_projs(pers, st, mode, fe, fuel - 1, &m, stk, h - 1),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:414-421 resolveProjM
/// Lean twin: `proof/ConRon/Arena/Core.lean:1886-1891 resolveProj` — the projection `(sn, j)` of `b` in
/// `whnf`'s loop, where the syntax alone resolves it.  One projection of a constructor application is
/// left to the evaluation of the scrutinee, which finds nothing to do.
pub fn resolve_proj(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    sn: &NIdx,
    j: u64,
    b: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    let none: Vec<(NIdx, u64)> = Vec::new();
    if b.tag() == ETAG_PROJ {
        let stk: Vec<(NIdx, u64)> = projs_push(none, 0, sn.dup2(), j);
        resolve_projs(pers, st, mode, fe, CORE_WALK_FUEL, b, stk, 1)
    } else {
        fold_projs(pers, st, b, sn, j, &none, 0)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:423-427 resolveHeadM
/// Lean twin: `proof/ConRon/Arena/Core.lean:1893-1899 resolveHead` — `resolve_proj` at a spine's head.
pub fn resolve_head(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    h: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if h.tag() == ETAG_PROJ {
        match view_proj(pers, st, h) {
            None => fail_dangling_e(),
            Some((sn, j, b)) => resolve_proj(pers, st, mode, fe, &sn, j, &b),
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1093-1102 WhnfStep
/// Lean twin: `proof/ConRon/Arena/Core.lean:1553-1561 WhnfStep` — the outcome
/// of one step of the head-normalization loop: the head normal form, or the
/// term the loop continues with (con-leche task #342 R2).  A step RETURNS its
/// continuation instead of calling it, so every reduction step is the loop's
/// own iteration and a chain of any length — a non-terminating one included —
/// runs in constant native stack.
pub enum WhnfStep {
    Done(EIdx),
    Cont(EIdx),
}

/// con-leche: none — con-leche's loop is a `partial_fixpoint` without a budget (its task #684)
/// Lean twin: `proof/ConRon/Arena/Core.lean:1563-1568 whnfCoreLoopFuel` — step
/// budget of the head-normalization loop: `2^62`, con-leche's value (task
/// #330); exhaustion is an internal error, never a verdict, and a runaway
/// input is left to the external timeout.
pub const WHNF_CORE_LOOP_FUEL: u64 = 4611686018427387904; // 2^62

/// con-leche: ConLeche/Kernel/Core.lean:1042-1091 whnfCoreBody
/// con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1901-1912 whnfCoreStepProj`
/// The `.proj` clause of the step: the scrutinee by `whnf`, or — in the CHEAP
/// mode (official `cheap_proj`) — by the cheap `whnfCore`, then the
/// projection rule (`reduce_proj_core`): a fired field is the term the loop
/// continues with.
///
/// **A stuck projection is its own input `e`** (con-leche's task #323,
/// KEEPPROJ; official `whnf_core`: `reduce_proj` fails and `r = e`): the
/// scrutinee's reduct is computed to try the rule and then dropped, so no
/// node is interned.
pub fn whnf_core_step_proj(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    cheap: bool,
    depth: u64,
    e: &EIdx,
    sn: &NIdx,
    i: u64,
    pe: &EIdx,
) -> Result<WhnfStep, CheckError> {
    let rc = if cheap {
        knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, true, depth, pe)
    } else {
        knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, pe)
    };
    match rc {
        Err(er) => Err(er),
        Ok(c) => match reduce_proj_core(pers, st, mode, fe, sn, i, &c) {
            Err(er) => Err(er),
            Ok(Some(m)) => Ok(WhnfStep::Cont(m)),
            Ok(None) => Ok(WhnfStep::Done(e.dup2())),
        },
    }
}

/// con-leche: none — `getAppFn` and `getAppArgsC` in one descent, plus the
/// spine's own application NODES (the arena's upward cutoff needs them)
/// Lean twin: `proof/ConRon/Arena/Core.lean:1503-1506 getAppSpine` —
/// `Expr.getAppFn e`, `Expr.getAppArgsC e` and the list of prefixes `e` is
/// built from.
///
/// The three results of one walk down an application spine: the head, the
/// arguments outermost-last (`get_app_args`'s order), and `nodes`, where
/// `nodes[i]` is the ORIGINAL application node that applies `args[i]` to the
/// prefix before it.  `nodes` is what keeps task #97-P6-5's upward cutoff
/// (`intern_app_rebuilt`) alive in the batched loop: the spec-shaped body got
/// the original node for free from its own recursion, and a loop does not.
pub fn get_app_spine(
    pers: &PersTier,
    st: &AState,
    fuel: u64,
    h: &EIdx,
) -> Result<(EIdx, Vec<EIdx>, Vec<EIdx>), CheckError> {
    get_app_spine_go(pers, st, fuel, h, 0)
}

/// con-leche: none — `getAppFn`/`getAppArgsC` in one descent (see
/// `get_app_spine`)
/// Lean twin: `proof/ConRon/Arena/Core.lean:1487-1501 getAppSpineGo` — the
/// cursor recursion behind `get_app_spine`.
///
/// `k` counts the arguments seen on the way DOWN and is spent at the head, as
/// the two vectors' capacity: `whnf_core` meets an application spine on every
/// reduction step, and a `Vec` grown from empty reallocates ⌈log₂ n⌉ times per
/// spine.  A capacity is a representation difference the refinement absorbs
/// (DESIGN §8.6's twin-ledger rule), so this costs the twin nothing.
pub fn get_app_spine_go(
    pers: &PersTier,
    st: &AState,
    fuel: u64,
    h: &EIdx,
    k: usize,
) -> Result<(EIdx, Vec<EIdx>, Vec<EIdx>), CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_WHNF_SPINE)))
    } else if h.tag() == ETAG_APP {
        match view_app(pers, st, h) {
            None => fail_dangling_e(),
            Some(p) => {
                let f: EIdx = p.0;
                let a: EIdx = p.1;
                match get_app_spine_go(pers, st, fuel - 1, &f, k + 1) {
                    Err(e) => Err(e),
                    Ok(t) => {
                        let hd: EIdx = t.0;
                        let mut args: Vec<EIdx> = t.1;
                        let mut nodes: Vec<EIdx> = t.2;
                        args.push(a);
                        nodes.push(h.dup2());
                        Ok((hd, args, nodes))
                    }
                }
            }
        }
    } else {
        Ok((h.dup2(), Vec::with_capacity(k), Vec::with_capacity(k)))
    }
}

/// con-leche: none — `getAppFn e` and `getAppArgsC e` in one place
/// Lean twin: `proof/ConRon/Arena/Core.lean:1508-1516 headAndArgs` — the head
/// and the argument vector of a term, as `whnf_app` needs them for its ι step.
///
/// `whnf_app` carries the head and the arguments of the application it has
/// accumulated so that `iota_rec_at` is O(1) per argument; when a reduction
/// replaces that application wholesale, the two have to be read off the new
/// term, which is what this does.  The handle's own tag makes the common
/// case — the reduct is not an application — one comparison and no walk.
pub fn head_and_args(
    pers: &PersTier,
    st: &AState,
    v: &EIdx,
) -> Result<(EIdx, Vec<EIdx>), CheckError> {
    if v.tag() == ETAG_APP {
        match get_app_fn(pers, st, CORE_WALK_FUEL, v) {
            Err(e) => Err(e),
            Ok(hd) => match get_app_args(pers, st, CORE_WALK_FUEL, v) {
                Err(e) => Err(e),
                Ok(va) => Ok((hd, va)),
            },
        }
    } else {
        Ok((v.dup2(), Vec::new()))
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1606-1627 whnfAppIota` — the ι step of
/// `whnf_app`'s loop at the application `hd vargs` it has accumulated (`n`
/// arguments), tried only where it can fire: a stored recursor at its own
/// number of levels, applied to exactly `m_i + 1` arguments.  The recursor's
/// record is looked up here, once, and handed to the step (`iota_rec_at`);
/// the arity test comes before the record's copies, which a branch that does
/// not fire never reads.
pub fn whnf_app_iota(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    node: &EIdx,
    hd: &EIdx,
    vargs: &Vec<EIdx>,
    n: usize,
) -> Result<Option<EIdx>, CheckError> {
    if hd.tag() == ETAG_CONST {
        match view_const(pers, st, hd) {
            None => fail_dangling_e(),
            Some((c, us)) => match env::ifenv_find(pers, fe, &c) {
                Some(IConstantInfo::RecInfo(cv0, m_i0, r_p0, is_k0, rules0)) => {
                    let m_i: u64 = *m_i0;
                    if n as u64 != m_i + 1 {
                        Ok(None)
                    } else {
                        match view_ls_len(pers, st, &us) {
                            None => fail_dangling_ls(),
                            Some(usl) => {
                                if usl != cv0.level_params.len() {
                                    Ok(None)
                                } else {
                                    let cv: IConstantVal = env::i_constant_val_dup(cv0);
                                    let rules: Vec<IRecRule> = env::i_rec_rules_dup(rules0);
                                    iota_rec_at(
                                        pers, st, mode, eager, lane, fuel, fe, depth, &c, &us, &cv, m_i,
                                        *r_p0, *is_k0, &rules, node, n as u64, vargs,
                                    )
                                }
                            }
                        }
                    }
                }
                Some(_) => Ok(None),
                None => Ok(None),
            },
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:827-924 iotaRec
/// con-leche: ConLeche/Cached/CoreC.lean:1235-1249 iotaRecAtI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1629-1636 iotaRecSpine` — **the ι
/// step at a spine `e`** (the dispatch of `iotaRec`): the head and the
/// arguments read off the term (`head_and_args`), then `whnf_app_iota`'s gate
/// (a stored recursor at its own number of levels, applied to exactly `m_i + 1`
/// arguments) and the step.
pub fn iota_rec_spine(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    match head_and_args(pers, st, e) {
        Err(er) => Err(er),
        Ok((hd, args)) => {
            let n: usize = args.len();
            whnf_app_iota(pers, st, mode, eager, lane, fuel, fe, depth, e, &hd, &args, n)
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:926-955 recEtaTele
/// con-leche: ConLeche/Cached/CoreC.lean:1549-1573 recEtaTeleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1638-1672 recEtaTele` — **the
/// η-expansion of a partially applied recursor, ι-reduced** (official's
/// `eta_expand_iota_reduce_recursor`, lean4#15374): `f`, of type `t`, is
/// applied to `k` fresh variables along `t`'s binders, each reached by head
/// normalization; the full application is ι-reduced (`iota_rec_spine`, with
/// the stuck-major rescues); the result is the reduct abstracted over the
/// variables, `λ x⃗. r`.  `None` where a rest is no ∀ or the ι step does not
/// fire.  At the verified mode only, **the typing certificate** (con-leche
/// task #632): the reduct's full-grade type against the codomain at the
/// variables.  The abstraction is the memoized `abstract1`.
pub fn rec_eta_tele(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    k: u64,
    depth: u64,
    f: &EIdx,
    t: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if k == 0 {
        match iota_rec_spine(pers, st, mode, eager, lane, fuel, fe, depth, f) {
            Err(er) => Err(er),
            Ok(None) => Ok(None),
            Ok(Some(e)) => {
                if verified_checks(mode) {
                    match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, &e) {
                        Err(er) => Err(er),
                        Ok(te) => match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &te, t) {
                            Err(er) => Err(er),
                            Ok(true) => Ok(Some(e)),
                            Ok(false) => Ok(None),
                        },
                    }
                } else {
                    Ok(Some(e))
                }
            }
        }
    } else {
        match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, t) {
            Err(er) => Err(er),
            Ok(w) => if w.tag() == ETAG_FORALL_E {
                match view_bind(pers, st, &w) {
                    None => fail_dangling_e(),
                    Some((dom, body)) => match intern_e_fvar(pers, st, depth, dom.dup2()) {
                        Err(er) => Err(er),
                        Ok(fv) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, &body, &fv, 0) {
                            Err(er) => Err(er),
                            Ok(body2) => match intern_e_app(pers, st, f.dup2(), fv) {
                                Err(er) => Err(er),
                                Ok(f2) => match rec_eta_tele(
                                    pers, st, mode, eager, lane, fuel, fe, k - 1, depth + 1, &f2, &body2,
                                ) {
                                    Err(er) => Err(er),
                                    Ok(None) => Ok(None),
                                    Ok(Some(e)) => match abstract1_fast(pers, st, CORE_WALK_FUEL, &e, depth, 0) {
                                        Err(er) => Err(er),
                                        Ok(ea) => match intern_e_lam(pers, st, dom, ea) {
                                            Err(er) => Err(er),
                                            Ok(lam) => Ok(Some(lam)),
                                        },
                                    },
                                },
                            },
                        },
                    },
                }
            } else {
                Ok(None)
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:957-974 recEtaCert
/// con-leche: ConLeche/Cached/CoreC.lean:1575-1586 recEtaCertI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1674-1690 recEtaCert` — **recursor
/// η** (official's `try_eta_expansion_core` arm since lean4#15374): `b` is a
/// partially applied recursor whose recursor is K or whose major ranges over an
/// η family (`rec_eta_partial`), expanded and ι-reduced to `λ x⃗. r`
/// (`rec_eta_tele`, along `b`'s io-inferred type), and `a` is definitionally
/// equal to that λ.  `a` must be neutral: the sides are weak-head normal, so
/// that is "`a` is no λ", official's arm order.
pub fn rec_eta_cert(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match io_neutral(pers, st, a) {
        Err(er) => Err(er),
        Ok(false) => Ok(false),
        Ok(true) => match rec_eta_partial(pers, st, fe, b) {
            Err(er) => Err(er),
            Ok(None) => Ok(false),
            Ok(Some(k)) => match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, b) {
                Err(er) => Err(er),
                Ok(tb) => match rec_eta_tele(pers, st, mode, eager, lane, fuel, fe, k, depth, b, &tb) {
                    Err(er) => Err(er),
                    Ok(None) => Ok(false),
                    Ok(Some(lam)) => knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, a, &lam),
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:976-987 stuckIrrel
/// con-leche: ConLeche/Cached/CoreC.lean:1588-1597 stuckIrrelI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1692-1703 stuckIrrel` — the
/// fallback for structurally distinct stuck terms: recursor η in either
/// direction (official's `try_eta_expansion`, whose function-η half is
/// `eta_cert`), structural eta in either direction, unit-likeness, else proof
/// irrelevance.
pub fn stuck_irrel(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match rec_eta_cert(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
        Err(e) => Err(e),
        Ok(true) => Ok(true),
        Ok(false) => match rec_eta_cert(pers, st, mode, eager, lane, fuel, fe, depth, b, a) {
            Err(e) => Err(e),
            Ok(true) => Ok(true),
            Ok(false) => match struct_eta_cert(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
                Err(e) => Err(e),
                Ok(true) => Ok(true),
                Ok(false) => match struct_eta_cert(pers, st, mode, eager, lane, fuel, fe, depth, b, a) {
                    Err(e) => Err(e),
                    Ok(true) => Ok(true),
                    Ok(false) => match struct_unit_cert(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
                        Err(e) => Err(e),
                        Ok(true) => Ok(true),
                        Ok(false) => proof_irrel(pers, st, mode, eager, lane, fuel, fe, depth, a, b),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1705-1730 whnfApp` — the cached
/// tier's bulk-β argument loop, the EXECUTED checker's own `.app` step.
///
/// **The batched instantiation lever** (task #97-P6-9).  The loop consumes
/// the spine against the whnf'd head `v` and hands a consecutive run of λ
/// binders to `beta_peel`, which substitutes the accumulated argument vector
/// in ONE `instantiate_list` walk (con-leche's `ConLeche/Verify/BetaSpine.lean`
/// identifies the two).  β is uniform (con-leche task #342 S0: no certificate,
/// no gate).  **It returns a `WhnfStep`** (task #342 R2): the stuck spine is
/// `Done`, and a fired ι hands the loop its reduct applied to the rest of the
/// spine (`Cont`) — the loop, not a nested call, continues with it.
///
/// Three things travel with `v`, all bookkeeping:
///   * `same` — `v` still IS the function part of `nodes[i]`, which is task
///     #97-P6-5's upward cutoff (`intern_app_rebuilt`);
///   * `hd` and `vargs` — `v = mkAppN hd vargs`, so that the ι step
///     (`whnf_app_iota`) is not a fresh `getAppFn`/`getAppArgs` walk per
///     argument;
///   * `i` — the cursor into `args`, which is the twin's list pattern.
pub fn whnf_app(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    v: &EIdx,
    hd: &EIdx,
    vargs: Vec<EIdx>,
    same: bool,
    args: &Vec<EIdx>,
    nodes: &Vec<EIdx>,
    i: usize,
) -> Result<WhnfStep, CheckError> {
    if i >= args.len() {
        Ok(WhnfStep::Done(v.dup2()))
    } else {
        let a: EIdx = args[i].dup2();
        let node: EIdx = nodes[i].dup2();
        if v.tag() == ETAG_LAM {
            match view_bind(pers, st, v) {
                None => fail_dangling_e(),
                Some((_, body)) => beta_peel(pers, st, false, &body, i, args, i + 1),
            }
        } else {
            match intern_app_rebuilt(pers, st, &node, same, v, &a) {
                Err(e) => Err(e),
                Ok(ap) => {
                    let same2: bool = ap.eq2(&node);
                    let mut va: Vec<EIdx> = vargs;
                    va.push(a);
                    let n: usize = va.len();
                    match whnf_app_iota(pers, st, mode, eager, lane, fuel, fe, depth, &ap, hd, &va, n) {
                        Err(e) => Err(e),
                        Ok(None) => whnf_app(
                            pers, st, mode, eager, lane, fuel, fe, depth, &ap, hd, va, same2, args,
                            nodes, i + 1,
                        ),
                        Ok(Some(e2)) => match mk_app_n_from(pers, st, &e2, args, i + 1) {
                            Err(e) => Err(e),
                            Ok(e3) => Ok(WhnfStep::Cont(e3)),
                        },
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1599-1623 betaPeelI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1584-1604 betaPeel` — the peel loop
/// of `whnf_app`.
///
/// `t` is the RAW (unsubstituted) λ body after the binders consumed so far,
/// their arguments the spine range `args[s:i]` (innermost last), `args[i:]`
/// the spine left.  The body is substituted once, when peeling stops, straight
/// from the spine (`instantiate_rev_range`: bound variable `j` is
/// `args[i - 1 - j]`, official `whnf_core`'s `instantiate(binding_body(f), m,
/// args.data() + (num_args - m))`), and handed to the loop (`Cont`) together
/// with the arguments left over.  The substitution keeps no memo across calls
/// (`instantiate_rev_range` clears its own per call), as official's
/// `instantiate` keeps no cache.
pub fn beta_peel(
    pers: &PersTier,
    st: &mut AState,
    opn: bool,
    t: &EIdx,
    s: usize,
    args: &Vec<EIdx>,
    i: usize,
) -> Result<WhnfStep, CheckError> {
    if i >= args.len() {
        match inst_rev_range_at(pers, st, opn, t, args, s, i) {
            Err(e) => Err(e),
            Ok(e2) => Ok(WhnfStep::Cont(e2)),
        }
    } else if t.tag() == ETAG_LAM {
        match view_bind(pers, st, t) {
            None => fail_dangling_e(),
            Some((_, body)) => beta_peel(pers, st, opn, &body, s, args, i + 1),
        }
    } else {
        match inst_rev_range_at(pers, st, opn, t, args, s, i) {
            Err(e) => Err(e),
            Ok(e2) => match mk_app_n_from(pers, st, &e2, args, i) {
                Err(e) => Err(e),
                Ok(e3) => Ok(WhnfStep::Cont(e3)),
            },
        }
    }
}

/// con-leche: none — `internE (.app f' a)`, the twin's one-line rebuild
/// Lean twin: `proof/ConRon/Arena/Core.lean:2091-2099 whnfCoreBody` — the stuck
/// application, re-interned.  Its own function because both the plain and the
/// gated β arm end in it.
pub fn intern_app(
    pers: &PersTier,
    st: &mut AState,
    f: &EIdx,
    a: &EIdx,
) -> Result<EIdx, CheckError>  {
    intern_e_app(pers, st, f.dup2(), a.dup2())
}

/// con-leche: none — `internE (.app f' a)`, the twin's one-line rebuild
/// Lean twin: `proof/ConRon/Arena/Core.lean:1481-1485 internAppRebuilt` — **the
/// UPWARD cutoff at the stuck application**, `expr_ops::intern_rebuilt`'s
/// clause where task #97-P6-5's lever 2 could not reach.
///
/// `whnfCore` of an application head-normalizes the function and re-interns
/// `.app f' a`.  When `f'` IS `f` — the head was already in normal form — the
/// node it re-interns is the node it started from, so the whole hash, cons
/// probe and (at Mathlib scale) guaranteed cache miss buy back a handle the
/// caller already holds.  On the Mathlib 25 % prefix **58.2 M of `whnfCore`'s
/// application and projection misses answer with their own argument**.
///
/// Handle-identical for the same reason task #97-P6-5 gives: the store is
/// hash-consed, `denoteE` is injective, and §8.3's cross-tier probe order
/// makes `intern` of a node's own view that node and not a twin of it in the
/// other tier.
pub fn intern_app_rebuilt(
    pers: &PersTier,
    st: &mut AState,
    h: &EIdx,
    same: bool,
    f: &EIdx,
    a: &EIdx,
) -> Result<EIdx, CheckError> {
    if same {
        Ok(h.dup2())
    } else {
        intern_app(pers, st, f, a)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:235-239 isStuckHeadC
/// Lean twin: `proof/ConRon/Arena/Core.lean:1734-1744 isStuckHead` — **a spine head that
/// is its own head normal form and not a λ**, off the handle's tag: a sort, a
/// free variable, a Π-type, a constant or a literal (`whnf_core_stuck_tag`'s
/// kinds but `lam`).
pub fn is_stuck_head(h: &EIdx) -> bool {
    let t: u32 = h.tag();
    if t == ETAG_SORT {
        true
    } else if t == ETAG_FVAR {
        true
    } else if t == ETAG_FORALL_E {
        true
    } else if t == ETAG_CONST {
        true
    } else if t == ETAG_LIT {
        true
    } else {
        false
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1746-1776 whnfStuck` — **a spine `e` whose
/// head `h` is its own head normal form and not a λ** (official `whnf_core`'s
/// `f == f0` arm, `src/kernel/type_checker.cpp:525-536`): the ι step, tried
/// once, at the one prefix where it can fire (a stored recursor at its own
/// number of levels: the prefix of `m_i + 1` arguments), on the spine's
/// argument vector, and otherwise the input itself, with nothing rebuilt.  The
/// recursor's record is looked up here, once, and handed to the ι step
/// (`iota_rec_at`).  A fired ι hands the loop its reduct applied to the rest
/// of the spine.
///
/// con-leche counts the spine (`iotaNumArgs`) before it builds the argument
/// array; here the vector is built at a recursor head and its length is the
/// count — a recursor head on too short a spine is the only case that builds
/// a vector it does not use.
pub fn whnf_stuck(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    h: &EIdx,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    if h.tag() == ETAG_CONST {
        match view_const(pers, st, h) {
            None => fail_dangling_e(),
            Some((c, us)) => match env::ifenv_find(pers, fe, &c) {
                Some(IConstantInfo::RecInfo(cv0, m_i0, r_p0, is_k0, rules0)) => {
                    let m_i: u64 = *m_i0;
                    match view_ls_len(pers, st, &us) {
                        None => fail_dangling_ls(),
                        Some(usl) => {
                            if usl != cv0.level_params.len() {
                                Ok(WhnfStep::Done(e.dup2()))
                            } else {
                                match get_app_args(pers, st, CORE_WALK_FUEL, e) {
                                    Err(er) => Err(er),
                                    Ok(sargs) => {
                                        if m_i + 1 <= sargs.len() as u64 {
                                            let k: usize = (m_i + 1) as usize;
                                            let args: Vec<EIdx> = take_eidx(&sargs, k);
                                            let cv: IConstantVal = env::i_constant_val_dup(cv0);
                                            let rules: Vec<IRecRule> = env::i_rec_rules_dup(rules0);
                                            match iota_rec_at(
                                                pers, st, mode, eager, lane, fuel, fe, depth, &c, &us,
                                                &cv, m_i, *r_p0, *is_k0, &rules, e,
                                                sargs.len() as u64, &args,
                                            ) {
                                                Err(er) => Err(er),
                                                Ok(None) => Ok(WhnfStep::Done(e.dup2())),
                                                Ok(Some(e2)) => match mk_app_n_from(pers, st, &e2, &sargs, k) {
                                                    Err(er) => Err(er),
                                                    Ok(e3) => Ok(WhnfStep::Cont(e3)),
                                                },
                                            }
                                        } else {
                                            Ok(WhnfStep::Done(e.dup2()))
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
                Some(_) => Ok(WhnfStep::Done(e.dup2())),
                None => Ok(WhnfStep::Done(e.dup2())),
            },
        }
    } else {
        Ok(WhnfStep::Done(e.dup2()))
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1914-1925 whnfCoreStepApp` — the `.app`
/// clause of the step at a head that is NOT its own head normal form (a λ, a
/// projection, a let-expression): **the batched β spine** (task #97-P6-9),
/// the spine's head normalized once and the whole argument vector run through
/// `whnf_app`.
pub fn whnf_core_step_app(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    cheap: bool,
    depth: u64,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match get_app_spine(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(sp) => {
            let hd: EIdx = sp.0;
            let args: Vec<EIdx> = sp.1;
            let nodes: Vec<EIdx> = sp.2;
            match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, cheap, depth, &hd) {
                Err(er) => Err(er),
                Ok(v) => {
                    let same: bool = v.eq2(&hd);
                    match head_and_args(pers, st, &v) {
                        Err(er) => Err(er),
                        Ok(hv) => whnf_app(
                            pers, st, mode, eager, lane, fuel, fe, depth, &v, &hv.0, hv.1, same,
                            &args, &nodes, 0,
                        ),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1042-1091 whnfCoreBody
/// con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1927-1952 whnfCoreStep` — one
/// head-normalization step (β, ι, projection, ζ — **no δ**), returning the head
/// normal form or the term to continue with.  Only the spine head's
/// normalization stays a knot call (genuine nesting, bounded by the term's
/// depth); every *reduction* step is the loop's iteration.  Values return
/// themselves, which over handles is the handle itself.  `h` is the term's
/// spine head, which the loop computes once per step for its memo policy; an
/// application whose head is its own head normal form is the stuck arm
/// (`whnf_stuck`).
pub fn whnf_core_step(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    cheap: bool,
    depth: u64,
    h: &EIdx,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match view(pers, st, e) {
        Err(er) => Err(er),
        Ok(ENodeView::Sort(_)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::FVar(_, _)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::ForallE(_, _)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::Lam(_, _)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::Const(_, _)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::Lit(_)) => Ok(WhnfStep::Done(e.dup2())),
        // `h` is the spine head, computed by the loop
        Ok(ENodeView::App(_, _)) => {
            if is_stuck_head(h) {
                // a head that is its own head normal form: the spine is stuck
                // but for ι, and is answered by itself
                whnf_stuck(pers, st, mode, eager, lane, fuel, fe, depth, h, e)
            } else {
                whnf_core_step_app(pers, st, mode, eager, lane, fuel, fe, cheap, depth, e)
            }
        }
        Ok(ENodeView::Proj(sn, i, pe)) => {
            whnf_core_step_proj(pers, st, mode, eager, lane, fuel, fe, cheap, depth, e, &sn, i, &pe)
        }
        // ζ, Lean's way (con-leche task #342 S0): lets are stored as Lean
        // stores them, and the reduct is the loop's next term.
        Ok(ENodeView::LetE(_, v, b)) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, &b, &v, 0) {
            Err(er) => Err(er),
            Ok(e2) => Ok(WhnfStep::Cont(e2)),
        },
        Ok(ENodeView::BVar(_)) => fail(CheckError::NotImplemented(code_points(&M_BVAR_WHNF))),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:465-476 whnfCoreKeyC
/// Lean twin: `proof/ConRon/Arena/Core.lean:1956-1964 whnfCoreKey` — **a `whnfCore` memo
/// key**: a term of an arm official `whnf_core` stores (`Proj`, `Let`, and an
/// application whose head is not its own head normal form).  An application
/// with a stuck head is official's `f == f0` arm, which returns before the
/// insert: never stored, so not looked up.  `h` is the term's spine head.
pub fn whnf_core_key(h: &EIdx, e: &EIdx) -> bool {
    let t: u32 = e.tag();
    if t == ETAG_APP {
        !is_stuck_head(h)
    } else if t == ETAG_PROJ {
        true
    } else if t == ETAG_LET_E {
        true
    } else {
        false
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:478-486 whnfCoreStoresDone
/// Lean twin: `proof/ConRon/Arena/Core.lean:1966-1970 whnfCoreStoresDone` — a key whose
/// step ended the chain with `v` is stored, but for an application answered by
/// itself (official's `f == f0` arm again).  A stuck projection is stored
/// (official's `Proj` case stores `r = e`).
pub fn whnf_core_stores_done(key: bool, e: &EIdx, v: &EIdx) -> bool {
    if e.tag() == ETAG_APP {
        if key {
            !v.eq2(e)
        } else {
            false
        }
    } else {
        key
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:488-500 whnfCoreCheapSafeC
/// Lean twin: `proof/ConRon/Arena/Core.lean:1972-1979 whnfCoreCheapSafe` — **a step the
/// two modes take alike**: a let-expression, or an application whose head is a
/// λ or stuck.  A chain of such steps answers the same in the cheap mode as in
/// the full one, so the full mode also stores its keys in the cheap memo.
pub fn whnf_core_cheap_safe(h: &EIdx, e: &EIdx) -> bool {
    let t: u32 = e.tag();
    if t == ETAG_APP {
        if h.tag() == ETAG_LAM {
            true
        } else {
            is_stuck_head(h)
        }
    } else if t == ETAG_LET_E {
        true
    } else {
        false
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:515-518 pushKey
/// Lean twin: `proof/ConRon/Arena/Core.lean:1981-1984 pushKey` — the pending keys past a
/// step on `e`: `e` joins them where it is stored (`b`).
pub fn push_key(b: bool, e: &EIdx, pend: Vec<EIdx>) -> Vec<EIdx> {
    let mut out: Vec<EIdx> = pend;
    if b {
        out.push(e.dup2());
    }
    out
}

/// con-leche: ConLeche/Cached/CoreC.lean:520-524 pushCheapKey
/// Lean twin: `proof/ConRon/Arena/Core.lean:1986-1991 pushCheapKey` — the cheap mode's
/// pending keys past a step on `e`: kept, and joined by `e` where it is stored,
/// past a step the two modes take alike (`safe`); dropped past any other.
pub fn push_cheap_key(safe: bool, b: bool, e: &EIdx, pend_c: Vec<EIdx>) -> Vec<EIdx> {
    if safe {
        push_key(b, e, pend_c)
    } else {
        Vec::new()
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:502-513 storeChain
/// Lean twin: `proof/ConRon/Arena/Core.lean:2011-2018 whnfCoreStoreKeys` — the keys
/// `pend[i..]` map to `v` in the full mode's memo.  **A real loop**, for
/// `whnf_core_loop`'s reason: a chain's keys are as many as its steps.
pub fn whnf_core_store_keys(st: &mut AState, pend: &Vec<EIdx>, i: usize, v: &EIdx) {
    let mut j: usize = i;
    loop {
        if j >= pend.len() {
            return;
        }
        whnf_core_set(st, &pend[j], v);
        j = j + 1;
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:502-513 storeChain
/// Lean twin: `proof/ConRon/Arena/Core.lean:2020-2027 whnfCoreStoreCheapKeys` — the
/// cheap keys `pend_c[i..]` map to `v` in the cheap mode's memo.
pub fn whnf_core_store_cheap_keys(st: &mut AState, pend_c: &Vec<EIdx>, i: usize, v: &EIdx) {
    let mut j: usize = i;
    loop {
        if j >= pend_c.len() {
            return;
        }
        whnf_core_cheap_set(st, &pend_c[j], v);
        j = j + 1;
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:548-554 storeChainI
/// con-leche: ConLeche/Cached/CoreC.lean:502-513 storeChain
/// Lean twin: `proof/ConRon/Arena/Core.lean:2029-2038 whnfCoreStoreChain` — **store a
/// finished chain**: its keys `pend` map to the answer `v` in the full mode's
/// memo, and those of them whose chain the cheap mode takes alike (`pend_c`)
/// in the cheap mode's.  The cheap mode stores nothing (official stores only
/// when not cheap), and a chain without keys has nothing to store.
pub fn whnf_core_store_chain(
    st: &mut AState,
    cheap: bool,
    pend: &Vec<EIdx>,
    pend_c: &Vec<EIdx>,
    v: &EIdx,
) {
    if cheap {
    } else if pend.len() == 0 {
    } else {
        whnf_core_store_keys(st, pend, 0, v);
        whnf_core_store_cheap_keys(st, pend_c, 0, v);
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:556-567 whnfCoreLookupI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2040-2044 whnfCoreLookup` — the `whnfCore`
/// memo of a mode: the full mode reads `whnf_core_c`, the cheap mode
/// `whnf_core_cheap_c`.
pub fn whnf_core_lookup(st: &AState, cheap: bool, e: &EIdx) -> Option<EIdx> {
    if cheap {
        whnf_core_cheap_probe(st, e)
    } else {
        whnf_core_probe(st, e)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2046-2050 whnfCoreLookupAt` — the loop's
/// lookup: the mode's memo at a key (`whnf_core_key`), nothing at a term no
/// arm stores.
pub fn whnf_core_lookup_at(st: &AState, key: bool, cheap: bool, e: &EIdx) -> Option<EIdx> {
    if key {
        whnf_core_lookup(st, cheap, e)
    } else {
        None
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2052-2089 whnfCoreLoop` — iterate
/// `whnf_core_step` on its own step budget, with official `whnf_core`'s memo
/// policy (`src/kernel/type_checker.cpp`, `whnf_core`).  Official recurses:
/// every call on a term that is not easy looks the term up, and after the
/// recursive call on its reduct returns, stores the answer for the β,
/// projection, ζ and head-reduced arms, but not for the ι and stuck arms
/// (`f == f0`), and only when not in a cheap mode.  The loop follows it
/// iteratively: an easy case (`whnf_core_stuck_tag`) ends the chain before any
/// lookup; every other step looks its term up (`whnf_core_key`: a term no arm
/// stores is not looked up), a hit ends the chain, and the keys of the steps
/// taken so far (`pend`) wait for the chain's answer, stored at its end
/// (`whnf_core_store_chain`).  The spine head is computed once per step and
/// handed to the step.
///
/// **The cheap mode.**  Official has one memo, read in both modes and written
/// only by the full one; a cheap query can so be answered by a full answer,
/// which the cheap specification need not compute.  Here the cheap mode reads
/// its own memo and stores nothing; the full mode writes there the keys whose
/// chain from the key on takes no step the two modes take differently
/// (`whnf_core_cheap_safe`; `pend_c`, emptied at any other step and at a hit).
///
/// **A real loop** (task #119, after con-leche task #342 R2): con-leche's self
/// tail call compiles to a jump, and Rust promises no tail calls, so the
/// iteration is spelled as one — a reduction chain of any length runs in
/// constant native stack, and a non-terminating one runs until the external
/// timeout.  Extraction's `-loops-to-rec` turns it back into the twin's
/// recursion.
pub fn whnf_core_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    cheap: bool,
    depth: u64,
    n: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    let mut k: u64 = n;
    let mut cur: EIdx = e.dup2();
    let mut pend: Vec<EIdx> = Vec::new();
    let mut pend_c: Vec<EIdx> = Vec::new();
    loop {
        if k == 0 {
            return fail(CheckError::Internal(code_points(&M_FUEL_WHNF_CORE_LOOP)));
        }
        if whnf_core_stuck_tag(&cur) {
            whnf_core_store_chain(st, cheap, &pend, &pend_c, &cur);
            return Ok(cur);
        }
        match get_app_fn(pers, st, CORE_WALK_FUEL, &cur) {
            Err(er) => return Err(er),
            Ok(h) => {
                let key: bool = whnf_core_key(&h, &cur);
                match whnf_core_lookup_at(st, key, cheap, &cur) {
                    Some(r) => {
                        let none_c: Vec<EIdx> = Vec::new();
                        whnf_core_store_chain(st, cheap, &pend, &none_c, &r);
                        return Ok(r);
                    }
                    None => {
                        let safe: bool = whnf_core_cheap_safe(&h, &cur);
                        match whnf_core_step(
                            pers, st, mode, eager, lane, fuel, fe, cheap, depth, &h, &cur,
                        ) {
                            Err(er) => return Err(er),
                            Ok(WhnfStep::Done(v)) => {
                                let stb: bool = if cheap {
                                    false
                                } else {
                                    whnf_core_stores_done(key, &cur, &v)
                                };
                                let pend2: Vec<EIdx> = push_key(stb, &cur, pend);
                                let pend_c2: Vec<EIdx> = push_cheap_key(safe, stb, &cur, pend_c);
                                whnf_core_store_chain(st, cheap, &pend2, &pend_c2, &v);
                                return Ok(v);
                            }
                            Ok(WhnfStep::Cont(e2)) => {
                                let stb: bool = if cheap { false } else { key };
                                pend = push_key(stb, &cur, pend);
                                pend_c = push_cheap_key(safe, stb, &cur, pend_c);
                                cur = e2;
                                k = k - 1;
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1042-1091 whnfCoreBody
/// con-leche: ConLeche/Cached/CoreC.lean:1852-1855 whnfCoreBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2091-2099 whnfCoreBody` — the
/// head-normalization body: the loop at its own step budget.
pub fn whnf_core_body(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    cheap: bool,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    whnf_core_loop(pers, st, mode, eager, lane, fuel, fe, cheap, depth, WHNF_CORE_LOOP_FUEL, e)
}

// ---------------------------------------------------------------------------
// Loops: `whnf`'s own, with its recursors specialised (con-leche's
// `Cached/CoreC.lean`)
//
// con-leche's `whnfCoreI` takes who asks (`CoreAt`); here what `whnf`'s loop
// asks (`.loops`) is an entry of its own (`knot_whnf_core_in`) over functions
// of their own, and `knot_whnf_core` is the lazy δ comparison's (`.full`,
// `.cheap`).  The two share the ι step, the projection rule and the β step;
// what is left of the plain ones costs nothing where loops are not specialised.
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/CoreC.lean:1251-1262 rescueInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2108-2116 rescueInLoop` — the rescue of a major premise for a
/// closed term of `whnf`'s loop, on the term that it stands for.
pub fn rescue_in_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rec_name: &NIdx,
    is_k: bool,
    rules: &Vec<IRecRule>,
    major: &EIdx,
) -> Result<MajorView, CheckError> {
    match unspec(pers, st, major) {
        Err(er) => Err(er),
        Ok(out) => {
            let b: BodySave = enter_body(st, None);
            match major_to_ctor(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, &out) {
                Err(er) => Err(er),
                Ok(v) => {
                    leave_body(st, b);
                    if major_view_is_ctor(&v) {
                        Ok(v)
                    } else {
                        Ok(MajorView::Stuck(major.dup2()))
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2118-2126 proofInLoop` — is the closed major premise `e` of
/// `whnf`'s loop a proof?  Asked of the term that it stands for.
pub fn proof_in_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rules: &Vec<IRecRule>,
    e: &EIdx,
) -> Result<bool, CheckError> {
    match unspec(pers, st, e) {
        Err(er) => Err(er),
        Ok(out) => {
            let b: BodySave = enter_body(st, None);
            match major_is_proof(pers, st, mode, eager, lane, fuel, fe, depth, rules, &out) {
                Err(er) => Err(er),
                Ok(r) => {
                    leave_body(st, b);
                    Ok(r)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2128-2140 prepareOpen` — an open major premise.
pub fn prepare_open(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    is_k: bool,
    first: bool,
    major: &EIdx,
    v: MajorView,
) -> Result<MajorView, CheckError> {
    if major_view_is_ctor(&v) {
        if first || is_k {
            open_major_view(pers, st, v)
        } else {
            match is_nat_succ_app(pers, st, major) {
                Err(er) => Err(er),
                Ok(true) => Ok(MajorView::Stuck(major.dup2())),
                Ok(false) => open_major_view(pers, st, v),
            }
        }
    } else if first {
        match knot_whnf_in(pers, st, mode, eager, lane, fuel, fe, depth, major) {
            Err(er) => Err(er),
            Ok(w) => {
                match lit_to_ctor_if_nat(pers, st, fe, &w) {
                    Err(er) => Err(er),
                    Ok(w1) => {
                        match ctor_view(pers, st, fe, &w1) {
                            Err(er) => Err(er),
                            Ok(v1) => open_major_view(pers, st, v1),
                        }
                    }
                }
            }
        }
    } else {
        Ok(v)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2142-2152 prepareWhnfIn` — a closed major premise,
/// head-normalised by the loop.
pub fn prepare_whnf_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rec_name: &NIdx,
    is_k: bool,
    first: bool,
    rules: &Vec<IRecRule>,
    e: &EIdx,
) -> Result<MajorView, CheckError> {
    match knot_whnf_in(pers, st, mode, eager, lane, fuel, fe, depth, e) {
        Err(er) => Err(er),
        Ok(w) => {
            match is_whnf_answer(pers, st, fe, &w) {
                Err(er) => Err(er),
                Ok(true) => {
                    match lit_to_ctor_if_nat(pers, st, fe, &w) {
                        Err(er) => Err(er),
                        Ok(w1) => {
                            match ctor_view(pers, st, fe, &w1) {
                                Err(er) => Err(er),
                                Ok(v) => {
                                    if major_view_is_ctor(&v) || first {
                                        Ok(v)
                                    } else {
                                        rescue_in_loop(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, &w1)
                                    }
                                }
                            }
                        }
                    }
                },
                Ok(false) => Ok(MajorView::Stuck(w)),
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2154-2161 prepareClosed` — a closed major premise past the
/// first rescue: a proof stays as it is.
pub fn prepare_closed(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rec_name: &NIdx,
    is_k: bool,
    first: bool,
    rules: &Vec<IRecRule>,
    v: MajorView,
) -> Result<MajorView, CheckError> {
    let x: EIdx = major_view_expr(&v);
    if first {
        prepare_whnf_in(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, first, rules, &x)
    } else {
        match proof_in_loop(pers, st, mode, eager, lane, fuel, fe, depth, rules, &x) {
            Err(er) => Err(er),
            Ok(true) => Ok(v),
            Ok(false) => {
                prepare_whnf_in(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, first, rules, &x)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2163-2171 prepareAfter` — a closed major premise's view `v`, at a
/// recursor that is not K: a constructor application is ready, but for `Nat.succ x`.
pub fn prepare_after(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rec_name: &NIdx,
    is_k: bool,
    first: bool,
    rules: &Vec<IRecRule>,
    v: MajorView,
) -> Result<MajorView, CheckError> {
    if major_view_is_ctor(&v) {
        match is_nat_succ_app(pers, st, &major_view_expr(&v)) {
            Err(er) => Err(er),
            Ok(true) => {
                prepare_closed(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, first, rules, v)
            },
            Ok(false) => Ok(v),
        }
    } else {
        prepare_closed(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, first, rules, v)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1262-1297 prepareInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2173-2187 prepareInLoop` — **the preparation of a major premise
/// inside `whnf`'s loop** (`prepare_major`).  One with loose bound variables is neither rescued
/// nor asked whether it is a proof, and is head-normalised only where every instance is, before
/// anything else (`head_normalised_first`).
pub fn prepare_in_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    rec_name: &NIdx,
    is_k: bool,
    rules: &Vec<IRecRule>,
    major: &EIdx,
) -> Result<MajorView, CheckError> {
    match ctor_view(pers, st, fe, major) {
        Err(er) => Err(er),
        Ok(v) => {
            let first: bool = !is_k && head_normalised_first(pers, fe, rules);
            match is_open(pers, st, major) {
                Err(er) => Err(er),
                Ok(true) => {
                    prepare_open(pers, st, mode, eager, lane, fuel, fe, depth, is_k, first, major, v)
                },
                Ok(false) => {
                    if is_k {
                        if major_view_is_ctor(&v) {
                            Ok(v)
                        } else {
                            rescue_in_loop(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, major)
                        }
                    } else if major_view_is_ctor(&v) || first {
                        prepare_after(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, first, rules, v)
                    } else {
                        match rescue_in_loop(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, rules, major) {
                            Err(er) => Err(er),
                            Ok(v1) => {
                                prepare_after(pers, st, mode, eager, lane, fuel, fe, depth, rec_name, is_k, first, rules, v1)
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1299-1327 iotaInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2189-2199 iotaFireIn` — the rule `rl` fires without a
/// certificate: its body at the redex's prefix node, the leading arguments and the fields.
#[allow(clippy::too_many_arguments)]
pub fn iota_fire_in(
    pers: &PersTier,
    st: &mut AState,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    r_p: u64,
    cn_p: u64,
    rl: &IRecRule,
    e: &EIdx,
    args: &Vec<EIdx>,
    margs: &Vec<EIdx>,
) -> Result<EIdx, CheckError> {
    match drop_args(pers, st, sub_nat(args.len() as u64, r_p), e) {
        Err(er) => Err(er),
        Ok(pn) => {
            match rule_body_at(pers, st, c, &rl.ctor, &cv.level_params, &rl.rhs, r_p, rl.nfields, us) {
                Err(er) => Err(er),
                Ok(body) => {
                    let vs: Vec<EIdx> = iota_vals_at(&pn, args, clamp_to(r_p, args.len()), margs, clamp_to(cn_p, margs.len()));
                    match is_open(pers, st, e) {
                        Err(er) => Err(er),
                        Ok(o) => {
                            match inst_rev_range_at(pers, st, o, &body, &vs, 0, vs.len()) {
                                Err(er) => Err(er),
                                Ok(red) => {
                                    match mark_hyps(pers, st, c, &rl.ctor, &red) {
                                        Err(er) => Err(er),
                                        Ok(()) => Ok(red),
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

/// con-leche: ConLeche/Cached/CoreC.lean:1299-1327 iotaInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2201-2210 iotaOutside` — the ι step of the term that the closed
/// redex, the spine `e` of `n` arguments cut after `m_i + 1` of them, stands for.
pub fn iota_outside(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    m_i: u64,
    e: &EIdx,
    n: u64,
) -> Result<Option<EIdx>, CheckError> {
    match drop_args(pers, st, sub_nat(n, m_i + 1), e) {
        Err(er) => Err(er),
        Ok(e1) => {
            match unspec(pers, st, &e1) {
                Err(er) => Err(er),
                Ok(out) => {
                    let b: BodySave = enter_body(st, None);
                    match iota_rec_spine(pers, st, mode, eager, lane, fuel, fe, depth, &out) {
                        Err(er) => Err(er),
                        Ok(x) => {
                            leave_body(st, b);
                            Ok(x)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1299-1327 iotaInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2212-2227 iotaInLoopAt` — at the prepared major premise `v`.
#[allow(clippy::too_many_arguments)]
pub fn iota_in_loop_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    e: &EIdx,
    args: &Vec<EIdx>,
    v: &MajorView,
) -> Result<Option<EIdx>, CheckError> {
    match v {
        MajorView::Ctor(major, cj, _, cvj, cn_p, _, induct) => match find_rule(rules, cj, 0) {
            None => Ok(None),
            Some(k) => {
                let rl: IRecRule = env::i_rec_rule_dup(&rules[k]);
                match get_app_args(pers, st, CORE_WALK_FUEL, major) {
                    Err(er) => Err(er),
                    Ok(margs) => {
                        if margs.len() as u64 != *cn_p + rl.nfields {
                            Ok(None)
                        } else if iota_no_cert(pers, fe, is_k, induct, rec_fire_level_count(&rl, &cvj.level_params)) {
                            match iota_fire_in(pers, st, c, us, cv, r_p, *cn_p, &rl, e, args, &margs) {
                                Err(er) => Err(er),
                                Ok(red) => Ok(Some(red)),
                            }
                        } else {
                            match is_open(pers, st, e) {
                                Err(er) => Err(er),
                                Ok(true) => Ok(None),
                                Ok(false) => {
                                    iota_outside(pers, st, mode, eager, lane, fuel, fe, depth, m_i, e, args.len() as u64)
                                }
                            }
                        }
                    }
                }
            }
        },
        MajorView::Stuck(_) => Ok(None),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1299-1327 iotaInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2229-2240 iotaInLoop` — **the ι step inside `whnf`'s loop**,
/// once a recursor is specialised: with loose bound variables, only where the rule needs no
/// certificate; where it needs one, the step of the term that the redex stands for.
#[allow(clippy::too_many_arguments)]
pub fn iota_in_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    e: &EIdx,
    args: &Vec<EIdx>,
) -> Result<Option<EIdx>, CheckError> {
    match peel_pis(pers, st, m_i + 1, &cv.ty) {
        Err(er) => Err(er),
        Ok(None) => Ok(None),
        Ok(Some(_)) => {
            match intern_e_bvar(pers, st, 0) {
                Err(er) => Err(er),
                Ok(b0) => {
                    let major: EIdx = get_d_eidx(args, m_i, &b0);
                    match prepare_in_loop(pers, st, mode, eager, lane, fuel, fe, depth, c, is_k, rules, &major) {
                        Err(er) => Err(er),
                        Ok(v) => {
                            iota_in_loop_at(pers, st, mode, eager, lane, fuel, fe, depth, c, us, cv, m_i, r_p, is_k, rules, e, args, &v)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1337-1344 normBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2242-2250 normBody` — head-normalise a body that is stored, and
/// specialise what is stuck in it, and mark what it leaves unevaluated.
pub fn norm_body(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    v: Option<u64>,
    body: &EIdx,
) -> Result<EIdx, CheckError> {
    let b: BodySave = enter_body(st, v);
    match knot_whnf_rule(pers, st, mode, eager, lane, fuel, fe, depth, body) {
        Err(er) => Err(er),
        Ok(w) => {
            leave_body(st, b);
            match specialise(pers, st, fe, CORE_WALK_FUEL, &w) {
                Err(er) => Err(er),
                Ok(w1) => {
                    mark_stored(pers, st, fe, &w1)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1346-1355 normUnderLamsI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2256-2269 normExtra` — past the λs of the variables: `ex` more
/// λs will be applied, so what is under each of them is normalised too.
pub fn norm_extra(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ex: u64,
    v: Option<u64>,
    b: &EIdx,
) -> Result<EIdx, CheckError> {
    if ex == 0 {
        Ok(b.dup2())
    } else if b.tag() == ETAG_LAM {
        match view_bind(pers, st, b) {
            None => fail_dangling_e(),
            Some((ty, b1)) => {
                let v1: Option<u64> = under_lam(v);
                match norm_body(pers, st, mode, eager, lane, fuel, fe, depth, v1, &b1) {
                    Err(er) => Err(er),
                    Ok(b2) => {
                        match norm_extra(pers, st, mode, eager, lane, fuel, fe, depth, ex - 1, v1, &b2) {
                            Err(er) => Err(er),
                            Ok(b3) => intern_e_lam(pers, st, ty, b3),
                        }
                    }
                }
            }
        }
    } else {
        Ok(b.dup2())
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1346-1355 normUnderLamsI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2252-2254 underLam` — the variable `v`, seen from under one
/// more λ.
pub fn under_lam(v: Option<u64>) -> Option<u64> {
    match v {
        None => None,
        Some(i) => Some(i + 1),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1346-1355 normUnderLamsI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2271-2284 normUnderLams` — normalise a λ-closed body under its
/// first `n` λs: the body itself has been, but the λs it begins with have not, and `ex` more of
/// them will be applied.
pub fn norm_under_lams(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    v: Option<u64>,
    ex: u64,
    n: u64,
    b: &EIdx,
) -> Result<EIdx, CheckError> {
    if n == 0 {
        norm_extra(pers, st, mode, eager, lane, fuel, fe, depth, ex, v, b)
    } else if b.tag() == ETAG_LAM {
        match view_bind(pers, st, b) {
            None => fail_dangling_e(),
            Some((ty, b1)) => {
                match norm_under_lams(pers, st, mode, eager, lane, fuel, fe, depth, v, ex, n - 1, &b1) {
                    Err(er) => Err(er),
                    Ok(b2) => intern_e_lam(pers, st, ty, b2),
                }
            }
        }
    } else {
        Ok(b.dup2())
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1357-1368 normRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2286-2298 normRule` — normalise the body `body` of a rule and
/// store it, λ-closed over `n` variables: head-normalised, and under as many of its own λs as
/// there are further arguments.  The raw body is stored first: a firing during its own
/// normalisation reads that.
#[allow(clippy::too_many_arguments)]
pub fn norm_rule(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    ctor: &NIdx,
    ex: u64,
    v: Option<u64>,
    n: u64,
    body: &EIdx,
) -> Result<EIdx, CheckError> {
    match close_lams(pers, st, n, body) {
        Err(er) => Err(er),
        Ok(raw) => {
            rule_c_set(st, spec_key(i, ctor, ex), &raw);
            match norm_body(pers, st, mode, eager, lane, fuel, fe, depth, v, body) {
                Err(er) => Err(er),
                Ok(w) => {
                    match close_lams(pers, st, n, &w) {
                        Err(er) => Err(er),
                        Ok(cl) => {
                            match norm_under_lams(pers, st, mode, eager, lane, fuel, fe, depth, v, ex, n, &cl) {
                                Err(er) => Err(er),
                                Ok(b) => {
                                    rule_c_set(st, spec_key(i, ctor, ex), &b);
                                    Ok(b)
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1369-1379 specRuleRootI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2300-2311 specRuleRoot` — the rule of the specialised recursor
/// number `i` (`sr`, without projections) for the constructor of `rl`, λ-closed over its
/// parameters and the constructor's fields, where its result is applied to `ex` arguments.  Made
/// on first use.
pub fn spec_rule_root(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    sr: &SpecRec,
    rl: &IRecRule,
    ex: u64,
) -> Result<EIdx, CheckError> {
    match rule_c_probe(st, &spec_key(i, &rl.ctor, ex)) {
        Some(b) => Ok(b),
        None => {
            match spec_rule_body(pers, st, fe, i, sr, rl) {
                Err(er) => Err(er),
                Ok(body) => {
                    match spec_nat_var(pers, st, fe, sr, rl) {
                        Err(er) => Err(er),
                        Ok(v) => {
                            norm_rule(pers, st, mode, eager, lane, fuel, fe, depth, i, &rl.ctor, ex, v, sr.k + rl.nfields, &body)
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1397-1410 specRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2313-2322 specRuleProj` — the rule of the recursor `root` that
/// `sr` stands for projections of, projected.
pub fn spec_rule_proj(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    sr: &SpecRec,
    root: &SpecRec,
    rl: &IRecRule,
    ex: u64,
) -> Result<EIdx, CheckError> {
    let n: u64 = sr.k + rl.nfields;
    match spec_rule_root(pers, st, mode, eager, lane, fuel, fe, depth, sr.root, root, rl, 0) {
        Err(er) => Err(er),
        Ok(b) => {
            match lam_body(pers, st, n, &b) {
                Err(er) => Err(er),
                Ok(b1) => {
                    match mk_projs(pers, st, &b1, &sr.projs, 0) {
                        Err(er) => Err(er),
                        Ok(body) => {
                            match spec_nat_var(pers, st, fe, sr, rl) {
                                Err(er) => Err(er),
                                Ok(v) => {
                                    norm_rule(pers, st, mode, eager, lane, fuel, fe, depth, i, &rl.ctor, ex, v, n, &body)
                                }
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1381-1395 normSpecRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2324-2333 normSpecRule` — the normalised rule of a specialised
/// recursor, which its caller has not found stored: one that stands for projections has the rule
/// of the recursor without them, projected.
pub fn norm_spec_rule(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    sr: &SpecRec,
    rl: &IRecRule,
    ex: u64,
) -> Result<EIdx, CheckError> {
    if sr.projs.len() == 0 {
        spec_rule_root(pers, st, mode, eager, lane, fuel, fe, depth, i, sr, rl, ex)
    } else {
        match spec_at(st, sr.root) {
            None => spec_rule_root(pers, st, mode, eager, lane, fuel, fe, depth, i, sr, rl, ex),
            Some(root) => spec_rule_proj(pers, st, mode, eager, lane, fuel, fe, depth, i, sr, &root, rl, ex),
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1397-1410 specRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2335-2341 specRuleStored` — the rule of a specialised recursor
/// that fires for the first time, as it is stored; the firing is recorded.
pub fn spec_rule_stored(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    sr: &SpecRec,
    rl: &IRecRule,
) -> Result<EIdx, CheckError> {
    match spec_rule_body(pers, st, fe, sr.root, sr, rl) {
        Err(er) => Err(er),
        Ok(body) => {
            mark_fired(st, sr.root, &rl.ctor);
            match mk_projs(pers, st, &body, &sr.projs, 0) {
                Err(er) => Err(er),
                Ok(b) => close_lams(pers, st, sr.k + rl.nfields, &b),
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1397-1410 specRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2343-2352 specRule` — **the rule of a specialised recursor that
/// fires**: normalised (`norm_spec_rule`) from its second firing on, the first time as it is stored
/// (`spec_rule_stored`).
pub fn spec_rule(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    sr: &SpecRec,
    rl: &IRecRule,
    ex: u64,
) -> Result<EIdx, CheckError> {
    match rule_c_probe(st, &spec_key(i, &rl.ctor, ex)) {
        Some(b) => Ok(b),
        None => {
            if has_fired(st, sr.root, &rl.ctor) {
                norm_spec_rule(pers, st, mode, eager, lane, fuel, fe, depth, i, sr, rl, ex)
            } else {
                spec_rule_stored(pers, st, fe, sr, rl)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1412-1425 ruleAtMajor
/// Lean twin: `proof/ConRon/Arena/Core.lean:2354-2374 ruleAtMajor` — **the rule that the major premise `m`
/// fires**, and the arguments of its constructor.
pub fn rule_at_major(
    pers: &PersTier,
    st: &AState,
    sr: &SpecRec,
    m: &EIdx,
) -> Result<Option<(IRecRule, Vec<EIdx>)>, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, m) {
        Err(er) => Err(er),
        Ok(h) => {
            if h.tag() == ETAG_CONST {
                match view_const_name(pers, st, &h) {
                    None => fail_dangling_e(),
                    Some(cj) => {
                        match find_rule(&sr.rules, &cj, 0) {
                            None => Ok(None),
                            Some(k) => {
                                let rl: IRecRule = env::i_rec_rule_dup(&sr.rules[k]);
                                match get_app_args(pers, st, CORE_WALK_FUEL, m) {
                                    Err(er) => Err(er),
                                    Ok(margs) => {
                                        if margs.len() as u64 != sr.n_p + rl.nfields {
                                            Ok(None)
                                        } else {
                                            match pin_nat_succ(st) {
                                                Err(er) => Err(er),
                                                Ok(ns) => {
                                                    if cj.eq2(&ns) {
                                                        match is_nat_succ_app(pers, st, m) {
                                                            Err(er) => Err(er),
                                                            Ok(true) => {
                                                                if rl.nfields == 1 {
                                                                    Ok(Some((rl, margs)))
                                                                } else {
                                                                    Ok(None)
                                                                }
                                                            },
                                                            Ok(false) => Ok(None),
                                                        }
                                                    } else {
                                                        Ok(Some((rl, margs)))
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
            } else {
                Ok(None)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1427-1433 ruleAtNat
/// Lean twin: `proof/ConRon/Arena/Core.lean:2376-2386 ruleAtNat` — `rule_at_major` at the literal `n`,
/// which is not built as a constructor application where the rules are `Nat`'s.
pub fn rule_at_nat(
    pers: &PersTier,
    st: &mut AState,
    sr: &SpecRec,
    n: &Nat,
) -> Result<Option<(IRecRule, Vec<EIdx>)>, CheckError> {
    if sr.is_nat && nat::is_zero(n) && 0 < sr.rules.len() {
        Ok(Some((env::i_rec_rule_dup(&sr.rules[0]), Vec::new())))
    } else if sr.is_nat && !nat::is_zero(n) && 1 < sr.rules.len() {
        match intern_e_lit(pers, st, Literal::NatVal(ptr::new(nat::pred(n)))) {
            Err(er) => Err(er),
            Ok(l) => {
                let mut margs: Vec<EIdx> = Vec::with_capacity(1);
                margs.push(l);
                Ok(Some((env::i_rec_rule_dup(&sr.rules[1]), margs)))
            }
        }
    } else {
        match nat_lit_to_constructor(pers, st, n) {
            Err(er) => Err(er),
            Ok(m) => rule_at_major(pers, st, sr, &m),
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1435-1444 ruleAtAnswer
/// Lean twin: `proof/ConRon/Arena/Core.lean:2388-2403 ruleAtAnswer` — `rule_at_major` at an answer of
/// `whnf`'s loop: none at an applied truth value.
pub fn rule_at_answer(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    sr: &SpecRec,
    w: &EIdx,
) -> Result<Option<(IRecRule, Vec<EIdx>)>, CheckError> {
    if w.tag() == ETAG_LIT {
        match view_lit(pers, st, w) {
            None => fail_dangling_e(),
            Some(Literal::NatVal(n)) => {
                if fe.nat_lit {
                    rule_at_nat(pers, st, sr, &n)
                } else {
                    Ok(None)
                }
            }
            Some(_) => Ok(None),
        }
    } else {
        match rule_at_major(pers, st, sr, w) {
            Err(er) => Err(er),
            Ok(None) => Ok(None),
            Ok(Some((rl, margs))) => {
                if margs.len() == 0 {
                    Ok(Some((rl, margs)))
                } else {
                    match is_applied_lit(pers, st, w) {
                        Err(er) => Err(er),
                        Ok(true) => Ok(None),
                        Ok(false) => Ok(Some((rl, margs))),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1445-1461 loopRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2405-2411 loopRuleWhnf` — a closed major premise of a recursor
/// with two rules, head-normalised; a literal over the maximum size is refused before it is a rule's.
pub fn loop_rule_whnf(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    sr: &SpecRec,
    major: &EIdx,
) -> Result<Option<(IRecRule, Vec<EIdx>)>, CheckError> {
    match knot_whnf_in(pers, st, mode, eager, lane, fuel, fe, depth, major) {
        Err(er) => Err(er),
        Ok(w) => match refuse_big_major(pers, st, fe, &w) {
            Err(er) => Err(er),
            Ok(()) => rule_at_answer(pers, st, fe, sr, &w),
        },
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1445-1461 loopRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2413-2421 loopRuleTwo` — a closed major premise of a recursor
/// with two rules: head-normalised, unless it is a constructor application already.
pub fn loop_rule_two(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    sr: &SpecRec,
    major: &EIdx,
) -> Result<Option<(IRecRule, Vec<EIdx>)>, CheckError> {
    match is_nat_succ_app(pers, st, major) {
        Err(er) => Err(er),
        Ok(true) => {
            loop_rule_whnf(pers, st, mode, eager, lane, fuel, fe, depth, sr, major)
        },
        Ok(false) => {
            match rule_at_major(pers, st, sr, major) {
                Err(er) => Err(er),
                Ok(Some(x)) => Ok(Some(x)),
                Ok(None) => loop_rule_whnf(pers, st, mode, eager, lane, fuel, fe, depth, sr, major),
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1445-1461 loopRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2423-2432 loopRule` — **the rule that a specialised recursor
/// fires at `major`**, and the arguments of the constructor.
pub fn loop_rule(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    sr: &SpecRec,
    major: &EIdx,
) -> Result<Option<(IRecRule, Vec<EIdx>)>, CheckError> {
    match is_open(pers, st, major) {
        Err(er) => Err(er),
        Ok(o) => {
            if !sr.is_k && 1 < sr.rules.len() && !o {
                loop_rule_two(pers, st, mode, eager, lane, fuel, fe, depth, sr, major)
            } else {
                match prepare_in_loop(pers, st, mode, eager, lane, fuel, fe, depth, &sr.rec_n, sr.is_k, &sr.rules, major) {
                    Err(er) => Err(er),
                    Ok(MajorView::Ctor(m, _, _, _, _, _, _)) => rule_at_major(pers, st, sr, &m),
                    Ok(MajorView::Stuck(_)) => Ok(None),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1463-1480 specIotaI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2434-2441 specIotaFire` — the rule `rl` at the parameters, the
/// fields `margs` and the arguments past the major premise, at position `p`.
#[allow(clippy::too_many_arguments)]
pub fn spec_iota_fire(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    sr: &SpecRec,
    args: &Vec<EIdx>,
    p: usize,
    rl: &IRecRule,
    margs: &Vec<EIdx>,
) -> Result<EIdx, CheckError> {
    match spec_rule(pers, st, mode, eager, lane, fuel, fe, depth, i, sr, rl, (args.len() - (p + 1)) as u64) {
        Err(er) => Err(er),
        Ok(b) => {
            match mk_app_range(pers, st, &b, args, 0, clamp_to(sr.k, args.len())) {
                Err(er) => Err(er),
                Ok(f1) => {
                    match mk_app_n_from(pers, st, &f1, margs, clamp_to(sr.n_p, margs.len())) {
                        Err(er) => Err(er),
                        Ok(f2) => mk_app_n_from(pers, st, &f2, args, p + 1),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1463-1480 specIotaI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2443-2459 specIota` — **the ι step of a specialised recursor**,
/// number `i`, on the arguments `args`: the rule at the parameters and the fields.  The reduct is
/// a β-redex: the memo of the head normalisation then finds the reduct of an equal firing.
pub fn spec_iota(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    args: &Vec<EIdx>,
) -> Result<Option<EIdx>, CheckError> {
    match spec_at(st, i) {
        None => Ok(None),
        Some(sr) => {
            let p: usize = clamp_to(major_pos(&sr), args.len());
            if is_marker(&sr) {
                Ok(None)
            } else if p < args.len() {
                match loop_rule(pers, st, mode, eager, lane, fuel, fe, depth, &sr, &args[p]) {
                    Err(er) => Err(er),
                    Ok(None) => Ok(None),
                    Ok(Some((rl, margs))) => {
                        match spec_iota_fire(pers, st, mode, eager, lane, fuel, fe, depth, i, &sr, args, p, &rl, &margs) {
                            Err(er) => Err(er),
                            Ok(x) => Ok(Some(x)),
                        }
                    }
                }
            } else {
                Ok(None)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1489-1510 loopIotaI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2461-2464 loopLitsOk` — may a recursor be specialised here?
/// Asked of the environment once, before the first one.
pub fn loop_lits_ok(pers: &PersTier, st: &mut AState, fe: &IFEnv) -> Result<bool, CheckError> {
    if has_specs(st) {
        Ok(true)
    } else {
        lit_ops_ok(pers, st, fe)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1489-1510 loopIotaI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2466-2485 loopIotaNew` — the recursor is specialised to its
/// prefix `args[..r_p]` here, on the second round, where the rule that has produced the redex has
/// fired once; `tail` are the arguments past the prefix.  In the normalisation of a rule the prefix can
/// have loose bound variables, which are then the recursor's parameters.
#[allow(clippy::too_many_arguments)]
pub fn loop_iota_new(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    e: &EIdx,
    args: &Vec<EIdx>,
    tail: Vec<EIdx>,
) -> Result<Option<EIdx>, CheckError> {
    match hyp_ctor(st, e) {
        None => Ok(None),
        Some(cj) => match loop_lits_ok(pers, st, fe) {
            Err(er) => Err(er),
            Ok(false) => Ok(None),
            Ok(true) => match specialisable(pers, st, fe, cv, us, m_i, r_p, is_k, rules) {
                Err(er) => Err(er),
                Ok(false) => Ok(None),
                Ok(true) => {
                    let pre: Vec<EIdx> = eidx_copy_upto(args, clamp_to(r_p, args.len()), 0, Vec::new());
                    match get_spec(pers, st, c, us, m_i, r_p, is_k, rules, ctor_params(pers, fe, rules), pre) {
                        Err(er) => Err(er),
                        Ok(p) => {
                            mark_fired(st, p.0, &cj);
                            match mark_entry(pers, st, fe, tail) {
                                Err(er) => Err(er),
                                Ok(tail1) => match push_bvars(pers, st, &p.1, 0, Vec::new()) {
                                    Err(er) => Err(er),
                                    Ok(vs) => {
                                        let args1: Vec<EIdx> = eidx_copy_upto(&tail1, tail1.len(), 0, vs);
                                        spec_iota(pers, st, mode, eager, lane, fuel, fe, depth, p.0, &args1)
                                    }
                                },
                            }
                        }
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1489-1510 loopIotaI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2487-2505 loopIota` — **the second round of a loop**: the redex
/// `c.{us} args[..m_i + 1]`, the prefix of the spine `e` of the arguments `args`, applied to the
/// rest of them and to `rest[i..]`, fires through the recursor specialised to its prefix, where
/// there is one already, or where an earlier ι step has produced the redex as an induction
/// hypothesis.
#[allow(clippy::too_many_arguments)]
pub fn loop_iota(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    e: &EIdx,
    args: &Vec<EIdx>,
    rest: &Vec<EIdx>,
    i: usize,
) -> Result<Option<EIdx>, CheckError> {
    if (args.len() as u64) < r_p {
        fail(CheckError::Internal(code_points(&M_LOOP_PREFIX)))
    } else {
        match drop_args(pers, st, sub_nat(args.len() as u64, r_p), e) {
            Err(er) => Err(er),
            Ok(pn) => {
                let tail0: Vec<EIdx> = eidx_copy_upto(args, args.len(), clamp_to(r_p, args.len()), Vec::new());
                let tail: Vec<EIdx> = eidx_copy_upto(rest, rest.len(), i, tail0);
                match spec_ix_probe(st, &eidx_nat_key(&pn, 0)) {
                    Some(j) => match mark_entry(pers, st, fe, tail) {
                        Err(er) => Err(er),
                        Ok(tail1) => spec_iota(pers, st, mode, eager, lane, fuel, fe, depth, j, &tail1),
                    },
                    None => {
                        match drop_args(pers, st, sub_nat(args.len() as u64, m_i + 1), e) {
                            Err(er) => Err(er),
                            Ok(e1) => {
                                loop_iota_new(pers, st, mode, eager, lane, fuel, fe, depth, c, us, cv, m_i, r_p, is_k, rules, &e1, args, tail)
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1329-1335 iotaAtI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2507-2515 iotaAt` — the ι step at the spine `e` as it stands:
/// the loop's own once a recursor is specialised.
#[allow(clippy::too_many_arguments)]
pub fn iota_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    e: &EIdx,
    args: &Vec<EIdx>,
) -> Result<Option<EIdx>, CheckError> {
    if has_specs(st) {
        iota_in_loop(pers, st, mode, eager, lane, fuel, fe, depth, c, us, cv, m_i, r_p, is_k, rules, e, args)
    } else {
        let sargs: Vec<EIdx> = take_eidx(args, clamp_to(m_i + 1, args.len()));
        iota_rec_at(pers, st, mode, eager, lane, fuel, fe, depth, c, us, cv, m_i, r_p, is_k, rules, e, args.len() as u64, &sargs)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI
/// con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2517-2528 iotaPlainIn` — the ι step as it stands (`iota_at`),
/// its answer applied to all arguments past the major premise.
#[allow(clippy::too_many_arguments)]
pub fn iota_plain_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    e: &EIdx,
    args: &Vec<EIdx>,
    rest: &Vec<EIdx>,
    i: usize,
) -> Result<Option<EIdx>, CheckError> {
    match iota_at(pers, st, mode, eager, lane, fuel, fe, depth, c, us, cv, m_i, r_p, is_k, rules, e, args) {
        Err(er) => Err(er),
        Ok(None) => Ok(None),
        Ok(Some(x)) => {
            match mk_app_n_from(pers, st, &x, args, clamp_to(m_i + 1, args.len())) {
                Err(er) => Err(er),
                Ok(y) => {
                    match mk_app_n_from(pers, st, &y, rest, i) {
                        Err(er) => Err(er),
                        Ok(z) => Ok(Some(z)),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI
/// con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2530-2541 iotaLoops` — **the ι step of `whnf`'s loop** at the
/// stored recursor `c`, on the spine `e` of the arguments `args`, more than `m_i` of them, which
/// is applied to `rest[i..]`: through a specialised recursor (`loop_iota`), or as it stands
/// (`iota_plain_in`).
#[allow(clippy::too_many_arguments)]
pub fn iota_loops(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    e: &EIdx,
    args: &Vec<EIdx>,
    rest: &Vec<EIdx>,
    i: usize,
) -> Result<Option<EIdx>, CheckError> {
    if st.caches.loops.has_hyps {
        match loop_iota(pers, st, mode, eager, lane, fuel, fe, depth, c, us, cv, m_i, r_p, is_k, rules, e, args, rest, i) {
            Err(er) => Err(er),
            Ok(Some(x)) => Ok(Some(x)),
            Ok(None) => iota_plain_in(pers, st, mode, eager, lane, fuel, fe, depth, c, us, cv, m_i, r_p, is_k, rules, e, args, rest, i),
        }
    } else {
        iota_plain_in(pers, st, mode, eager, lane, fuel, fe, depth, c, us, cv, m_i, r_p, is_k, rules, e, args, rest, i)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1512-1518 markRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2543-2550 markRule` — the term `body` behind the marker number `i`
/// with `k` parameters, where the marker is applied to `ex` arguments beyond these: normalised, and λ-closed
/// over the parameters.  Made on first use.  `nm` is the anonymous name, the marker's `SpecRec::rec_n`.
#[allow(clippy::too_many_arguments)]
pub fn mark_rule(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    nm: &NIdx,
    k: u64,
    body: &EIdx,
    ex: u64,
) -> Result<EIdx, CheckError> {
    match rule_c_probe(st, &spec_key(i, nm, ex)) {
        Some(b) => Ok(b),
        None => norm_rule(pers, st, mode, eager, lane, fuel, fe, depth, i, nm, ex, None, k, body),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1520-1533 unfoldMarkI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2552-2570 unfoldMark` — the marker number `i` at the arguments
/// `args` unfolds to what it stands for, normalised (`None` at a specialised recursor).  `opn`: an argument
/// may have loose bound variables.
#[allow(clippy::too_many_arguments)]
pub fn unfold_mark(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    opn: bool,
    args: &Vec<EIdx>,
) -> Result<Option<EIdx>, CheckError> {
    match spec_at(st, i) {
        None => Ok(None),
        Some(sr) => match &sr.mark {
            None => Ok(None),
            Some(body) => {
                if sr.k <= args.len() as u64 {
                    match mark_rule(pers, st, mode, eager, lane, fuel, fe, depth, i, &sr.rec_n, sr.k, body, args.len() as u64 - sr.k) {
                        Err(er) => Err(er),
                        Ok(b) => match lam_body(pers, st, sr.k, &b) {
                            Err(er) => Err(er),
                            Ok(b1) => {
                                let q: usize = clamp_to(sr.k, args.len());
                                match inst_rev_range_at(pers, st, opn, &b1, args, 0, q) {
                                    Err(er) => Err(er),
                                    Ok(x) => match mk_app_n_from(pers, st, &x, args, q) {
                                        Err(er) => Err(er),
                                        Ok(y) => Ok(Some(y)),
                                    },
                                }
                            }
                        },
                    }
                } else {
                    Ok(None)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1535-1547 unfoldLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2572-2592 unfoldLoop` — **δ in `whnf`**, once a recursor is
/// specialised, and at a marker.  An operation the core computes on literals is left alone until its
/// arguments are there, at the head of a body (`body`) also where they are.
pub fn unfold_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    body: bool,
    e: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(h) => {
            if h.tag() == ETAG_CONST {
                match view_const_name(pers, st, &h) {
                    None => fail_dangling_e(),
                    Some(n) => match is_open(pers, st, e) {
                        Err(er) => Err(er),
                        Ok(o) => match num_args(pers, st, CORE_WALK_FUEL, e) {
                            Err(er) => Err(er),
                            Ok(nargs) => match is_pending_lit_op(st, body, o, &n, nargs) {
                                Err(er) => Err(er),
                                Ok(true) => Ok(None),
                                Ok(false) => unfold_definition(pers, st, fe, o, e),
                            },
                        },
                    },
                }
            } else if h.tag() == ETAG_FVAR {
                match spec_num(pers, st, &h) {
                    Err(er) => Err(er),
                    Ok(None) => Ok(None),
                    Ok(Some(i)) => match is_open(pers, st, e) {
                        Err(er) => Err(er),
                        Ok(o) => match get_app_args(pers, st, CORE_WALK_FUEL, e) {
                            Err(er) => Err(er),
                            Ok(args) => {
                                unfold_mark(pers, st, mode, eager, lane, fuel, fe, depth, i, o, &args)
                            }
                        },
                    },
                }
            } else {
                Ok(None)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2594-2612 whnfAppIotaIn` — the ι step of `whnf_app_in`'s loop
/// at the application `node = hd vargs` it has accumulated, which is applied to `rest[i..]`.
pub fn whnf_app_iota_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    node: &EIdx,
    hd: &EIdx,
    vargs: &Vec<EIdx>,
    rest: &Vec<EIdx>,
    i: usize,
) -> Result<Option<EIdx>, CheckError> {
    if hd.tag() == ETAG_CONST {
        match view_const(pers, st, hd) {
            None => fail_dangling_e(),
            Some((c, us)) => {
                match env::ifenv_find(pers, fe, &c) {
                    Some(IConstantInfo::RecInfo(cv, m_i, r_p, is_k, rules)) => {
                        if vargs.len() as u64 != *m_i + 1 {
                            Ok(None)
                        } else {
                            match view_ls_len(pers, st, &us) {
                                None => fail_dangling_ls(),
                                Some(usl) => {
                                    if usl != cv.level_params.len() {
                                        Ok(None)
                                    } else {
                                        iota_loops(pers, st, mode, eager, lane, fuel, fe, depth, &c, &us, cv, *m_i, *r_p, *is_k, rules, node, vargs, rest, i)
                                    }
                                }
                            }
                        }
                    }
                    Some(_) => Ok(None),
                    None => Ok(None),
                }
            }
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1625-1666 whnfAppI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2614-2634 whnfAppIn` — `whnf_app` in `whnf`'s loop: `opn`, a
/// value may be open; the ι step is `iota_loops`.
#[allow(clippy::too_many_arguments)]
pub fn whnf_app_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    opn: bool,
    v: &EIdx,
    hd: &EIdx,
    vargs: Vec<EIdx>,
    same: bool,
    args: &Vec<EIdx>,
    nodes: &Vec<EIdx>,
    i: usize,
) -> Result<WhnfStep, CheckError> {
    if i >= args.len() {
        Ok(WhnfStep::Done(v.dup2()))
    } else {
        let a: EIdx = args[i].dup2();
        let node: EIdx = nodes[i].dup2();
        if v.tag() == ETAG_LAM {
            match view_bind(pers, st, v) {
                None => fail_dangling_e(),
                Some((_, body)) => beta_peel(pers, st, opn, &body, i, args, i + 1),
            }
        } else {
            match intern_app_rebuilt(pers, st, &node, same, v, &a) {
                Err(er) => Err(er),
                Ok(ap) => {
                    let same2: bool = ap.eq2(&node);
                    let mut va: Vec<EIdx> = vargs;
                    va.push(a);
                    match whnf_app_iota_in(pers, st, mode, eager, lane, fuel, fe, depth, &ap, hd, &va, args, i + 1) {
                        Err(er) => Err(er),
                        Ok(None) => whnf_app_in(pers, st, mode, eager, lane, fuel, fe, depth, opn, &ap, hd, va, same2, args, nodes, i + 1),
                        Ok(Some(e2)) => Ok(WhnfStep::Cont(e2)),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1668-1682 keepMajorI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2636-2655 keepMajor` — **the answer for the spine
/// `e = h args` that is stuck on its major premise**, the argument `pos`, in the normalisation of a
/// body: the premise is stored as it has been reduced, not to be reduced again in every round.  Only
/// where every instance head-normalises it before anything else, and not where it has come down to
/// a projection, whose value the memo would not know.
#[allow(clippy::too_many_arguments)]
pub fn keep_major(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    pos: u64,
    h: &EIdx,
    args: &Vec<EIdx>,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    let p: usize = clamp_to(pos, args.len());
    if p < args.len() {
        match is_open(pers, st, &args[p]) {
            Err(er) => Err(er),
            Ok(o) => {
                if o && !is_k {
                    match ctor_view(pers, st, fe, &args[p]) {
                        Err(er) => Err(er),
                        Ok(v) => {
                            if major_view_is_ctor(&v) {
                                Ok(e.dup2())
                            } else if head_normalised_first(pers, fe, rules) {
                                match knot_whnf_in(pers, st, mode, eager, lane, fuel, fe, depth, &args[p]) {
                                    Err(er) => Err(er),
                                    Ok(w) => {
                                        if w.tag() == ETAG_PROJ {
                                            Ok(e.dup2())
                                        } else {
                                            let args2: Vec<EIdx> = set_eidx(args, p, w);
                                            mk_app_n_from(pers, st, h, &args2, 0)
                                        }
                                    }
                                }
                            } else {
                                Ok(e.dup2())
                            }
                        }
                    }
                } else {
                    Ok(e.dup2())
                }
            }
        }
    } else {
        Ok(e.dup2())
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2657-2666 keepMajorSpec` — a specialised recursor's spine
/// that is stuck: `sr` is the record of its head `h`.
#[allow(clippy::too_many_arguments)]
pub fn keep_major_spec(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    i: u64,
    h: &EIdx,
    args: &Vec<EIdx>,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match spec_at(st, i) {
        None => Ok(WhnfStep::Done(e.dup2())),
        Some(sr) => {
            if is_marker(&sr) {
                Ok(WhnfStep::Done(e.dup2()))
            } else {
                match keep_major(pers, st, mode, eager, lane, fuel, fe, depth, sr.is_k, &sr.rules, major_pos(&sr), h, args, e) {
                    Err(er) => Err(er),
                    Ok(x) => Ok(WhnfStep::Done(x)),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2668-2678 keepMajorRec` — a stored recursor's spine that is
/// stuck: its major premise is kept reduced in a loop's rule, where the recursor will be specialised.
#[allow(clippy::too_many_arguments)]
pub fn keep_major_rec(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    h: &EIdx,
    args: &Vec<EIdx>,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match is_open(pers, st, e) {
        Err(er) => Err(er),
        Ok(false) => Ok(WhnfStep::Done(e.dup2())),
        Ok(true) => {
            match specialisable(pers, st, fe, cv, us, m_i, r_p, is_k, rules) {
                Err(er) => Err(er),
                Ok(false) => Ok(WhnfStep::Done(e.dup2())),
                Ok(true) => {
                    match keep_major(pers, st, mode, eager, lane, fuel, fe, depth, is_k, rules, m_i, h, args, e) {
                        Err(er) => Err(er),
                        Ok(x) => Ok(WhnfStep::Done(x)),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2680-2690 whnfStuckSpec` — in `whnf`'s loop, at a specialised
/// recursor's constant `h`.
pub fn whnf_stuck_spec(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    h: &EIdx,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match spec_num(pers, st, h) {
        Err(er) => Err(er),
        Ok(None) => Ok(WhnfStep::Done(e.dup2())),
        Ok(Some(i)) => {
            match get_app_args(pers, st, CORE_WALK_FUEL, e) {
                Err(er) => Err(er),
                Ok(args) => {
                    match spec_iota(pers, st, mode, eager, lane, fuel, fe, depth, i, &args) {
                        Err(er) => Err(er),
                        Ok(None) => keep_major_spec(pers, st, mode, eager, lane, fuel, fe, depth, i, h, &args, e),
                        Ok(Some(x)) => Ok(WhnfStep::Cont(x)),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2692-2706 whnfStuckRec` — in `whnf`'s loop, at a stored
/// recursor `c`.
#[allow(clippy::too_many_arguments)]
pub fn whnf_stuck_rec(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    us: &LsIdx,
    cv: &IConstantVal,
    m_i: u64,
    r_p: u64,
    is_k: bool,
    rules: &Vec<IRecRule>,
    h: &EIdx,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match view_ls_len(pers, st, us) {
        None => fail_dangling_ls(),
        Some(usl) => {
            if usl != cv.level_params.len() {
                Ok(WhnfStep::Done(e.dup2()))
            } else {
                match get_app_args(pers, st, CORE_WALK_FUEL, e) {
                    Err(er) => Err(er),
                    Ok(sargs) => {
                        if m_i + 1 <= sargs.len() as u64 {
                            let none: Vec<EIdx> = Vec::new();
                            match iota_loops(pers, st, mode, eager, lane, fuel, fe, depth, c, us, cv, m_i, r_p, is_k, rules, e, &sargs, &none, 0) {
                                Err(er) => Err(er),
                                Ok(None) => keep_major_rec(pers, st, mode, eager, lane, fuel, fe, depth, us, cv, m_i, r_p, is_k, rules, h, &sargs, e),
                                Ok(Some(x)) => Ok(WhnfStep::Cont(x)),
                            }
                        } else {
                            Ok(WhnfStep::Done(e.dup2()))
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1684-1724 whnfStuckI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2708-2720 whnfStuckIn` — `whnf_stuck` in `whnf`'s loop.
pub fn whnf_stuck_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    h: &EIdx,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    if h.tag() == ETAG_CONST {
        match view_const(pers, st, h) {
            None => fail_dangling_e(),
            Some((c, us)) => {
                match env::ifenv_find(pers, fe, &c) {
                    Some(IConstantInfo::RecInfo(cv, m_i, r_p, is_k, rules)) => {
                        whnf_stuck_rec(pers, st, mode, eager, lane, fuel, fe, depth, &c, &us, cv, *m_i, *r_p, *is_k, rules, h, e)
                    }
                    Some(_) => Ok(WhnfStep::Done(e.dup2())),
                    None => Ok(WhnfStep::Done(e.dup2())),
                }
            }
        }
    } else if h.tag() == ETAG_FVAR {
        whnf_stuck_spec(pers, st, mode, eager, lane, fuel, fe, depth, h, e)
    } else {
        Ok(WhnfStep::Done(e.dup2()))
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1726-1740 projInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2722-2734 projOpenIn` — the projection of an open scrutinee: a
/// stuck one keeps the normalised scrutinee `c`.
pub fn proj_open_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    sn: &NIdx,
    i: u64,
    c: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match is_nat_succ_app(pers, st, c) {
        Err(er) => Err(er),
        Ok(true) => {
            match intern_e_proj(pers, st, sn.dup2(), i, c.dup2()) {
                Err(er) => Err(er),
                Ok(x) => Ok(WhnfStep::Done(x)),
            }
        },
        Ok(false) => {
            match reduce_proj_core(pers, st, mode, fe, sn, i, c) {
                Err(er) => Err(er),
                Ok(Some(m)) => Ok(WhnfStep::Cont(m)),
                Ok(None) => {
                    match intern_e_proj(pers, st, sn.dup2(), i, c.dup2()) {
                        Err(er) => Err(er),
                        Ok(x) => Ok(WhnfStep::Done(x)),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1726-1740 projInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2736-2744 projClosedIn` — the projection `e` of a closed
/// scrutinee, whose answer is `c`.
pub fn proj_closed_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    e: &EIdx,
    sn: &NIdx,
    i: u64,
    c: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match is_whnf_answer(pers, st, fe, c) {
        Err(er) => Err(er),
        Ok(true) => {
            match reduce_proj_core(pers, st, mode, fe, sn, i, c) {
                Err(er) => Err(er),
                Ok(Some(m)) => Ok(WhnfStep::Cont(m)),
                Ok(None) => Ok(WhnfStep::Done(e.dup2())),
            }
        },
        Ok(false) => Ok(WhnfStep::Done(e.dup2())),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1726-1740 projInLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2746-2756 projInLoop` — **the projection inside `whnf`'s loop**
/// `e = pe.i`, once a recursor is specialised: resolved, or fired on the loop's
/// answer for the scrutinee.
pub fn proj_in_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
    sn: &NIdx,
    i: u64,
    pe: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match resolve_proj(pers, st, mode, fe, sn, i, pe) {
        Err(er) => Err(er),
        Ok(Some(f)) => Ok(WhnfStep::Cont(f)),
        Ok(None) => {
            match knot_whnf_in(pers, st, mode, eager, lane, fuel, fe, depth, pe) {
                Err(er) => Err(er),
                Ok(c) => {
                    match is_open(pers, st, pe) {
                        Err(er) => Err(er),
                        Ok(true) => proj_open_in(pers, st, mode, fe, sn, i, &c),
                        Ok(false) => proj_closed_in(pers, st, mode, fe, e, sn, i, &c),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2758-2774 whnfCoreHeadIn` — the `.app` clause in `whnf`'s loop,
/// past the projection that is resolved: the spine's head `hd` normalised; `spd`, a recursor is
/// specialised.
#[allow(clippy::too_many_arguments)]
pub fn whnf_core_head_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    spd: bool,
    e: &EIdx,
    hd: &EIdx,
    args: &Vec<EIdx>,
    nodes: &Vec<EIdx>,
) -> Result<WhnfStep, CheckError> {
    match knot_whnf_core_in(pers, st, mode, eager, lane, fuel, fe, depth, hd) {
        Err(er) => Err(er),
        Ok(v) => {
            let same: bool = v.eq2(hd);
            match head_and_args(pers, st, &v) {
                Err(er) => Err(er),
                Ok(hv) => {
                    if spd {
                        match spec_num(pers, st, &hv.0) {
                            Err(er) => Err(er),
                            Ok(Some(_)) => {
                                match mk_app_n_from(pers, st, &v, args, 0) {
                                    Err(er) => Err(er),
                                    Ok(x) => whnf_stuck_in(pers, st, mode, eager, lane, fuel, fe, depth, &hv.0, &x),
                                }
                            }
                            Ok(None) => {
                                match is_open(pers, st, e) {
                                    Err(er) => Err(er),
                                    Ok(o) => {
                                        whnf_app_in(pers, st, mode, eager, lane, fuel, fe, depth, o, &v, &hv.0, hv.1, same, args, nodes, 0)
                                    }
                                }
                            }
                        }
                    } else {
                        whnf_app_in(pers, st, mode, eager, lane, fuel, fe, depth, false, &v, &hv.0, hv.1, same, args, nodes, 0)
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2776-2788 whnfCoreStepAppIn` — the `.app` clause in `whnf`'s
/// loop at a head that is not its own head normal form: a projection head that is
/// resolved keeps its spine; a loop fires on its whole spine.
pub fn whnf_core_step_app_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match get_app_spine(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(sp) => {
            if has_specs(st) {
                match resolve_head(pers, st, mode, fe, &sp.0) {
                    Err(er) => Err(er),
                    Ok(Some(f)) => {
                        match mk_app_n_from(pers, st, &f, &sp.1, 0) {
                            Err(er) => Err(er),
                            Ok(x) => Ok(WhnfStep::Cont(x)),
                        }
                    }
                    Ok(None) => whnf_core_head_in(pers, st, mode, eager, lane, fuel, fe, depth, true, e, &sp.0, &sp.1, &sp.2),
                }
            } else {
                whnf_core_head_in(pers, st, mode, eager, lane, fuel, fe, depth, false, e, &sp.0, &sp.1, &sp.2)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2790-2800 whnfCoreStepLetIn` — a let-expression in `whnf`'s
/// loop: in a loop's rule the value can have loose bound variables, and is lifted.
pub fn whnf_core_step_let_in(
    pers: &PersTier,
    st: &mut AState,
    v: &EIdx,
    b: &EIdx,
) -> Result<WhnfStep, CheckError> {
    let spd: bool = has_specs(st);
    match is_open(pers, st, v) {
        Err(er) => Err(er),
        Ok(o) => {
            if spd && o {
                let mut vs: Vec<EIdx> = Vec::with_capacity(1);
                vs.push(v.dup2());
                match instantiate_lift_fast(pers, st, CORE_WALK_FUEL, b, &vs, 0) {
                    Err(er) => Err(er),
                    Ok(x) => Ok(WhnfStep::Cont(x)),
                }
            } else {
                match instantiate1_fast(pers, st, CORE_WALK_FUEL, b, v, 0) {
                    Err(er) => Err(er),
                    Ok(x) => Ok(WhnfStep::Cont(x)),
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1742-1803 whnfCoreStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2802-2818 whnfCoreStepIn` — **one head-normalization step of
/// `whnf`'s loop** (`whnf_core_step`).
pub fn whnf_core_step_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    h: &EIdx,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match view(pers, st, e) {
        Err(er) => Err(er),
        Ok(ENodeView::Sort(_)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::FVar(_, _)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::ForallE(_, _)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::Lam(_, _)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::Const(_, _)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::Lit(_)) => Ok(WhnfStep::Done(e.dup2())),
        Ok(ENodeView::App(_, _)) => {
            if is_stuck_head(h) {
                whnf_stuck_in(pers, st, mode, eager, lane, fuel, fe, depth, h, e)
            } else {
                whnf_core_step_app_in(pers, st, mode, eager, lane, fuel, fe, depth, e)
            }
        }
        Ok(ENodeView::Proj(sn, i, pe)) => {
            if has_specs(st) {
                proj_in_loop(pers, st, mode, eager, lane, fuel, fe, depth, e, &sn, i, &pe)
            } else {
                whnf_core_step_proj(pers, st, mode, eager, lane, fuel, fe, false, depth, e, &sn, i, &pe)
            }
        }
        Ok(ENodeView::LetE(_, v, b)) => whnf_core_step_let_in(pers, st, &v, &b),
        Ok(ENodeView::BVar(_)) => {
            if has_specs(st) {
                Ok(WhnfStep::Done(e.dup2()))
            } else {
                fail(CheckError::NotImplemented(code_points(&M_BVAR_WHNF)))
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:525-534 LoopState.storeCore
/// Lean twin: `proof/ConRon/Arena/Core.lean:2820-2823 coreCSet`.
pub fn core_c_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.loops.core_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/CoreC.lean:525-534 LoopState.storeCore
/// Lean twin: `proof/ConRon/Arena/Core.lean:2825-2828 openCoreCSet` — an open term.
pub fn open_core_c_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.loops.open_core_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/CoreC.lean:536-545 LoopState.storeWhnf
/// Lean twin: `proof/ConRon/Arena/Core.lean:2830-2833 loopWhnfCSet`.
pub fn loop_whnf_c_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.loops.whnf_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/CoreC.lean:536-545 LoopState.storeWhnf
/// Lean twin: `proof/ConRon/Arena/Core.lean:2835-2838 openWhnfCSet` — an open term.
pub fn open_whnf_c_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.loops.open_whnf_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/Core.lean:2840-2842 coreCProbe`.
pub fn core_c_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.loops.core_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/Core.lean:2844-2846 openCoreCProbe`.
pub fn open_core_c_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.loops.open_core_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/Core.lean:2848-2850 loopWhnfCProbe`.
pub fn loop_whnf_c_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.loops.whnf_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/Core.lean:2852-2854 openWhnfCProbe`.
pub fn open_whnf_c_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.loops.open_whnf_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:525-534 LoopState.storeCore
/// Lean twin: `proof/ConRon/Arena/Core.lean:2856-2859 storeCoreIn` — store an answer of `whnf_core` inside
/// `whnf`'s loop.
pub fn store_core_in(pers: &PersTier, st: &mut AState, e: &EIdx, r: &EIdx) -> Result<(), CheckError> {
    match is_open(pers, st, e) {
        Err(er) => Err(er),
        Ok(true) => {
            open_core_c_set(st, e, r);
            Ok(())
        },
        Ok(false) => {
            core_c_set(st, e, r);
            Ok(())
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:548-554 storeChainI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2861-2868 storeKeysIn` — the keys `pend[i..]` map to `v` in the
/// loops' memos.
pub fn store_keys_in(
    pers: &PersTier,
    st: &mut AState,
    pend: &Vec<EIdx>,
    i: usize,
    v: &EIdx,
) -> Result<(), CheckError> {
    if i >= pend.len() {
        Ok(())
    } else {
        match store_core_in(pers, st, &pend[i], v) {
            Err(er) => Err(er),
            Ok(()) => store_keys_in(pers, st, pend, i + 1, v),
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:548-554 storeChainI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2870-2876 storeChainIn` — store a finished chain of `whnf`'s
/// loop: in the loops' memos once a recursor is specialised, else as any other.
pub fn store_chain_in(
    pers: &PersTier,
    st: &mut AState,
    pend: &Vec<EIdx>,
    pend_c: &Vec<EIdx>,
    v: &EIdx,
) -> Result<(), CheckError> {
    if pend.len() == 0 {
        Ok(())
    } else if has_specs(st) {
        store_keys_in(pers, st, pend, 0, v)
    } else {
        whnf_core_store_chain(st, false, pend, pend_c, v);
        Ok(())
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2878-2882 storeAnswerIn` — a finished chain, stored, and its
/// answer.
pub fn store_answer_in(
    pers: &PersTier,
    st: &mut AState,
    pend: &Vec<EIdx>,
    pend_c: &Vec<EIdx>,
    v: EIdx,
) -> Result<EIdx, CheckError> {
    match store_chain_in(pers, st, pend, pend_c, &v) {
        Err(er) => Err(er),
        Ok(()) => Ok(v),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:559-571 whnfCoreLookupI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2884-2893 whnfCoreLookupIn` — the memo of `whnf_core` in
/// `whnf`'s loop: the loops' own, and then the plain one, where no term mentions a specialised
/// recursor.
pub fn whnf_core_lookup_in(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<Option<EIdx>, CheckError> {
    if has_specs(st) {
        match is_open(pers, st, e) {
            Err(er) => Err(er),
            Ok(true) => Ok(open_core_c_probe(st, e)),
            Ok(false) => {
                match core_c_probe(st, e) {
                    Some(x) => Ok(Some(x)),
                    None => {
                        if mentions_spec(pers, st, e) {
                            Ok(None)
                        } else {
                            Ok(whnf_core_probe(st, e))
                        }
                    }
                }
            }
        }
    } else {
        Ok(whnf_core_probe(st, e))
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2895-2897 whnfCoreLookupInAt` — the loop's lookup.
pub fn whnf_core_lookup_in_at(
    pers: &PersTier,
    st: &mut AState,
    key: bool,
    e: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if key {
        whnf_core_lookup_in(pers, st, e)
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1805-1850 whnfCoreLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2899-2921 whnfCoreLoopIn` — `whnf_core_loop` in `whnf`'s loop.
pub fn whnf_core_loop_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    n: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    let mut k: u64 = n;
    let mut cur: EIdx = e.dup2();
    let mut pend: Vec<EIdx> = Vec::new();
    let mut pend_c: Vec<EIdx> = Vec::new();
    loop {
        if k == 0 {
            return fail(CheckError::Internal(code_points(&M_FUEL_WHNF_CORE_LOOP)));
        }
        if whnf_core_stuck_tag(&cur) {
            return store_answer_in(pers, st, &pend, &pend_c, cur);
        }
        match get_app_fn(pers, st, CORE_WALK_FUEL, &cur) {
            Err(er) => return Err(er),
            Ok(h) => {
                let key: bool = whnf_core_key(&h, &cur);
                match whnf_core_lookup_in_at(pers, st, key, &cur) {
                    Err(er) => return Err(er),
                    Ok(Some(r)) => {
                        let none_c: Vec<EIdx> = Vec::new();
                        return store_answer_in(pers, st, &pend, &none_c, r);
                    }
                    Ok(None) => {
                        let safe: bool = whnf_core_cheap_safe(&h, &cur);
                        match whnf_core_step_in(pers, st, mode, eager, lane, fuel, fe, depth, &h, &cur) {
                            Err(er) => return Err(er),
                            Ok(WhnfStep::Done(v)) => {
                                let stb: bool = whnf_core_stores_done(key, &cur, &v);
                                let pend2: Vec<EIdx> = push_key(stb, &cur, pend);
                                let pend_c2: Vec<EIdx> = push_cheap_key(safe, stb, &cur, pend_c);
                                return store_answer_in(pers, st, &pend2, &pend_c2, v);
                            }
                            Ok(WhnfStep::Cont(e2)) => {
                                pend = push_key(key, &cur, pend);
                                pend_c = push_cheap_key(safe, key, &cur, pend_c);
                                cur = e2;
                                k = k - 1;
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: none — con-leche's loop is a `partial_fixpoint` without a budget (its task #684)
/// Lean twin: `proof/ConRon/Arena/Core.lean:2923-2929 whnfLoopFuel` — step budget of
/// the `whnf` reduction loop.  Literal-acceleration and delta steps are
/// *iteration*, not recursion.  Effectively unbounded since con-leche task
/// #330: `2^62`, con-leche's value (exhaustion is an internal error, never an
/// accept; a runaway input is left to an external timeout).
pub const WHNF_LOOP_FUEL: u64 = 4611686018427387904; // 2^62

/// con-leche: ConLeche/Kernel/Core.lean:1109-1127 whnfStep
/// con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2931-2949 whnfStep` — one iteration
/// of the reduction loop: head-normalize, try literal acceleration, unfold one
/// definition.  A literal the acceleration computed is the answer at once
/// (`Done`), as the official kernel's `whnf` returns `reduce_nat`'s value; any
/// other reduct — a `Bool` constructor from `Nat.beq`/`Nat.ble`, which an
/// environment may store as a definition — continues.  **The continuation is
/// returned, not called** (task #119): the cited `k e'` is `Cont(e')`, and
/// `whnf_loop` — a real loop — continues with it.  con-leche makes the same
/// move by folding the step into its loop (`whnfLoopI`) so that its
/// continuation call is the loop's own tail call; a Rust tail call is not a
/// jump, so the port returns the step, as `whnf_core_step` does.
pub fn whnf_step(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, false, depth, e) {
        Err(er) => Err(er),
        Ok(e1) => match reduce_nat(pers, st, mode, eager, lane, fuel, fe, false, depth, &e1) {
            Err(er) => Err(er),
            Ok(Some(e2)) => if e2.tag() == ETAG_LIT {
                Ok(WhnfStep::Done(e2))
            } else {
                Ok(WhnfStep::Cont(e2))
            },
            Ok(None) => match unfold_definition(pers, st, fe, false, &e1) {
                Err(er) => Err(er),
                Ok(Some(e2)) => Ok(WhnfStep::Cont(e2)),
                Ok(None) => Ok(WhnfStep::Done(e1)),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1129-1135 whnfBody
/// con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2951-2960 whnfLoop` — the reduction
/// loop: iterate `whnf_step` on its own step budget, so the whole chain costs
/// one knot level however many steps it takes.  **A real loop** (task #119),
/// for `whnf_core_loop`'s reason: a δ chain of any length runs in constant
/// native stack (con-leche fixture `whnf_delta_loop`).
pub fn whnf_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    n: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    let mut k: u64 = n;
    let mut cur: EIdx = e.dup2();
    loop {
        if k == 0 {
            return fail(CheckError::Internal(code_points(&M_FUEL_WHNF_LOOP)));
        }
        match whnf_step(pers, st, mode, eager, lane, fuel, fe, depth, &cur) {
            Err(er) => return Err(er),
            Ok(WhnfStep::Done(v)) => return Ok(v),
            Ok(WhnfStep::Cont(e2)) => {
                cur = e2;
                k = k - 1;
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1129-1135 whnfBody
/// Lean twin: `proof/ConRon/Arena/Core.lean:2962-2965 whnfBody` — the reduction
/// loop's body: run `whnfLoop` at its own step budget.
pub fn whnf_body(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    whnf_loop(pers, st, mode, eager, lane, fuel, fe, depth, WHNF_LOOP_FUEL, e)
}

/// con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2967-2970 deltaIn` — δ in the loop that looks for loops (an
/// operation's argument can have specialised the first recursor).
pub fn delta_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if has_specs(st) {
        unfold_loop(pers, st, mode, eager, lane, fuel, fe, depth, false, e)
    } else {
        unfold_definition(pers, st, fe, false, e)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2972-2982 whnfStepIn` — one iteration of the reduction loop
/// that looks for loops and runs them specialised.
pub fn whnf_step_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<WhnfStep, CheckError> {
    match knot_whnf_core_in(pers, st, mode, eager, lane, fuel, fe, depth, e) {
        Err(er) => Err(er),
        Ok(e1) => {
            let spd: bool = has_specs(st);
            match reduce_nat(pers, st, mode, eager, lane, fuel, fe, spd, depth, &e1) {
                Err(er) => Err(er),
                Ok(Some(e2)) => {
                    if e2.tag() == ETAG_LIT {
                        Ok(WhnfStep::Done(e2))
                    } else {
                        Ok(WhnfStep::Cont(e2))
                    }
                }
                Ok(None) => match delta_in(pers, st, mode, eager, lane, fuel, fe, depth, &e1) {
                    Err(er) => Err(er),
                    Ok(Some(e2)) => Ok(WhnfStep::Cont(e2)),
                    Ok(None) => Ok(WhnfStep::Done(e1)),
                },
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1914-1932 whnfLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2984-2991 whnfLoopIn` — the reduction loop that runs loops
/// specialised.
pub fn whnf_loop_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    n: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    let mut k: u64 = n;
    let mut cur: EIdx = e.dup2();
    loop {
        if k == 0 {
            return fail(CheckError::Internal(code_points(&M_FUEL_WHNF_LOOP)));
        }
        match whnf_step_in(pers, st, mode, eager, lane, fuel, fe, depth, &cur) {
            Err(er) => return Err(er),
            Ok(WhnfStep::Done(v)) => return Ok(v),
            Ok(WhnfStep::Cont(e2)) => {
                cur = e2;
                k = k - 1;
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1948-1950 whnfBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2993-2995 whnfBodyIn` — in the loop.
pub fn whnf_body_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    whnf_loop_in(pers, st, mode, eager, lane, fuel, fe, depth, WHNF_LOOP_FUEL, e)
}

/// con-leche: ConLeche/Cached/CoreC.lean:2849-2868 whnfInI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2997-3003 whnfInMiss` — `whnf` inside its loop, past the memo: a
/// term that has left the loop before is asked for under the name it had there (`known_as`), which the memo
/// knows.
pub fn whnf_in_miss(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    match known_as(pers, st, e) {
        Err(er) => Err(er),
        Ok(Some(e2)) => knot_whnf_in(pers, st, mode, eager, lane, fuel, fe, depth, &e2),
        Ok(None) => whnf_body_in(pers, st, mode, eager, lane, fuel, fe, depth, e),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1934-1945 whnfRuleLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3005-3015 whnfRuleLoop` — **`whnf`'s loop on a body** that is
/// stored: the rule of a specialised recursor or the value of a marker, reached with any number
/// of further arguments, which the loop cannot see.  Its steps are those that do not depend on them: an
/// operation on literals at the head is left alone (its instance is computed, or unfolded).
pub fn whnf_rule_loop(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    n: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    let mut k: u64 = n;
    let mut cur: EIdx = e.dup2();
    loop {
        if k == 0 {
            return fail(CheckError::Internal(code_points(&M_FUEL_WHNF_LOOP)));
        }
        match knot_whnf_core_in(pers, st, mode, eager, lane, fuel, fe, depth, &cur) {
            Err(er) => return Err(er),
            Ok(e1) => match unfold_loop(pers, st, mode, eager, lane, fuel, fe, depth, true, &e1) {
                Err(er) => return Err(er),
                Ok(None) => return Ok(e1),
                Ok(Some(e2)) => {
                    cur = e2;
                    k = k - 1;
                }
            },
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1934-1945 whnfRuleLoopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3017-3019 whnfRuleBody` — at the loop's budget.
pub fn whnf_rule_body(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    whnf_rule_loop(pers, st, mode, eager, lane, fuel, fe, depth, WHNF_LOOP_FUEL, e)
}

/// con-leche: ConLeche/Cached/CoreC.lean:1952-1961 whnfEnterI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3021-3029 whnfEnter` — the loop's answer for a term from
/// outside: as the loop knows it, if it came from there.
pub fn whnf_enter(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if has_specs(st) {
        let e2: EIdx = enter_loop(st, e);
        match loop_whnf_c_probe(st, &e2) {
            Some(x) => Ok(x),
            None => whnf_body_in(pers, st, mode, eager, lane, fuel, fe, depth, &e2),
        }
    } else {
        whnf_body_in(pers, st, mode, eager, lane, fuel, fe, depth, e)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1960-1971 whnfTopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3031-3038 whnfThrough` — `whnf` through the loop: an answer
/// that is not `whnf`'s is computed again without specialisation; one that is leaves the loop.
pub fn whnf_through(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    match whnf_enter(pers, st, mode, eager, lane, fuel, fe, depth, e) {
        Err(er) => Err(er),
        Ok(w) => {
            if has_specs(st) {
                match is_whnf_answer(pers, st, fe, &w) {
                    Err(er) => Err(er),
                    Ok(true) => unspec(pers, st, &w),
                    Ok(false) => whnf_body(pers, st, mode, eager, lane, fuel, fe, depth, e),
                }
            } else {
                Ok(w)
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1960-1971 whnfTopI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3040-3046 whnfTop` — **`whnf` of a term outside the loop**.  A
/// term with a loose bound variable (none that the checker builds) does not enter the loop, nor
/// does any where the configuration does not evaluate loops partially.
pub fn whnf_top(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if st.pins.loop_partial_eval {
        match is_open(pers, st, e) {
            Err(er) => Err(er),
            Ok(true) => whnf_body(pers, st, mode, eager, lane, fuel, fe, depth, e),
            Ok(false) => whnf_through(pers, st, mode, eager, lane, fuel, fe, depth, e),
        }
    } else {
        whnf_body(pers, st, mode, eager, lane, fuel, fe, depth, e)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:579-586 lookupInM
/// Lean twin: `proof/ConRon/Arena/Core.lean:3048-3054 whnfLookupIn` — the memo of `whnf` inside its loop.
pub fn whnf_lookup_in(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<Option<EIdx>, CheckError> {
    match is_open(pers, st, e) {
        Err(er) => Err(er),
        Ok(true) => Ok(open_whnf_c_probe(st, e)),
        Ok(false) => {
            match loop_whnf_c_probe(st, e) {
                Some(x) => Ok(Some(x)),
                None => {
                    if mentions_spec(pers, st, e) {
                        Ok(None)
                    } else {
                        Ok(whnf_probe(st, e))
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:588-591 storeInM
/// Lean twin: `proof/ConRon/Arena/Core.lean:3056-3058 whnfStoreIn`.
pub fn whnf_store_in(pers: &PersTier, st: &mut AState, e: &EIdx, r: &EIdx) -> Result<(), CheckError> {
    match is_open(pers, st, e) {
        Err(er) => Err(er),
        Ok(true) => {
            open_whnf_c_set(st, e, r);
            Ok(())
        },
        Ok(false) => {
            loop_whnf_c_set(st, e, r);
            Ok(())
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1137-1143 ensureSort
/// Lean twin: `proof/ConRon/Arena/Core.lean:3060-3069 ensureSort` — ensure `e`
/// (the type of some expression) is a sort, returning its level.
pub fn ensure_sort(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<LIdx, CheckError> {
    match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, e) {
        Err(er) => Err(er),
        Ok(w) => if w.tag() == ETAG_SORT {
            match view_sort(pers, st, &w) {
                None => fail_dangling_e(),
                Some(u) => Ok(u),
            }
        } else {
            fail(CheckError::Invalid(code_points(&M_SORT)))
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1145-1159 checkGuardRows
/// con-leche: ConLeche/Cached/CoreC.lean:1980-1992 checkGuardRowsI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3071-3093 checkGuardRows` — **the rows of a
/// projection's guard** (official `infer_proj`'s `is_prop` tests): each row's
/// term, inferred at the io grade at its own depth and head-normalized, has a
/// sort that is zero wherever `guard_sort` is (`Level.zeroWhereZero`, on the
/// levels read back).  The list recursion is an index recursion here.
pub fn check_guard_rows(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    guard_sort: &Level,
    rows: &Vec<(u64, EIdx)>,
    i: usize,
) -> Result<(), CheckError> {
    if i >= rows.len() {
        Ok(())
    } else {
        let d: u64 = rows[i].0;
        let dom: EIdx = rows[i].1.dup2();
        match knot_infer_io(pers, st, mode, eager, lane, fuel, fe, d, &dom) {
            Err(e) => Err(e),
            Ok(t) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, d, &t) {
                Err(e) => Err(e),
                Ok(w) => if w.tag() == ETAG_SORT {
                    match view_sort(pers, st, &w) {
                        None => fail_dangling_e(),
                        Some(u) => match read_level_m(pers, st, &u) {
                            Err(e) => Err(e),
                            Ok(ul) => {
                                if level::zero_where_zero(guard_sort, &ul) {
                                    check_guard_rows(pers, st, mode, eager, lane, fuel, fe, guard_sort, rows, i + 1)
                                } else {
                                    fail(CheckError::Invalid(code_points(&M_PROP)))
                                }
                            }
                        },
                    }
                } else {
                    fail(CheckError::Invalid(code_points(&M_SORT)))
                },
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1161-1177 projGuardSort
/// con-leche: ConLeche/Cached/CoreC.lean:1994-2004 projGuardSortI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3095-3115 projGuardSort` — **the sort a
/// projection's rows answer to**, at this use: `none` where the guard has
/// nothing to ask.  A stored type that ends in a sort answers at once (`Prop`
/// asks for propositions, any other sort nothing); otherwise the sort is
/// walked to at the use's levels (`former_sort_loop`): never zero asks
/// nothing, a sort that may be zero is the guard sort, and no sort at all is a
/// reject.  The level is read back (deviation 4).
pub fn proj_guard_sort(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    cvt: &IConstantVal,
    caps: &IIndCaps,
    us: &LsIdx,
) -> Result<Option<Level>, CheckError> {
    match former_res_sort(pers, st, &cvt.ty) {
        Err(e) => Err(e),
        Ok(Some(s)) => match read_level_m(pers, st, &s) {
            Err(e) => Err(e),
            Ok(sl) => {
                if level::is_always_zero(&sl) {
                    Ok(Some(level::zero()))
                } else {
                    Ok(None)
                }
            }
        },
        Ok(None) => match inst_lp_fast(pers, st, CORE_WALK_FUEL, &cvt.level_params, us, &cvt.ty) {
            Err(e) => Err(e),
            Ok(ty) => {
                match former_sort_loop(pers, st, mode, eager, lane, fuel, fe, 0, caps.nparams + caps.n_idx, &ty) {
                    Err(e) => Err(e),
                    Ok(Some(s)) => match read_level_m(pers, st, &s) {
                        Err(e) => Err(e),
                        Ok(sl) => {
                            if prop_when::is_never(&level::zeroness_of(&sl)) {
                                Ok(None)
                            } else {
                                Ok(Some(sl))
                            }
                        }
                    },
                    Ok(None) => fail(CheckError::Invalid(code_points(&M_PROJ_NO_SORT))),
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1399-1409 openPisAtFvars
/// Lean twin: `proof/ConRon/Arena/Core.lean:3117-3133 openPisAtFvars` —
/// open the first `n` `∀`-binders at fresh free variables `0..n-1` (each
/// fvar's type is the binder domain, instantiated with the earlier fvars).
/// Structural on `n`, so no fuel of its own.
pub fn open_pis_at_fvars(
    pers: &PersTier,
    st: &mut AState,
    n: u64,
    h: &EIdx,
    i: u64,
) -> Result<Option<(Vec<EIdx>, EIdx)>, CheckError> {
    if n == 0 {
        Ok(Some((Vec::new(), h.dup2())))
    } else {
        if h.tag() == ETAG_FORALL_E {
            match view_bind(pers, st, h) {
                None => fail_dangling_e(),
                Some((dom, body)) => match intern_e_fvar(pers, st, i, dom) {
                    Err(e) => Err(e),
                    Ok(fv) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, &body, &fv, 0) {
                        Err(e) => Err(e),
                        Ok(b) => match open_pis_at_fvars(pers, st, n - 1, &b, i + 1) {
                            Err(e) => Err(e),
                            Ok(Some((fvs, e2))) => Ok(Some((cons_eidx(&fv, &fvs), e2))),
                            Ok(None) => Ok(None),
                        },
                    },
                },
            }
        } else {
            Ok(None)
        }
    }
}

/// con-leche: ConLeche/Cached/ExprOpsC.lean:2365-2380 openPisRawGoC
/// Lean twin: `proof/ConRon/Arena/Core.lean:3135-3154 openPisRawGo` — the one-pass
/// opening loop, the residual left raw: `acc` holds the already-created fvars
/// — the list `instantiate_list` takes at cursor 0, in PUSH order on an OWNED
/// vector — and each domain is instantiated by them in one `instantiateList`
/// pass, where `openPisAtFvars` re-instantiates the whole remaining body at
/// every binder.  Returns the fvars, the substitution they make and the raw
/// residual.  The list of fvars RETURNED keeps its cons: it is built on the
/// way out.
pub fn open_pis_raw_go(
    pers: &PersTier,
    st: &mut AState,
    acc: Vec<EIdx>,
    n: u64,
    h: &EIdx,
    i: u64,
) -> Result<Option<(Vec<EIdx>, Vec<EIdx>, EIdx)>, CheckError> {
    if n == 0 {
        Ok(Some((Vec::new(), acc, h.dup2())))
    } else {
        if h.tag() == ETAG_FORALL_E {
            match view_bind(pers, st, h) {
                None => fail_dangling_e(),
                Some((dom, body)) => {
                    match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &dom, &acc, 0) {
                        Err(e) => Err(e),
                        Ok(d) => match intern_e_fvar(pers, st, i, d) {
                            Err(e) => Err(e),
                            Ok(fv) => {
                                let mut acc2: Vec<EIdx> = acc;
                                acc2.push(fv.dup2());
                                match open_pis_raw_go(pers, st, acc2, n - 1, &body, i + 1) {
                                    Err(e) => Err(e),
                                    Ok(Some((fvs, acc3, r))) => {
                                        Ok(Some((cons_eidx(&fv, &fvs), acc3, r)))
                                    }
                                    Ok(None) => Ok(None),
                                }
                            }
                        },
                    }
                },
            }
        } else {
            Ok(None)
        }
    }
}

/// con-leche: ConLeche/Cached/ExprOpsC.lean:2382-2389 openPisAtFvarsGoC
/// con-leche: ConLeche/Cached/ExprOpsC.lean:2391-2399 openPisAtFvarsC
/// Lean twin: `proof/ConRon/Arena/Core.lean:3156-3166 openPisAtFvarsF` — the
/// one-pass `openPisAtFvars`: the raw opening, then the residual in one
/// `instantiateList` pass.  No fallback: instantiating at free variables never
/// makes a binder appear, so where the one pass finds no `∀` the sequential
/// opening finds none either.  **The executed one.**
pub fn open_pis_at_fvars_f(
    pers: &PersTier,
    st: &mut AState,
    n: u64,
    e: &EIdx,
    i: u64,
) -> Result<Option<(Vec<EIdx>, EIdx)>, CheckError> {
    match open_pis_raw_go(pers, st, Vec::new(), n, e, i) {
        Err(err) => Err(err),
        Ok(Some((fvs, acc, r))) => {
            match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &r, &acc, 0) {
                Err(err) => Err(err),
                Ok(b) => Ok(Some((fvs, b))),
            }
        }
        Ok(None) => Ok(None),
    }
}

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: hasLooseBVarB"`, as code points.
pub const M_FUEL_HLB: [u32; 29] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 104, 97, 115, 76,
    111, 111, 115, 101, 66, 86, 97, 114, 66,
];

/// con-leche: none — extraction rule 5 (DESIGN.md's task #97-P4c): a `HashMap::get` match is its own function
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:2065-2111 hasLooseBVarBGo`
/// — the `memo[(h, i)]?` probe of the `hasLooseBVarB` walk.  Inline, Aeneas
/// reports *"Could not match the contexts"* on the joined arms.
pub fn hlb_probe(memo: &HashMap<EIdxNat, bool>, k: &EIdxNat) -> Option<bool> {
    match memo.get(k) {
        Some(r) => Some(*r),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/ExprOpsC.lean:1716-1783 hasLooseBVarBXP
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:2058-2063 hasLooseBVarBIns`
/// — record one answer for `(e, i)` in the memo the walk hands back.
pub fn has_loose_bvar_b_ins(
    e: &EIdx,
    i: u64,
    r: (bool, HashMap<EIdxNat, bool>),
) -> (bool, HashMap<EIdxNat, bool>) {
    let mut memo: HashMap<EIdxNat, bool> = r.1;
    memo.insert(eidx_nat_key(e, i), r.0);
    (r.0, memo)
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1411-1424 Expr.hasLooseBVar
/// con-leche: ConLeche/Kernel/CoreDefs.lean:1426-1444 Expr.hasLooseBVarB
/// con-leche: ConLeche/Cached/ExprOpsC.lean:1716-1783 hasLooseBVarBXP
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:2065-2111 hasLooseBVarBGo`
/// — does `bvar i` occur loose in `e`?  The packed-bound cutoff (`bvarB ≤ i`)
/// and a per-call memo, as the cached walk has them: the cutoff stops the walk
/// where the variable CANNOT occur, the memo shares a shared node's answer
/// across the paths that reach it.  The memo is keyed by the node AND the
/// index, because the index shifts under binders.
pub fn has_loose_bvar_b_go(
    pers: &PersTier,
    st: &mut AState,
    memo: HashMap<EIdxNat, bool>,
    i: u64,
    fuel: u64,
    h: &EIdx,
) -> Result<(bool, HashMap<EIdxNat, bool>), CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_HLB)))
    } else {
        match expr_ops::bvar_b(pers, st, fuel - 1, h) {
            Err(e) => Err(e),
            Ok(bb) => {
                if bb <= i {
                    Ok((false, memo))
                } else {
                    match view(pers, st, h) {
                        Err(e) => Err(e),
                        Ok(ENodeView::BVar(j)) => Ok((i == j, memo)),
                        Ok(ENodeView::FVar(_, _)) => Ok((false, memo)),
                        Ok(ENodeView::Sort(_)) => Ok((false, memo)),
                        Ok(ENodeView::Const(_, _)) => Ok((false, memo)),
                        Ok(ENodeView::Lit(_)) => Ok((false, memo)),
                        Ok(v) => {
                            let k: EIdxNat = eidx_nat_key(h, i);
                            match hlb_probe(&memo, &k) {
                                Some(r) => Ok((r, memo)),
                                None => match has_loose_bvar_b_node(pers, st, memo, i, fuel - 1, v) {
                                    Err(e) => Err(e),
                                    Ok(r) => Ok(has_loose_bvar_b_ins(h, i, r)),
                                },
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/ExprOpsC.lean:1716-1783 hasLooseBVarBXP
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:2065-2111 hasLooseBVarBGo`
/// — the walk's compound arms, split off so that the `view`'s loans are dead
/// at the memo's join (task #97-P4c's extraction rule 5, and P4a's second).
pub fn has_loose_bvar_b_node(
    pers: &PersTier,
    st: &mut AState,
    memo: HashMap<EIdxNat, bool>,
    i: u64,
    fuel: u64,
    v: ENodeView,
) -> Result<(bool, HashMap<EIdxNat, bool>), CheckError> {
    match v {
        ENodeView::App(f, a) => match has_loose_bvar_b_go(pers, st, memo, i, fuel, &f) {
            Err(e) => Err(e),
            Ok((true, m)) => Ok((true, m)),
            Ok((false, m)) => has_loose_bvar_b_go(pers, st, m, i, fuel, &a),
        },
        ENodeView::Lam(ty, b) => match has_loose_bvar_b_go(pers, st, memo, i, fuel, &ty) {
            Err(e) => Err(e),
            Ok((true, m)) => Ok((true, m)),
            Ok((false, m)) => has_loose_bvar_b_go(pers, st, m, i + 1, fuel, &b),
        },
        ENodeView::ForallE(ty, b) => match has_loose_bvar_b_go(pers, st, memo, i, fuel, &ty) {
            Err(e) => Err(e),
            Ok((true, m)) => Ok((true, m)),
            Ok((false, m)) => has_loose_bvar_b_go(pers, st, m, i + 1, fuel, &b),
        },
        ENodeView::LetE(t, val, b) => match has_loose_bvar_b_go(pers, st, memo, i, fuel, &t) {
            Err(e) => Err(e),
            Ok((true, m)) => Ok((true, m)),
            Ok((false, m)) => match has_loose_bvar_b_go(pers, st, m, i, fuel, &val) {
                Err(e) => Err(e),
                Ok((true, m2)) => Ok((true, m2)),
                Ok((false, m2)) => has_loose_bvar_b_go(pers, st, m2, i + 1, fuel, &b),
            },
        },
        ENodeView::Proj(_, _, sub) => has_loose_bvar_b_go(pers, st, memo, i, fuel, &sub),
        _ => Ok((false, memo)),
    }
}

/// con-leche: ConLeche/Cached/ExprOpsC.lean:1785-1789 hasLooseBVarBC
/// Lean twin: `proof/ConRon/Arena/CoreDefs.lean:2113-2116 hasLooseBVarBFast`
/// — the executed `hasLooseBVarB` (one memoized DAG walk).
pub fn has_loose_bvar_b_fast(
    pers: &PersTier,
    st: &mut AState,
    i: u64,
    e: &EIdx,
) -> Result<bool, CheckError>  {
    match has_loose_bvar_b_go(pers, st, HashMap::new(), i, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(r) => Ok(r.0),
    }
}

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `"fuel exhausted: hasLooseBVarIn"`, as code points.
pub const M_FUEL_HLBI: [u32; 30] = [
    102, 117, 101, 108, 32, 101, 120, 104, 97, 117, 115, 116, 101, 100, 58, 32, 104, 97, 115, 76,
    111, 111, 115, 101, 66, 86, 97, 114, 73, 110,
];

/// con-leche: ConLeche/Cached/ExprOpsC.lean:1800-1813 hasLooseBVarInP
/// con-leche: ConLeche/Cached/ExprOpsC.lean:1829-1882 hasLooseBVarInXP
/// Lean twin: `proof/ConRon/Arena/Core.lean:3168-3213 hasLooseBVarInGo` — does a loose
/// bound variable of index `d ..< d + w` occur in `e`?  Read only: no node is
/// built.  The packed-bound cutoff (`bvarB ≤ d`: no loose variable at or above
/// `d`) at every node; under a binder the window moves up by one.  The memo is
/// `has_loose_bvar_b_go`'s, keyed by the node and the window's base (`w` is
/// fixed for the walk).
pub fn has_loose_bvar_in_go(
    pers: &PersTier,
    st: &mut AState,
    memo: HashMap<EIdxNat, bool>,
    w: u64,
    d: u64,
    fuel: u64,
    h: &EIdx,
) -> Result<(bool, HashMap<EIdxNat, bool>), CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_HLBI)))
    } else {
        match expr_ops::bvar_b(pers, st, fuel - 1, h) {
            Err(e) => Err(e),
            Ok(bb) => {
                if bb <= d {
                    Ok((false, memo))
                } else {
                    match view(pers, st, h) {
                        Err(e) => Err(e),
                        Ok(ENodeView::BVar(j)) => Ok((d <= j && j - d < w, memo)),
                        Ok(ENodeView::FVar(_, _)) => Ok((false, memo)),
                        Ok(ENodeView::Sort(_)) => Ok((false, memo)),
                        Ok(ENodeView::Const(_, _)) => Ok((false, memo)),
                        Ok(ENodeView::Lit(_)) => Ok((false, memo)),
                        Ok(v) => {
                            let k: EIdxNat = eidx_nat_key(h, d);
                            match hlb_probe(&memo, &k) {
                                Some(r) => Ok((r, memo)),
                                None => match has_loose_bvar_in_node(pers, st, memo, w, d, fuel - 1, v) {
                                    Err(e) => Err(e),
                                    Ok(r) => Ok(has_loose_bvar_b_ins(h, d, r)),
                                },
                            }
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/ExprOpsC.lean:1829-1882 hasLooseBVarInXP
/// Lean twin: `proof/ConRon/Arena/Core.lean:3168-3213 hasLooseBVarInGo` — the walk's
/// compound arms, split off so that the `view`'s loans are dead at the memo's
/// join (extraction rule 5).
pub fn has_loose_bvar_in_node(
    pers: &PersTier,
    st: &mut AState,
    memo: HashMap<EIdxNat, bool>,
    w: u64,
    d: u64,
    fuel: u64,
    v: ENodeView,
) -> Result<(bool, HashMap<EIdxNat, bool>), CheckError> {
    match v {
        ENodeView::App(f, a) => match has_loose_bvar_in_go(pers, st, memo, w, d, fuel, &f) {
            Err(e) => Err(e),
            Ok((true, m)) => Ok((true, m)),
            Ok((false, m)) => has_loose_bvar_in_go(pers, st, m, w, d, fuel, &a),
        },
        ENodeView::Lam(ty, b) => match has_loose_bvar_in_go(pers, st, memo, w, d, fuel, &ty) {
            Err(e) => Err(e),
            Ok((true, m)) => Ok((true, m)),
            Ok((false, m)) => has_loose_bvar_in_go(pers, st, m, w, d + 1, fuel, &b),
        },
        ENodeView::ForallE(ty, b) => match has_loose_bvar_in_go(pers, st, memo, w, d, fuel, &ty) {
            Err(e) => Err(e),
            Ok((true, m)) => Ok((true, m)),
            Ok((false, m)) => has_loose_bvar_in_go(pers, st, m, w, d + 1, fuel, &b),
        },
        ENodeView::LetE(t, val, b) => match has_loose_bvar_in_go(pers, st, memo, w, d, fuel, &t) {
            Err(e) => Err(e),
            Ok((true, m)) => Ok((true, m)),
            Ok((false, m)) => match has_loose_bvar_in_go(pers, st, m, w, d, fuel, &val) {
                Err(e) => Err(e),
                Ok((true, m2)) => Ok((true, m2)),
                Ok((false, m2)) => has_loose_bvar_in_go(pers, st, m2, w, d + 1, fuel, &b),
            },
        },
        ENodeView::Proj(_, _, sub) => has_loose_bvar_in_go(pers, st, memo, w, d, fuel, &sub),
        _ => Ok((false, memo)),
    }
}

/// con-leche: ConLeche/Cached/ExprOpsC.lean:1884-1888 hasLooseBVarInC
/// Lean twin: `proof/ConRon/Arena/Core.lean:3215-3219 hasLooseBVarIn` — the window
/// query (one memoized DAG walk); an empty window asks nothing.
pub fn has_loose_bvar_in(
    pers: &PersTier,
    st: &mut AState,
    d: u64,
    w: u64,
    e: &EIdx,
) -> Result<bool, CheckError> {
    if w == 0 {
        Ok(false)
    } else {
        let memo: HashMap<EIdxNat, bool> = crate::arena::core_state::take_walk_memo(&mut st.memos.hlbi_c);
        match has_loose_bvar_in_go(pers, st, memo, w, d, CORE_WALK_FUEL, e) {
            Err(er) => Err(er),
            Ok(r) => {
                st.memos.hlbi_c = r.1;
                Ok(r.0)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1446-1453 structUsedLater
/// con-leche: ConLeche/Cached/IndPositivity.lean:280-284 structUsedLaterC
/// Lean twin: `proof/ConRon/Arena/Core.lean:3221-3227 structUsedLater`
/// — **field `j` is used by a later field**, the official `infer_proj`'s
/// `has_loose_bvars(binding_body(r))` at step `j`.
pub fn struct_used_later(
    pers: &PersTier,
    st: &mut AState,
    cty: &EIdx,
    n_p: u64,
    j: u64,
) -> Result<bool, CheckError> {
    match expr_ops::strip_pis(pers, st, n_p + j + 1, cty) {
        Err(e) => Err(e),
        Ok(Some(q)) => has_loose_bvar_b_fast(pers, st, 0, &q.1),
        Ok(None) => Ok(false),
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1455-1473 projGuardRowsGo
/// con-leche: ConLeche/Cached/ExprOpsC.lean:2450-2461 projGuardRowsGoC
/// Lean twin: `proof/ConRon/Arena/Core.lean:3230-3254 projGuardRowsGo` — **the rows of
/// a projection's guard: the field loop of the official `infer_proj`.**  `h`
/// is the constructor telescope with its parameters and every field before
/// the current one opened, the current field's variable at depth `d`; `k`
/// fields remain before the projected one.  A field the rest of the telescope
/// uses is a row (its domain at depth `d`) and is opened at its variable; one
/// it does not use is stepped over.  The projected field's domain is the last
/// row.  `None` where the telescope binds too few fields.  The cited list is
/// built front to back, here as an accumulator in push order.
pub fn proj_guard_rows_go(
    pers: &PersTier,
    st: &mut AState,
    k: u64,
    d: u64,
    h: &EIdx,
    out: Vec<(u64, EIdx)>,
) -> Result<Option<Vec<(u64, EIdx)>>, CheckError> {
    if h.tag() == ETAG_FORALL_E {
        match view_bind(pers, st, h) {
            None => fail_dangling_e(),
            Some((dom, body)) => {
                if k == 0 {
                    let mut out2: Vec<(u64, EIdx)> = out;
                    out2.push((d, dom));
                    Ok(Some(out2))
                } else {
                    match has_loose_bvar_b_fast(pers, st, 0, &body) {
                        Err(e) => Err(e),
                        Ok(false) => proj_guard_rows_go(pers, st, k - 1, d + 1, &body, out),
                        Ok(true) => match intern_e_fvar(pers, st, d, dom.dup2()) {
                            Err(e) => Err(e),
                            Ok(fv) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, &body, &fv, 0) {
                                Err(e) => Err(e),
                                Ok(b2) => {
                                    let mut out2: Vec<(u64, EIdx)> = out;
                                    out2.push((d, dom));
                                    proj_guard_rows_go(pers, st, k - 1, d + 1, &b2, out2)
                                }
                            },
                        },
                    }
                }
            }
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Cached/ExprOpsC.lean:2463-2475 projGuardFastC
/// Lean twin: `proof/ConRon/Arena/Core.lean:3256-3275 projGuardFast` — **the
/// projection guard's fast case**, on the RAW field telescope (the parameters
/// not substituted): `Some` the projected field's raw domain where no field's
/// type up to the projected one, and nothing after it, mentions a field before
/// it — then no earlier field is used and the projected field's domain is the
/// one row.  `None` otherwise, and where the telescope binds too few fields.
/// `j` counts the fields passed; every query is the read-only window query
/// `has_loose_bvar_in` over the fields, the parameters above it.
pub fn proj_guard_fast(
    pers: &PersTier,
    st: &mut AState,
    k: u64,
    j: u64,
    h: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    if h.tag() == ETAG_FORALL_E {
        match view_bind(pers, st, h) {
            None => fail_dangling_e(),
            Some((dom, body)) => {
                if k == 0 {
                    match has_loose_bvar_in(pers, st, 0, j, h) {
                        Err(e) => Err(e),
                        Ok(true) => Ok(None),
                        Ok(false) => Ok(Some(dom)),
                    }
                } else {
                    match has_loose_bvar_in(pers, st, 0, j, &dom) {
                        Err(e) => Err(e),
                        Ok(true) => Ok(None),
                        Ok(false) => proj_guard_fast(pers, st, k - 1, j + 1, &body),
                    }
                }
            }
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Kernel/CoreDefs.lean:1475-1493 projGuardRows
/// con-leche: ConLeche/Cached/ExprOpsC.lean:2477-2492 projGuardRowsC
/// con-leche: ConLeche/Cached/CoreC.lean:2006-2017 checkProjRowsI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3290-3313 projGuardRows` — **what a `.proj`
/// use on a structure that may be a proposition must show**: the domains, at
/// the use's level instantiation and at the constructor telescope's own
/// variables, that must be propositions.  `None` where the stored constructor
/// does not bind what the entry says.  The executed shape is the cached
/// twin's: the constructor's type at the use's levels through the
/// per-declaration memo (`const_ty_at`), its parameters opened with the
/// residual left raw (`open_pis_raw_go`).  Where no field before the
/// projected one is mentioned after it (`proj_guard_fast`), the one row is the
/// projected field's domain, its parameters substituted — the rest of the
/// telescope is read, not rebuilt.  Otherwise the residual is substituted and
/// its fields stepped (`proj_guard_rows_go`).
pub fn proj_guard_rows(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    entry: &IProjEntry,
    us: &LsIdx,
) -> Result<Option<Vec<(u64, EIdx)>>, CheckError> {
    match env::ifenv_find(pers, fe, &entry.ctor) {
        Some(ci) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(ci);
            match const_ty_at(pers, st, &cv, us) {
                Err(e) => Err(e),
                Ok(cty) => match open_pis_raw_go(pers, st, Vec::new(), entry.num_params, &cty, 0) {
                    Err(e) => Err(e),
                    Ok(Some((_, acc, r))) => proj_guard_rows_at(pers, st, entry, &acc, &r),
                    Ok(None) => Ok(None),
                },
            }
        }
        None => Ok(None),
    }
}

/// con-leche: ConLeche/Cached/ExprOpsC.lean:2477-2492 projGuardRowsC
/// Lean twin: `proof/ConRon/Arena/Core.lean:3277-3288 projGuardRowsAt` — the rows past
/// the parameters' raw opening: the fast case, else the substituted residual
/// stepped.
pub fn proj_guard_rows_at(
    pers: &PersTier,
    st: &mut AState,
    entry: &IProjEntry,
    acc: &Vec<EIdx>,
    r: &EIdx,
) -> Result<Option<Vec<(u64, EIdx)>>, CheckError> {
    match proj_guard_fast(pers, st, entry.idx, 0, r) {
        Err(e) => Err(e),
        Ok(Some(dom)) => match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &dom, acc, entry.idx) {
            Err(e) => Err(e),
            Ok(d) => {
                let mut out: Vec<(u64, EIdx)> = Vec::new();
                out.push((entry.num_params + entry.idx, d));
                Ok(Some(out))
            }
        },
        Ok(None) => match instantiate_list_fast(pers, st, CORE_WALK_FUEL, r, acc, 0) {
            Err(e) => Err(e),
            Ok(r2) => proj_guard_rows_go(pers, st, entry.idx, entry.num_params, &r2, Vec::new()),
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1179-1192 checkProjGuard
/// con-leche: ConLeche/Cached/CoreC.lean:2019-2031 checkProjGuardI
/// con-leche: ConLeche/Cached/CoreC.lean:2006-2017 checkProjRowsI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3315-3332 checkProjGuard` — **the official
/// `infer_proj` restriction** at this use (con-leche task #480), computed
/// here from the stored structure and constructor types; nothing about it is
/// stored.  The rows are inferred at the io grade in every body, as official's
/// `infer_type` inside `is_prop`.
pub fn check_proj_guard(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    entry: &IProjEntry,
    us: &LsIdx,
) -> Result<(), CheckError> {
    match env::ifenv_find(pers, fe, &entry.struct_name) {
        Some(IConstantInfo::IndInfo(cvt0, caps0)) => {
            let cvt: IConstantVal = env::i_constant_val_dup(cvt0);
            let caps: IIndCaps = env::i_ind_caps_dup(caps0);
            match proj_guard_sort(pers, st, mode, eager, lane, fuel, fe, &cvt, &caps, us) {
                Err(e) => Err(e),
                Ok(None) => Ok(()),
                Ok(Some(gs)) => match proj_guard_rows(pers, st, fe, entry, us) {
                    Err(e) => Err(e),
                    Ok(Some(rows)) => check_guard_rows(pers, st, mode, eager, lane, fuel, fe, &gs, &rows, 0),
                    Ok(None) => fail(CheckError::Invalid(code_points(&M_PROP))),
                },
            }
        }
        Some(_) => fail(CheckError::Invalid(code_points(&M_PROP))),
        None => fail(CheckError::Invalid(code_points(&M_PROP))),
    }
}

// ---------------------------------------------------------------------------
// Inference (`Core.lean:1057-1268`)
//
// `inferBody` (the full grade) and `inferBodyIO` (official's `infer_only`)
// differ at four clauses since con-leche's task #342: the application's
// per-argument check, the λ's domain-sort run, the ∀/λ telescope loops (the
// io grade's binder clauses are chained) and the `let` (the full grade runs
// official's `infer_let` triple, the io grade infers the body at its value);
// the other six agree verbatim, the projection's included (`inferBodyIOI`'s
// `| _ => inferBodyI r fe depth e` at the io view).  The twin writes both
// out in full, as con-leche does; the port spells each shared clause once
// and calls it from both, the projection with the `io` flag that is the io
// view.
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// Lean twin: `proof/ConRon/Arena/Core.lean:3334-3340 inferLamResult` — the λ
/// clause's result, `.forallE ty (bt.abstract1 depth)`.
pub fn infer_lam_result(
    pers: &PersTier,
    st: &mut AState,
    ty: &EIdx,
    bt: &EIdx,
    depth: u64,
) -> Result<EIdx, CheckError> {
    match abstract1_fast(pers, st, CORE_WALK_FUEL, bt, depth, 0) {
        Err(e) => Err(e),
        Ok(ab) => intern_e_forall_e(pers, st, ty.dup2(), ab),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody`
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO`
/// The `.sort` clause, which both bodies write identically.
pub fn infer_sort(pers: &PersTier, st: &mut AState, u: &LIdx) -> Result<EIdx, CheckError> {
    match intern_l_node(pers, st, LNodeView::Succ(u.dup2())) {
        Err(e) => Err(e),
        Ok(su) => intern_e_sort(pers, st, su),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody`
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO`
/// The `.fvar` clause — the scope check at the leaf of a traversal that
/// happens anyway — which both bodies write identically.
pub fn infer_fvar(idx: u64, ty: &EIdx, depth: u64) -> Result<EIdx, CheckError> {
    if idx < depth {
        Ok(ty.dup2())
    } else {
        fail(CheckError::Invalid(code_points(&M_FVAR)))
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody`
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO`
/// The `.const` clause, which both bodies write identically: the stored type
/// read through `constTyAt`, so a constant inferred twice at the same levels
/// pays the level substitution once.
pub fn infer_const(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    n: &NIdx,
    us: &LsIdx,
) -> Result<EIdx, CheckError> {
    match env::ifenv_find(pers, fe, n) {
        None => match unknown_const_error(st, n) {
            Err(e) => Err(e),
            Ok(err) => fail(err),
        },
        Some(ci) => {
            let cv: IConstantVal = env::i_constant_info_to_constant_val(ci);
            match view_ls_len(pers, st, us) {
                None => fail_dangling_ls(),
                Some(usl) => {
                    if usl != cv.level_params.len() {
                        fail(CheckError::Invalid(code_points(&M_LEVELS)))
                    } else {
                        const_ty_at(pers, st, &cv, us)
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody`
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO`
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// The `.lit (.natVal n)` clause, which both bodies write identically: a
/// numeral entering the checker is bounded by the run's maximum `Nat` size
/// (the cited cached clause, official `infer_lit`).
pub fn infer_lit_nat(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    n: &Nat,
) -> Result<EIdx, CheckError>  {
    if fe.nat_lit {
        if nat_size_refused(st, n) {
            fail(CheckError::Invalid(code_points(&M_NAT_NUMERAL_TOO_BIG)))
        } else {
            match pin_nat(st) {
                Err(e) => Err(e),
                Ok(nn) => const_e(pers, st, &nn),
            }
        }
    } else {
        fail(CheckError::Invalid(code_points(&M_NAT)))
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody`
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO`
/// The `.lit (.strVal _)` clause, which both bodies write identically: `String`
/// where the literal's constants are stored and `String` is the structure it is
/// a value of (`str_table_ok`), else a decline.
pub fn infer_lit_str(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<EIdx, CheckError>  {
    let ok: Result<bool, CheckError> = if fe.str_lit {
        str_table_ok(pers, st, fe)
    } else {
        Ok(false)
    };
    match ok {
        Err(e) => Err(e),
        Ok(true) => match pin_string(st) {
            Err(e) => Err(e),
            Ok(sn) => const_e(pers, st, &sn),
        },
        Ok(false) => fail(CheckError::NotImplemented(code_points(&M_STR))),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// The `.lit (.byteArrayVal _)` clause (lean4#16917), which both bodies write
/// identically: `ByteArray` where the literal's constants are stored
/// (`byte_lit_stored_by`) and `ByteArray` is the structure its projection reads
/// (`byte_table_ok`), else a decline.
pub fn infer_lit_bytes(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
) -> Result<EIdx, CheckError>  {
    let ok: Result<bool, CheckError> = if env::byte_lit_stored_by(pers, fe) {
        byte_table_ok(pers, st, fe)
    } else {
        Ok(false)
    };
    match ok {
        Err(e) => Err(e),
        Ok(true) => match pin_byte_array(st) {
            Err(e) => Err(e),
            Ok(bn) => const_e(pers, st, &bn),
        },
        Ok(false) => fail(CheckError::NotImplemented(code_points(&M_BYTES))),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody` — the full
/// body's `.forallE` clause: the domain's sort, then the binder-telescope loop
/// (`infer_pis`), which infers the codomain sort and folds `imax` outward.
pub fn infer_forall(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty: &EIdx,
    body: &EIdx,
) -> Result<EIdx, CheckError> {
    match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, ty) {
        Err(e) => Err(e),
        Ok(tty) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tty) {
            Err(e) => Err(e),
            Ok(w) => if w.tag() == ETAG_SORT {
                // Binder-telescope loop (con-leche's task #72, `inferBodyI`'s
                // `.forallE` case): the first binder is peeled here, which is
                // why `infer_pis` starts at `k = 1` with one free variable and
                // a one-entry stack.
                match view_sort(pers, st, &w) {
                    None => fail_dangling_e(),
                    Some(u) => match intern_e_fvar(pers, st, depth, ty.dup2()) {
                        Err(e) => Err(e),
                        Ok(fv) => {
                            let mut fvs: Vec<EIdx> = Vec::new();
                            fvs.push(fv);
                            let mut stk: Vec<LIdx> = Vec::new();
                            stk.push(u);
                            infer_pis(
                                pers, st, mode, eager, lane, fuel, fe, depth, PEEL_FUEL, body, 1,
                                fvs, stk,
                            )
                        }
                    },
                }
            } else {
                fail(CheckError::Invalid(code_points(&M_SORT)))
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3584-3618 inferProj` — the `.proj`
/// clause, shared by both bodies (`inferBodyIOI` dispatches it to
/// `inferBodyI` at `io := true`, which is the `io` flag here): the subject's
/// type head-normalized, its head a constant with a projection-table entry at
/// field `i`; without one, official's `infer_proj` verdict
/// (`proj_miss_error`); a head that is no constant rejects.
pub fn infer_proj(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    io: bool,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    sn: &NIdx,
    i: u64,
    pe: &EIdx,
) -> Result<EIdx, CheckError> {
    match knot_infer_at(pers, st, mode, eager, lane, io, fuel, fe, depth, pe) {
        Err(e) => Err(e),
        Ok(tp) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tp) {
            Err(e) => Err(e),
            Ok(te) => match get_app_fn(pers, st, CORE_WALK_FUEL, &te) {
                Err(e) => Err(e),
                Ok(hd) => if hd.tag() == ETAG_CONST {
                    match view_const(pers, st, &hd) {
                        None => fail_dangling_e(),
                        Some((t, us)) => {
                            match env::ifenv_find_proj(pers, fe, &t, i) {
                                Some(entry) => infer_proj_at(
                                    pers, st, mode, eager, lane, fuel, fe, &te, sn, pe, &t, &us,
                                    &entry,
                                ),
                                None => infer_proj_miss(pers, st, fe, &te, &t, sn, i),
                            }
                        },
                    }
                } else {
                    fail(CheckError::Invalid(code_points(&M_INVALID_PROJ)))
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3584-3618 inferProj` — the
/// `.proj` clause with no table entry at field `i`: `projMissError` at the
/// table's presence and the subject type's argument count.
pub fn infer_proj_miss(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    te: &EIdx,
    t: &NIdx,
    sn: &NIdx,
    i: u64,
) -> Result<EIdx, CheckError> {
    let has_table: bool = env::ifenv_find_table(pers, fe, t).is_some();
    match get_app_args(pers, st, CORE_WALK_FUEL, te) {
        Err(e) => Err(e),
        Ok(targs) => fail(proj_miss_error(pers, fe, has_table, t, sn, i, targs.len() as u64)),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody` — the `.proj`
/// clause's body, once the entry has been found: the node must name the
/// subject type's head (official `infer_proj`, con-leche's TASK #271) at the
/// entry's parameter count — two rejects that the annotate pass used to make
/// and inference makes since con-leche task #342 L-CK — then the levels, the
/// projection's guard at this use (`check_proj_guard`) and the instantiated
/// body.
pub fn infer_proj_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    te: &EIdx,
    sn: &NIdx,
    pe: &EIdx,
    t: &NIdx,
    us: &LsIdx,
    entry: &IProjEntry,
) -> Result<EIdx, CheckError> {
    match get_app_args(pers, st, CORE_WALK_FUEL, te) {
        Err(e) => Err(e),
        Ok(targs) => {
            if !t.eq2(sn) {
                fail(CheckError::Invalid(code_points(&M_OTHER_STRUCT)))
            } else if targs.len() as u64 != entry.num_params {
                fail(CheckError::Invalid(code_points(&M_PARAMS)))
            } else {
                match view_ls_len(pers, st, us) {
                    None => fail_dangling_ls(),
                    Some(usl) => {
                        if usl == entry.level_params.len() {
                            match check_proj_guard(pers, st, mode, eager, lane, fuel, fe, entry, us) {
                                Err(e) => Err(e),
                                Ok(()) => proj_entry_type_at(pers, st, entry, us, &targs, pe),
                            }
                        } else {
                            fail(CheckError::NotImplemented(code_points(&M_NOENTRY)))
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody` — the full
/// body's λ clause: the domain's sort is run (unlike the io grade's), then the
/// binder-telescope loop (`infer_lams`).
pub fn infer_lam(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty: &EIdx,
    body: &EIdx,
) -> Result<EIdx, CheckError> {
    match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, ty) {
        Err(e) => Err(e),
        Ok(tty) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tty) {
            Err(e) => Err(e),
            Ok(w) => if w.tag() == ETAG_SORT {
                // Binder-telescope loop (con-leche's task #72): the first binder
                // is peeled here, which is why `infer_lams` starts at `k = 1`
                // with one free variable and a one-entry stack.  The domain's
                // sort itself is not read: the `.lam` case wants only that the
                // type's whnf IS a sort, which the handle's own tag says.
                match intern_e_fvar(pers, st, depth, ty.dup2()) {
                    Err(e) => Err(e),
                    Ok(fv) => {
                        let mut fvs: Vec<EIdx> = Vec::new();
                        fvs.push(fv);
                        let mut stk: Vec<EIdx> = Vec::new();
                        stk.push(ty.dup2());
                        infer_lams(
                            pers, st, mode, eager, lane, fuel, fe, depth, PEEL_FUEL, body, 1, fvs,
                            stk,
                        )
                    }
                }
            } else {
                fail(CheckError::Invalid(code_points(&M_SORT)))
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// con-leche: ConLeche/Cached/CoreC.lean:2238-2287 inferBodyIOI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO` — the io
/// body's λ clause, chained: no domain-sort run (official's `infer_lambda` at
/// `infer_only`), the binder opened at a fresh free variable, the body's type
/// inferred through this lane (`io`, the knot's `ioView`), and the result.
pub fn infer_lam_open(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty: &EIdx,
    body: &EIdx,
    io: bool,
) -> Result<EIdx, CheckError> {
    match intern_e_fvar(pers, st, depth, ty.dup2()) {
        Err(e) => Err(e),
        Ok(fv) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, body, &fv, 0) {
            Err(e) => Err(e),
            Ok(ob) => match knot_infer_at(pers, st, mode, eager, lane, io, fuel, fe, depth + 1, &ob) {
                Err(e) => Err(e),
                Ok(bt) => infer_lam_result(pers, st, ty, &bt, depth),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody` — the full
/// body's `let` clause, official's `infer_let` (con-leche task #342 S0): the
/// `let`'s type is a type, the value's type matches it, then the body with the
/// value substituted — the ζ reduct, as Lean's kernel infers it.
pub fn infer_let(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty: &EIdx,
    v: &EIdx,
    b: &EIdx,
) -> Result<EIdx, CheckError> {
    match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, ty) {
        Err(e) => Err(e),
        Ok(tty) => match ensure_sort(pers, st, mode, eager, lane, fuel, fe, depth, &tty) {
            Err(e) => Err(e),
            Ok(_) => match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, v) {
                Err(e) => Err(e),
                Ok(tv) => match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &tv, ty) {
                    Err(e) => Err(e),
                    Ok(false) => fail(CheckError::Invalid(code_points(&M_LET_VALUE))),
                    Ok(true) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, b, v, 0) {
                        Err(e) => Err(e),
                        Ok(ob) => knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, &ob),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// con-leche: ConLeche/Cached/CoreC.lean:2238-2287 inferBodyIOI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO` — the io
/// body's `let` clause, official's `infer_let` at `infer_only` (con-leche task
/// #342 R-C): the body at its value, no check of the type or the value.
pub fn infer_let_io(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    io: bool,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    v: &EIdx,
    b: &EIdx,
) -> Result<EIdx, CheckError> {
    match instantiate1_fast(pers, st, CORE_WALK_FUEL, b, v, 0) {
        Err(e) => Err(e),
        Ok(ob) => knot_infer_at(pers, st, mode, eager, lane, io, fuel, fe, depth, &ob),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1194-1200 defeqArg
/// con-leche: ConLeche/Cached/CoreC.lean:1857-1860 defeqArgI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3505-3511 defeqArg` — **the argument check
/// of a full-grade application** (official `infer_app`): the type of an
/// `eagerReduce _ _` argument is compared with the domain in the eager tower
/// (`knot_defeq_e`), every other argument's in the knot's own.
pub fn defeq_arg(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    ta: &EIdx,
    ty: &EIdx,
) -> Result<bool, CheckError> {
    match is_eager_reduce(pers, st, a) {
        Err(e) => Err(e),
        Ok(true) => knot_defeq_e(pers, st, mode, eager, lane, fuel, fe, depth, ta, ty),
        Ok(false) => knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, ta, ty),
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1862-1891 inferSpineI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3513-3542 inferSpine` — the cached
/// tier's application-inference spine loop, the EXECUTED checker's own `.app`
/// clause.
///
/// **The batched instantiation lever** (task #97-P6-9), the telescope half.
/// This walks the RAW telescope structurally with the arguments accumulated in
/// `acc` (the list `instantiate_list` takes at cursor 0, in PUSH order on an
/// OWNED vector — task #97-P6-15) and substitutes each domain, and the
/// residual, in ONE walk.  con-leche proves the identification with the
/// spec-shaped clause (`ConLeche/Verify/BetaSpine.lean`, `inferSpine_sound`).
///
/// The non-`forallE` arm is the twin's: substitute, `whnf`, and restart the
/// accumulator.  Every argument is checked against its domain, at the full
/// grade.  It is the cited `inferSpineI` at `io := false`: the io
/// body's `.app` clause is `infer_spine_io`.
pub fn infer_spine(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty: &EIdx,
    acc: Vec<EIdx>,
    args: &Vec<EIdx>,
    i: usize,
) -> Result<EIdx, CheckError> {
    if i >= args.len() {
        instantiate_list_fast(pers, st, CORE_WALK_FUEL, ty, &acc, 0)
    } else {
        let a: EIdx = args[i].dup2();
        if ty.tag() == ETAG_FORALL_E {
            match view_bind(pers, st, ty) {
                None => fail_dangling_e(),
                Some((dom, body)) => {
                    match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &dom, &acc, 0) {
                        Err(e) => Err(e),
                        Ok(dom2) => {
                            match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, &a) {
                                Err(e) => Err(e),
                                Ok(ta) => match defeq_arg(
                                    pers, st, mode, eager, lane, fuel, fe, depth, &a, &ta, &dom2,
                                ) {
                                    Err(e) => Err(e),
                                    Ok(false) => {
                                        fail(CheckError::Invalid(code_points(&M_APP_MISMATCH)))
                                    }
                                    Ok(true) => {
                                        let mut acc2: Vec<EIdx> = acc;
                                        acc2.push(a);
                                        infer_spine(
                                            pers, st, mode, eager, lane, fuel, fe, depth, &body, acc2,
                                            args, i + 1,
                                        )
                                    }
                                },
                            }
                        }
                    }
                },
            }
        } else {
            match instantiate_list_fast(pers, st, CORE_WALK_FUEL, ty, &acc, 0) {
                Err(e) => Err(e),
                Ok(ty2) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &ty2) {
                    Err(e) => Err(e),
                    Ok(w) => if w.tag() == ETAG_FORALL_E {
                        match view_bind(pers, st, &w) {
                            None => fail_dangling_e(),
                            Some((dom, body)) => {
                                match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, &a) {
                                    Err(e) => Err(e),
                                    Ok(ta) => match defeq_arg(
                                        pers, st, mode, eager, lane, fuel, fe, depth, &a, &ta, &dom,
                                    ) {
                                        Err(e) => Err(e),
                                        Ok(false) => {
                                            fail(CheckError::Invalid(code_points(&M_APP_MISMATCH)))
                                        }
                                        Ok(true) => {
                                            let mut acc2: Vec<EIdx> = Vec::new();
                                            acc2.push(a);
                                            infer_spine(
                                                pers, st, mode, eager, lane, fuel, fe, depth, &body,
                                                acc2, args, i + 1,
                                            )
                                        }
                                    },
                                }
                            },
                        }
                    } else {
                        fail(CheckError::Invalid(code_points(&M_FN)))
                    },
                },
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3544-3551 inferApp` — the `.app`
/// clause of the cached inference body: the spine's head is inferred once and
/// its Π-telescope is walked against the whole spine.
pub fn infer_app(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    match head_and_args(pers, st, e) {
        Err(er) => Err(er),
        Ok(hv) => match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, &hv.0) {
            Err(er) => Err(er),
            Ok(tf) => {
                let acc: Vec<EIdx> = Vec::new();
                infer_spine(pers, st, mode, eager, lane, fuel, fe, depth, &tf, acc, &hv.1, 0)
            }
        },
    }
}

// ---------------------------------------------------------------------------
// The inference binder-telescope loops (con-leche's task #72,
// `Cached/CoreC.lean:910-1023`) — task #97-P6-12.
//
// con-leche's cached tier peels the whole chain: each domain is opened against
// the free variables accumulated so far in ONE `instantiate_list`, the
// residual leaf is opened once and inferred once, and the rebuild closes each
// domain with ONE `abstract_range`.  The identification with the chained spec
// bodies is `ConLeche/Verify/BinderLoop.lean` (`inferLams_sound`,
// `inferPis_sound`).
//
// The two shapes that are the arena's rather than con-leche's: the stack is a
// `Vec` pushed OUTERMOST-first and consumed by a count `n` counting down,
// where con-leche conses a `List` innermost-first and consumes its head — so
// `stk[j]` is the binder at level `d + j` and `j` is exactly the
// `abstract_range` width its domain wants; and `fvs` is built with
// `Vec::push` and read by `instantiate_list` at cursor 0 FROM THE END (task
// #97-P6-15).
//
// **Only the full grade loops.**  con-leche's `inferBodyIOI` keeps BOTH binder
// clauses chained on purpose, so `infer_lam_open` / `infer_forall_io` are the
// io body's binder clauses.  Task #119 (con-leche task #342): the stacks carry
// no binder datum and the leaf runs no codomain check.
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/CoreC.lean:429-440 inferLamsOutI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3366-3377 inferLamsOut` — the
/// outward rebuild of the λ telescope loop: fold the stack innermost binder
/// first, rebuilding one `∀` node per entry.  `stk[j]` is the binder at level
/// `d + j` and its opened domain may mention the `j` free variables below it,
/// so `abstract_range ty d j` closes it.  The intermediate `∀`-node inferences
/// of the chained body are value-determined and cannot fail.
pub fn infer_lams_out(
    pers: &PersTier,
    st: &mut AState,
    d: u64,
    stk: &Vec<EIdx>,
    n: usize,
    cur: &EIdx,
) -> Result<EIdx, CheckError> {
    if n == 0 {
        Ok(cur.dup2())
    } else {
        let j: usize = n - 1;
        match abstract_range_fast(pers, st, CORE_WALK_FUEL, &stk[j], d, j as u64, 0) {
            Err(e) => Err(e),
            Ok(ty_abs) => match intern_e_forall_e(pers, st, ty_abs, cur.dup2()) {
                Err(e) => Err(e),
                Ok(nd) => infer_lams_out(pers, st, d, stk, j, &nd),
            },
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:2051-2064 inferLamsLeafI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3379-3388 inferLamsLeaf` — the leaf
/// phase of the λ telescope loop: bulk-open the residual body against the whole
/// accumulated free-variable vector, infer it ONCE, close the leaf with ONE
/// `abstract_range`, then rebuild outward.
/// It is the cited `inferLamsLeafI` at `io := false`: the io body's binder clauses
/// are chained (`infer_lam_open`, `infer_forall_io`).
pub fn infer_lams_leaf(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    d: u64,
    t: &EIdx,
    k: u64,
    fvs: Vec<EIdx>,
    stk: &Vec<EIdx>,
) -> Result<EIdx, CheckError> {
    match instantiate_list_fast(pers, st, CORE_WALK_FUEL, t, &fvs, 0) {
        Err(e) => Err(e),
        Ok(ob) => match knot_infer(pers, st, mode, eager, lane, fuel, fe, d + k, &ob) {
            Err(e) => Err(e),
            Ok(bt) => match abstract_range_fast(pers, st, CORE_WALK_FUEL, &bt, d, k, 0) {
                Err(e) => Err(e),
                Ok(cur) => {
                    let n: usize = stk.len();
                    infer_lams_out(pers, st, d, stk, n, &cur)
                }
            },
        },
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:2066-2086 inferLamsI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3390-3415 inferLams` — the
/// λ-telescope inference loop: peel the raw λ-chain, checking each opened
/// domain to be a type on the way in. `k >= 1` counts the opened binders (the
/// first is peeled by `infer_lam`'s own clause) and `fvs` holds their free
/// variables, in PUSH order on an OWNED vector (task #97-P6-15).
/// It is the cited `inferLamsI` at `io := false`: the io body's binder clauses
/// are chained (`infer_lam_open`, `infer_forall_io`).
pub fn infer_lams(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    d: u64,
    peel: u64,
    t: &EIdx,
    k: u64,
    fvs: Vec<EIdx>,
    stk: Vec<EIdx>,
) -> Result<EIdx, CheckError> {
    if peel == 0 || t.tag() != ETAG_LAM {
        infer_lams_leaf(pers, st, mode, eager, lane, fuel, fe, d, t, k, fvs, &stk)
    } else {
        match view_bind(pers, st, t) {
            None => fail_dangling_e(),
            Some((ty, body)) => match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &ty, &fvs, 0) {
                Err(e) => Err(e),
                Ok(tyo) => match knot_infer(pers, st, mode, eager, lane, fuel, fe, d + k, &tyo) {
                    Err(e) => Err(e),
                    Ok(tty) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, d + k, &tty) {
                        Err(e) => Err(e),
                        Ok(w) => {
                            if w.tag() == ETAG_SORT {
                                match intern_e_fvar(pers, st, d + k, tyo.dup2()) {
                                    Err(e) => Err(e),
                                    Ok(fv) => {
                                        let mut fvs2: Vec<EIdx> = fvs;
                                        fvs2.push(fv);
                                        let mut stk2: Vec<EIdx> = stk;
                                        stk2.push(tyo);
                                        infer_lams(
                                            pers, st, mode, eager, lane, fuel, fe, d, peel - 1, &body,
                                            k + 1, fvs2, stk2,
                                        )
                                    }
                                }
                            } else {
                                fail(CheckError::Invalid(code_points(&M_SORT)))
                            }
                        }
                    },
                },
            },
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:442-453 inferPisOutI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3417-3426 inferPisOut` — the
/// outward fold of the ∀ telescope loop: fold the accumulated domain sorts by
/// `imax`, innermost binder first, which is exactly the chained `∀`-rule's
/// result value.  It reads no per-node datum (con-leche task #272: a walk of
/// the growing right spine was `O(k²)`).
pub fn infer_pis_out(
    pers: &PersTier,
    st: &mut AState,
    stk: &Vec<LIdx>,
    n: usize,
    v: &LIdx,
) -> Result<LIdx, CheckError> {
    if n == 0 {
        Ok(v.dup2())
    } else {
        let j: usize = n - 1;
        match intern_l_node(pers, st, LNodeView::Imax(stk[j].dup2(), v.dup2())) {
            Err(e) => Err(e),
            Ok(v2) => infer_pis_out(pers, st, stk, j, &v2),
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:2088-2099 inferPisLeafI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3428-3439 inferPisLeaf` — the leaf
/// phase of the ∀ telescope loop: bulk-open the residual body against the whole
/// accumulated free-variable vector, infer its sort ONCE, then fold the domain
/// sorts outward.
/// It is the cited `inferPisLeafI` at `io := false`: the io body's binder clauses
/// are chained (`infer_lam_open`, `infer_forall_io`).
pub fn infer_pis_leaf(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    d: u64,
    t: &EIdx,
    k: u64,
    fvs: Vec<EIdx>,
    stk: &Vec<LIdx>,
) -> Result<EIdx, CheckError> {
    match instantiate_list_fast(pers, st, CORE_WALK_FUEL, t, &fvs, 0) {
        Err(e) => Err(e),
        Ok(ob) => match knot_infer(pers, st, mode, eager, lane, fuel, fe, d + k, &ob) {
            Err(e) => Err(e),
            Ok(bt) => match ensure_sort(pers, st, mode, eager, lane, fuel, fe, d + k, &bt) {
                Err(e) => Err(e),
                Ok(v) => {
                    let n: usize = stk.len();
                    match infer_pis_out(pers, st, stk, n, &v) {
                        Err(e) => Err(e),
                        Ok(iv) => intern_e_sort(pers, st, iv),
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:2101-2122 inferPisI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3441-3463 inferPis` — the
/// ∀-telescope inference loop: peel the raw ∀-chain, checking each opened
/// domain to be a type on the way in and accumulating its sort, infer the
/// bulk-opened leaf's sort once, and fold `imax` outward.  The stack carries
/// levels and no expression at all.
/// It is the cited `inferPisI` at `io := false`: the io body's binder clauses
/// are chained (`infer_lam_open`, `infer_forall_io`).
pub fn infer_pis(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    d: u64,
    peel: u64,
    t: &EIdx,
    k: u64,
    fvs: Vec<EIdx>,
    stk: Vec<LIdx>,
) -> Result<EIdx, CheckError> {
    if peel == 0 || t.tag() != ETAG_FORALL_E {
        infer_pis_leaf(pers, st, mode, eager, lane, fuel, fe, d, t, k, fvs, &stk)
    } else {
        match view_bind(pers, st, t) {
            None => fail_dangling_e(),
            Some((ty, body)) => match instantiate_list_fast(pers, st, CORE_WALK_FUEL, &ty, &fvs, 0) {
                Err(e) => Err(e),
                Ok(tyo) => match knot_infer(pers, st, mode, eager, lane, fuel, fe, d + k, &tyo) {
                    Err(e) => Err(e),
                    Ok(tty) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, d + k, &tty) {
                        Err(e) => Err(e),
                        Ok(w) => {
                            if w.tag() == ETAG_SORT {
                                match view_sort(pers, st, &w) {
                                    None => fail_dangling_e(),
                                    Some(u) => match intern_e_fvar(pers, st, d + k, tyo.dup2()) {
                                        Err(e) => Err(e),
                                        Ok(fv) => {
                                            let mut fvs2: Vec<EIdx> = fvs;
                                            fvs2.push(fv);
                                            let mut stk2: Vec<LIdx> = stk;
                                            stk2.push(u);
                                            infer_pis(
                                                pers, st, mode, eager, lane, fuel, fe, d, peel - 1,
                                                &body, k + 1, fvs2, stk2,
                                            )
                                        }
                                    },
                                }
                            } else {
                                fail(CheckError::Invalid(code_points(&M_SORT)))
                            }
                        }
                    },
                },
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1202-1313 inferBody
/// con-leche: ConLeche/Cached/CoreC.lean:2124-2236 inferBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3620-3696 inferBody` — the
/// full-grade inference body (official's `infer_type_core` with
/// `infer_only = false`).  It is the cited `inferBodyI` at `io := false`; the
/// clauses `inferBodyI` runs at `io := true` (`inferBodyIOI`'s fall-through)
/// are `infer_body_io`'s own arms, shared with this body where they agree.
pub fn infer_body(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    match view(pers, st, e) {
        Err(er) => Err(er),
        Ok(ENodeView::Sort(u)) => infer_sort(pers, st, &u),
        Ok(ENodeView::FVar(idx, ty)) => infer_fvar(idx, &ty, depth),
        Ok(ENodeView::Const(n, us)) => infer_const(pers, st, fe, &n, &us),
        Ok(ENodeView::Lit(Literal::NatVal(n))) => infer_lit_nat(pers, st, fe, &n),
        Ok(ENodeView::Lit(Literal::StrVal(_))) => infer_lit_str(pers, st, fe),
        Ok(ENodeView::Lit(Literal::ByteArrayVal(_))) => infer_lit_bytes(pers, st, fe),
        Ok(ENodeView::ForallE(ty, body)) => {
            infer_forall(pers, st, mode, eager, lane, fuel, fe, depth, &ty, &body)
        }
        Ok(ENodeView::Lam(ty, body)) => {
            infer_lam(pers, st, mode, eager, lane, fuel, fe, depth, &ty, &body)
        }
        Ok(ENodeView::App(_, _)) => infer_app(pers, st, mode, eager, lane, fuel, fe, depth, e),
        Ok(ENodeView::Proj(sn, i, pe)) => {
            infer_proj(pers, st, mode, eager, lane, false, fuel, fe, depth, &sn, i, &pe)
        }
        Ok(ENodeView::LetE(ty, v, b)) => {
            infer_let(pers, st, mode, eager, lane, fuel, fe, depth, &ty, &v, &b)
        }
        Ok(ENodeView::BVar(_)) => {
            fail(CheckError::NotImplemented(code_points(&M_BVAR_INFER)))
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// con-leche: ConLeche/Cached/CoreC.lean:2238-2287 inferBodyIOI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO` — **the io
/// inference body**, official's `infer_type_core` with `infer_only = true`
/// (con-leche tasks #161, #170, #346): the application's arguments are not
/// checked against their domains, the λ's domain is not checked to be a type,
/// and a `let` infers its body at its value with no check of the type or the
/// value.  The binder clauses are chained.
///
/// The `io` flag is the twin's `CoreFnsA.ioView`: it says whether this body's
/// `r.infer` is the knot's `inferIO` slot (`coreKnot`'s io slot passes
/// `ioView (coreKnot … fuel)`) or its `infer` slot (`coreKnotIO` passes the
/// plain record).
pub fn infer_body_io(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    io: bool,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    match view(pers, st, e) {
        Err(er) => Err(er),
        Ok(ENodeView::Sort(u)) => infer_sort(pers, st, &u),
        Ok(ENodeView::FVar(idx, ty)) => infer_fvar(idx, &ty, depth),
        Ok(ENodeView::Const(n, us)) => infer_const(pers, st, fe, &n, &us),
        Ok(ENodeView::Lit(Literal::NatVal(n))) => infer_lit_nat(pers, st, fe, &n),
        Ok(ENodeView::Lit(Literal::StrVal(_))) => infer_lit_str(pers, st, fe),
        Ok(ENodeView::Lit(Literal::ByteArrayVal(_))) => infer_lit_bytes(pers, st, fe),
        Ok(ENodeView::ForallE(ty, body)) => {
            infer_forall_io(pers, st, mode, eager, lane, io, fuel, fe, depth, &ty, &body)
        }
        Ok(ENodeView::Lam(ty, body)) => {
            infer_lam_open(pers, st, mode, eager, lane, fuel, fe, depth, &ty, &body, io)
        }
        Ok(ENodeView::App(_, _)) => {
            infer_app_io_at(pers, st, mode, eager, lane, io, fuel, fe, depth, e)
        }
        Ok(ENodeView::Proj(sn, i, pe)) => {
            infer_proj(pers, st, mode, eager, lane, io, fuel, fe, depth, &sn, i, &pe)
        }
        Ok(ENodeView::LetE(_, v, b)) => {
            infer_let_io(pers, st, mode, eager, lane, io, fuel, fe, depth, &v, &b)
        }
        Ok(ENodeView::BVar(_)) => {
            fail(CheckError::NotImplemented(code_points(&M_BVAR_INFER)))
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// con-leche: ConLeche/Cached/CoreC.lean:2238-2287 inferBodyIOI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO` — the io
/// body's ∀ clause, chained: the domain's sort through this lane, then
/// `infer_forall_io_at`.
pub fn infer_forall_io(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    io: bool,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty: &EIdx,
    body: &EIdx,
) -> Result<EIdx, CheckError> {
    match knot_infer_at(pers, st, mode, eager, lane, io, fuel, fe, depth, ty) {
        Err(e) => Err(e),
        Ok(tty) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &tty) {
            Err(e) => Err(e),
            Ok(w) => if w.tag() == ETAG_SORT {
                match view_sort(pers, st, &w) {
                    None => fail_dangling_e(),
                    Some(u) => infer_forall_io_at(
                        pers, st, mode, eager, lane, io, fuel, fe, depth, ty, body, &u,
                    ),
                }
            } else {
                fail(CheckError::Invalid(code_points(&M_SORT)))
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// con-leche: ConLeche/Cached/CoreC.lean:2238-2287 inferBodyIOI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO` — the io
/// body's ∀ clause, once the domain's sort is known: the opened codomain's
/// sort and `imax`.
pub fn infer_forall_io_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    io: bool,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty: &EIdx,
    body: &EIdx,
    u: &LIdx,
) -> Result<EIdx, CheckError> {
    match intern_e_fvar(pers, st, depth, ty.dup2()) {
        Err(e) => Err(e),
        Ok(fv) => match instantiate1_fast(pers, st, CORE_WALK_FUEL, body, &fv, 0) {
            Err(e) => Err(e),
            Ok(ob) => match knot_infer_at(pers, st, mode, eager, lane, io, fuel, fe, depth + 1, &ob) {
                Err(e) => Err(e),
                Ok(tb) => match ensure_sort(pers, st, mode, eager, lane, fuel, fe, depth + 1, &tb) {
                    Err(e) => Err(e),
                    Ok(v) => match intern_l_node(pers, st, LNodeView::Imax(u.dup2(), v.dup2())) {
                        Err(e) => Err(e),
                        Ok(iu) => intern_e_sort(pers, st, iu),
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1315-1412 inferBodyIO
/// con-leche: ConLeche/Cached/CoreC.lean:2238-2287 inferBodyIOI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3698-3784 inferBodyIO` — the io
/// body's `.app` clause, with `r.infer` resolved through this lane.
pub fn infer_app_io_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    io: bool,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    match head_and_args(pers, st, e) {
        Err(er) => Err(er),
        Ok(hv) => {
            match knot_infer_at(pers, st, mode, eager, lane, io, fuel, fe, depth, &hv.0) {
                Err(er) => Err(er),
                Ok(tf) => {
                    let acc: Vec<EIdx> = Vec::new();
                    infer_spine_io(pers, st, mode, eager, lane, fuel, fe, depth, &tf, acc, &hv.1, 0)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:1893-1912 inferSpineIOI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3553-3574 inferSpineIO` — **the
/// io-grade spine walk**, official's `infer_only` (con-leche task #342, #346):
/// the function's type is walked through the arguments with no argument
/// inference and no domain comparison.  A syntactic `.forallE` is its own
/// whnf; anything else is instantiated and whnf'd before the next step.
pub fn infer_spine_io(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    ty: &EIdx,
    acc: Vec<EIdx>,
    args: &Vec<EIdx>,
    i: usize,
) -> Result<EIdx, CheckError> {
    if i >= args.len() {
        instantiate_list_fast(pers, st, CORE_WALK_FUEL, ty, &acc, 0)
    } else {
        let a: EIdx = args[i].dup2();
        if ty.tag() == ETAG_FORALL_E {
            match view_bind(pers, st, ty) {
                None => fail_dangling_e(),
                Some((_, body)) => {
                    let mut acc2: Vec<EIdx> = acc;
                    acc2.push(a);
                    infer_spine_io(pers, st, mode, eager, lane, fuel, fe, depth, &body, acc2, args, i + 1)
                }
            }
        } else {
            match instantiate_list_fast(pers, st, CORE_WALK_FUEL, ty, &acc, 0) {
                Err(e) => Err(e),
                Ok(ty2) => match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, &ty2) {
                    Err(e) => Err(e),
                    Ok(w) => {
                        if w.tag() == ETAG_FORALL_E {
                            match view_bind(pers, st, &w) {
                                None => fail_dangling_e(),
                                Some((_, body)) => {
                                    let mut acc2: Vec<EIdx> = Vec::new();
                                    acc2.push(a);
                                    infer_spine_io(
                                        pers, st, mode, eager, lane, fuel, fe, depth, &body, acc2, args,
                                        i + 1,
                                    )
                                }
                            }
                        } else {
                            fail(CheckError::Invalid(code_points(&M_FN)))
                        }
                    }
                },
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Definitional equality (`Core.lean:2342-2593`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Core.lean:1414-1442 defeqSpine
/// Lean twin: `proof/ConRon/Arena/Core.lean:3790-3815 defeqSpine` —
/// levels-and-spine congruence for two applications of the *same* stored
/// constant (the lazy delta same-head short-circuit, official's
/// `try_eq_const_app`).  The arguments are compared **last to first**, as
/// official `is_def_eq_args` walks `app_arg`/`app_fn` from the outermost
/// application inwards (`tests/e2e/src/spine_arg_order.lean`): the spines are
/// reversed with `eidx_rev` and handed to `def_eq_list`.
pub fn defeq_spine(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, a) {
        Err(e) => Err(e),
        Ok(ha) => if ha.tag() == ETAG_CONST {
            match view_const(pers, st, &ha) {
                None => fail_dangling_e(),
                Some((n, us)) => match get_app_fn(pers, st, CORE_WALK_FUEL, b) {
                    Err(e) => Err(e),
                    Ok(hb) => if hb.tag() == ETAG_CONST {
                        match view_const(pers, st, &hb) {
                            None => fail_dangling_e(),
                            Some((n2, us2)) => match get_app_args(pers, st, CORE_WALK_FUEL, a) {
                                Err(e) => Err(e),
                                Ok(aa) => match get_app_args(pers, st, CORE_WALK_FUEL, b) {
                                    Err(e) => Err(e),
                                    Ok(bb) => {
                                        if n.eq2(&n2) && aa.len() == bb.len() {
                                            match lvls_eq(pers, st, &us, &us2) {
                                                Err(e) => Err(e),
                                                Ok(true) => {
                                                    // last to first, as
                                                    // official `is_def_eq_args`
                                                    let ra: Vec<EIdx> = eidx_rev(&aa, aa.len(), Vec::with_capacity(aa.len()));
                                                    let rb: Vec<EIdx> = eidx_rev(&bb, bb.len(), Vec::with_capacity(bb.len()));
                                                    def_eq_list(
                                                        pers, st, mode, eager, lane, fuel, fe, depth, &ra, &rb, 0,
                                                    )
                                                }
                                                Ok(false) => Ok(false),
                                            }
                                        } else {
                                            Ok(false)
                                        }
                                    }
                                },
                            },
                        }
                    } else {
                        Ok(false)
                    },
                },
            }
        } else {
            Ok(false)
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1650-1683 lazyDeltaReduction
/// Lean twin: `proof/ConRon/Arena/Core.lean:3817-3825 defeqNoFvars` — the
/// literal-acceleration guard: *both* sides free of free variables, mirroring
/// the official kernel's `lazy_delta_reduction`.  The arena reads the `O(1)`
/// eager per-node fvar range where the specification walks.
pub fn defeq_no_fvars(
    pers: &PersTier,
    st: &mut AState,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError>  {
    match has_fvar_fast(pers, st, CORE_WALK_FUEL, a) {
        Err(e) => Err(e),
        Ok(true) => Ok(false),
        Ok(false) => match has_fvar_fast(pers, st, CORE_WALK_FUEL, b) {
            Err(e) => Err(e),
            Ok(y) => Ok(!y),
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1650-1683 lazyDeltaReduction
/// Lean twin: `proof/ConRon/Arena/Core.lean:3827-3833 lazyFoldOk` — **the literal
/// fold's guard**: the eager flag (official `m_eager_reduce`)
/// or both sides free of free variables — official's
/// `(!has_fvar(t_n) && !has_fvar(s_n)) || m_eager_reduce`.  Under the flag the
/// sides are not walked.
pub fn lazy_fold_ok(
    pers: &PersTier,
    st: &mut AState,
    eager: bool,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    if eager {
        Ok(true)
    } else {
        defeq_no_fvars(pers, st, a, b)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1444-1447 bindersFuel
/// Lean twin: `proof/ConRon/Arena/Core.lean:3837-3841 bindersFuel` — descent
/// budget of the binder-telescope comparison (`defeq_binders`): `2^62`.
/// Exhaustion is not an error: the level reached is compared as the innermost
/// one, which is always sound.
pub const BINDERS_FUEL: u64 = 4611686018427387904; // 2^62

/// con-leche: ConLeche/Kernel/Core.lean:1449-1456 defeqBindersInner
/// con-leche: ConLeche/Cached/CoreC.lean:2289-2298 defeqBindersInnerI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3843-3854 defeqBindersInner` — the
/// innermost level of `defeq_binders`: the opened bodies, and for two
/// λ-telescopes (`lam`) at the verified mode their FULL-grade types (the λ
/// check).
pub fn defeq_binders_inner(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    lam: bool,
    depth: u64,
    b1: &EIdx,
    b2: &EIdx,
) -> Result<bool, CheckError> {
    match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth + 1, b1, b2) {
        Err(e) => Err(e),
        Ok(false) => Ok(false),
        Ok(true) => {
            if lam && verified_checks(mode) {
                match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth + 1, b1) {
                    Err(e) => Err(e),
                    Ok(t1) => match knot_infer(pers, st, mode, eager, lane, fuel, fe, depth + 1, b2) {
                        Err(e) => Err(e),
                        Ok(t2) => knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth + 1, &t1, &t2),
                    },
                }
            } else {
                Ok(true)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1458-1462 defeqDomain
/// con-leche: ConLeche/Cached/CoreC.lean:2300-2306 defeqDomainI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3856-3866 defeqDomain` — one
/// level's domains in `defeq_binders`: the same RAW domain handle is `true`;
/// otherwise the left domain, opened over the variables so far in one
/// `instantiate_list` (`fvs`, push order), against the opened right one `dom2`.
pub fn defeq_domain(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    fvs: &Vec<EIdx>,
    ty1: &EIdx,
    ty2: &EIdx,
    dom2: &EIdx,
) -> Result<bool, CheckError> {
    if ty1.eq2(ty2) {
        Ok(true)
    } else {
        match instantiate_list_fast(pers, st, CORE_WALK_FUEL, ty1, fvs, 0) {
            Err(e) => Err(e),
            Ok(dom1) => knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &dom1, dom2),
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1464-1487 defeqBinders
/// con-leche: ConLeche/Cached/CoreC.lean:2308-2323 defeqBindersI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3868-3898 defeqBinders` —
/// **binder-telescope congruence** (the official kernel's
/// `is_def_eq_binding`): two ∀-telescopes (`!lam`) or two λ-telescopes (`lam`)
/// are peeled together while both bodies are binders of that kind
/// (`binder_pair`).  The bodies stay RAW: `fvs` holds the variables of the
/// levels above, in push order (outermost first), and every opening is one
/// `instantiate_list` over it.  Per level the right domain is opened (`dom2`),
/// the domains are compared by `defeq_domain`, and the variable
/// `fvar (depth, dom2)` is pushed.  At the innermost level both bodies are
/// opened once and compared by `defeq_binders_inner`.
pub fn defeq_binders(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    lam: bool,
    bfuel: u64,
    depth: u64,
    fvs: Vec<EIdx>,
    ty1: &EIdx,
    body1: &EIdx,
    ty2: &EIdx,
    body2: &EIdx,
) -> Result<bool, CheckError> {
    match instantiate_list_fast(pers, st, CORE_WALK_FUEL, ty2, &fvs, 0) {
        Err(e) => Err(e),
        Ok(dom2) => match defeq_domain(pers, st, mode, eager, lane, fuel, fe, depth, &fvs, ty1, ty2, &dom2) {
            Err(e) => Err(e),
            Ok(false) => Ok(false),
            Ok(true) => match intern_e_fvar(pers, st, depth, dom2) {
                Err(e) => Err(e),
                Ok(fv) => {
                    let mut fvs2: Vec<EIdx> = fvs;
                    fvs2.push(fv);
                    let bp: Result<Option<(EIdx, EIdx, EIdx, EIdx)>, CheckError> = if bfuel == 0 {
                        Ok(None)
                    } else {
                        binder_pair(pers, st, lam, body1, body2)
                    };
                    match bp {
                        Err(e) => Err(e),
                        Ok(Some((ty1b, body1b, ty2b, body2b))) => defeq_binders(
                            pers, st, mode, eager, lane, fuel, fe, lam, bfuel - 1, depth + 1, fvs2, &ty1b,
                            &body1b, &ty2b, &body2b,
                        ),
                        Ok(None) => match instantiate_list_fast(pers, st, CORE_WALK_FUEL, body1, &fvs2, 0) {
                            Err(e) => Err(e),
                            Ok(o1) => match instantiate_list_fast(pers, st, CORE_WALK_FUEL, body2, &fvs2, 0) {
                                Err(e) => Err(e),
                                Ok(o2) => defeq_binders_inner(
                                    pers, st, mode, eager, lane, fuel, fe, lam, depth, &o1, &o2,
                                ),
                            },
                        },
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1489-1511 quickDefEq
/// con-leche: ConLeche/Cached/CoreC.lean:2325-2340 quickDefEqI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3900-3926 quickDefEq` — **the easy
/// cases** (the official kernel's `quick_is_def_eq`): the syntactic fast path,
/// and the pairs decided on the spot — two sorts, two literals, two `∀`s and
/// two `λ`s (binder-telescope congruence, `defeq_binders`).
/// `None` is "not an easy case".  Only a pair of equal tags among those four
/// kinds is viewed.
pub fn quick_defeq(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<Option<bool>, CheckError> {
    if a.eq2(b) {
        Ok(Some(true))
    } else {
        let ta: u32 = a.tag();
        if ta != b.tag() {
            Ok(None)
        } else if ta == ETAG_SORT || ta == ETAG_LIT || ta == ETAG_FORALL_E || ta == ETAG_LAM {
            match view(pers, st, a) {
                Err(e) => Err(e),
                Ok(va) => match view(pers, st, b) {
                    Err(e) => Err(e),
                    Ok(vb) => match (va, vb) {
                        (ENodeView::Sort(u), ENodeView::Sort(v)) => {
                            match lvl_eq(pers, st, &u, &v) {
                                Err(e) => Err(e),
                                Ok(ok) => Ok(Some(ok)),
                            }
                        }
                        (ENodeView::Lit(l1), ENodeView::Lit(l2)) => {
                            Ok(Some(expr::literal_beq(&l1, &l2)))
                        }
                        (ENodeView::ForallE(ty1, body1), ENodeView::ForallE(ty2, body2)) => {
                            match defeq_binders(
                                pers, st, mode, eager, lane, fuel, fe, false, BINDERS_FUEL, depth, Vec::new(),
                                &ty1, &body1, &ty2, &body2,
                            ) {
                                Err(e) => Err(e),
                                Ok(ok) => Ok(Some(ok)),
                            }
                        }
                        (ENodeView::Lam(ty1, body1), ENodeView::Lam(ty2, body2)) => {
                            match defeq_binders(
                                pers, st, mode, eager, lane, fuel, fe, true, BINDERS_FUEL, depth, Vec::new(),
                                &ty1, &body1, &ty2, &body2,
                            ) {
                                Err(e) => Err(e),
                                Ok(ok) => Ok(Some(ok)),
                            }
                        }
                        (_, _) => Ok(None),
                    },
                },
            }
        } else {
            Ok(None)
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1513-1517 Expr.isNatZero
/// Lean twin: `proof/ConRon/Arena/Core.lean:3928-3942 isNatZero` — `Nat.zero` or the
/// literal `0` (official `is_nat_zero`).
pub fn is_nat_zero(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<bool, CheckError> {
    if e.tag() == ETAG_LIT {
        match view(pers, st, e) {
            Err(er) => Err(er),
            Ok(ENodeView::Lit(Literal::NatVal(n))) => Ok(nat::is_zero(&n)),
            Ok(_) => Ok(false),
        }
    } else if e.tag() == ETAG_CONST {
        match view_const(pers, st, e) {
            None => fail_dangling_e(),
            Some((c, us)) => match empty_levels(st) {
                Err(er) => Err(er),
                Ok(el) => match pin_nat_zero(st) {
                    Err(er) => Err(er),
                    Ok(nz) => Ok(c.eq2(&nz) && us.eq2(&el)),
                },
            },
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1519-1524 Expr.natPred?
/// Lean twin: `proof/ConRon/Arena/Core.lean:3944-3966 natPred?` — the predecessor of a
/// successor form (official `is_nat_succ`): a nonzero literal (its predecessor
/// literal interned), or `Nat.succ x`.
pub fn nat_pred(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<Option<EIdx>, CheckError> {
    if e.tag() == ETAG_LIT {
        match view(pers, st, e) {
            Err(er) => Err(er),
            Ok(ENodeView::Lit(Literal::NatVal(n))) => {
                if nat::is_zero(&n) {
                    Ok(None)
                } else {
                    let k: Nat = nat::pred(&n);
                    match intern_e_lit(pers, st, expr::literal_nat(k)) {
                        Err(er) => Err(er),
                        Ok(l) => Ok(Some(l)),
                    }
                }
            }
            Ok(_) => Ok(None),
        }
    } else if e.tag() == ETAG_APP {
        match view_app(pers, st, e) {
            None => fail_dangling_e(),
            Some((f, x)) => {
                if f.tag() == ETAG_CONST {
                    match view_const(pers, st, &f) {
                        None => fail_dangling_e(),
                        Some((c, us)) => match empty_levels(st) {
                            Err(er) => Err(er),
                            Ok(el) => match pin_nat_succ(st) {
                                Err(er) => Err(er),
                                Ok(ns) => {
                                    if c.eq2(&ns) && us.eq2(&el) {
                                        Ok(Some(x))
                                    } else {
                                        Ok(None)
                                    }
                                }
                            },
                        },
                    }
                } else {
                    Ok(None)
                }
            }
        }
    } else {
        Ok(None)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1526-1538 defeqOffset
/// con-leche: ConLeche/Cached/CoreC.lean:2342-2351 defeqOffsetI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3968-3986 defeqOffset` — **offsets** (the
/// official kernel's `is_def_eq_offset`): two zeros are equal, two successor
/// forms compare their predecessors; two literals are left to `quick_defeq`.
pub fn defeq_offset(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<Option<bool>, CheckError> {
    match is_nat_zero(pers, st, a) {
        Err(e) => Err(e),
        Ok(za) => match is_nat_zero(pers, st, b) {
            Err(e) => Err(e),
            Ok(zb) => {
                if za && zb {
                    Ok(Some(true))
                } else if a.tag() == ETAG_LIT && b.tag() == ETAG_LIT {
                    Ok(None)
                } else {
                    match nat_pred(pers, st, a) {
                        Err(e) => Err(e),
                        Ok(None) => Ok(None),
                        Ok(Some(x)) => match nat_pred(pers, st, b) {
                            Err(e) => Err(e),
                            Ok(None) => Ok(None),
                            Ok(Some(y)) => {
                                match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &x, &y) {
                                    Err(e) => Err(e),
                                    Ok(ok) => Ok(Some(ok)),
                                }
                            }
                        },
                    }
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1540-1544 Expr.headIsProj
/// Lean twin: `proof/ConRon/Arena/Core.lean:3988-3992 headIsProj` — is the head of
/// the application spine a projection?
pub fn head_is_proj(pers: &PersTier, st: &mut AState, e: &EIdx) -> Result<bool, CheckError> {
    match get_app_fn(pers, st, CORE_WALK_FUEL, e) {
        Err(er) => Err(er),
        Ok(h) => Ok(h.tag() == ETAG_PROJ),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1546-1554 tryUnfoldProjApp
/// con-leche: ConLeche/Cached/CoreC.lean:2353-2359 tryUnfoldProjAppI
/// Lean twin: `proof/ConRon/Arena/Core.lean:3994-4003 tryUnfoldProjApp` — official
/// `try_unfold_proj_app`: a projection-headed term through the FULL `whnfCore`;
/// `Some` whenever that changed it.
pub fn try_unfold_proj_app(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<Option<EIdx>, CheckError> {
    match head_is_proj(pers, st, e) {
        Err(er) => Err(er),
        Ok(false) => Ok(None),
        Ok(true) => match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, false, depth, e) {
            Err(er) => Err(er),
            Ok(e2) => {
                if e2.eq2(e) {
                    Ok(None)
                } else {
                    Ok(Some(e2))
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1556-1563 DeltaStep
/// Lean twin: `proof/ConRon/Arena/Core.lean:4005-4011 DeltaStepA` — the outcome of one
/// lazy-delta step (official `reduction_status`), over handles.
pub enum DeltaStepA {
    /// con-leche: ConLeche/Kernel/Core.lean:1556-1563 DeltaStep
    /// Continue with the reduced pair.
    Cont(EIdx, EIdx),
    /// con-leche: ConLeche/Kernel/Core.lean:1556-1563 DeltaStep
    /// Definitionally equal.
    Eq,
    /// con-leche: ConLeche/Kernel/Core.lean:1556-1563 DeltaStep
    /// Not definitionally equal.
    Diff,
    /// con-leche: ConLeche/Kernel/Core.lean:1556-1563 DeltaStep
    /// Neither side unfolds.
    Unknown,
}

/// con-leche: ConLeche/Kernel/Core.lean:1565-1570 deltaQuick
/// con-leche: ConLeche/Cached/CoreC.lean:2361-2367 deltaQuickI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4013-4021 deltaQuick` — the end of a
/// lazy-delta step: `quick_defeq` on the new pair.
pub fn delta_quick(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<DeltaStepA, CheckError> {
    match quick_defeq(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
        Err(e) => Err(e),
        Ok(Some(true)) => Ok(DeltaStepA::Eq),
        Ok(Some(false)) => Ok(DeltaStepA::Diff),
        Ok(None) => Ok(DeltaStepA::Cont(a.dup2(), b.dup2())),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1572-1641 lazyDeltaStep
/// Lean twin: `proof/ConRon/Arena/Core.lean:4023-4090 lazyDeltaStep` — one side
/// unfolded: the CHEAP `whnfCore` of the unfolding, then `delta_quick` with the
/// sides in their places (`flipped`: the unfolded side is `b`).
pub fn lazy_delta_one(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    u: &EIdx,
    other: &EIdx,
    flipped: bool,
) -> Result<DeltaStepA, CheckError> {
    match unfold_definition(pers, st, fe, false, u) {
        Err(e) => Err(e),
        Ok(None) => Ok(DeltaStepA::Unknown),
        Ok(Some(u2)) => match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, true, depth, &u2) {
            Err(e) => Err(e),
            Ok(u3) => {
                if flipped {
                    delta_quick(pers, st, mode, eager, lane, fuel, fe, depth, other, &u3)
                } else {
                    delta_quick(pers, st, mode, eager, lane, fuel, fe, depth, &u3, other)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1572-1641 lazyDeltaStep
/// con-leche: ConLeche/Cached/CoreC.lean:2369-2423 lazyDeltaStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4023-4090 lazyDeltaStep` — one side
/// unfoldable: a string literal on the OTHER side against a `String.ofList`
/// application expands to its old constructor form (`str_of_list_expand`, task
/// #662), else the next rung (`lazy_delta_side_proj`).  `flipped`: the
/// unfoldable side is `b`.
pub fn lazy_delta_side(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    u: &EIdx,
    other: &EIdx,
    flipped: bool,
) -> Result<DeltaStepA, CheckError> {
    match str_of_list_expand(pers, st, fe, other, u) {
        Err(e) => Err(e),
        Ok(Some(o2)) => {
            if flipped {
                delta_quick(pers, st, mode, eager, lane, fuel, fe, depth, &o2, u)
            } else {
                delta_quick(pers, st, mode, eager, lane, fuel, fe, depth, u, &o2)
            }
        }
        Ok(None) => lazy_delta_side_proj(pers, st, mode, eager, lane, fuel, fe, depth, u, other, flipped),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1572-1641 lazyDeltaStep
/// con-leche: ConLeche/Cached/CoreC.lean:2369-2423 lazyDeltaStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4023-4090 lazyDeltaStep` — one side
/// unfoldable, no string literal expanded: a projection application on the
/// OTHER side is reduced first (official `try_unfold_proj_app`), else the
/// unfoldable side unfolds.  `flipped`: the unfoldable side is `b`.
pub fn lazy_delta_side_proj(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    u: &EIdx,
    other: &EIdx,
    flipped: bool,
) -> Result<DeltaStepA, CheckError> {
    match try_unfold_proj_app(pers, st, mode, eager, lane, fuel, fe, depth, other) {
        Err(e) => Err(e),
        Ok(Some(o2)) => {
            if flipped {
                delta_quick(pers, st, mode, eager, lane, fuel, fe, depth, &o2, u)
            } else {
                delta_quick(pers, st, mode, eager, lane, fuel, fe, depth, u, &o2)
            }
        }
        Ok(None) => lazy_delta_one(pers, st, mode, eager, lane, fuel, fe, depth, u, other, flipped),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1572-1641 lazyDeltaStep
/// Lean twin: `proof/ConRon/Arena/Core.lean:4023-4090 lazyDeltaStep` — both sides
/// unfold: the CHEAP `whnfCore` of each unfolding, then `delta_quick`.
pub fn lazy_delta_unfold_both(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<DeltaStepA, CheckError> {
    match unfold_definition(pers, st, fe, false, a) {
        Err(e) => Err(e),
        Ok(ua) => match unfold_definition(pers, st, fe, false, b) {
            Err(e) => Err(e),
            Ok(ub) => match (ua, ub) {
                (Some(a2), Some(b2)) => {
                    match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, true, depth, &a2) {
                        Err(e) => Err(e),
                        Ok(a3) => {
                            match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, true, depth, &b2)
                            {
                                Err(e) => Err(e),
                                Ok(b3) => {
                                    delta_quick(pers, st, mode, eager, lane, fuel, fe, depth, &a3, &b3)
                                }
                            }
                        }
                    }
                }
                (_, _) => Ok(DeltaStepA::Unknown),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1572-1641 lazyDeltaStep
/// Lean twin: `proof/ConRon/Arena/Core.lean:4023-4090 lazyDeltaStep` — both sides
/// unfoldable: the hint comparison decides which side unfolds; at equal hints
/// the same-head spine shortcut (equal *regular* hints only), then both.
pub fn lazy_delta_both(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<DeltaStepA, CheckError> {
    match head_hint(pers, st, fe, a) {
        Err(e) => Err(e),
        Ok(ha) => match head_hint(pers, st, fe, b) {
            Err(e) => Err(e),
            Ok(hb) => {
                if crate::kernel::env::reducibility_hint_lt(&hb, &ha) {
                    lazy_delta_one(pers, st, mode, eager, lane, fuel, fe, depth, a, b, false)
                } else if crate::kernel::env::reducibility_hint_lt(&ha, &hb) {
                    lazy_delta_one(pers, st, mode, eager, lane, fuel, fe, depth, b, a, true)
                } else {
                    match same_const_heads(pers, st, a, b) {
                        Err(e) => Err(e),
                        Ok(sch) => {
                            let sp = if crate::kernel::env::reducibility_hint_same_regular(&ha, &hb)
                                && sch
                            {
                                defeq_spine(pers, st, mode, eager, lane, fuel, fe, depth, a, b)
                            } else {
                                Ok(false)
                            };
                            match sp {
                                Err(e) => Err(e),
                                Ok(true) => Ok(DeltaStepA::Eq),
                                Ok(false) => lazy_delta_unfold_both(
                                    pers, st, mode, eager, lane, fuel, fe, depth, a, b,
                                ),
                            }
                        }
                    }
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1572-1641 lazyDeltaStep
/// con-leche: ConLeche/Cached/CoreC.lean:2369-2423 lazyDeltaStepI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4023-4090 lazyDeltaStep` — **one
/// lazy-delta step** (the official kernel's `lazy_delta_reduction_step`):
/// `unfoldableHead` decides, and only the chosen side is unfolded.
pub fn lazy_delta_step(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<DeltaStepA, CheckError> {
    match unfoldable_head(pers, st, fe, a) {
        Err(e) => Err(e),
        Ok(ua) => match unfoldable_head(pers, st, fe, b) {
            Err(e) => Err(e),
            Ok(ub) => {
                if !ua && !ub {
                    Ok(DeltaStepA::Unknown)
                } else if ua && !ub {
                    lazy_delta_side(pers, st, mode, eager, lane, fuel, fe, depth, a, b, false)
                } else if !ua && ub {
                    lazy_delta_side(pers, st, mode, eager, lane, fuel, fe, depth, b, a, true)
                } else {
                    lazy_delta_both(pers, st, mode, eager, lane, fuel, fe, depth, a, b)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1643-1648 LazyRes
/// Lean twin: `proof/ConRon/Arena/Core.lean:4092-4096 LazyResA` — the outcome of the
/// lazy-delta loop, over handles: a verdict, or the pair it got stuck on.
pub enum LazyResA {
    /// con-leche: ConLeche/Kernel/Core.lean:1643-1648 LazyRes
    /// The loop decided.
    Verdict(bool),
    /// con-leche: ConLeche/Kernel/Core.lean:1643-1648 LazyRes
    /// Neither side unfolds any more: the pair reached.
    Unknown(EIdx, EIdx),
}

/// con-leche: none — con-leche's loop is a `partial_fixpoint` without a budget (its task #684)
/// Lean twin: `proof/ConRon/Arena/Core.lean:4098-4101 defeqLoopFuel` — step budget of
/// the two lazy-delta loops.  Exhaustion is an internal error, never a
/// verdict.  Effectively unbounded since con-leche task #330: `2^62`.
pub const DEFEQ_LOOP_FUEL: u64 = 4611686018427387904; // 2^62

/// con-leche: ConLeche/Kernel/Core.lean:1650-1683 lazyDeltaReduction
/// Lean twin: `proof/ConRon/Arena/Core.lean:4103-4131 lazyDeltaReduction` — the
/// loop's literal acceleration, guarded on both sides being fvar-free; its
/// reduct restarts the comparison (`defeq`).  `None`: neither side folds.
pub fn lazy_delta_nat(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<Option<bool>, CheckError> {
    match lazy_fold_ok(pers, st, eager, a, b) {
        Err(e) => Err(e),
        Ok(nf) => {
            let ra = if nf {
                reduce_nat(pers, st, mode, eager, lane, fuel, fe, false, depth, a)
            } else {
                Ok(None)
            };
            match ra {
                Err(e) => Err(e),
                Ok(Some(a2)) => match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &a2, b) {
                    Err(e) => Err(e),
                    Ok(v) => Ok(Some(v)),
                },
                Ok(None) => {
                    let rb = if nf {
                        reduce_nat(pers, st, mode, eager, lane, fuel, fe, false, depth, b)
                    } else {
                        Ok(None)
                    };
                    match rb {
                        Err(e) => Err(e),
                        Ok(Some(b2)) => {
                            match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, a, &b2) {
                                Err(e) => Err(e),
                                Ok(v) => Ok(Some(v)),
                            }
                        }
                        Ok(None) => Ok(None),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1650-1683 lazyDeltaReduction
/// con-leche: ConLeche/Cached/CoreC.lean:2425-2449 lazyDeltaReductionI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4103-4131 lazyDeltaReduction` — **the
/// lazy-delta loop** (the official kernel's `lazy_delta_reduction`): per
/// iteration the offset check, the literal acceleration, then one
/// `lazy_delta_step`, each unfolding one iteration on the loop's own budget
/// `n`.
pub fn lazy_delta_reduction(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    n: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<LazyResA, CheckError> {
    if n == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_DEFEQ_LOOP)))
    } else {
        match defeq_offset(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
            Err(e) => Err(e),
            Ok(Some(v)) => Ok(LazyResA::Verdict(v)),
            Ok(None) => match lazy_delta_nat(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
                Err(e) => Err(e),
                Ok(Some(v)) => Ok(LazyResA::Verdict(v)),
                Ok(None) => match lazy_delta_step(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
                    Err(e) => Err(e),
                    Ok(DeltaStepA::Cont(a2, b2)) => lazy_delta_reduction(
                        pers, st, mode, eager, lane, fuel, fe, depth, n - 1, &a2, &b2,
                    ),
                    Ok(DeltaStepA::Eq) => Ok(LazyResA::Verdict(true)),
                    Ok(DeltaStepA::Diff) => Ok(LazyResA::Verdict(false)),
                    Ok(DeltaStepA::Unknown) => Ok(LazyResA::Unknown(a.dup2(), b.dup2())),
                },
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1685-1703 lazyDeltaProjReduction
/// Lean twin: `proof/ConRon/Arena/Core.lean:4133-4153 lazyDeltaProjReduction` — the
/// projection loop's exit: the projection tried on both scrutinees and the
/// projected fields compared; failing that, the scrutinees themselves.
pub fn lazy_delta_proj_fields(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    sn: &NIdx,
    i: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match reduce_proj_core(pers, st, mode, fe, sn, i, a) {
        Err(e) => Err(e),
        Ok(Some(x)) => match reduce_proj_core(pers, st, mode, fe, sn, i, b) {
            Err(e) => Err(e),
            Ok(Some(y)) => knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &x, &y),
            Ok(None) => knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, a, b),
        },
        Ok(None) => knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, a, b),
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1685-1703 lazyDeltaProjReduction
/// con-leche: ConLeche/Cached/CoreC.lean:2451-2465 lazyDeltaProjReductionI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4133-4153 lazyDeltaProjReduction` —
/// **`a.i =?= b.i` by its scrutinees** (the official kernel's
/// `lazy_delta_proj_reduction`): lazy-delta steps on the two scrutinees, on
/// the loop's own budget `n`.
pub fn lazy_delta_proj_reduction(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    sn: &NIdx,
    i: u64,
    n: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    if n == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_PROJ_LOOP)))
    } else {
        match lazy_delta_step(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
            Err(e) => Err(e),
            Ok(DeltaStepA::Cont(a2, b2)) => lazy_delta_proj_reduction(
                pers, st, mode, eager, lane, fuel, fe, depth, sn, i, n - 1, &a2, &b2,
            ),
            Ok(DeltaStepA::Eq) => Ok(true),
            Ok(DeltaStepA::Diff) => {
                lazy_delta_proj_fields(pers, st, mode, eager, lane, fuel, fe, depth, sn, i, a, b)
            }
            Ok(DeltaStepA::Unknown) => {
                lazy_delta_proj_fields(pers, st, mode, eager, lane, fuel, fe, depth, sn, i, a, b)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1705-1714 defeqProjPair
/// con-leche: ConLeche/Cached/CoreC.lean:2467-2476 defeqProjPairI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4155-4168 defeqProjPair` — the proj/proj
/// check of `is_def_eq_core`: two projections at the same slot go through
/// `lazy_delta_proj_reduction` on their scrutinees.
pub fn defeq_proj_pair(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    if a.tag() == ETAG_PROJ && b.tag() == ETAG_PROJ {
        match view(pers, st, a) {
            Err(e) => Err(e),
            Ok(va) => match view(pers, st, b) {
                Err(e) => Err(e),
                Ok(vb) => match (va, vb) {
                    (ENodeView::Proj(s1, i1, e1), ENodeView::Proj(s2, i2, e2)) => {
                        if s1.eq2(&s2) && i1 == i2 {
                            lazy_delta_proj_reduction(
                                pers, st, mode, eager, lane, fuel, fe, depth, &s1, i1,
                                DEFEQ_LOOP_FUEL, &e1, &e2,
                            )
                        } else {
                            Ok(false)
                        }
                    }
                    (_, _) => Ok(false),
                },
            },
        }
    } else {
        Ok(false)
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1716-1762 defeqStuck
/// Lean twin: `proof/ConRon/Arena/Core.lean:4170-4209 defeqStuck` — stuck
/// applications: **spine-wise** congruence (official's `is_def_eq_app`), never
/// a recursion on the partial applications.
pub fn defeq_apps(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a2: &EIdx,
    b2: &EIdx,
) -> Result<bool, CheckError> {
    match get_app_args(pers, st, CORE_WALK_FUEL, a2) {
        Err(e) => Err(e),
        Ok(aa) => match get_app_args(pers, st, CORE_WALK_FUEL, b2) {
            Err(e) => Err(e),
            Ok(bb) => {
                if aa.len() == bb.len() {
                    match get_app_fn(pers, st, CORE_WALK_FUEL, a2) {
                        Err(e) => Err(e),
                        Ok(fa) => match get_app_fn(pers, st, CORE_WALK_FUEL, b2) {
                            Err(e) => Err(e),
                            Ok(fb) => {
                                match knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &fa, &fb)
                                {
                                    Err(e) => Err(e),
                                    Ok(false) => stuck_irrel(
                                        pers, st, mode, eager, lane, fuel, fe, depth, a2, b2,
                                    ),
                                    Ok(true) => {
                                        match def_eq_list(
                                            pers, st, mode, eager, lane, fuel, fe, depth, &aa, &bb, 0,
                                        ) {
                                            Err(e) => Err(e),
                                            Ok(true) => Ok(true),
                                            Ok(false) => stuck_irrel(
                                                pers, st, mode, eager, lane, fuel, fe, depth, a2, b2,
                                            ),
                                        }
                                    }
                                }
                            }
                        },
                    }
                } else {
                    stuck_irrel(pers, st, mode, eager, lane, fuel, fe, depth, a2, b2)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1716-1762 defeqStuck
/// con-leche: ConLeche/Cached/CoreC.lean:2478-2510 defeqStuckI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4170-4209 defeqStuck` — **the stuck
/// comparison** (the tail of the official kernel's `is_def_eq_core`): the same
/// free variable, the same constant at equivalent levels, the application
/// spine, η on a one-sided λ; every failing arm ends in `stuck_irrel`.
/// (lean4#16917 dropped `try_string_lit_expansion`; its task-#662 bolt-on is in
/// `lazy_delta_side`.)
pub fn defeq_stuck(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a2: &EIdx,
    b2: &EIdx,
) -> Result<bool, CheckError> {
    match view(pers, st, a2) {
        Err(e) => Err(e),
        Ok(va) => match view(pers, st, b2) {
            Err(e) => Err(e),
            Ok(vb) => match (va, vb) {
                (ENodeView::FVar(i, _), ENodeView::FVar(j, _)) => {
                    if i == j {
                        Ok(true)
                    } else {
                        stuck_irrel(pers, st, mode, eager, lane, fuel, fe, depth, a2, b2)
                    }
                }
                (ENodeView::Const(n, us), ENodeView::Const(n2, us2)) => {
                    if n.eq2(&n2) {
                        match lvls_eq(pers, st, &us, &us2) {
                            Err(e) => Err(e),
                            Ok(true) => Ok(true),
                            Ok(false) => {
                                stuck_irrel(pers, st, mode, eager, lane, fuel, fe, depth, a2, b2)
                            }
                        }
                    } else {
                        stuck_irrel(pers, st, mode, eager, lane, fuel, fe, depth, a2, b2)
                    }
                }
                (ENodeView::App(_, _), ENodeView::App(_, _)) => {
                    defeq_apps(pers, st, mode, eager, lane, fuel, fe, depth, a2, b2)
                }
                (ENodeView::Lam(ty1, body1), _) => {
                    match eta_cert(pers, st, mode, eager, lane, fuel, fe, depth, &ty1, &body1, b2)
                    {
                        Err(e) => Err(e),
                        Ok(true) => Ok(true),
                        Ok(false) => stuck_irrel(pers, st, mode, eager, lane, fuel, fe, depth, a2, b2),
                    }
                }
                (_, ENodeView::Lam(ty2, body2)) => {
                    match eta_cert(pers, st, mode, eager, lane, fuel, fe, depth, &ty2, &body2, a2)
                    {
                        Err(e) => Err(e),
                        Ok(true) => Ok(true),
                        Ok(false) => stuck_irrel(pers, st, mode, eager, lane, fuel, fe, depth, a2, b2),
                    }
                }
                (_, _) => stuck_irrel(pers, st, mode, eager, lane, fuel, fe, depth, a2, b2),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1764-1815 defeqLazy
/// Lean twin: `proof/ConRon/Arena/Core.lean:4211-4242 defeqLazy` — the tail of the
/// body after the lazy-delta loop came back undecided: the proj/proj check,
/// then the FULL `whnfCore` of both sides (only when one is projection-headed)
/// and, if either changed, a restart; else the stuck comparison.
pub fn defeq_after_lazy(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a1: &EIdx,
    b1: &EIdx,
) -> Result<bool, CheckError> {
    match defeq_proj_pair(pers, st, mode, eager, lane, fuel, fe, depth, a1, b1) {
        Err(e) => Err(e),
        Ok(true) => Ok(true),
        Ok(false) => match head_is_proj(pers, st, a1) {
            Err(e) => Err(e),
            Ok(pa) => match head_is_proj(pers, st, b1) {
                Err(e) => Err(e),
                Ok(pb) => {
                    if !pa && !pb {
                        defeq_stuck(pers, st, mode, eager, lane, fuel, fe, depth, a1, b1)
                    } else {
                        match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, false, depth, a1) {
                            Err(e) => Err(e),
                            Ok(a2) => {
                                match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, false, depth, b1)
                                {
                                    Err(e) => Err(e),
                                    Ok(b2) => {
                                        if a2.eq2(a1) && b2.eq2(b1) {
                                            defeq_stuck(pers, st, mode, eager, lane, fuel, fe, depth, a1, b1)
                                        } else {
                                            knot_defeq(pers, st, mode, eager, lane, fuel, fe, depth, &a2, &b2)
                                        }
                                    }
                                }
                            }
                        }
                    }
                }
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1764-1815 defeqLazy
/// Lean twin: `proof/ConRon/Arena/Core.lean:4211-4242 defeqLazy` — the lazy
/// comparison after the CHEAP head normalization of both sides: `quick_defeq`
/// on the reducts, the lazy-delta loop, and `defeq_after_lazy`.  (Proof
/// irrelevance runs on the UNREDUCED pair, in `defeq_lazy`.)
pub fn defeq_after_whnf(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a2: &EIdx,
    b2: &EIdx,
) -> Result<bool, CheckError> {
    match quick_defeq(pers, st, mode, eager, lane, fuel, fe, depth, a2, b2) {
        Err(e) => Err(e),
        Ok(Some(v)) => Ok(v),
        Ok(None) => {
            match lazy_delta_reduction(
                pers, st, mode, eager, lane, fuel, fe, depth, DEFEQ_LOOP_FUEL, a2, b2,
            ) {
                Err(e) => Err(e),
                Ok(LazyResA::Verdict(v)) => Ok(v),
                Ok(LazyResA::Unknown(a3, b3)) => {
                    defeq_after_lazy(pers, st, mode, eager, lane, fuel, fe, depth, &a3, &b3)
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1764-1815 defeqLazy
/// con-leche: ConLeche/Cached/CoreC.lean:2512-2534 defeqLazyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4211-4242 defeqLazy` — **the lazy
/// comparison**, the official kernel's `is_def_eq_core` past its syntactic
/// fast path and its eq-true clause: `quick_defeq` and proof irrelevance on
/// the UNREDUCED pair (con-leche task #333), so that a proof is never
/// head-normalized to be compared; then the CHEAP head normalization of both
/// sides and `defeq_after_whnf`.
pub fn defeq_lazy(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match quick_defeq(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
        Err(e) => Err(e),
        Ok(Some(v)) => Ok(v),
        Ok(None) => match prop_irrel(pers, st, mode, eager, lane, fuel, fe, depth, a, b) {
            Err(e) => Err(e),
            Ok(true) => Ok(true),
            Ok(false) => {
                match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, true, depth, a) {
                    Err(e) => Err(e),
                    Ok(a2) => {
                        match knot_whnf_core(pers, st, mode, eager, lane, fuel, fe, true, depth, b) {
                            Err(e) => Err(e),
                            Ok(b2) => defeq_after_whnf(
                                pers, st, mode, eager, lane, fuel, fe, depth, &a2, &b2,
                            ),
                        }
                    }
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1817-1859 defeqBody
/// con-leche: ConLeche/Cached/CoreC.lean:2536-2556 defeqBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4244-4275 defeqBody` — the constructor
/// shortcut at a target `c` on the RIGHT (`b`): the left side head-normalised
/// (`whnf`) and its head read against `c` (`ctor_head_against`) — head `c`
/// continues with the lazy comparison of the normal form, another
/// constructor is `false`, anything else is the lazy comparison of the
/// original pair.
pub fn defeq_ctor_right(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, a) {
        Err(e) => Err(e),
        Ok(w) => match ctor_head_against(pers, st, fe, c, &w) {
            Err(e) => Err(e),
            Ok(Some(true)) => defeq_lazy(pers, st, mode, eager, lane, fuel, fe, depth, &w, b),
            Ok(Some(false)) => Ok(false),
            Ok(None) => defeq_lazy(pers, st, mode, eager, lane, fuel, fe, depth, a, b),
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1817-1859 defeqBody
/// con-leche: ConLeche/Cached/CoreC.lean:2536-2556 defeqBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4244-4275 defeqBody` — the constructor
/// shortcut at a target `c` on the LEFT (`a`): `defeq_ctor_right` with the
/// sides' roles swapped, the pair kept in its order.
pub fn defeq_ctor_left(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    c: &NIdx,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    match knot_whnf(pers, st, mode, eager, lane, fuel, fe, depth, b) {
        Err(e) => Err(e),
        Ok(w) => match ctor_head_against(pers, st, fe, c, &w) {
            Err(e) => Err(e),
            Ok(Some(true)) => defeq_lazy(pers, st, mode, eager, lane, fuel, fe, depth, a, &w),
            Ok(Some(false)) => Ok(false),
            Ok(None) => defeq_lazy(pers, st, mode, eager, lane, fuel, fe, depth, a, b),
        },
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1817-1859 defeqBody
/// con-leche: ConLeche/Cached/CoreC.lean:2536-2556 defeqBodyI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4244-4275 defeqBody` — **the
/// definitional-equality body** (the official kernel's `is_def_eq_core`): the
/// syntactic fast path, the constructor shortcut — a closed, fully applied
/// constructor application of a family that is never a proposition, has no η
/// law and is not `Nat` (`ctor_target_for`), the right side tried first — and
/// otherwise the lazy comparison (`defeq_lazy`).
pub fn defeq_body(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    if a.eq2(b) {
        Ok(true)
    } else {
        match ctor_target_for(pers, st, fe, eager, a, b) {
            Err(e) => Err(e),
            Ok(Some(c)) => defeq_ctor_right(pers, st, mode, eager, lane, fuel, fe, depth, &c, a, b),
            Ok(None) => match ctor_target_for(pers, st, fe, eager, b, a) {
                Err(e) => Err(e),
                Ok(Some(c)) => defeq_ctor_left(pers, st, mode, eager, lane, fuel, fe, depth, &c, a, b),
                Ok(None) => defeq_lazy(pers, st, mode, eager, lane, fuel, fe, depth, a, b),
            },
        }
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:411-415 peelFuel
/// Lean twin: `proof/ConRon/Arena/Core.lean:3360-3364 peelFuel` — the fuel of
/// the two telescope peels, con-leche's number verbatim. Exhaustion is not an
/// error: the loop falls through to its leaf phase with the binders peeled so
/// far, which is con-leche's own `| 0, t, k, fvs, stk => …LeafI` clause.
pub const PEEL_FUEL: u64 = 16777216;

// ---------------------------------------------------------------------------
// The knot (`Core.lean:2721-2859`)
//
// con-leche's `Core.lean`:2897-2936 with the memo probes of
// `ConLeche/Cached/CoreC.lean`:1877-1906 inlined in the slots (the twin's
// deviation 6).  The six slots are six plain mutually recursive functions
// here (the module note's deviation 1), each taking the `lane` that says which
// of the arena's two knots it belongs to.  The eager slot (`knot_defeq_e`)
// runs the knot one level down at `eager` true, so `mode` and `eager` are
// the record's other component.
//
// The twin's detach-before-update (lesson 14) and `@[noinline]` (lesson 15)
// have no Rust counterpart: `&mut` IS the unique reference the detaching
// manufactures, and `@[noinline]` is a Lean reference-count concern.  Each
// recorder is a plain insert, as con-leche's `memoEI`/`memoBI` are: the cap
// they once carried was removed by task #115 (`arena::core_state`'s module
// note).
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Core.lean:1042-1091 whnfCoreBody
/// con-leche: ConLeche/Cached/CoreC.lean:455-463 whnfCoreEasy
/// Lean twin: `proof/ConRon/Arena/Core.lean:1518-1532 whnfCoreStuckTag` — **the
/// head kinds `whnfCoreBody` answers with its own argument**, read off the
/// handle's constructor tag without decoding the node.
///
/// `whnfCoreBody`'s first six clauses are `pure e` (`sort`, `fvar`, `forallE`,
/// `lam`, `const`, `lit`), exactly `whnfCoreEasy`'s kinds; only `app` and
/// `proj` reduce, and `letE`/`bvar` fail.  `whnf_core_loop` tests them at every
/// step before the memo, in both modes, as the cited loop does.  Without the
/// test a step would spend a memo probe, a `view` decode, a `dup` and a memo
/// insert to learn the tag it already had in its hand.  On
/// the Mathlib 25 % prefix that is **61.25 M of the 164.95 M `whnfCore` misses
/// (37.1 %) and 9.57 M of the 33.85 M hits (28.3 %)**, and those 61.25 M rows
/// were also 37 % of the biggest per-declaration table.
///
/// The answer is `e` ITSELF, not a handle denoting the same term, so the
/// clause is handle-identical and the memo it bypasses could only ever have
/// answered `e` too.
pub fn whnf_core_stuck_tag(e: &EIdx) -> bool {
    let t: u32 = e.tag();
    if t == ETAG_APP {
        false
    } else if t == ETAG_PROJ {
        false
    } else if t == ETAG_LET_E {
        false
    } else if t == ETAG_BVAR {
        false
    } else {
        true
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:1109-1127 whnfStep
/// con-leche: ConLeche/Cached/CoreC.lean:569-577 whnfEasy
/// Lean twin: `proof/ConRon/Arena/Core.lean:2962-2965 whnfBody` — **the head
/// kinds `whnfBody` answers with its own argument**, again off the tag alone.
/// `whnfEasy`'s kinds plus `lam` (deviation below).
///
/// One iteration of the reduction loop is `whnfCore`, then `reduceNat`, then
/// `unfoldDefinition`, and it stops when the last two decline.  At `sort`,
/// `fvar`, `lam`, `forallE` and `lit`: `whnfCore` is the identity (above);
/// `reduceNat` matches only an `app`, so it is `none`; and `unfoldDefinition`
/// takes the head of the application spine, which for a non-`app` is the node
/// itself, and matches only a `const`, so it is `none` too.  The loop returns
/// its argument at the first step.
///
/// Deviation: `whnfEasy` leaves `lam` to the memo, as official `whnf` does;
/// the memo could only answer a `lam` with itself, so this test returns that
/// answer before the probe.
///
/// **`const` is NOT in this set** — that is exactly the node
/// `unfoldDefinition` unfolds — and `app`/`proj` are not, and `letE`/`bvar`
/// must still reach `whnfCore`'s failure.  On the prefix the five kinds are
/// **23.16 M of the 28.08 M `whnf` misses (82.5 %) and 11.07 M of the 12.41 M
/// hits (89.3 %)**.
pub fn whnf_stuck_tag(e: &EIdx) -> bool {
    let t: u32 = e.tag();
    if t == ETAG_SORT {
        true
    } else if t == ETAG_FVAR {
        true
    } else if t == ETAG_LAM {
        true
    } else if t == ETAG_FORALL_E {
        true
    } else if t == ETAG_LIT {
        true
    } else {
        false
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:1993-2000 whnfCoreSet` — record a
/// `whnfCore` answer.
pub fn whnf_core_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.whnf_core_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:2002-2009 whnfCoreCheapSet` — record
/// a CHEAP-mode `whnfCore` answer, in the cheap mode's own table.
pub fn whnf_core_cheap_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.whnf_core_cheap_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4285-4291 whnfSet` — record a
/// `whnf` answer.
pub fn whnf_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.whnf_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4293-4299 inferSet` — record a
/// full-grade `infer` answer.
pub fn infer_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.infer_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4301-4308 inferIOSet` — record an
/// io-grade `infer` answer, in the io grade's OWN table (con-leche's task #170
/// memo ruling).
pub fn infer_io_set(st: &mut AState, e: &EIdx, r: &EIdx) {
    let _ = st.caches.infer_io_c.insert(e.dup2(), r.dup2());
}

/// con-leche: ConLeche/Cached/CoreC.lean:613-626 memoBI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4310-4317 defeqSet` — record a
/// `defeq` verdict at the ORDERED pair, both signs (con-leche's `defeqC` stores
/// the `Bool` result `r`, which is what makes a negative memo sound).
pub fn defeq_set(st: &mut AState, a: &EIdx, b: &EIdx, r: bool) {
    let k: EIdxPair = eidx_pair(a, b);
    let _ = st.caches.defeq_c.insert(k, r);
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — the `whnfCoreC`
/// probe, over a *shared* state borrow so the map's borrow ends before the
/// miss branch writes (`con_ron_core::cached::core_c::whnf_core_probe`'s
/// reason, task #14's rule).
pub fn whnf_core_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.whnf_core_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — the
/// `whnfCoreCheapC` probe (the cheap mode's own table).
pub fn whnf_core_cheap_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.whnf_core_cheap_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — the `whnfC` probe.
pub fn whnf_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.whnf_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — the `inferC` probe.
pub fn infer_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.infer_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:593-611 memoEI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — the `inferIOC`
/// probe.
pub fn infer_io_probe(st: &AState, e: &EIdx) -> Option<EIdx> {
    match st.caches.infer_io_c.get(e) {
        Some(r) => Some(r.dup2()),
        None => None,
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:613-626 memoBI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — the `defeqC` probe
/// at the ORDERED pair.
pub fn defeq_probe(st: &AState, k: &EIdxPair) -> Option<bool> {
    match st.caches.defeq_c.get(k) {
        Some(r) => Some(*r),
        None => None,
    }
}

/// con-leche: ConLeche/Kernel/TypeChecker.lean:55-63 whnfCore
/// con-leche: ConLeche/Cached/CoreC.lean:2828-2835 whnfCoreI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot`
/// Lean twin: `proof/ConRon/Arena/CoreIO.lean:37-61 coreKnotIO` — **the
/// `whnfCore` slot**: the loop itself (`whnf_core_body`), which answers an easy
/// case off the tag and looks its terms up in the mode's memo.  At `LANE_FULL`
/// and `LANE_IO` alike (`coreKnotIO`'s slot *is* the full knot's, at the same
/// fuel).
pub fn knot_whnf_core(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    _lane: u32,
    fuel: u64,
    fe: &IFEnv,
    cheap: bool,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_WHNF_CORE)))
    } else {
        whnf_core_body(pers, st, mode, eager, LANE_FULL, fuel - 1, fe, cheap, depth, e)
    }
}

/// con-leche: ConLeche/Kernel/TypeChecker.lean:65-71 whnf
/// con-leche: ConLeche/Cached/CoreC.lean:2837-2847 whnfI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot`
/// Lean twin: `proof/ConRon/Arena/CoreIO.lean:37-61 coreKnotIO` — the `whnf` slot.
pub fn knot_whnf(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    _lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_WHNF)))
    } else if whnf_stuck_tag(e) {
        Ok(e.dup2())
    } else {
        match whnf_probe(st, e) {
            Some(r) => Ok(r),
            None => match whnf_top(pers, st, mode, eager, LANE_FULL, fuel - 1, fe, depth, e) {
                Err(er) => Err(er),
                Ok(r) => {
                    whnf_set(st, e, &r);
                    Ok(r)
                }
            },
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:2828-2835 whnfCoreI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — **the `whnfCoreIn` slot**: the head
/// normalisation that `whnf`'s loop asks for.
pub fn knot_whnf_core_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    _lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_WHNF_CORE)))
    } else {
        whnf_core_loop_in(pers, st, mode, eager, LANE_FULL, fuel - 1, fe, depth, WHNF_CORE_LOOP_FUEL, e)
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:2849-2868 whnfInI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — **the `whnfIn` slot**: `whnf` inside its
/// own loop, once a recursor is specialised.
pub fn knot_whnf_in(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    _lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_WHNF)))
    } else if whnf_stuck_tag(e) {
        Ok(e.dup2())
    } else {
        match whnf_lookup_in(pers, st, e) {
            Err(er) => Err(er),
            Ok(Some(r)) => Ok(r),
            Ok(None) => {
                match whnf_in_miss(pers, st, mode, eager, LANE_FULL, fuel - 1, fe, depth, e) {
                    Err(er) => Err(er),
                    Ok(r) => {
                        match whnf_store_in(pers, st, e, &r) {
                            Err(er) => Err(er),
                            Ok(()) => Ok(r),
                        }
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Cached/CoreC.lean:2870-2879 whnfRuleI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — **the `whnfRule` slot**: `whnf`'s loop on
/// a body that is stored, past the memo.
pub fn knot_whnf_rule(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    _lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_WHNF)))
    } else {
        whnf_rule_body(pers, st, mode, eager, LANE_FULL, fuel - 1, fe, depth, e)
    }
}

/// con-leche: ConLeche/Kernel/TypeChecker.lean:73-80 inferTypeCore
/// con-leche: ConLeche/Cached/CoreC.lean:2881-2898 inferI
/// con-leche: ConLeche/Kernel/TypeChecker.lean:82-89 inferTypeIO
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot`
/// Lean twin: `proof/ConRon/Arena/CoreIO.lean:37-61 coreKnotIO` — **the `infer`
/// slot.**  At `LANE_FULL` it is `inferBody` under `inferC`; at `LANE_IO` it is
/// `inferBodyIO` tied to the io knot, unmemoized (the leaf lane).
/// At `LANE_FULL` this is the cited `inferI` at `io := false`.
pub fn knot_infer(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_INFER)))
    } else if lane == LANE_IO {
        infer_body_io(pers, st, mode, eager, lane, false, fuel - 1, fe, depth, e)
    } else {
        match infer_probe(st, e) {
            Some(r) => Ok(r),
            None => match infer_body(pers, st, mode, eager, LANE_FULL, fuel - 1, fe, depth, e) {
                Err(er) => Err(er),
                Ok(r) => {
                    infer_set(st, e, &r);
                    Ok(r)
                }
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/TypeChecker.lean:82-89 inferTypeIO
/// con-leche: ConLeche/Cached/CoreC.lean:2881-2898 inferI
/// con-leche: ConLeche/Kernel/Core.lean:141-147 CoreFns.ioView
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot`
/// Lean twin: `proof/ConRon/Arena/CoreIO.lean:37-61 coreKnotIO` — **the `inferIO`
/// slot.**  At `LANE_FULL` it is the io body at every mode (con-leche task
/// #346: official's `infer_only`) under its own table (`inferIOC`): a hit in
/// one grade never serves the other (DESIGN.md §8.3, lesson 9).  `LANE_IO`'s
/// is its `infer` slot again.
/// At `LANE_FULL` this is the cited `inferI` at `io := true`.
pub fn knot_infer_io(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_INFER)))
    } else if lane == LANE_IO {
        infer_body_io(pers, st, mode, eager, lane, false, fuel - 1, fe, depth, e)
    } else {
        match infer_io_probe(st, e) {
            Some(r) => Ok(r),
            None => {
                match infer_body_io(pers, st, mode, eager, LANE_FULL, true, fuel - 1, fe, depth, e) {
                    Err(er) => Err(er),
                    Ok(r) => {
                        infer_io_set(st, e, &r);
                        Ok(r)
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Core.lean:141-147 CoreFns.ioView
/// con-leche: ConLeche/Cached/CoreC.lean:2881-2898 inferI
/// Lean twin: `proof/ConRon/Arena/Core.lean:196-201 CoreFnsA.ioView` — the knot
/// slot a body's `r.infer` call resolves to: the `infer` slot under the plain
/// record, the `inferIO` slot under its io view.  **This function IS the
/// `ioView` substitution in the port**: the knot is plain functions, so there
/// is no record whose `infer` field can be rebound.  It is the cached
/// `inferI` with its `io` flag passed through (`io` selects the grade and its
/// memo).
pub fn knot_infer_at(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    lane: u32,
    io: bool,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    if io {
        knot_infer_io(pers, st, mode, eager, lane, fuel, fe, depth, e)
    } else {
        knot_infer(pers, st, mode, eager, lane, fuel, fe, depth, e)
    }
}

/// con-leche: ConLeche/Kernel/TypeChecker.lean:91-97 isDefEqCore
/// con-leche: ConLeche/Cached/CoreC.lean:2900-2906 defeqI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot`
/// Lean twin: `proof/ConRon/Arena/CoreIO.lean:37-61 coreKnotIO` — the `defeq`
/// slot, memoized at the ORDERED pair.
pub fn knot_defeq(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    _lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_DEFEQ)))
    } else {
        let k: EIdxPair = eidx_pair(a, b);
        match defeq_probe(st, &k) {
            Some(r) => Ok(r),
            None => match defeq_body(pers, st, mode, eager, LANE_FULL, fuel - 1, fe, depth, a, b) {
                Err(er) => Err(er),
                Ok(r) => {
                    defeq_set(st, a, b, r);
                    Ok(r)
                }
            },
        }
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:633-646 CState.enterEager
/// con-leche: ConLeche/Cached/StateC.lean:629-631 CState.modeMemos
/// Lean twin: `proof/ConRon/Arena/Core.lean:4319-4334 enterEager` — **enter the
/// eager tower.**  With the flag clear (`eager` false) the plain memos move out
/// (returned), the stored eager ones move into the six fields, and the eager
/// slot is left empty (`ModeMemos::empty` allocates nothing).  Every table
/// moves, none is copied, so the comparison that follows mutates the eager
/// tables in place.  With the flag set the six fields already hold the eager
/// set: nothing moves.
pub fn enter_eager(st: &mut AState, eager: bool) -> Option<ModeMemos> {
    if eager {
        None
    } else {
        let em: ModeMemos = core::mem::replace(&mut st.caches.eager_memos, ModeMemos::empty());
        Some(ModeMemos {
            whnf_core_c: core::mem::replace(&mut st.caches.whnf_core_c, em.whnf_core_c),
            whnf_core_cheap_c: core::mem::replace(
                &mut st.caches.whnf_core_cheap_c,
                em.whnf_core_cheap_c,
            ),
            whnf_c: core::mem::replace(&mut st.caches.whnf_c, em.whnf_c),
            infer_c: core::mem::replace(&mut st.caches.infer_c, em.infer_c),
            infer_io_c: core::mem::replace(&mut st.caches.infer_io_c, em.infer_io_c),
            defeq_c: core::mem::replace(&mut st.caches.defeq_c, em.defeq_c),
            loops: core::mem::replace(&mut st.caches.loops, em.loops),
        })
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:648-658 CState.leaveEager
/// con-leche: ConLeche/Cached/StateC.lean:629-631 CState.modeMemos
/// Lean twin: `proof/ConRon/Arena/Core.lean:4336-4350 leaveEager` — **leave the
/// eager tower**: the six fields (now the eager tower's, with what the
/// comparison added) are stored back as the eager set, and the plain memos
/// `saved` return to the six fields; nothing moves when `enter_eager` moved
/// nothing.
pub fn leave_eager(st: &mut AState, saved: Option<ModeMemos>) {
    match saved {
        None => {}
        Some(mm) => {
            let em: ModeMemos = ModeMemos {
                whnf_core_c: core::mem::replace(&mut st.caches.whnf_core_c, mm.whnf_core_c),
                whnf_core_cheap_c: core::mem::replace(
                    &mut st.caches.whnf_core_cheap_c,
                    mm.whnf_core_cheap_c,
                ),
                whnf_c: core::mem::replace(&mut st.caches.whnf_c, mm.whnf_c),
                infer_c: core::mem::replace(&mut st.caches.infer_c, mm.infer_c),
                infer_io_c: core::mem::replace(&mut st.caches.infer_io_c, mm.infer_io_c),
                defeq_c: core::mem::replace(&mut st.caches.defeq_c, mm.defeq_c),
                loops: core::mem::replace(&mut st.caches.loops, mm.loops),
            };
            st.caches.eager_memos = em;
        }
    }
}

/// con-leche: ConLeche/Kernel/TypeChecker.lean:91-97 isDefEqCore
/// con-leche: ConLeche/Cached/CoreC.lean:2908-2914 defeqEI
/// con-leche: ConLeche/Cached/StateC.lean:660-678 withEagerMemos
/// Lean twin: `proof/ConRon/Arena/Core.lean:4352-4455 coreKnot` — **the eager slot**:
/// definitional equality in the eager tower, `defeq_body` at `eager` true
/// one level down (the flag holds for the comparison and everything it calls,
/// as official's `flet` scope does), memoized at the ordered pair in the
/// eager tower's own tables: `enter_eager` swaps the stored eager set in,
/// `leave_eager` stores it back with what the comparison added and restores
/// the plain memos (on both exits of the memo: con-leche's
/// `withEagerMemos mode (memoBI …)` with the bind pushed into the probe's
/// two branches).  An eager entry never serves a plain query, nor the other
/// way round; the mode-independent caches are shared.  A nested eager
/// comparison (`eager` already set) runs on the eager set as it is.  On
/// an error the plain memos are not put back, as con-leche's (the state is
/// not read after an error).
pub fn knot_defeq_e(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    eager: bool,
    _lane: u32,
    fuel: u64,
    fe: &IFEnv,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    if fuel == 0 {
        fail(CheckError::Internal(code_points(&M_FUEL_DEFEQ)))
    } else {
        let saved: Option<ModeMemos> = enter_eager(st, eager);
        let k: EIdxPair = eidx_pair(a, b);
        match defeq_probe(st, &k) {
            Some(r) => {
                leave_eager(st, saved);
                Ok(r)
            }
            None => {
                match defeq_body(pers, st, mode, true, LANE_FULL, fuel - 1, fe, depth, a, b) {
                    Err(er) => Err(er),
                    Ok(r) => {
                        defeq_set(st, a, b, r);
                        leave_eager(st, saved);
                        Ok(r)
                    }
                }
            }
        }
    }
}

/// con-leche: none — con-leche's knot is a `partial_fixpoint` without fuel (its task #684)
/// Lean twin: `proof/ConRon/Arena/Core.lean:4457-4463 checkFuel` — the shared fuel
/// for the checker core, counted in knot levels.  **Effectively unbounded**
/// (`2^62`, as `WHNF_CORE_LOOP_FUEL`): the fuel exists so that the knot is a
/// structural recursion the proofs can induct over, and running out of it is
/// an internal error (exit 3), never an accept.  Each knot level is native
/// recursion, so what bounds the depth is the native stack: every checker
/// thread is spawned with `STACK_BYTES` (3 GiB, `crates/con-ron`'s
/// `driver.rs`; the Lean runtime's default con-leche relies on is 1), and a
/// recursion deeper than it holds hits the thread's guard page, which the
/// Rust runtime turns into `thread … has overflowed its stack` and an abort
/// (exit 134) — an error, never an
/// accept.
pub const CHECK_FUEL: u64 = 4611686018427387904; // 2^62

// ---------------------------------------------------------------------------
// The fueled entry points (`Core.lean:2866-2923`)
//
// `ConLeche/Kernel/TypeChecker.lean`, whose seven (T) declarations live here
// because the arena has ONE knot (the twin's deviation 5): con-leche's
// `pureFns` is `coreKnot mode env id` at `CheckM` with no memo, and the
// arena's `coreKnot` already carries the memos, so `pureFnsA` is the same
// expression over handles.  `pureFnsA` itself has no Rust counterpart — a
// record of functions is what §3.4 rules out — and its place is taken by
// `LANE_FULL`, which every entry below passes.  `whnfCore` and `inferTypeIO`
// have no entry here: every caller goes to `knot_whnf_core` /
// `knot_infer_io` directly, as the twin's callers go to the knot.
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/TypeChecker.lean:65-71 whnf
/// con-leche: ConLeche/Cached/CheckerC.lean:162-164 opW
/// Lean twin: `proof/ConRon/Arena/Core.lean:4481-4486 whnf` — the full
/// reduction loop (fueled; the cited `opW` is this at `checkFuel`, which the
/// callers pass as `CHECK_FUEL`).
pub fn whnf(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    fuel: u64,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    knot_whnf(pers, st, mode, false, LANE_FULL, fuel, fe, depth, e)
}

/// con-leche: ConLeche/Kernel/TypeChecker.lean:73-80 inferTypeCore
/// con-leche: ConLeche/Cached/CheckerC.lean:157-160 opI
/// Lean twin: `proof/ConRon/Arena/Core.lean:4488-4494 inferTypeCore` —
/// full-grade type inference (fueled): the declaration front door's entry
/// (the cited `opI` is this at `checkFuel`, which the callers pass as
/// `CHECK_FUEL`).
pub fn infer_type_core(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    fuel: u64,
    depth: u64,
    e: &EIdx,
) -> Result<EIdx, CheckError> {
    knot_infer(pers, st, mode, false, LANE_FULL, fuel, fe, depth, e)
}

/// con-leche: ConLeche/Kernel/TypeChecker.lean:91-97 isDefEqCore
/// Lean twin: `proof/ConRon/Arena/Core.lean:4496-4500 isDefEqCore` —
/// definitional equality (fueled).
pub fn is_def_eq_core(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    fuel: u64,
    depth: u64,
    a: &EIdx,
    b: &EIdx,
) -> Result<bool, CheckError> {
    knot_defeq(pers, st, mode, false, LANE_FULL, fuel, fe, depth, a, b)
}

/// con-leche: ConLeche/Kernel/TypeChecker.lean:107-109 ensureSortCore
/// Lean twin: `proof/ConRon/Arena/Core.lean:4502-4506 ensureSortCore` —
/// `ensureSort` over the knot (fueled).
pub fn ensure_sort_core(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    fuel: u64,
    depth: u64,
    e: &EIdx,
) -> Result<LIdx, CheckError> {
    ensure_sort(pers, st, mode, false, LANE_FULL, fuel, fe, depth, e)
}

// ---------------------------------------------------------------------------
// The per-declaration bracket (`Core.lean:2925-2958`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/StateC.lean:617-625 CState.flushed
/// Lean twin: `proof/ConRon/Arena/Core.lean:4514-4520 flushCaches` — **what
/// the per-declaration bracket does to the caches**: it drops them whole,
/// which is con-leche's own `flushC`, the operation its driver runs at exactly
/// this point.
///
/// Task #97-P4c ported DESIGN.md §8.3's survivor policy instead — keep the
/// rows whose key AND value are persistent — which is sound and strictly more
/// caching; task #97f measured what it costs (`filter` is `O(table)` and the
/// survivors accumulate, so the fold pays `O(declarations × surviving rows)`:
/// 16 % of `Init`'s first 4 380 declarations' cycles, 213 s → 124 s).  The
/// twin's `Caches.dropScratchEntries` stays as the SPECIFICATION of a
/// surviving row, and so does `Caches::drop_scratch_entries` below it with
/// its eleven journals — P3 needs it to state that flushing is sound.
pub fn flush_caches(st: &mut AState) {
    st.caches.reset();
}

/// con-leche: none — **a job's bracket, closed** (DESIGN.md §8.3)
/// Lean twin: `proof/ConRon/Arena/Core.lean:4522-4530 dropScratch` —
/// the twin's `dropScratch` on a store that STAYS frozen (task #98-FREEZE): the
/// caches flushed and the scratch tiers emptied, the flag untouched.  A
/// worker's store is frozen for its whole life, so between two jobs it is
/// frozen with an empty scratch tier where the twin's is scratch-off; nothing
/// is interned there.
pub fn leave_record(st: &mut AState) {
    flush_caches(st);
    st.store.clear_scratch();
}

/// con-leche: none — **a job's bracket, opened** (DESIGN.md §8.3)
/// Lean twin: `proof/ConRon/Arena/Core.lean:4532-4539 enterScratch` —
/// the twin's `enterScratch` on an already frozen store (task #98-FREEZE): the
/// memos cleared and the scratch tiers emptied, the flag untouched.
pub fn enter_record(st: &mut AState) {
    st.memos.reset();
    st.store.clear_scratch();
}

// ---------------------------------------------------------------------------
// The differential test (`proof/ConRon/Arena/CoreTest.lean`)
// ---------------------------------------------------------------------------
#[cfg(test)]
mod tests {
    // Task #97-SWAP: this module's tests were a DIFFERENTIAL harness — every
    // one ran the subject here and `con-ron-core`'s `Expr`-tree twin of it on
    // the same fixture and compared the two outcomes, which is how the arena
    // was brought up beside the shipping checker (DESIGN.md §8.6).  The swap
    // deleted the twin: this IS the checker now, and there is nothing left to
    // compare against in-process.  `scripts/diff-e2e.sh` is the differential
    // test from here — 383 fixtures through the whole binary, against
    // con-leche's own verdicts — and it is a gate, not a unit test.
    use super::*;
    use crate::arena::intern::intern_expr;
    use crate::arena::store::EStore;
    use crate::kernel::level;

    /// A string literal's `List.cons` spine, 200 000 characters long, on a
    /// thread with a 1 MiB stack (task #169): a walk with one frame per
    /// character overflows it.
    #[test]
    fn str_lit_cons_spine_of_a_long_literal() {
        std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(|| {
                let pers: &PersTier = &PersTier::empty();
                let mut st = AState::init(EStore::empty());
                let c = intern_expr(pers, &mut st, &expr::sort(level::zero())).ok().unwrap();
                let s: Vec<u32> = (0..200_000u32).map(|i| 97 + i % 26).collect();
                let e = str_lit_cons_spine(pers, &mut st, &c, &c, &c, &s, 0).ok().unwrap();
                let e1 = str_lit_cons_spine(pers, &mut st, &c, &c, &c, &s, 1).ok().unwrap();
                // the spine from 0 is one cell onto the spine from 1, interned
                let lit = intern_e_lit(pers, &mut st, expr::literal_nat(nat::from_u64(97))).ok().unwrap();
                let ch = intern_e_app(pers, &mut st, c.dup2(), lit).ok().unwrap();
                let f = intern_e_app(pers, &mut st, c.dup2(), ch).ok().unwrap();
                let cell = intern_e_app(pers, &mut st, f, e1).ok().unwrap();
                assert!(cell.eq2(&e));
            })
            .unwrap()
            .join()
            .unwrap();
    }

    // --- operations on literals and the loops (con-leche's `CheckerIOTests.lean`,
    // `MajorConversion` and `LoopRuleFurther`; the twin's are in `CoreTest.lean`)

    use crate::arena::env::{ifenv_layer, ifenv_push, i_constant_info_dup};
    use crate::arena::intern::{intern_ci_list, intern_expr as ie};
    use crate::kernel::basis_names::{nat_name, nat_succ_name, nat_zero_name};
    use crate::kernel::core_k::{nat_mul_name, nat_pow_name};
    use crate::kernel::env::{BasisKind, ConstantInfo, ConstantVal, ReducibilityHint};
    use crate::kernel::expr::Expr;
    use crate::kernel::name;

    fn ok<T>(r: Result<T, CheckError>) -> T {
        match r {
            Ok(x) => x,
            Err(_) => panic!("the fixture must build"),
        }
    }

    fn pinned_state() -> AState {
        let mut st = AState::init(EStore::empty());
        ok(crate::arena::pins::intern_reserved_pins(&PersTier::empty(), &mut st));
        st
    }

    fn konst(n: Name) -> Expr {
        expr::mk_const(n, Vec::new())
    }

    fn nat_e() -> Expr {
        konst(nat_name())
    }

    fn num(n: Nat) -> Expr {
        expr::lit(expr::literal_nat(n))
    }

    fn small(n: u64) -> Expr {
        num(nat::from_u64(n))
    }

    fn nat_rec(z: Expr, s: Expr, m: Expr) -> Expr {
        let rec = name::mk_str(nat_name(), "rec".chars().map(|c| c as u32).collect());
        let motive = expr::lam(nat_e(), nat_e());
        let step = expr::lam(nat_e(), expr::lam(nat_e(), s));
        let r = expr::mk_const(rec, vec![level::succ(level::zero())]);
        expr::app(expr::app(expr::app(expr::app(r, motive), z), step), m)
    }

    /// The basis of `Nat`, never a proposition as an install finds it (a loop over it is specialised only
    /// then), and a `Nat.mul` by recursion on its second argument.
    fn mul_env(pers: &PersTier, st: &mut AState) -> IFEnv {
        let mut cs: Vec<ConstantInfo> = crate::kernel::basis_raw::basis_kind_decls(&BasisKind::NatK);
        match &mut cs[0] {
            ConstantInfo::IndInfo(_, caps) => caps.never_zero = true,
            _ => panic!("the first constant is the type"),
        }
        let ty = expr::forall_e(nat_e(), expr::forall_e(nat_e(), nat_e()));
        let body = nat_rec(konst(nat_zero_name()), expr::bvar(0), expr::bvar(0));
        cs.push(ConstantInfo::DefnInfo(
            ConstantVal { name: nat_mul_name(), level_params: Vec::new(), ty },
            expr::lam(nat_e(), expr::lam(nat_e(), body)),
            ReducibilityHint::Abbrev,
        ));
        let cs = ok(intern_ci_list(pers, st, &cs));
        let mut fe: IFEnv = ifenv_layer(0, 0, true, false);
        for c in cs.iter() {
            fe = ifenv_push(pers, fe, i_constant_info_dup(c));
        }
        fe
    }

    /// `whnf` of `e` with the loops evaluated partially or not: its answer is `v`, or it is refused; and
    /// a loop was specialised in the first case only.
    fn whnf_is(e: &Expr, v: Option<&Expr>) -> bool {
        [false, true].iter().all(|on| {
            let pers: &PersTier = &PersTier::empty();
            let mut st = pinned_state();
            st.pins.loop_partial_eval = *on;
            let fe = mul_env(pers, &mut st);
            let h = ok(ie(pers, &mut st, e));
            let r = whnf(pers, &mut st, &CheckMode::Verified, &fe, CHECK_FUEL, 0, &h);
            assert_eq!(has_specs(&st), *on);
            match (r, v) {
                (Ok(w), Some(v)) => w.eq2(&ok(ie(pers, &mut st, v))),
                (Err(CheckError::Invalid(_)), None) => true,
                _ => false,
            }
        })
    }

    /// A loop whose result is an operation on literals that is refused when it is computed: applied to
    /// a further argument the operation is unfolded, never computed.
    #[test]
    fn loop_rule_with_a_further_argument() {
        let refused = || {
            let two = expr::app(konst(nat_pow_name()), small(2));
            expr::app(two, small(1 << 40))
        };
        let mul = || expr::app(expr::app(konst(nat_mul_name()), refused()), small(0));
        let looped = |z: Expr| nat_rec(z, expr::bvar(0), small(3));
        let zero7 = expr::app(konst(nat_zero_name()), small(7));
        assert!(whnf_is(&looped(small(5)), Some(&small(5))));
        assert!(whnf_is(&expr::app(looped(mul()), small(7)), Some(&zero7)));
        let under_let = expr::let_e(nat_e(), small(1), looped(mul()));
        assert!(whnf_is(&expr::app(under_let, small(7)), Some(&zero7)));
        assert!(whnf_is(&looped(mul()), None));
    }

    /// A loop's exit is used as it is stored in the first run, and is normalised in the second; the
    /// recursive rule is normalised in the first, since the plain step before the loop counts.  The
    /// exit is an operation on literals that is refused when it is computed: its normalised form
    /// leaves it alone.
    #[test]
    fn a_rule_is_normalised_at_its_second_firing() {
        let pers: &PersTier = &PersTier::empty();
        let mut st = pinned_state();
        st.pins.loop_partial_eval = true;
        let fe = mul_env(pers, &mut st);
        let zero = ok(crate::arena::monad::intern_name(pers, &mut st, &nat_zero_name()));
        let succ = ok(crate::arena::monad::intern_name(pers, &mut st, &nat_succ_name()));
        for (n, exit_normalised) in [(7, false), (8, true)] {
            let refused = expr::app(expr::app(konst(nat_pow_name()), small(2)), small(1 << 40));
            let mul = expr::app(expr::app(konst(nat_mul_name()), refused), small(0));
            let e = expr::app(nat_rec(mul, expr::bvar(0), small(3)), small(n));
            let h = ok(ie(pers, &mut st, &e));
            let w = ok(whnf(pers, &mut st, &CheckMode::Verified, &fe, CHECK_FUEL, 0, &h));
            assert!(w.eq2(&ok(ie(pers, &mut st, &expr::app(konst(nat_zero_name()), small(n))))));
            assert!(has_fired(&st, 0, &succ) && has_fired(&st, 0, &zero));
            assert!(rule_c_probe(&st, &spec_key(0, &succ, 1)).is_some());
            assert_eq!(rule_c_probe(&st, &spec_key(0, &zero, 1)).is_some(), exit_normalised);
        }
    }

    /// A loop's rule that is stuck on another recursor keeps the major premise as it is reduced, and has
    /// an open `let` reduced: the premise is a variable, whether written so, as a β-redex or by a `let`.
    #[test]
    fn a_rule_keeps_the_reduced_major() {
        let pers: &PersTier = &PersTier::empty();
        let mut st = pinned_state();
        st.pins.loop_partial_eval = true;
        let fe = mul_env(pers, &mut st);
        let succ = ok(crate::arena::monad::intern_name(pers, &mut st, &nat_succ_name()));
        // from the outer loop's result `#ih` on, by recursion on the outer loop's variable
        let inner = |ih: u64, m: Expr| nat_rec(expr::bvar(ih), expr::bvar(0), m);
        let redex = inner(0, expr::app(expr::lam(nat_e(), expr::bvar(0)), expr::bvar(1)));
        let steps = [inner(0, expr::bvar(1)), redex, expr::let_e(nat_e(), expr::bvar(1), inner(1, expr::bvar(0)))];
        for step in steps {
            let e = nat_rec(small(1), step, small(4));
            let h = ok(ie(pers, &mut st, &e));
            let w = ok(whnf(pers, &mut st, &CheckMode::Verified, &fe, CHECK_FUEL, 0, &h));
            assert!(w.eq2(&ok(ie(pers, &mut st, &small(1)))));
            // the outer loop is the one with this step in its prefix
            let step = ok(get_app_args(pers, &st, CORE_WALK_FUEL, &h))[2].dup2();
            let k = st.caches.loops.specs.iter().position(|sr| sr.pre[2].eq2(&step)).unwrap();
            let rule = rule_c_probe(&st, &spec_key(k as u64, &succ, 0)).unwrap();
            // under the λ for the constructor's field, the inner loop on that field
            let body = view_bind(pers, &st, &rule).unwrap().1;
            assert!(ok(crate::arena::loop_spec::spec_head(pers, &st, &body)).is_some());
            let args = ok(get_app_args(pers, &st, CORE_WALK_FUEL, &body));
            assert_eq!(view_bvar(pers, &st, &args[args.len() - 1]), Some(0));
        }
    }

    /// What a loop's rule leaves unevaluated is a marker at its variables, `R a (M b a)`, and the marker's
    /// term is normalised when it is evaluated.
    #[test]
    fn an_unevaluated_argument_is_a_marker() {
        let pers: &PersTier = &PersTier::empty();
        let mut st = pinned_state();
        st.pins.loop_partial_eval = true;
        let fe = mul_env(pers, &mut st);
        let succ = ok(crate::arena::monad::intern_name(pers, &mut st, &nat_succ_name()));
        // `R (n + 1) x := R n (x * n)`, with the accumulator `x` a further argument
        let mul = expr::app(expr::app(konst(nat_mul_name()), expr::bvar(0)), expr::bvar(2));
        let step = expr::lam(nat_e(), expr::app(expr::bvar(1), mul));
        let e = expr::app(nat_rec(expr::lam(nat_e(), expr::bvar(0)), step, small(4)), small(5));
        let h = ok(ie(pers, &mut st, &e));
        let w = ok(whnf(pers, &mut st, &CheckMode::Verified, &fe, CHECK_FUEL, 0, &h));
        assert!(w.eq2(&ok(ie(pers, &mut st, &small(0)))));
        let rule = rule_c_probe(&st, &spec_key(0, &succ, 1)).unwrap();
        let body = ok(lam_body(pers, &st, 2, &rule));
        let arg = ok(get_app_args(pers, &st, CORE_WALK_FUEL, &body))[1].dup2();
        let i = ok(spec_num(pers, &st, &ok(get_app_fn(pers, &st, CORE_WALK_FUEL, &arg)))).unwrap();
        let sr = spec_at(&st, i).unwrap();
        assert!(is_marker(&sr) && sr.k == 2);
        assert_eq!(ok(get_app_args(pers, &st, CORE_WALK_FUEL, &arg)).len(), 2);
        assert!(ok(crate::arena::loop_spec::spec_head(pers, &st, &arg)).is_none());
        assert!(rule_c_probe(&st, &spec_key(i, &sr.rec_n, 0)).is_some());
    }

    /// A chain of projections of a specialised recursor is one recursor, projected by all of them.
    #[test]
    fn projections_of_a_loop_are_folded() {
        let pers: &PersTier = &PersTier::empty();
        let mut st = pinned_state();
        st.pins.loop_partial_eval = true;
        let fe = mul_env(pers, &mut st);
        let h = ok(ie(pers, &mut st, &nat_rec(small(1), expr::bvar(0), small(3))));
        ok(whnf(pers, &mut st, &CheckMode::Verified, &fe, CHECK_FUEL, 0, &h));
        let sn = ok(crate::arena::monad::intern_name(pers, &mut st, &nat_name()));
        let r = ok(crate::arena::loop_spec::spec_const(pers, &mut st, 0));
        let three = ok(ie(pers, &mut st, &small(3)));
        let r3 = ok(intern_e_app(pers, &mut st, r, three.dup2()));
        let p1 = ok(intern_e_proj(pers, &mut st, sn.dup2(), 1, r3));
        let p2 = ok(intern_e_proj(pers, &mut st, sn.dup2(), 0, p1));
        let p3 = ok(intern_e_proj(pers, &mut st, sn.dup2(), 2, p2));
        let v = ok(resolve_head(pers, &mut st, &CheckMode::Verified, &fe, &p3)).unwrap();
        let (i, sr) = ok(crate::arena::loop_spec::spec_head(pers, &st, &v)).unwrap();
        assert_eq!(sr.projs.iter().map(|p| p.1).collect::<Vec<u64>>(), vec![1, 0, 2]);
        let c = ok(crate::arena::loop_spec::spec_const(pers, &mut st, i));
        assert!(v.eq2(&ok(intern_e_app(pers, &mut st, c, three))));
        // of a term that is neither a loop nor a constructor application nothing is resolved
        let q1 = ok(intern_e_proj(pers, &mut st, sn.dup2(), 1, h));
        let q2 = ok(intern_e_proj(pers, &mut st, sn, 0, q1));
        assert!(ok(resolve_head(pers, &mut st, &CheckMode::Verified, &fe, &q2)).is_none());
    }

    /// A literal over the maximum size is refused as a major premise, in the conversion and on its own.
    #[test]
    fn a_big_major_is_refused() {
        let pers: &PersTier = &PersTier::empty();
        let big = || nat::add(&nat::from_u64(u64::MAX), &nat::from_u64(1));
        let run = |limit: u64, n: Nat, nat_lit: bool| {
            let mut st = pinned_state();
            st.pins.max_nat_size = nat::from_u64(limit);
            let fe: IFEnv = ifenv_layer(0, 0, nat_lit, false);
            let h = ok(ie(pers, &mut st, &num(n)));
            let alone = refuse_big_major(pers, &st, &fe, &h).is_ok();
            assert_eq!(alone, lit_to_ctor_if_nat(pers, &mut st, &fe, &h).is_ok());
            alone
        };
        assert!(run(16, big(), true));
        assert!(!run(8, big(), true));
        assert!(run(8, nat::from_u64(u64::MAX), true));
        assert!(run(8, big(), false));
    }
}
