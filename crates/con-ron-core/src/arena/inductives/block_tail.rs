//! `arena::inductives::block_tail` — the inductive block's check.
//!
//! The Rust twin of `proof/ConRon/Arena/Inductives/BlockTail.lean`, which is
//! `ConLeche/Kernel/Inductives/BlockTail.lean` over handles — `checkBlock`,
//! the block's check and install — at the executed tier's discipline:
//! `ConLeche/Cached/CheckerC.lean`'s `checkBlockKS`/`checkBlockPassS`/
//! `checkBlockTailS`/`reduceMemberS`, whose flushes at the environment
//! transitions are the arena's (task #97g item 4; the arena has one core, the
//! cached one).
//!
//! ## The twin's deviations
//!
//! * **`BlockPass` is not generic** in the environment representation:
//!   con-leche parameterises it because it has two (`Env` and `FEnv`); the
//!   arena has one.
//! * **The index is threaded by value**, and the recursor stage hands it
//!   back (`arena::inductives::gen_rec`'s module note).
//! * **The rule-less generated recursors are pushed in place and popped**
//!   (`cons_block_recs_bare_temp`, `gen_rec::class_fe_r_pop`), where con-leche's
//!   cached driver reads an overlay on the constructors' index
//!   (`FEnv.overlay`): the same read-only environment, a flush entering and
//!   leaving it, and no copy of the index.
//! * **The block's install is pushed onto the constructors' environment the
//!   checks built**, not onto a kept copy of the environment the block was
//!   checked at: `check_block_tail` hands that environment back, and it holds
//!   exactly `blockFormers p₀` and `blockCtors p₀` above the original (the
//!   formers are consed as declared, and `blockCapsAt` reads neither the sort
//!   the pass completes nor the members' reduced telescopes).  So the push of
//!   the recursors and the tables there (`install::block_recs`, the tables
//!   `install::block_tables` built once after the pass) is con-leche's
//!   `pushDelta (blockConstants p₀) Q` on the original, with no copy of the
//!   index.

use super::block_install;
use super::block_shape;
use super::block_shape::{shape_member_names, BlockShape, MemberShape};
use super::class_read::ClassRead;
use super::gen_rec;
use super::positivity;
use super::positivity::{nest_seeds, NestCtorNf, NestFieldKind};
use super::rec_check;
use super::rec_check::TargetMajor;
use super::stream_recs;
use super::struct_install;
use crate::arena::checker_base;
use crate::arena::core;
use crate::arena::env;
use crate::arena::env::{IConstantInfo, IConstantVal, IFEnv, IProjTable};
use crate::arena::handle::{EIdx, NIdx};
use crate::arena::install;
use crate::arena::monad::{fail, AState};
use crate::arena::pins;
use crate::arena::store::PersTier;
use crate::kernel::core_types;
use crate::kernel::core_types::{code_points, CheckError};
use crate::kernel::env::CheckMode;
use crate::ron::hashmap::Dup;

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `direct rec: duplicate constructor`, as code points.
pub const M_DUP_CTOR: [u32; 33] = [
    100, 105, 114, 101, 99, 116, 32, 114, 101, 99, 58, 32, 100, 117, 112, 108, 105, 99, 97, 116,
    101, 32, 99, 111, 110, 115, 116, 114, 117, 99, 116, 111, 114,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// ``direct rec: a family at a `Bool` constructor's name``, as code points.
pub const M_BOOL_NAME: [u32; 51] = [
    100, 105, 114, 101, 99, 116, 32, 114, 101, 99, 58, 32, 97, 32, 102, 97, 109, 105, 108, 121, 32,
    97, 116, 32, 97, 32, 96, 66, 111, 111, 108, 96, 32, 99, 111, 110, 115, 116, 114, 117, 99, 116,
    111, 114, 39, 115, 32, 110, 97, 109, 101,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `this family stored at a definition`, as code points (the interpolated name dropped).
pub const M_AT_DEFINITION: [u32; 34] = [
    116, 104, 105, 115, 32, 102, 97, 109, 105, 108, 121, 32, 115, 116, 111, 114, 101, 100, 32, 97,
    116, 32, 97, 32, 100, 101, 102, 105, 110, 105, 116, 105, 111, 110,
];

/// con-leche: none — the port stores every Lean `String` as `Vec<u32>` code points (DESIGN.md §3.3)
/// `direct sum: a type former's declared type and its reduct differ`, as code points.
pub const M_REDUCT_DIFFERS: [u32; 63] = [
    100, 105, 114, 101, 99, 116, 32, 115, 117, 109, 58, 32, 97, 32, 116, 121, 112, 101, 32, 102,
    111, 114, 109, 101, 114, 39, 115, 32, 100, 101, 99, 108, 97, 114, 101, 100, 32, 116, 121, 112,
    101, 32, 97, 110, 100, 32, 105, 116, 115, 32, 114, 101, 100, 117, 99, 116, 32, 100, 105, 102,
    102, 101, 114,
];

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:24-42 BlockPass
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:50-62 BlockPass` — **what one
/// pass over the formers, the constructors and the classes yields**: the
/// environment holding all k formers, the completed record (the sort read),
/// the positivity function's field kinds, the canonical parameters, the
/// pre-pass's reading, the classes, and the positivity check's table.
pub struct BlockPass {
    pub env1: IFEnv,
    pub p: BlockShape,
    pub kinds: Vec<Vec<Vec<NestFieldKind>>>,
    pub params: Vec<EIdx>,
    pub rd: ClassRead,
    pub cls: Vec<TargetMajor>,
    pub tbl: Vec<NestCtorNf>,
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:44-62 checkBlockPass
/// con-leche: ConLeche/Cached/CheckerC.lean:218-232 checkBlockPassS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:64-83 checkBlockPass` — **one
/// pass over the formers, the constructors and the classes** at the block's
/// `is_rec` verdict: the formers (and the flush entering the environment
/// that holds them all), the constructors, the classes, and the positivity
/// check as ONE walk — the members' root frame, then every outside class.
pub fn check_block_pass(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: IFEnv,
    p0: &BlockShape,
    is_rec: bool,
) -> Result<BlockPass, CheckError> {
    match block_install::check_block_inds(pers, st, mode, fe, p0, is_rec) {
        Err(e) => Err(e),
        Ok((fe1, p1)) => {
            core::flush_caches(st);
            match block_install::check_block_ctors(pers, st, mode, &fe1, &fe1, &p1, 0) {
                Err(e) => Err(e),
                Ok(()) => check_block_pass_classes(pers, st, mode, fe1, p1),
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:44-62 checkBlockPass
/// con-leche: ConLeche/Cached/CheckerC.lean:218-232 checkBlockPassS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:64-83 checkBlockPass` — the
/// walk's context, the classes, the root frame and the seeds.
pub fn check_block_pass_classes(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe1: IFEnv,
    p1: BlockShape,
) -> Result<BlockPass, CheckError> {
    match block_install::block_nest_ctx(pers, st, &p1) {
        Err(e) => Err(e),
        Ok((ctx, holes)) => match gen_rec::check_block_classes(pers, st, mode, &fe1, &p1, &ctx.params) {
            Err(e) => Err(e),
            Ok((rd, ms)) => match block_install::check_block_positivity(pers, st, mode, &fe1, &p1) {
                Err(e) => Err(e),
                Ok((outs, pos)) => match gen_rec::class_seeds(pers, st, &ctx, &holes, &ms, 0, Vec::new()) {
                    Err(e) => Err(e),
                    Ok(seeds) => match nest_seeds(pers, st, mode, &fe1, &ctx, &seeds, 0, pos) {
                        Err(e) => Err(e),
                        Ok(ns) => {
                            let params: Vec<EIdx> = env::eidx_vec_dup(&ctx.params);
                            Ok(BlockPass {
                                env1: fe1,
                                p: p1,
                                kinds: block_install::nest_out_kinds(&outs, 0, Vec::new()),
                                params,
                                rd,
                                cls: ms,
                                tbl: ns.ctor_nfs,
                            })
                        }
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:64-77 checkBlockRec
/// con-leche: ConLeche/Cached/CheckerC.lean:234-257 checkBlockTailS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:85-94 checkBlockRec` — **the
/// installer's recursor stage**: the GENERATED recursor stage at the
/// constructors' environment, on the stream's own recursor family (the raw
/// `block`), the pass's classes and table, and the container bit.
#[allow(clippy::too_many_arguments)]
#[allow(clippy::type_complexity)]
pub fn check_block_rec(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: IFEnv,
    p: &BlockShape,
    nested: bool,
    params: &Vec<EIdx>,
    tbl: &Vec<NestCtorNf>,
    rd: &ClassRead,
    ms: &Vec<TargetMajor>,
    block: &Vec<IConstantInfo>,
) -> Result<(IFEnv, Vec<(IConstantVal, TargetMajor, Vec<EIdx>)>), CheckError> {
    gen_rec::gen_rec_check(pers, st, mode, fe, p, nested, params, tbl, rd, ms, block)
}

/// con-leche: ConLeche/Kernel/CheckDecl.lean:38-189 checkDeclKind
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove block_tail::cons_block_recs_temp_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:96-107 consBlockRecsTemp` —
/// **constants consed TEMPORARILY**: `infos` from `i` on, pushed in place
/// (`iota_read::block_reads_at`: the block's install, against which every
/// recursor it installs reads).  Returns the rows the pushes displaced, for
/// `gen_rec::class_fe_r_pop`.
pub fn cons_block_recs_temp(
    pers: &PersTier,
    infos: &Vec<IConstantInfo>,
    i: usize,
    fe: IFEnv,
    prevs: Vec<(NIdx, Option<u64>)>,
) -> (IFEnv, Vec<(NIdx, Option<u64>)>) {
    if i >= infos.len() {
        (fe, prevs)
    } else {
        let n: NIdx = env::i_constant_info_name(&infos[i]);
        let mut fe2: IFEnv = fe;
        let prev: Option<u64> = env::ifenv_push_temp(pers, &mut fe2, env::i_constant_info_dup(&infos[i]));
        let mut ps: Vec<(NIdx, Option<u64>)> = prevs;
        ps.push((n, prev));
        cons_block_recs_temp(pers, infos, i + 1, fe2, ps)
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockInstall.lean:333-341 consBlockRecsBare
/// con-leche: ConLeche/Cached/IndRec.lean:41-45 blockRecInfosBare
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:109-125 consBlockRecsBareTemp` —
/// **the generated family consed WITHOUT its rules, TEMPORARILY**: from `i`
/// on, each generated recursor at its record's major index and rule prefix,
/// K flag `false`, no rule, pushed in place (the environment the generated
/// rules are typed at; con-leche's `out.map fun t => (t.1, t.2.1.nIdx)`, whose
/// index counts are not read).  Returns the rows the pushes displaced, for
/// `gen_rec::class_fe_r_pop`.
#[allow(clippy::type_complexity)]
pub fn cons_block_recs_bare_temp(
    pers: &PersTier,
    p: &BlockShape,
    out: &Vec<(IConstantVal, TargetMajor, Vec<EIdx>)>,
    i: usize,
    fe: IFEnv,
    prevs: Vec<(NIdx, Option<u64>)>,
) -> (IFEnv, Vec<(NIdx, Option<u64>)>) {
    if i >= out.len() {
        (fe, prevs)
    } else {
        let n: NIdx = out[i].0.name.dup2();
        let mut fe2: IFEnv = fe;
        let prev: Option<u64> = env::ifenv_push_temp(
            pers,
            &mut fe2,
            IConstantInfo::RecInfo(
                env::i_constant_val_dup(&out[i].0),
                block_shape::major_idx_at(p, i as u64),
                block_shape::rule_prefix_at(p, i as u64),
                false,
                Vec::new(),
            ),
        );
        let mut ps: Vec<(NIdx, Option<u64>)> = prevs;
        ps.push((n, prev));
        cons_block_recs_bare_temp(pers, p, out, i + 1, fe2, ps)
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:92-96 checkBlockBound
/// con-leche: ConLeche/Cached/IndBlock.lean:189-192 checkBlockBoundC
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:127-134 checkBlockBound` — **the
/// ordinary field bound at a `bounded_prop` block**: the constructors' stage
/// again, at the block taken as no proposition, so that every field's sort is
/// at most the result sort.
pub fn check_block_bound(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    p: &BlockShape,
) -> Result<(), CheckError> {
    if block_shape::bounded_prop(p) {
        let mut q: BlockShape = block_shape::block_shape_dup(p);
        q.is_prop = false;
        block_install::check_block_ctors(pers, st, mode, fe, fe, &q, 0)
    } else {
        Ok(())
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:98-104 checkBlockTables
/// con-leche: ConLeche/Cached/IndTail.lean:185-190 checkBlockTablesC
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:136-144 checkBlockTables` — **the
/// checks of the block's projection tables** (`install::block_tables`) from
/// table `i` on, at the environment holding the formers and the constructors.
pub fn check_block_tables(
    pers: &PersTier,
    st: &mut AState,
    fe: &IFEnv,
    q: &Vec<IProjTable>,
    i: usize,
) -> Result<(), CheckError> {
    if i >= q.len() {
        Ok(())
    } else {
        match struct_install::check_struct_proj_table(pers, st, &q[i], fe) {
            Err(e) => Err(e),
            Ok(()) => check_block_tables(pers, st, fe, q, i + 1),
        }
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:106-125 checkBlockTail
/// con-leche: ConLeche/Cached/CheckerC.lean:234-257 checkBlockTailS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:158-193 checkBlockTail` —
/// **the stream's recursors against the generated ones**: the K flags, then
/// the generated family pushed WITHOUT its rules (`cons_block_recs_bare_temp`:
/// no ι step of the block's own recursors takes part in the comparison, so a
/// stream rule that is the generated one only after ι is rejected), a flush
/// entering it, the comparison (at a block whose recursors carry no rules,
/// against the generated ones without rules or constructors,
/// `rec_check::rule_out_all`), the pushes undone, a flush leaving it, and the
/// checks of the block's projection tables `q` at the constructors'
/// environment, which is handed back.
pub fn check_block_tail_stream(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    p: &BlockShape,
    out: &Vec<(IConstantVal, TargetMajor, Vec<EIdx>)>,
    q: &Vec<IProjTable>,
    fe: IFEnv,
) -> Result<IFEnv, CheckError> {
    match stream_recs::stream_k_check(p, &p.recs, out, 0) {
        Err(e) => Err(e),
        Ok(()) => {
            let nl: bool = fe.nat_lit;
            let sl: bool = fe.str_lit;
            let (fe_b, prevs) = cons_block_recs_bare_temp(pers, p, out, 0, fe, Vec::new());
            core::flush_caches(st);
            let checked: Result<(), CheckError> = if block_shape::no_rules(p) {
                let out_r: Vec<(IConstantVal, TargetMajor, Vec<EIdx>)> = rec_check::rule_out_all(out, 0, Vec::new());
                stream_recs::stream_recs_check(pers, st, mode, &fe_b, &p.recs, &out_r, 0)
            } else {
                stream_recs::stream_recs_check(pers, st, mode, &fe_b, &p.recs, out, 0)
            };
            match checked {
                Err(e) => Err(e),
                Ok(()) => {
                    let mut fe2: IFEnv = gen_rec::class_fe_r_pop(fe_b, &prevs, prevs.len());
                    env::ifenv_set_flags(&mut fe2, nl, sl);
                    core::flush_caches(st);
                    match check_block_tables(pers, st, &fe2, q, 0) {
                        Err(e) => Err(e),
                        Ok(()) => Ok(fe2),
                    }
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:106-125 checkBlockTail
/// con-leche: ConLeche/Cached/CheckerC.lean:234-257 checkBlockTailS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:158-193 checkBlockTail` — **the
/// checks after the pass**: the index binders' sorts, the constructors consed
/// (and the flush entering that environment), the generated recursors, the
/// stream's recursors against them and the block's projection tables
/// `tables`.  Returns the constructors' environment (the module note's last
/// deviation).
pub fn check_block_tail(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    block: &Vec<IConstantInfo>,
    q: BlockPass,
    tables: &Vec<IProjTable>,
) -> Result<IFEnv, CheckError> {
    match check_block_flags(pers, st, &q) {
        Err(e) => Err(e),
        Ok(()) => match check_block_bound(pers, st, mode, &q.env1, &q.p) {
            Err(e) => Err(e),
            Ok(()) => check_block_tail_ctors(pers, st, mode, block, q, tables),
        },
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:106-125 checkBlockTail
/// con-leche: ConLeche/Cached/CheckerC.lean:234-257 checkBlockTailS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:146-156 checkBlockFlags` — the
/// declared feature flags validated (`stream_recs::block_flags_check`, at
/// official's `is_rec` of the pass's record, its classes and the formers'
/// environment); a block without declared flags reads nothing.
pub fn check_block_flags(pers: &PersTier, st: &mut AState, q: &BlockPass) -> Result<(), CheckError> {
    match &q.p.flags {
        None => Ok(()),
        Some(_) => match block_install::block_is_rec(pers, st, &q.p) {
            Err(e) => Err(e),
            Ok(is_rec) => stream_recs::block_flags_check(pers, st, &q.p, is_rec, &q.cls, &q.env1),
        },
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:106-125 checkBlockTail
/// con-leche: ConLeche/Cached/CheckerC.lean:234-257 checkBlockTailS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:158-193 checkBlockTail` — from
/// the index binders' sorts on: the constructors consed (and the flush
/// entering that environment), the generated recursors, and the stream's
/// recursors against them (`check_block_tail_stream`).
pub fn check_block_tail_ctors(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    block: &Vec<IConstantInfo>,
    q: BlockPass,
    tables: &Vec<IProjTable>,
) -> Result<IFEnv, CheckError> {
    match block_install::check_block_idx_sorts(pers, st, mode, &q.env1, &q.p, 0) {
        Err(e) => Err(e),
        Ok(()) => {
            let groups: Vec<(NIdx, Vec<(IConstantVal, u64)>)> =
                block_shape::ctor_groups(&q.p.members, 0, Vec::new());
            let fe2: IFEnv = block_install::cons_block_ctors(pers, q.p.n_p, &groups, 0, q.env1);
            core::flush_caches(st);
            let nested: bool = rec_check::block_nested_bit(&q.p, &q.kinds);
            match check_block_rec(pers, st, mode, fe2, &q.p, nested, &q.params, &q.tbl, &q.rd, &q.cls, block) {
                Err(e) => Err(e),
                Ok((fe2b, out)) => check_block_tail_stream(pers, st, mode, &q.p, &out, tables, fe2b),
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The block's check
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:129-138 declinedAtDefinition
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:197-203 declinedAtDefinition` — **the
/// families declined at a definition**: the names a literal's meaning applies
/// (`String.ofByteArray`, `List.nil`, `List.cons`, `ByteArray.mk`, `Array.mk`,
/// `UInt8.ofNat`), and `Bool`, in the cited order.
pub fn declined_at_definition(st: &AState) -> Result<Vec<NIdx>, CheckError> {
    match pins::pin_string_of_byte_array(st) {
        Err(e) => Err(e),
        Ok(a) => match pins::pin_list_nil(st) {
            Err(e) => Err(e),
            Ok(b) => match pins::pin_list_cons(st) {
                Err(e) => Err(e),
                Ok(c) => match pins::pin_bool(st) {
                    Err(e) => Err(e),
                    Ok(d) => match pins::pin_byte_array_mk(st) {
                        Err(e) => Err(e),
                        Ok(f) => match pins::pin_array_mk(st) {
                            Err(e) => Err(e),
                            Ok(g) => match pins::pin_uint8_of_nat(st) {
                                Err(e) => Err(e),
                                Ok(h) => {
                                    let mut ns: Vec<NIdx> = Vec::new();
                                    ns.push(a);
                                    ns.push(b);
                                    ns.push(c);
                                    ns.push(d);
                                    ns.push(f);
                                    ns.push(g);
                                    ns.push(h);
                                    Ok(ns)
                                }
                            },
                        },
                    },
                },
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:140-152 reduceMember
/// con-leche: ConLeche/Cached/CheckerC.lean:259-270 reduceMemberS
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove block_tail::reduce_member_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:205-222 reduceMember` — **a
/// member's former at its telescope**, official's `whnf` loop where the
/// declared type does not show it: the declared type checked, reduced, and
/// the two compared; a member already at its telescope as it is.
pub fn reduce_member(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    ms: &MemberShape,
    n_p: u64,
) -> Result<MemberShape, CheckError> {
    match core::former_def_headed(pers, st, &ms.cv_t) {
        Err(e) => Err(e),
        Ok(false) => Ok(block_shape::member_shape_dup(ms)),
        Ok(true) => match declined_at_definition(st) {
            Err(e) => Err(e),
            Ok(declined) => {
                if positivity::names_contain(&declined, &ms.cv_t.name, 0) {
                    fail(core_types::not_implemented(code_points(&M_AT_DEFINITION)))
                } else {
                    reduce_member_checked(pers, st, mode, fe, ms, n_p)
                }
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:140-152 reduceMember
/// con-leche: ConLeche/Cached/CheckerC.lean:259-270 reduceMemberS
/// con-leche: CHANGED since 2605918c — re-port, re-test, re-prove block_tail::reduce_member_checked_refines, then delete this line
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:205-222 reduceMember` — the inner
/// `do` block: the constant check, the reduct (`reducedFormer`) and the
/// definitional comparison of the two types.
pub fn reduce_member_checked(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    ms: &MemberShape,
    n_p: u64,
) -> Result<MemberShape, CheckError> {
    match checker_base::check_constant_val(pers, st, mode, fe, &ms.cv_t, false, false, false) {
        Err(e) => Err(e),
        Ok(()) => match positivity::reduced_former(pers, st, mode, fe, &ms.cv_t, n_p + ms.n_idx) {
            Err(e) => Err(e),
            Ok(cv_r) => match core::is_def_eq_core(pers, st, mode, fe, core::CHECK_FUEL, 0, &ms.cv_t.ty, &cv_r.ty) {
                Err(e) => Err(e),
                Ok(false) => fail(core_types::invalid(code_points(&M_REDUCT_DIFFERS))),
                Ok(true) => Ok(MemberShape {
                    cv_t: cv_r,
                    declared: env::i_constant_val_dup(&ms.declared),
                    n_idx: ms.n_idx,
                    ctors: block_shape::ctors_dup(&ms.ctors, 0, Vec::new()),
                }),
            },
        },
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:154-161 reduceMembers
/// con-leche: ConLeche/Cached/CheckerC.lean:272-279 reduceMembersS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:224-234 reduceMembers` — the members
/// from `i` on, each at its telescope, a flush before each (the cached
/// twin's).
pub fn reduce_members(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: &IFEnv,
    n_p: u64,
    ms: &Vec<MemberShape>,
    i: usize,
    out: Vec<MemberShape>,
) -> Result<Vec<MemberShape>, CheckError> {
    if i >= ms.len() {
        Ok(out)
    } else {
        core::flush_caches(st);
        match reduce_member(pers, st, mode, fe, &ms[i], n_p) {
            Err(e) => Err(e),
            Ok(m) => {
                let mut o: Vec<MemberShape> = out;
                o.push(m);
                reduce_members(pers, st, mode, fe, n_p, ms, i + 1, o)
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:163-179 checkBlock
/// con-leche: ConLeche/Cached/CheckerC.lean:281-293 checkBlockKS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:236-266 checkBlock` — **check
/// an inductive block and install it**: the distinct names, no member at a
/// `Bool` constructor's name, each former reduced to its telescope once
/// (official's `check_inductive_types`), the flush, the pass at official's
/// `is_rec` (`blockIsRec`, read off the block as declared), the projection
/// tables read off the block, the checks after it (the tables' among them),
/// and the block's install (`install::block_recs` and the same tables on the
/// constructors' environment: the module note's last deviation).
pub fn check_block(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: IFEnv,
    block: &Vec<IConstantInfo>,
    p0: &BlockShape,
) -> Result<IFEnv, CheckError> {
    let ctor_names: Vec<NIdx> =
        rec_check::ctor_names(&block_shape::all_ctors(&p0.members, 0, Vec::new()), 0, Vec::new());
    let names: Vec<NIdx> = shape_member_names(p0);
    if !checker_base::name_nodup(&ctor_names) || !checker_base::name_nodup(&names) {
        fail(core_types::invalid(code_points(&M_DUP_CTOR)))
    } else {
        match pins::pin_bool_true(st) {
            Err(e) => Err(e),
            Ok(bt) => match pins::pin_bool_false(st) {
                Err(e) => Err(e),
                Ok(bf) => {
                    if positivity::names_contain(&names, &bt, 0) || positivity::names_contain(&names, &bf, 0) {
                        fail(core_types::invalid(code_points(&M_BOOL_NAME)))
                    } else {
                        check_block_reduced(pers, st, mode, fe, block, p0)
                    }
                }
            },
        }
    }
}

/// con-leche: ConLeche/Kernel/Inductives/BlockTail.lean:163-179 checkBlock
/// con-leche: ConLeche/Cached/CheckerC.lean:281-293 checkBlockKS
/// Lean twin: `proof/ConRon/Arena/Inductives/BlockTail.lean:236-266 checkBlock` — after the
/// name checks: the members reduced, the flush, the pass, the projection
/// tables read off the block's `proj_members` once (an internal error where a constructor is
/// too short for them), the tail, which checks those tables, and the install,
/// which pushes the same tables.
pub fn check_block_reduced(
    pers: &PersTier,
    st: &mut AState,
    mode: &CheckMode,
    fe: IFEnv,
    block: &Vec<IConstantInfo>,
    p0: &BlockShape,
) -> Result<IFEnv, CheckError> {
    match reduce_members(pers, st, mode, &fe, p0.n_p, &p0.members, 0, Vec::new()) {
        Err(e) => Err(e),
        Ok(ms) => {
            core::flush_caches(st);
            match block_install::block_is_rec(pers, st, p0) {
                Err(e) => Err(e),
                Ok(is_rec) => {
                    let mut p: BlockShape = block_shape::block_shape_dup(p0);
                    p.members = ms;
                    match check_block_pass(pers, st, mode, fe, &p, is_rec) {
                        Err(e) => Err(e),
                        Ok(q) => match install::block_tables(pers, st, p0, &block_shape::proj_members(p0), 0, Vec::new()) {
                            Err(e) => Err(e),
                            Ok(o) => match checker_base::unwrap_or(
                                o,
                                core_types::internal(code_points(&struct_install::M_TBL_BODIES)),
                            ) {
                                Err(e) => Err(e),
                                Ok(tables) => match check_block_tail(pers, st, mode, block, q, &tables) {
                                    Err(e) => Err(e),
                                    Ok(fe2) => match install::block_recs(pers, st, p0, &p0.recs, 0, Vec::new()) {
                                        Err(e) => Err(e),
                                        Ok(recs) => Ok(install::push_delta(pers, fe2, recs, tables)),
                                    },
                                },
                            },
                        },
                    }
                }
            }
        }
    }
}
