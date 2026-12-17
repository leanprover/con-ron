//! Port of the `Level` part of `ConLeche/Kernel/Expr.lean` (lines 40-139) and
//! of `ConLeche/Kernel/Level.lean`, function by function, in source order.
//!
//! Brought into the crate at task #9 from the task-#3 scale spike (`spikes/`, removed at task #76),
//! which stays untouched as task #3's recorded evidence; this copy is the
//! living code, and it additionally carries the `crate::ron::hashmap`
//! dictionaries (`Hashable`, `Eq2`) at the end of the file.
//!
//! Conventions, as in `name.rs`: `Level`s are `P` trees with the
//! `@[computed_field] hashData` stored in the node; arguments come in by
//! shared reference and results go out owned; Lean's `List` becomes `Vec`
//! walked by an index (DESIGN.md §3.3).
//!
//! The comparison (con-leche #677, #678) runs three stages: syntactic
//! equality, the cheap reading `flat` (sound, incomplete: it only ever answers
//! "yes"), and the guarded normal form.  The normal form is an association
//! list of `Piece`s (key: a guard and an optional parameter; value: the
//! largest offset), built bottom-up by `norm_go` with a memo per `max`/`imax`
//! node, and its guards are SETS of names (task #220; the porting ruling of
//! con-leche #678 leaves the map, the guard encoding and the memo to the
//! port).  The refinement proof (`proof/ConRon/Refine/Level.lean`) is
//! therefore semantic: each stage is proved sound, the normal forms complete,
//! against `Level.eval`, and con-leche's `leq_iff`/`isEquiv_iff` close the
//! equation with con-leche's functions.  The offsets `k : Nat` become `u64`:
//! they grow by one per `succ`, so an overflow needs a level of 2^64 nodes,
//! and in the Aeneas model it is a `fail`.

use crate::ron::hashmap::Eq2;
use crate::ron::hashmap::HashMap;
use crate::ron::hashmap::Hashable;
use crate::kernel::name;
use crate::kernel::name::Name;
use crate::kernel::prop_when;
use crate::kernel::prop_when::PropWhen;
use crate::ron::ptr;
use crate::ron::ptr::P;

/// con-leche: ConLeche/Kernel/Expr.lean:26-45 Level
/// The five constructors of `inductive Level`; the cached hash sits in
/// `LevelNode` (DESIGN.md §3.2).
pub enum LevelKind {
    Zero,
    Succ(Level),
    Max(Level, Level),
    Imax(Level, Level),
    Param(Name),
}

/// con-leche: ConLeche/Kernel/Expr.lean:26-45 Level
/// The heap node of a `Level`: the cited inductive's `@[computed_field]
/// hashData` beside the constructor data.
pub struct LevelNode {
    pub hash: u64,
    pub kind: LevelKind,
}

/// con-leche: ConLeche/Kernel/Expr.lean:26-45 Level
/// A universe level, as a `P` tree.
pub struct Level(pub P<LevelNode>);

/// con-leche: ConLeche/Kernel/Expr.lean:26-45 Level
/// The cached hash, an `O(1)` field read.
pub fn hash_data(u: &Level) -> u64 {
    u.0.hash
}

/// con-leche: ConLeche/Kernel/Expr.lean:26-45 Level
/// `Level.zero`, hash `1`.
pub fn zero() -> Level {
    Level(ptr::new(LevelNode { hash: 1, kind: LevelKind::Zero }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:26-45 Level
/// `Level.succ`, hash `mixHash 3 u.hashData`.
pub fn succ(u: Level) -> Level {
    let h: u64 = name::mix_hash(3, hash_data(&u));
    Level(ptr::new(LevelNode { hash: h, kind: LevelKind::Succ(u) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:26-45 Level
/// `Level.max`, hash `mixHash 5 (mixHash u.hashData v.hashData)`.
pub fn max(u: Level, v: Level) -> Level {
    let h: u64 = name::mix_hash(5, name::mix_hash(hash_data(&u), hash_data(&v)));
    Level(ptr::new(LevelNode { hash: h, kind: LevelKind::Max(u, v) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:26-45 Level
/// `Level.imax`, hash `mixHash 7 (mixHash u.hashData v.hashData)`.
pub fn imax(u: Level, v: Level) -> Level {
    let h: u64 = name::mix_hash(7, name::mix_hash(hash_data(&u), hash_data(&v)));
    Level(ptr::new(LevelNode { hash: h, kind: LevelKind::Imax(u, v) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:26-45 Level
/// `Level.param`, hash `mixHash 11 (hash n)`.
pub fn param(n: Name) -> Level {
    let h: u64 = name::mix_hash(11, name::hash_data(&n));
    Level(ptr::new(LevelNode { hash: h, kind: LevelKind::Param(n) }))
}

/// con-leche: none — the `P` bump that Lean's value semantics hides (DESIGN.md §3.2)
/// Share a level.
pub fn dup(u: &Level) -> Level {
    Level(ptr::clone(&u.0))
}

/// con-leche: ConLeche/Kernel/Expr.lean:78-115 Level.decEqPtr
/// The pointer test behind the cited `withPtrEqDecEq`; modeled as `false` in
/// the generated Lean (DESIGN.md §3.2).
pub fn ptr_eq(a: &Level, b: &Level) -> bool {
    ptr::ptr_eq(&a.0, &b.0)
}

/// con-leche: ConLeche/Kernel/Expr.lean:78-115 Level.decEqPtr
/// con-leche: ConLeche/Kernel/Expr.lean:51-76 Level.decEq
/// con-leche: ConLeche/Kernel/Expr.lean:125-126 Level.beq
/// `Level.decEqPtr` is the *executed* `Level.beq` (`decide` over the
/// instance, whose structural `Level.decEq` is `@[csimp]`-substituted):
/// pointer, cached hash, then one structural step whose children start over
/// with the pointer.
pub fn beq(a: &Level, b: &Level) -> bool {
    if ptr_eq(a, b) {
        true
    } else if hash_data(a) != hash_data(b) {
        false
    } else {
        match (&a.0.kind, &b.0.kind) {
            (LevelKind::Zero, LevelKind::Zero) => true,
            (LevelKind::Succ(u), LevelKind::Succ(v)) => beq(u, v),
            (LevelKind::Max(u1, v1), LevelKind::Max(u2, v2)) => beq(u1, u2) && beq(v1, v2),
            (LevelKind::Imax(u1, v1), LevelKind::Imax(u2, v2)) => beq(u1, u2) && beq(v1, v2),
            (LevelKind::Param(n), LevelKind::Param(m)) => name::beq(n, m),
            _ => false,
        }
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:202-210 levelHasParam
/// con-leche: ConLeche/Kernel/ExprOps.lean:1008-1014 Level.hasParam
/// `levelHasParam`.  The second citation is the same recurrence written as
/// the *spec* function `Level.hasParam` in `ExprOps.lean`; the cited file's
/// `levelHasParam_eq` (`:2524-2527`) is the equation between them, so one
/// Rust function stands for both (task #13).
pub fn level_has_param(u: &Level) -> bool {
    match &u.0.kind {
        LevelKind::Zero => false,
        LevelKind::Param(_) => true,
        LevelKind::Succ(v) => level_has_param(v),
        LevelKind::Max(a, b) => level_has_param(a) || level_has_param(b),
        LevelKind::Imax(a, b) => level_has_param(a) || level_has_param(b),
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:212-215 levelsHaveParam
/// `levelsHaveParam`.
pub fn levels_have_param(us: &Vec<Level>) -> bool {
    levels_have_param_from(us, 0)
}

/// con-leche: ConLeche/Kernel/Expr.lean:212-215 levelsHaveParam
/// The index recursion the cited `List` recursion becomes (DESIGN.md §3.3).
pub fn levels_have_param_from(us: &Vec<Level>, i: usize) -> bool {
    if i >= us.len() {
        false
    } else {
        level_has_param(&us[i]) || levels_have_param_from(us, i + 1)
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:217-219 levelHash
/// `levelHash`.
pub fn level_hash(u: &Level) -> u64 {
    hash_data(u)
}

/// con-leche: ConLeche/Kernel/Expr.lean:221-224 levelsHash
/// `levelsHash`.
pub fn levels_hash(us: &Vec<Level>) -> u64 {
    levels_hash_from(us, 0)
}

/// con-leche: ConLeche/Kernel/Expr.lean:221-224 levelsHash
/// The index recursion the cited `List` recursion becomes.
pub fn levels_hash_from(us: &Vec<Level>, i: usize) -> u64 {
    if i >= us.len() {
        13
    } else {
        name::mix_hash(level_hash(&us[i]), levels_hash_from(us, i + 1))
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:22-33 subst
/// `Level.subst`.
pub fn subst(ks: &Vec<Name>, vs: &Vec<Level>, u: &Level) -> Level {
    match &u.0.kind {
        LevelKind::Zero => zero(),
        LevelKind::Succ(l) => succ(subst(ks, vs, l)),
        LevelKind::Max(l, r) => max(subst(ks, vs, l), subst(ks, vs, r)),
        LevelKind::Imax(l, r) => imax(subst(ks, vs, l), subst(ks, vs, r)),
        LevelKind::Param(n) => subst_go(ks, vs, 0, n),
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:22-33 subst.go
/// The cited `where go` clause: the parallel walk down the two lists,
/// here by a shared index.
pub fn subst_go(ks: &Vec<Name>, vs: &Vec<Level>, i: usize, n: &Name) -> Level {
    if i >= ks.len() || i >= vs.len() {
        param(name::dup(n))
    } else if name::beq(&ks[i], n) {
        dup(&vs[i])
    } else {
        subst_go(ks, vs, i + 1, n)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:35-40 allParamsDefined
/// `Level.allParamsDefined`.
pub fn all_params_defined(params: &Vec<Name>, u: &Level) -> bool {
    match &u.0.kind {
        LevelKind::Zero => true,
        LevelKind::Succ(l) => all_params_defined(params, l),
        LevelKind::Max(l, r) => all_params_defined(params, l) && all_params_defined(params, r),
        LevelKind::Imax(l, r) => all_params_defined(params, l) && all_params_defined(params, r),
        LevelKind::Param(n) => name::contains(params, n),
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:42-51 isNeverZero
/// `Level.isNeverZero`.
pub fn is_never_zero(u: &Level) -> bool {
    match &u.0.kind {
        LevelKind::Zero => false,
        LevelKind::Param(_) => false,
        LevelKind::Succ(_) => true,
        LevelKind::Max(l, r) => is_never_zero(l) || is_never_zero(r),
        LevelKind::Imax(_, r) => is_never_zero(r),
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:125-127 Key
/// con-leche: ConLeche/Kernel/Level.lean:129-131 NF
/// A piece of a level's guarded normal form: one entry of the cited map
/// `NF`, its key `(guard, var)` and its offset `k`.  `var = None` is the
/// constant `k` where every parameter of the guard is nonzero (else `0`);
/// `var = Some(x)` is `x + k` where `x` and the guard are nonzero (else
/// `0`).  A normal form is a `Vec<Piece>` whose keys are pairwise distinct.
/// Deviations (task #220, the free choices of con-leche #678's porting
/// ruling): the map is this association list, not a hash map (a normal form
/// has one to three pieces; con-ron's own `ron::HashMap` has no iteration);
/// a guard is a SET of names — its order is insertion order, and two keys are
/// the same key when their parameters agree and their guards hold the same
/// names (`key_eq`) — so neither con-leche's guard order (`nameCmp`,
/// `nameLt`) nor its sorted merge (`guardUnion`) is ported.
pub struct Piece {
    pub guard: Vec<Name>,
    pub var: Option<Name>,
    pub k: u64,
}

/// con-leche: none — a guard, copied (Lean shares the `List`; a `Piece`
/// owns its `Vec`, and an empty guard, the common case, allocates nothing)
pub fn guard_dup(g: &Vec<Name>) -> Vec<Name> {
    let mut out: Vec<Name> = Vec::new();
    let mut i = 0usize;
    while i < g.len() {
        out.push(name::dup(&g[i]));
        i += 1;
    }
    out
}

/// con-leche: none — an optional parameter, copied (the `P` bump of DESIGN.md §3.2)
pub fn opt_name_dup(v: &Option<Name>) -> Option<Name> {
    match v {
        None => None,
        Some(x) => Some(name::dup(x)),
    }
}

/// con-leche: none — a piece, copied (Lean shares it)
pub fn piece_dup(p: &Piece) -> Piece {
    Piece { guard: guard_dup(&p.guard), var: opt_name_dup(&p.var), k: p.k }
}

/// con-leche: none — a normal form, copied (Lean shares it; the memo hands
/// out copies of what it holds)
pub fn nf_dup(m: &Vec<Piece>) -> Vec<Piece> {
    let mut out: Vec<Piece> = Vec::new();
    let mut i = 0usize;
    while i < m.len() {
        out.push(piece_dup(&m[i]));
        i += 1;
    }
    out
}

/// con-leche: ConLeche/Kernel/Level.lean:122-123 subsetNames
/// `Level.subsetNames a b = a.all b.contains`, the index recursion
/// `names_all_in_from` already is.
pub fn subset_names(a: &Vec<Name>, b: &Vec<Name>) -> bool {
    names_all_in_from(a, b, 0)
}

/// con-leche: none — the equality of two pieces' parameters (`Option Name`'s `==`)
pub fn opt_name_beq(a: &Option<Name>, b: &Option<Name>) -> bool {
    match a {
        None => match b {
            None => true,
            Some(_) => false,
        },
        Some(x) => match b {
            None => false,
            Some(y) => name::beq(x, y),
        },
    }
}

/// con-leche: none — the key equality of the port's guard encoding (task
/// #220): the same parameter and the same SET of guard names, where
/// con-leche's sorted guards compare as lists
pub fn key_eq(p: &Piece, g: &Vec<Name>, v: &Option<Name>) -> bool {
    opt_name_beq(&p.var, v) && subset_names(&p.guard, g) && subset_names(g, &p.guard)
}

/// con-leche: ConLeche/Kernel/Level.lean:138-142 NF.insertMax
/// The index of the piece of `m` at the key of `p`, from `i`; `m.len()` if
/// there is none (the lookup of the cited `alter`).
pub fn nf_find_from(m: &Vec<Piece>, p: &Piece, i: usize) -> usize {
    if i >= m.len() {
        i
    } else if key_eq(&m[i], &p.guard, &p.var) {
        i
    } else {
        nf_find_from(m, p, i + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:138-142 NF.insertMax
/// `NF.insertMax`: add a piece, keeping the larger offset at a key already
/// present.
pub fn nf_insert_max(m: Vec<Piece>, p: Piece) -> Vec<Piece> {
    let i: usize = nf_find_from(&m, &p, 0);
    let mut out: Vec<Piece> = m;
    if i < out.len() {
        if out[i].k < p.k {
            out[i].k = p.k;
        }
    } else {
        out.push(p);
    }
    out
}

/// con-leche: ConLeche/Kernel/Level.lean:144-145 NF.union
/// The cited fold over `b`, from index `i`.
pub fn nf_union_from(acc: Vec<Piece>, b: &Vec<Piece>, i: usize) -> Vec<Piece> {
    if i >= b.len() {
        acc
    } else {
        let acc1: Vec<Piece> = nf_insert_max(acc, piece_dup(&b[i]));
        nf_union_from(acc1, b, i + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:144-145 NF.union
/// `NF.union`: the pieces of both, the normal form of `max`.
pub fn nf_union(a: Vec<Piece>, b: &Vec<Piece>) -> Vec<Piece> {
    nf_union_from(a, b, 0)
}

/// con-leche: ConLeche/Kernel/Level.lean:147-151 NF.shift
/// The cited `map`: every offset from index `i` on `+ s`.
pub fn nf_add_from(m: Vec<Piece>, s: u64, i: usize) -> Vec<Piece> {
    if i >= m.len() {
        m
    } else {
        let mut out: Vec<Piece> = m;
        out[i].k = out[i].k + s;
        nf_add_from(out, s, i + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:147-151 NF.shift
/// `NF.shift`: the normal form of `l + s` from that of `l` (`s ≥ 1`): every
/// offset `+ s`, and the constant `s`.
pub fn nf_shift(m: Vec<Piece>, s: u64) -> Vec<Piece> {
    let m1: Vec<Piece> = nf_add_from(m, s, 0);
    nf_insert_max(m1, Piece { guard: Vec::new(), var: None, k: s })
}

/// con-leche: ConLeche/Kernel/Level.lean:112-120 guardUnion
/// The union of two guards, from index `i` of `g`.  Deviation: on the
/// port's set-guards, `g`'s names that `acc` lacks are pushed, where
/// con-leche merges two lists sorted by `nameLt` (task #220).
pub fn guard_union_from(acc: Vec<Name>, g: &Vec<Name>, i: usize) -> Vec<Name> {
    if i >= g.len() {
        acc
    } else if name::contains(&acc, &g[i]) {
        guard_union_from(acc, g, i + 1)
    } else {
        let mut a1: Vec<Name> = acc;
        a1.push(name::dup(&g[i]));
        guard_union_from(a1, g, i + 1)
    }
}

/// con-leche: none — a guard without the name `y`, from index `i` (the
/// `List.erase` of `extKey`; on a set, every occurrence)
pub fn guard_erase_from(g: &Vec<Name>, y: &Name, i: usize, acc: Vec<Name>) -> Vec<Name> {
    if i >= g.len() {
        acc
    } else if name::beq(&g[i], y) {
        guard_erase_from(g, y, i + 1, acc)
    } else {
        let mut a1: Vec<Name> = acc;
        a1.push(name::dup(&g[i]));
        guard_erase_from(g, y, i + 1, a1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:153-156 extKey
/// `extKey`: the piece `p` with the condition `c` added to its guard (and
/// its own parameter taken out of it).
pub fn ext_piece(c: &Vec<Name>, p: &Piece) -> Piece {
    let g: Vec<Name> = guard_union_from(guard_dup(c), &p.guard, 0);
    match &p.var {
        None => Piece { guard: g, var: None, k: p.k },
        Some(y) => Piece { guard: guard_erase_from(&g, y, 0, Vec::new()), var: Some(name::dup(y)), k: p.k },
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:158-160 NF.extend
/// The cited fold over `u`, from index `i`.
pub fn nf_extend_from(c: &Vec<Name>, u: &Vec<Piece>, i: usize, acc: Vec<Piece>) -> Vec<Piece> {
    if i >= u.len() {
        acc
    } else {
        let acc1: Vec<Piece> = nf_insert_max(acc, ext_piece(c, &u[i]));
        nf_extend_from(c, u, i + 1, acc1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:158-160 NF.extend
/// `NF.extend`: add the pieces of `u`, each under the condition `c` too.
pub fn nf_extend(c: &Vec<Name>, u: &Vec<Piece>, acc: Vec<Piece>) -> Vec<Piece> {
    nf_extend_from(c, u, 0, acc)
}

/// con-leche: ConLeche/Kernel/Level.lean:162-165 addCond
/// `cs.any (subsetNames · c)` of `addCond`, from index `i`.
pub fn any_cond_in_from(cs: &Vec<Vec<Name>>, c: &Vec<Name>, i: usize) -> bool {
    if i >= cs.len() {
        false
    } else if subset_names(&cs[i], c) {
        true
    } else {
        any_cond_in_from(cs, c, i + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:162-165 addCond
/// `cs.filter (!subsetNames c ·)` of `addCond`, from index `i`.
pub fn conds_without_from(cs: &Vec<Vec<Name>>, c: &Vec<Name>, i: usize, acc: Vec<Vec<Name>>) -> Vec<Vec<Name>> {
    if i >= cs.len() {
        acc
    } else if subset_names(c, &cs[i]) {
        conds_without_from(cs, c, i + 1, acc)
    } else {
        let mut a1: Vec<Vec<Name>> = acc;
        a1.push(guard_dup(&cs[i]));
        conds_without_from(cs, c, i + 1, a1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:162-165 addCond
/// `addCond`: add a condition unless one of `cs` is contained in it, and
/// drop those that contain it.  Deviation: `c` goes last, where Lean conses
/// it (the conditions are a set: their only reader is a fold that merges).
pub fn add_cond(c: Vec<Name>, cs: Vec<Vec<Name>>) -> Vec<Vec<Name>> {
    if any_cond_in_from(&cs, &c, 0) {
        cs
    } else {
        let mut out: Vec<Vec<Name>> = conds_without_from(&cs, &c, 0, Vec::new());
        out.push(c);
        out
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:167-171 condOf
/// `x` added to a guard unless already there: the `guardUnion [x] g` of
/// `condOf`, on the port's set-guards.
pub fn add_guard(x: &Name, guard: &Vec<Name>) -> Vec<Name> {
    let mut g: Vec<Name> = guard_dup(guard);
    if !name::contains(guard, x) {
        g.push(name::dup(x));
    }
    g
}

/// con-leche: ConLeche/Kernel/Level.lean:167-171 condOf
/// con-leche: ConLeche/Kernel/Level.lean:173-177 addCondOf
/// `addCondOf`: add the condition under which the piece `p` is nonzero
/// (`condOf`; none for a constant `0`).
pub fn add_cond_of(cs: Vec<Vec<Name>>, p: &Piece) -> Vec<Vec<Name>> {
    match &p.var {
        None => {
            if p.k == 0 {
                cs
            } else {
                add_cond(guard_dup(&p.guard), cs)
            }
        }
        Some(x) => add_cond(add_guard(x, &p.guard), cs),
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:179-181 NF.conds
/// The cited fold over `v`, from index `i`.
pub fn nf_conds_from(v: &Vec<Piece>, i: usize, cs: Vec<Vec<Name>>) -> Vec<Vec<Name>> {
    if i >= v.len() {
        cs
    } else {
        let cs1: Vec<Vec<Name>> = add_cond_of(cs, &v[i]);
        nf_conds_from(v, i + 1, cs1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:179-181 NF.conds
/// `NF.conds`: conditions under which `v` is nonzero, one of which holds
/// wherever it is.
pub fn nf_conds(v: &Vec<Piece>) -> Vec<Vec<Name>> {
    nf_conds_from(v, 0, Vec::new())
}

/// con-leche: ConLeche/Kernel/Level.lean:183-184 NF.imax
/// The cited `foldl` over the conditions, from index `i`.
pub fn nf_imax_from(u: &Vec<Piece>, cs: &Vec<Vec<Name>>, i: usize, acc: Vec<Piece>) -> Vec<Piece> {
    if i >= cs.len() {
        acc
    } else {
        let acc1: Vec<Piece> = nf_extend(&cs[i], u, acc);
        nf_imax_from(u, cs, i + 1, acc1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:183-184 NF.imax
/// `NF.imax`: the normal form of `imax u v` from those of `u` and `v`.
pub fn nf_imax(u: &Vec<Piece>, v: Vec<Piece>) -> Vec<Piece> {
    let cs: Vec<Vec<Name>> = nf_conds(&v);
    nf_imax_from(u, &cs, 0, v)
}

/// con-leche: ConLeche/Kernel/Level.lean:186-192 isSimple
/// `Level.isSimple`: a level without `max` and `imax`.
pub fn is_simple(l: &Level) -> bool {
    match &l.0.kind {
        LevelKind::Zero => true,
        LevelKind::Param(_) => true,
        LevelKind::Succ(u) => is_simple(u),
        LevelKind::Max(_, _) => false,
        LevelKind::Imax(_, _) => false,
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:194-196 Memo
/// The memo of `norm_go` (`Memo`), probed for a level: a copy of the normal
/// form it holds, if any.
pub fn memo_probe(memo: &HashMap<Level, Vec<Piece>>, l: &Level) -> Option<Vec<Piece>> {
    match memo.get(l) {
        None => None,
        Some(r) => Some(nf_dup(r)),
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:201-247 normGo
/// con-leche: ConLeche/Kernel/Level.lean:133-136 NF.empty
/// `Level.normGo`: the normal form of `l` (`pre = None`), or of `imax u l`
/// where `pre = Some(a)` and `a` is the normal form of `u` (an `imax` chain
/// `imax u (imax v w)` read as `imax (max u v) w`).  The memo holds the
/// normal forms of the `max`/`imax` nodes met so far that are not of two
/// simple levels; it is threaded by value, as in Lean.
pub fn norm_go(l: &Level, pre: Option<Vec<Piece>>, memo: HashMap<Level, Vec<Piece>>) -> (Vec<Piece>, HashMap<Level, Vec<Piece>>) {
    match pre {
        Some(a) => match &l.0.kind {
            LevelKind::Imax(v, w) => {
                let (b, memo1) = norm_go(v, None, memo);
                norm_go(w, Some(nf_union(a, &b)), memo1)
            }
            _ => {
                let (b, memo1) = norm_go(l, None, memo);
                (nf_imax(&a, b), memo1)
            }
        },
        None => match &l.0.kind {
            LevelKind::Zero => (Vec::new(), memo),
            LevelKind::Param(x) => {
                let mut out: Vec<Piece> = Vec::new();
                out.push(Piece { guard: Vec::new(), var: Some(name::dup(x)), k: 0 });
                (out, memo)
            }
            LevelKind::Succ(u) => {
                let (a, memo1) = norm_go(u, None, memo);
                (nf_shift(a, 1), memo1)
            }
            LevelKind::Max(u, v) => {
                if is_simple(u) && is_simple(v) {
                    let (a, memo1) = norm_go(u, None, memo);
                    let (b, memo2) = norm_go(v, None, memo1);
                    (nf_union(a, &b), memo2)
                } else {
                    match memo_probe(&memo, l) {
                        Some(r) => (r, memo),
                        None => {
                            let (a, memo1) = norm_go(u, None, memo);
                            let (b, memo2) = norm_go(v, None, memo1);
                            let r: Vec<Piece> = nf_union(a, &b);
                            let mut memo3: HashMap<Level, Vec<Piece>> = memo2;
                            memo3.insert(dup(l), nf_dup(&r));
                            (r, memo3)
                        }
                    }
                }
            }
            LevelKind::Imax(u, v) => {
                if is_simple(u) && is_simple(v) {
                    let (a, memo1) = norm_go(u, None, memo);
                    norm_go(v, Some(a), memo1)
                } else {
                    match memo_probe(&memo, l) {
                        Some(r) => (r, memo),
                        None => {
                            let (a, memo1) = norm_go(u, None, memo);
                            let (r, memo2) = norm_go(v, Some(a), memo1);
                            let mut memo3: HashMap<Level, Vec<Piece>> = memo2;
                            memo3.insert(dup(l), nf_dup(&r));
                            (r, memo3)
                        }
                    }
                }
            }
        },
    }
}

/// con-leche: none — `subsetNames h (x :: g)` of `pieceLe`'s last arm,
/// from index `i`: `(x :: g).contains n` is `n == x || g.contains n`
pub fn subset_names_cons_from(h: &Vec<Name>, x: &Name, g: &Vec<Name>, i: usize) -> bool {
    if i >= h.len() {
        true
    } else if name::beq(&h[i], x) || name::contains(g, &h[i]) {
        subset_names_cons_from(h, x, g, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:249-255 pieceLe
/// `Level.pieceLe`: domination of one piece by another.
pub fn piece_le(a: &Piece, b: &Piece) -> bool {
    match &a.var {
        None => match &b.var {
            None => a.k <= b.k && subset_names(&b.guard, &a.guard),
            Some(y) => a.k <= b.k + 1 && name::contains(&a.guard, y) && subset_names(&b.guard, &a.guard),
        },
        Some(x) => match &b.var {
            None => false,
            Some(y) => name::beq(x, y) && a.k <= b.k && subset_names_cons_from(&b.guard, x, &a.guard, 0),
        },
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:257-259 NF.undominated
/// `NF.undominated`: no piece of `m` other than the `i`th, from index `j`,
/// dominates the `i`th (the keys being distinct, "another key" is "another
/// index").
pub fn undominated_from(m: &Vec<Piece>, i: usize, j: usize) -> bool {
    if j >= m.len() {
        true
    } else if j != i && piece_le(&m[i], &m[j]) {
        false
    } else {
        undominated_from(m, i, j + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:261-266 NF.minimize
/// The cited `filter`, from index `i`.
pub fn nf_minimize_from(m: &Vec<Piece>, i: usize, acc: Vec<Piece>) -> Vec<Piece> {
    if i >= m.len() {
        acc
    } else if undominated_from(m, i, 0) {
        let mut a1: Vec<Piece> = acc;
        a1.push(piece_dup(&m[i]));
        nf_minimize_from(m, i + 1, a1)
    } else {
        nf_minimize_from(m, i + 1, acc)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:261-266 NF.minimize
/// `NF.minimize`: drop every piece dominated by another (Géran's
/// minimisation).  Deviation: always a new list (a normal form has a handful
/// of pieces; Lean returns the map itself when nothing is dominated).
pub fn nf_minimize(m: &Vec<Piece>) -> Vec<Piece> {
    nf_minimize_from(m, 0, Vec::new())
}

/// con-leche: ConLeche/Kernel/Level.lean:272-274 NF.canon
/// A piece of `b`, from index `j`, at the key and with the offset of `p`.
pub fn nf_has_from(b: &Vec<Piece>, p: &Piece, j: usize) -> bool {
    if j >= b.len() {
        false
    } else if key_eq(&b[j], &p.guard, &p.var) && b[j].k == p.k {
        true
    } else {
        nf_has_from(b, p, j + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:272-274 NF.canon
/// Every piece of `a`, from index `i`, is a piece of `b`.
pub fn nf_all_in_from(a: &Vec<Piece>, b: &Vec<Piece>, i: usize) -> bool {
    if i >= a.len() {
        true
    } else if nf_has_from(b, &a[i], 0) {
        nf_all_in_from(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:268-270 CNF
/// con-leche: ConLeche/Kernel/Level.lean:272-274 NF.canon
/// The equality of two canonical forms (`NF.canon a == NF.canon b`, the
/// equality of `Std.ExtHashMap`s): the same pieces, as sets of (key,
/// offset).  Deviation: the port keeps the minimised lists and compares them
/// so (con-leche #678's porting ruling), as no `ExtHashMap` exists here.
pub fn nf_canon_eq(a: &Vec<Piece>, b: &Vec<Piece>) -> bool {
    nf_all_in_from(a, b, 0) && nf_all_in_from(b, a, 0)
}

/// con-leche: ConLeche/Kernel/Level.lean:279-280 normLe
/// `b.any (pieceLe t ·)` of `Level.normLe`, from index `j`.
pub fn any_le_from(t: &Piece, b: &Vec<Piece>, j: usize) -> bool {
    if j >= b.len() {
        false
    } else if piece_le(t, &b[j]) {
        true
    } else {
        any_le_from(t, b, j + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:279-280 normLe
/// `Level.normLe`'s `a.all`, from index `i`.
pub fn norm_le_from(a: &Vec<Piece>, b: &Vec<Piece>, i: usize) -> bool {
    if i >= a.len() {
        true
    } else if any_le_from(&a[i], b, 0) {
        norm_le_from(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:279-280 normLe
/// `Level.normLe`: every piece of `a` is dominated by a piece of `b`.
pub fn norm_le(a: &Vec<Piece>, b: &Vec<Piece>) -> bool {
    norm_le_from(a, b, 0)
}

/// con-leche: ConLeche/Kernel/Level.lean:276-277 norm
/// con-leche: ConLeche/Kernel/Level.lean:198-199 Memo.empty
/// `Level.norm`: the normal form of a level, before `NF.canon` (whose
/// `minimize` `is_equiv_nf` applies), with a fresh memo.
pub fn norm(l: &Level) -> Vec<Piece> {
    let (a, _memo) = norm_go(l, None, HashMap::new());
    a
}

/// con-leche: ConLeche/Kernel/Level.lean:311-315 simpleView
/// `Level.simpleView`: a simple level as its parameter (none for `0`) and
/// its constant.
pub fn simple_view(l: &Level) -> (Option<Name>, u64) {
    match &l.0.kind {
        LevelKind::Succ(u) => {
            let (x, k) = simple_view(u);
            (x, k + 1)
        }
        LevelKind::Param(x) => (Some(name::dup(x)), 0),
        _ => (None, 0),
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:317-323 simpleLe
/// `Level.simpleLe`: `≤` of simple levels at every assignment.
pub fn simple_le(l: &Level, r: &Level) -> bool {
    let (x, k) = simple_view(l);
    let (y, m) = simple_view(r);
    match x {
        None => k <= m,
        Some(x1) => match y {
            None => false,
            Some(y1) => name::beq(&x1, &y1) && k <= m,
        },
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:334-335 Flat
/// One offset base `b + k` of the cheap reading of a level; a `Flat` is a
/// `Vec<FlatPiece>` in the order of the cited `List`.
pub struct FlatPiece {
    pub base: Level,
    pub k: u64,
}

/// con-leche: none — an offset base, copied (Lean shares it)
pub fn flat_piece_dup(e: &FlatPiece) -> FlatPiece {
    FlatPiece { base: dup(&e.base), k: e.k }
}

/// con-leche: none — the pieces of `fs` from index `i` appended to `acc`
/// (the tail a cons cell shares in Lean)
pub fn flat_copy_from(fs: &Vec<FlatPiece>, i: usize, acc: Vec<FlatPiece>) -> Vec<FlatPiece> {
    if i >= fs.len() {
        acc
    } else {
        let mut a1: Vec<FlatPiece> = acc;
        a1.push(flat_piece_dup(&fs[i]));
        flat_copy_from(fs, i + 1, a1)
    }
}

/// con-leche: none — `b == .zero` of the cheap stage
pub fn is_zero_level(b: &Level) -> bool {
    match &b.0.kind {
        LevelKind::Zero => true,
        _ => false,
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:337-344 flatIns
/// `flatIns e fs` from index `i`, `acc` holding the pieces before it: at an
/// equal base the larger offset, else before the first base of a larger
/// hash.  The hash is the port's (DESIGN.md §3.2), so the order of a `Flat`
/// may differ from Lean's; only its soundness is read (con-leche #678).
pub fn flat_ins_from(e: FlatPiece, fs: &Vec<FlatPiece>, i: usize, acc: Vec<FlatPiece>) -> Vec<FlatPiece> {
    if i >= fs.len() {
        let mut a1: Vec<FlatPiece> = acc;
        a1.push(e);
        a1
    } else if beq(&e.base, &fs[i].base) {
        let mut a1: Vec<FlatPiece> = acc;
        let k: u64 = if fs[i].k < e.k { e.k } else { fs[i].k };
        a1.push(FlatPiece { base: e.base, k: k });
        flat_copy_from(fs, i + 1, a1)
    } else if hash_data(&e.base) < hash_data(&fs[i].base) {
        let mut a1: Vec<FlatPiece> = acc;
        a1.push(e);
        flat_copy_from(fs, i, a1)
    } else {
        let mut a1: Vec<FlatPiece> = acc;
        a1.push(flat_piece_dup(&fs[i]));
        flat_ins_from(e, fs, i + 1, a1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:346-347 flatUnion
/// `flatUnion`'s fold over `b`, from index `i`.
pub fn flat_union_from(acc: Vec<FlatPiece>, b: &Vec<FlatPiece>, i: usize) -> Vec<FlatPiece> {
    if i >= b.len() {
        acc
    } else {
        let acc1: Vec<FlatPiece> = flat_ins_from(flat_piece_dup(&b[i]), &acc, 0, Vec::new());
        flat_union_from(acc1, b, i + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:349-355 flatPrune
/// The largest constant of `fs` from index `i` (`c` of `flatPrune`).
pub fn flat_const_from(fs: &Vec<FlatPiece>, i: usize, c: u64) -> u64 {
    if i >= fs.len() {
        c
    } else if is_zero_level(&fs[i].base) && c < fs[i].k {
        flat_const_from(fs, i + 1, fs[i].k)
    } else {
        flat_const_from(fs, i + 1, c)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:349-355 flatPrune
/// A non-constant piece of `fs` from index `i` with an offset of at least `c`.
pub fn flat_above_from(fs: &Vec<FlatPiece>, i: usize, c: u64) -> bool {
    if i >= fs.len() {
        false
    } else if !is_zero_level(&fs[i].base) && c <= fs[i].k {
        true
    } else {
        flat_above_from(fs, i + 1, c)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:349-355 flatPrune
/// The non-constant pieces of `fs` from index `i`.
pub fn flat_drop_consts_from(fs: &Vec<FlatPiece>, i: usize, acc: Vec<FlatPiece>) -> Vec<FlatPiece> {
    if i >= fs.len() {
        acc
    } else if is_zero_level(&fs[i].base) {
        flat_drop_consts_from(fs, i + 1, acc)
    } else {
        let mut a1: Vec<FlatPiece> = acc;
        a1.push(flat_piece_dup(&fs[i]));
        flat_drop_consts_from(fs, i + 1, a1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:349-355 flatPrune
/// `flatPrune`: drop the constants when another piece has an offset at
/// least as large.
pub fn flat_prune(fs: Vec<FlatPiece>) -> Vec<FlatPiece> {
    let c: u64 = flat_const_from(&fs, 0, 0);
    if flat_above_from(&fs, 0, c) {
        flat_drop_consts_from(&fs, 0, Vec::new())
    } else {
        fs
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:357-359 flatSucc
/// `flatSucc`'s `map`, from index `i`.
pub fn flat_succ_from(fs: Vec<FlatPiece>, i: usize) -> Vec<FlatPiece> {
    if i >= fs.len() {
        fs
    } else {
        let mut out: Vec<FlatPiece> = fs;
        out[i].k = out[i].k + 1;
        flat_succ_from(out, i + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:357-359 flatSucc
/// `flatSucc`: `l + 1` from `l`.
pub fn flat_succ(fs: Vec<FlatPiece>) -> Vec<FlatPiece> {
    if fs.len() == 0 {
        let mut out: Vec<FlatPiece> = Vec::new();
        out.push(FlatPiece { base: zero(), k: 1 });
        out
    } else {
        flat_succ_from(fs, 0)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:361-364 addOffset
/// `addOffset`: `b + k` as a level.
pub fn add_offset(b: &Level, k: u64) -> Level {
    if k == 0 {
        dup(b)
    } else {
        succ(add_offset(b, k - 1))
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:366-370 flatToLevel
/// `flatToLevel` of the pieces from index `i`: their maximum as a level.
pub fn flat_to_level_from(fs: &Vec<FlatPiece>, i: usize) -> Level {
    if i >= fs.len() {
        zero()
    } else if i + 1 >= fs.len() {
        add_offset(&fs[i].base, fs[i].k)
    } else {
        max(add_offset(&fs[i].base, fs[i].k), flat_to_level_from(fs, i + 1))
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:372-388 flat
/// `fb.any (fun e => e.2 != 0)` of `flat`'s `imax` arm, from index `i`.
pub fn flat_any_offset_from(fs: &Vec<FlatPiece>, i: usize) -> bool {
    if i >= fs.len() {
        false
    } else if fs[i].k != 0 {
        true
    } else {
        flat_any_offset_from(fs, i + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:372-388 flat
/// `fa == fb` of `flat`'s `imax` arm (`List (Level × Nat)`'s `==`), from
/// index `i`.
pub fn flat_beq_from(a: &Vec<FlatPiece>, b: &Vec<FlatPiece>, i: usize) -> bool {
    if i >= a.len() && i >= b.len() {
        true
    } else if i >= a.len() || i >= b.len() {
        false
    } else if beq(&a[i].base, &b[i].base) && a[i].k == b[i].k {
        flat_beq_from(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:372-388 flat
/// `flat`: the cheap reading of a level.  `imax u v` is `max u v` where `v`
/// has a piece with an offset, `0` where `v` has no piece, `v` where `u` has
/// none, `u` where both read alike, and else an `imax` base.
pub fn flat(l: &Level) -> Vec<FlatPiece> {
    match &l.0.kind {
        LevelKind::Zero => Vec::new(),
        LevelKind::Param(_) => {
            let mut out: Vec<FlatPiece> = Vec::new();
            out.push(FlatPiece { base: dup(l), k: 0 });
            out
        }
        LevelKind::Succ(u) => flat_succ(flat(u)),
        LevelKind::Max(a, b) => {
            if beq(a, b) {
                flat(a)
            } else {
                let fa: Vec<FlatPiece> = flat(a);
                let fb: Vec<FlatPiece> = flat(b);
                flat_prune(flat_union_from(fa, &fb, 0))
            }
        }
        LevelKind::Imax(a, b) => {
            let fb: Vec<FlatPiece> = flat(b);
            if flat_any_offset_from(&fb, 0) {
                let fa: Vec<FlatPiece> = flat(a);
                flat_prune(flat_union_from(fa, &fb, 0))
            } else if fb.len() == 0 {
                Vec::new()
            } else {
                let fa: Vec<FlatPiece> = flat(a);
                if fa.len() == 0 {
                    fb
                } else if flat_beq_from(&fa, &fb, 0) {
                    fa
                } else {
                    let mut out: Vec<FlatPiece> = Vec::new();
                    out.push(FlatPiece { base: imax(flat_to_level_from(&fa, 0), flat_to_level_from(&fb, 0)), k: 0 });
                    out
                }
            }
        }
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:390-393 flatLe
/// `b.any …` of `flatLe` for the piece `e`, from index `j`.
pub fn flat_any_le_from(e: &FlatPiece, b: &Vec<FlatPiece>, j: usize) -> bool {
    if j >= b.len() {
        false
    } else if (beq(&e.base, &b[j].base) || is_zero_level(&e.base)) && e.k <= b[j].k {
        true
    } else {
        flat_any_le_from(e, b, j + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:390-393 flatLe
/// `flatLe`: every piece of `a`, from index `i`, is below a piece of `b`.
pub fn flat_le_from(a: &Vec<FlatPiece>, b: &Vec<FlatPiece>, i: usize) -> bool {
    if i >= a.len() {
        true
    } else if flat_any_le_from(&a[i], b, 0) {
        flat_le_from(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:397-400 leqNF
/// `Level.leqNF`: `≤` through the normal forms (simple levels directly), one
/// memo for both sides.
pub fn leq_nf(l: &Level, r: &Level) -> bool {
    if is_simple(l) && is_simple(r) {
        simple_le(l, r)
    } else {
        let (a, memo) = norm_go(l, None, HashMap::new());
        let (b, _memo1) = norm_go(r, None, memo);
        norm_le(&a, &b)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:402-406 leq
/// `Level.leq`: `l ≤ r` at every assignment — syntactic equality, the cheap
/// stage, the normal forms.
pub fn leq(l: &Level, r: &Level) -> bool {
    beq(l, r) || flat_le_from(&flat(l), &flat(r), 0) || leq_nf(l, r)
}

/// con-leche: ConLeche/Kernel/Level.lean:408-416 isEquivNF
/// `Level.isEquivNF`: `=` through the canonical forms; against `0` the
/// zero-ness datum decides, two simple levels are equal only if equal.
pub fn is_equiv_nf(l: &Level, r: &Level) -> bool {
    if is_zero_level(r) {
        is_always_zero(l)
    } else if is_simple(l) && is_simple(r) {
        false
    } else {
        let (a, memo) = norm_go(l, None, HashMap::new());
        let (b, _memo1) = norm_go(r, None, memo);
        nf_canon_eq(&nf_minimize(&a), &nf_minimize(&b))
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:418-424 isEquiv
/// `Level.isEquiv`: `l = r` at every assignment — syntactic equality, the
/// cheap stage, the canonical forms.
pub fn is_equiv(l: &Level, r: &Level) -> bool {
    beq(l, r) || flat_beq_from(&flat(l), &flat(r), 0) || is_equiv_nf(l, r)
}

/// con-leche: ConLeche/Kernel/Level.lean:426-431 isEquivList
/// `Level.isEquivList`.
pub fn is_equiv_list(ls: &Vec<Level>, rs: &Vec<Level>) -> bool {
    is_equiv_list_from(ls, rs, 0)
}

/// con-leche: ConLeche/Kernel/Level.lean:426-431 isEquivList
/// The index recursion the cited `List` recursion becomes; a length
/// mismatch is `false`.
pub fn is_equiv_list_from(ls: &Vec<Level>, rs: &Vec<Level>, i: usize) -> bool {
    if i >= ls.len() && i >= rs.len() {
        true
    } else if i >= ls.len() || i >= rs.len() {
        false
    } else if is_equiv(&ls[i], &rs[i]) {
        is_equiv_list_from(ls, rs, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:292-302 zeronessOf
/// `Level.zeronessOf`: the zero-ness datum of a level — a `max` is zero iff
/// both sides are (`inter`), an `imax` iff its right side is.  Filled in at
/// task #13: task #3 deferred it only because `PropWhen` did not exist yet.
pub fn zeroness_of(l: &Level) -> PropWhen {
    match &l.0.kind {
        LevelKind::Zero => prop_when::if_all_zero(Vec::new()),
        LevelKind::Succ(_) => prop_when::never(),
        LevelKind::Param(n) => {
            let mut ps: Vec<Name> = Vec::new();
            ps.push(name::dup(n));
            prop_when::if_all_zero(ps)
        }
        LevelKind::Max(a, b) => prop_when::inter(&zeroness_of(a), &zeroness_of(b)),
        LevelKind::Imax(_, b) => zeroness_of(b),
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:304-309 isAlwaysZero
/// `Level.isAlwaysZero`: a level that is zero at every valuation (official's
/// `is_zero` after normalising) — its zero-ness datum is `ifAllZero []`.
pub fn is_always_zero(s: &Level) -> bool {
    match zeroness_of(s) {
        PropWhen::IfAllZero(ps) => ps.len() == 0,
        PropWhen::Never => false,
    }
}

/// con-leche: none — `qs.all ps.contains` of `zeroWhereZero`, from index `i`
/// The index recursion of the cited `List.all`.
pub fn names_all_in_from(qs: &Vec<Name>, ps: &Vec<Name>, i: usize) -> bool {
    if i >= qs.len() {
        true
    } else if name::contains(ps, &qs[i]) {
        names_all_in_from(qs, ps, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:433-440 zeroWhereZero
/// `Level.zeroWhereZero`: is `u` zero at every valuation at which `s` is?
/// Exact: the implication holds exactly when `u`'s parameters are among
/// `s`'s, or `s` is never zero.
pub fn zero_where_zero(s: &Level, u: &Level) -> bool {
    let zs: PropWhen = zeroness_of(s);
    let zu: PropWhen = zeroness_of(u);
    match zs {
        PropWhen::Never => true,
        PropWhen::IfAllZero(ps) => match zu {
            PropWhen::Never => false,
            PropWhen::IfAllZero(qs) => names_all_in_from(&qs, &ps, 0),
        },
    }
}

/// con-leche: none — replaces the `fun n => zeronessOf (subst.go ks vs n)` of `substPW`
/// The one-method dictionary that stands for `substPW`'s function argument
/// (task #9's pattern 1; DESIGN.md §3.4 forbids closures).  It captures the
/// two substitution lists by shared reference, which is what Lean's closure
/// captures by value.
pub struct SubstZ<'a> {
    pub ks: &'a Vec<Name>,
    pub vs: &'a Vec<Level>,
}

/// con-leche: none — the `fun n => zeronessOf (subst.go ks vs n)` of `substPW`
/// The cited closure's body.
impl<'a> prop_when::NameToPw for SubstZ<'a> {
    /// con-leche: none — the `fun n => zeronessOf (subst.go ks vs n)` of `substPW`
    fn apply(&self, n: &Name) -> PropWhen {
        zeroness_of(&subst_go(self.ks, self.vs, 0, n))
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:442-448 substPW
/// `Level.substPW`: push a level-parameter substitution through a zero-ness
/// datum.  Canonical on output, because `PropWhen.bindZ` is.  Filled in at
/// task #13 alongside `zeroness_of`; `crate::kernel::expr_ops`'s
/// `instantiate_level_params` is its one caller, as con-leche's
/// `instantiateLevelParams` is.
pub fn subst_pw(ks: &Vec<Name>, vs: &Vec<Level>, pw: &PropWhen) -> PropWhen {
    prop_when::bind_z(&SubstZ { ks: ks, vs: vs }, pw)
}

/* Not ported here: `Expr.instantiateLevelParams` (Level.lean:234) and
   `Expr.allLevelParamsDefined` (:256) with its memoized twin (:300) are
   `Expr` operations spelled in this file for import order; all three are in
   `crate::kernel::expr_ops` (the first at task #13, the other two at task
   #24, where `checkConstantVal` first needed them). */

// ---------------------------------------------------------------------------
// The hash-map dictionaries (`crate::ron::hashmap`'s own traits, task #7)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Expr.lean:46-48 _
/// The cited `instance : Hashable Level := ⟨Level.hashData⟩`, as the key
/// dictionary of `crate::ron::hashmap` — this is what the `lnzC` and `eqvC` memo
/// tables will probe with.
impl Hashable for Level {
    /// con-leche: ConLeche/Kernel/Expr.lean:46-48 _
        /// The stored word, an `O(1)` field read.
    fn hash64(&self) -> u64 {
        hash_data(self)
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:128 _
/// The cited `instance : BEq Level := ⟨Level.beq⟩`, as the key dictionary of
/// `crate::ron::hashmap`.  Deviation: `Eq2` is our own one-method trait, so the
/// instance is `beq` with its pointer and hash fast paths (DESIGN.md §3.2).
impl Eq2 for Level {
    /// con-leche: ConLeche/Kernel/Expr.lean:125-126 Level.beq
    /// `Level.beq`, i.e. `decide` over `Level.decEqPtr`.
    fn eq2(&self, other: &Self) -> bool {
        beq(self, other)
    }
}

#[cfg(test)]
mod tests {
    use crate::ron::hashmap::Eq2;
    use crate::ron::hashmap::Hashable;
    use crate::kernel::level;
    use crate::kernel::level::Level;
    use crate::kernel::name;
    use crate::kernel::name::Name;

    /// A single `str` component under `anonymous`.
    fn nm(s: &str) -> Name {
        let cs: Vec<u32> = s.chars().map(|c| c as u32).collect();
        name::mk_str(name::anonymous(), cs)
    }

    fn p(s: &str) -> Level {
        level::param(nm(s))
    }

    #[test]
    fn level_beq_and_hash() {
        let a = level::max(p("u"), level::succ(level::zero()));
        let b = level::max(p("u"), level::succ(level::zero()));
        assert!(!level::ptr_eq(&a, &b));
        assert!(level::beq(&a, &b));
        assert_eq!(level::hash_data(&a), level::hash_data(&b));
        assert!(!level::beq(&a, &level::imax(p("u"), level::succ(level::zero()))));
    }

    #[test]
    fn the_hash_map_dictionaries_are_hash_data_and_beq() {
        let a = level::max(p("u"), level::succ(level::zero()));
        let b = level::max(p("u"), level::succ(level::zero()));
        assert!(a.eq2(&b));
        assert!(!a.eq2(&p("u")));
        assert_eq!(a.hash64(), level::hash_data(&b));
    }

    /// `max u v ≥ u` and `max u v ≥ v`.
    fn leq_max(u: &Level, v: &Level) {
        let m = level::max(level::dup(u), level::dup(v));
        assert!(level::leq(u, &m));
        assert!(level::leq(v, &m));
    }

    fn one() -> Level {
        level::succ(level::zero())
    }

    #[test]
    fn max_is_an_upper_bound() {
        leq_max(&p("u"), &p("v"));
        leq_max(&level::zero(), &p("v"));
        leq_max(&level::succ(p("u")), &level::succ(level::succ(p("u"))));
    }

    #[test]
    fn succ_chain_is_ordered() {
        let z = level::zero();
        let two = level::succ(one());
        assert!(level::leq(&z, &one()));
        assert!(level::leq(&one(), &two));
        assert!(!level::leq(&two, &one()));
        assert!(level::leq(&p("u"), &level::succ(p("u"))));
        assert!(!level::leq(&level::succ(p("u")), &p("u")));
    }

    /// The normal form: `imax u 0` has no piece, `imax u v` is `v`'s piece
    /// and `u` under the guard `v`; duplicates merge.
    #[test]
    fn guarded_normal_form() {
        assert_eq!(level::norm(&level::imax(p("u"), level::zero())).len(), 0);
        assert_eq!(level::norm(&level::zero()).len(), 0);
        let n = level::norm(&level::imax(p("u"), p("v")));
        assert_eq!(n.len(), 2);
        let mut found = false;
        let mut i = 0;
        while i < n.len() {
            if n[i].guard.len() == 1 {
                assert!(name::beq(&n[i].guard[0], &nm("v")));
                match &n[i].var {
                    Some(x) => assert!(name::beq(x, &nm("u"))),
                    None => panic!("expected the guarded parameter piece"),
                }
                assert_eq!(n[i].k, 0);
                found = true;
            }
            i += 1;
        }
        assert!(found);
        // a chain of n binders is n + 1 pieces, not 2^n
        let mut c = p("x0");
        let mut i = 0;
        while i < 64 {
            c = level::imax(p("y"), c);
            i += 1;
        }
        assert_eq!(level::norm(&c).len(), 2);
        // `max u (max u … u)` is one piece, and `u+1` two (`u+1`, `1`)
        let mut d = p("u");
        let mut j = 0;
        while j < 100 {
            d = level::max(p("u"), d);
            j += 1;
        }
        assert_eq!(level::norm(&d).len(), 1);
        assert_eq!(level::norm(&level::succ(p("u"))).len(), 2);
    }

    /// A shared tower `T = max T' T'`, 40 deep: the cheap stage reads each
    /// node once, and the normal form is memoised per node.
    #[test]
    fn dag_tower() {
        let x = level::max(level::succ(p("u")), p("v"));
        let x2 = level::max(p("v"), level::succ(p("u")));
        let mut t = level::dup(&x);
        let mut i = 0;
        while i < 40 {
            t = level::max(level::dup(&t), level::dup(&t));
            i += 1;
        }
        assert!(level::is_equiv(&t, &x2));
        assert!(level::leq(&t, &x2));
        // the normal form alone (the cheap stage bypassed), through an `imax`
        let mut s = level::imax(p("w"), level::dup(&x));
        let mut j = 0;
        while j < 40 {
            s = level::max(level::dup(&s), level::dup(&s));
            j += 1;
        }
        assert!(level::is_equiv_nf(&s, &level::imax(p("w"), level::dup(&x2))));
        assert!(level::leq_nf(&s, &level::max(p("w"), level::dup(&x2))));
    }

    /// The cheap stage alone: sound readings, never a wrong "yes".
    #[test]
    fn cheap_stage() {
        let a = level::max(level::succ(p("u")), level::succ(p("v")));
        let b = level::succ(level::max(p("v"), p("u")));
        assert!(level::flat_beq_from(&level::flat(&a), &level::flat(&b), 0));
        let c = level::imax(one(), one());
        assert!(level::flat_beq_from(&level::flat(&c), &level::flat(&one()), 0));
        // `imax u v` against `max u v`: not the same reading
        let d = level::imax(p("u"), p("v"));
        let e = level::max(p("u"), p("v"));
        assert!(!level::flat_beq_from(&level::flat(&d), &level::flat(&e), 0));
        assert!(!level::is_equiv(&d, &e));
        // a constant below an offset is dropped
        let f = level::max(one(), level::succ(p("u")));
        assert_eq!(level::flat(&f).len(), 1);
    }

    /// The value of a level at an assignment of `a`, `b`, `c`.
    fn eval3(l: &Level, phi: &[u64; 3]) -> u64 {
        match &l.0.kind {
            level::LevelKind::Zero => 0,
            level::LevelKind::Succ(u) => eval3(u, phi) + 1,
            level::LevelKind::Max(u, v) => std::cmp::max(eval3(u, phi), eval3(v, phi)),
            level::LevelKind::Imax(u, v) => {
                let w = eval3(v, phi);
                if w == 0 { 0 } else { std::cmp::max(eval3(u, phi), w) }
            }
            level::LevelKind::Param(n) => {
                if name::beq(n, &nm("a")) { phi[0] } else if name::beq(n, &nm("b")) { phi[1] } else { phi[2] }
            }
        }
    }

    fn rnd_level(seed: &mut u64, depth: u32) -> Level {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        let r = *seed % 9;
        if depth == 0 || r < 2 {
            match *seed % 4 {
                0 => level::zero(),
                1 => p("a"),
                2 => p("b"),
                _ => p("c"),
            }
        } else if r < 4 {
            level::succ(rnd_level(seed, depth - 1))
        } else if r < 6 {
            let u = rnd_level(seed, depth - 1);
            level::max(u, rnd_level(seed, depth - 1))
        } else {
            let u = rnd_level(seed, depth - 1);
            level::imax(u, rnd_level(seed, depth - 1))
        }
    }

    /// Differential test against the brute-force reading at every
    /// assignment in `0..8` (enough: offsets stay below 5 here, and the
    /// separation argument raises a parameter only above the largest offset
    /// plus two): `leq`, `is_equiv`, the normal forms and the cheap stage.
    #[test]
    fn differential_brute_force() {
        let mut seed: u64 = 0x9e3779b97f4a7c15;
        let mut n = 0;
        while n < 3000 {
            let l = rnd_level(&mut seed, 4);
            let r = rnd_level(&mut seed, 4);
            let mut le = true;
            let mut eq = true;
            let mut x = 0;
            while x < 512 {
                let phi = [x % 8, (x / 8) % 8, x / 64];
                let (vl, vr) = (eval3(&l, &phi), eval3(&r, &phi));
                if vl > vr { le = false; }
                if vl != vr { eq = false; }
                x += 1;
            }
            assert_eq!(level::leq(&l, &r), le);
            assert_eq!(level::is_equiv(&l, &r), eq);
            if level::flat_le_from(&level::flat(&l), &level::flat(&r), 0) { assert!(le); }
            if level::flat_beq_from(&level::flat(&l), &level::flat(&r), 0) { assert!(eq); }
            if !(level::is_simple(&l) && level::is_simple(&r)) {
                assert_eq!(level::leq_nf(&l, &r), le);
                if !level::is_zero_level(&r) {
                    assert_eq!(level::is_equiv_nf(&l, &r), eq);
                }
            }
            n += 1;
        }
    }

    /// Guards are sets: the same guard in another order is the same key.
    #[test]
    fn guard_sets() {
        let l = level::imax(p("a"), level::imax(p("u"), p("v")));
        let r = level::imax(level::max(p("u"), p("a")), p("v"));
        assert!(level::is_equiv_nf(&l, &r));
        let s = level::imax(p("a"), level::max(level::imax(p("u"), p("v")), level::imax(p("v"), p("u"))));
        assert!(level::is_equiv_nf(&s, &level::imax(p("a"), level::imax(p("u"), level::max(p("v"), p("u"))))));
        assert!(!level::is_equiv_nf(&l, &level::max(p("a"), p("v"))));
    }

    #[test]
    fn is_equiv_and_lists() {
        let a = level::max(p("u"), level::zero());
        assert!(level::is_equiv(&a, &p("u")));
        assert!(!level::is_equiv(&p("u"), &p("v")));

        let mut ls: Vec<Level> = Vec::new();
        ls.push(level::max(level::zero(), p("u")));
        ls.push(one());
        let mut rs: Vec<Level> = Vec::new();
        rs.push(p("u"));
        rs.push(level::imax(one(), one()));
        assert!(level::is_equiv_list(&ls, &rs));
        rs.push(level::zero());
        assert!(!level::is_equiv_list(&ls, &rs));
    }

    /// The `imax` cases, complete (con-leche #677).
    #[test]
    fn imax_cases() {
        let l = level::imax(p("u"), p("v"));
        let r = level::max(p("u"), p("v"));
        assert!(level::leq(&l, &r));
        assert!(!level::leq(&r, &l));
        let nested = level::imax(p("u"), level::imax(p("v"), p("w")));
        assert!(level::is_equiv(&nested, &nested));
        assert!(level::leq(&nested, &level::max(p("u"), level::max(p("v"), p("w")))));
        assert!(level::is_equiv(&nested, &level::imax(level::max(p("u"), p("v")), p("w"))));
    }

    /// The Zulip examples official v4.37.0 does not identify:
    /// `U = max (imax (u+1) u) 1` and `V = max U (u+1)` are equal, and
    /// `u+1 ≤ max 1 (imax (u+1) u)`.
    #[test]
    fn complete_comparison() {
        let su = level::succ(p("u"));
        let im = level::imax(level::dup(&su), p("u"));
        let big_u = level::max(level::dup(&im), one());
        let big_v = level::max(level::dup(&big_u), level::dup(&su));
        assert!(level::is_equiv(&big_u, &big_v));
        assert!(level::is_equiv(&big_v, &big_u));
        assert!(level::leq(&su, &level::max(one(), im)));
        assert!(!level::leq(&level::succ(level::succ(p("u"))), &big_u));
    }

    #[test]
    fn subst_and_params() {
        let mut ks: Vec<Name> = Vec::new();
        ks.push(nm("u"));
        let mut vs: Vec<Level> = Vec::new();
        vs.push(one());
        let l = level::max(p("u"), p("v"));
        let s = level::subst(&ks, &vs, &l);
        assert!(level::beq(&s, &level::max(level::succ(level::zero()), p("v"))));

        assert!(level::level_has_param(&l));
        assert!(!level::level_has_param(&level::succ(level::zero())));

        let mut params: Vec<Name> = Vec::new();
        params.push(nm("u"));
        assert!(!level::all_params_defined(&params, &l));
        params.push(nm("v"));
        assert!(level::all_params_defined(&params, &l));
    }

    #[test]
    fn never_zero() {
        assert!(level::is_never_zero(&level::succ(p("u"))));
        assert!(!level::is_never_zero(&level::imax(level::succ(p("u")), p("v"))));
        assert!(level::is_never_zero(&level::max(level::zero(), level::succ(p("u")))));
    }

    /// `isAlwaysZero` is "zero at every valuation"; `zeroWhereZero s u` is
    /// "`u`'s parameters among `s`'s, or `s` never zero".
    #[test]
    fn always_zero_and_zero_where_zero() {
        assert!(level::is_always_zero(&level::zero()));
        assert!(level::is_always_zero(&level::imax(p("u"), level::zero())));
        assert!(!level::is_always_zero(&p("u")));
        assert!(!level::is_always_zero(&level::succ(level::zero())));
        // `s` never zero: anything goes
        assert!(level::zero_where_zero(&level::succ(p("u")), &p("v")));
        // `s` may be zero, `u` never: no
        assert!(!level::zero_where_zero(&p("u"), &level::succ(level::zero())));
        // `Prop`: only a level zero everywhere passes
        assert!(level::zero_where_zero(&level::zero(), &level::zero()));
        assert!(!level::zero_where_zero(&level::zero(), &p("v")));
        // parameters: `max u v` is zero only where both are, so `u` is zero there
        assert!(level::zero_where_zero(&level::max(p("u"), p("v")), &p("u")));
        assert!(!level::zero_where_zero(&p("u"), &level::max(p("u"), p("w"))));
        assert!(level::zero_where_zero(&level::max(p("u"), p("w")), &level::imax(p("v"), p("w"))));
    }
}
