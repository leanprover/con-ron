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
//! The comparison (con-leche #677) reads a level through its guarded normal
//! form, a `Vec<Guarded>` kept in the REVERSE order of the cited `List`, so
//! that Lean's prepends are pushes.  The offsets `k : Nat` become `u64`: they
//! grow by one per `succ` peeled off a level, so an overflow needs a level of
//! 2^64 nodes, and in the Aeneas model it is a `fail`.

use crate::ron::hashmap::Eq2;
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

/// con-leche: ConLeche/Kernel/Level.lean:73-79 Guarded
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::Guarded_refines, then delete this line
/// A piece of a level's guarded normal form: `Const(g, k)` is `k` where
/// every parameter of the guard `g` is nonzero, else `0`; `Var(g, x, k)` is
/// `x + k` where `x` and the guard are nonzero, else `0`.  Deviation: the
/// guard `Vec` holds the cited `List` in REVERSE order (`add_guard` pushes
/// where Lean conses); every reader of a guard (`contains`, `subsetNames`)
/// is blind to the order.
pub enum Guarded {
    Const(Vec<Name>, u64),
    Var(Vec<Name>, Name, u64),
}

/// con-leche: none — a guard, copied (Lean shares the `List`; a `Guarded`
/// piece owns its `Vec`, and an empty guard, the common case, allocates
/// nothing)
pub fn guard_dup(g: &Vec<Name>) -> Vec<Name> {
    let mut out: Vec<Name> = Vec::new();
    let mut i = 0usize;
    while i < g.len() {
        out.push(name::dup(&g[i]));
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

/// con-leche: ConLeche/Kernel/Level.lean:84-86 addConst
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::add_const_refines, then delete this line
/// `Level.addConst`: the constant piece `k` at `guard`, nothing for `k = 0`.
/// `acc` is the cited `List` reversed: Lean's `::` is `push`.
pub fn add_const(guard: &Vec<Name>, k: u64, acc: Vec<Guarded>) -> Vec<Guarded> {
    if k == 0 {
        acc
    } else {
        let mut out: Vec<Guarded> = acc;
        out.push(Guarded::Const(guard_dup(guard), k));
        out
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:88-90 addGuard
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::add_guard_refines, then delete this line
/// `Level.addGuard`: `x` added to a guard unless already there (a push, the
/// guard being the cited `List` reversed).
pub fn add_guard(x: &Name, guard: &Vec<Name>) -> Vec<Name> {
    let mut g: Vec<Name> = guard_dup(guard);
    if !name::contains(guard, x) {
        g.push(name::dup(x));
    }
    g
}

/// con-leche: ConLeche/Kernel/Level.lean:100-115 normAux
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::norm_aux_refines, then delete this line
/// `Level.normAux`: the pieces of `l + k` at guard `g`, added to `acc` (the
/// cited `List` reversed: its prepends are pushes).  Rust's `match` cannot
/// look through the handle, so the five `imax` arms are a second `match` on
/// the right side.
pub fn norm_aux(l: &Level, g: &Vec<Name>, k: u64, acc: Vec<Guarded>) -> Vec<Guarded> {
    match &l.0.kind {
        LevelKind::Zero => add_const(g, k, acc),
        LevelKind::Succ(u) => norm_aux(u, g, k + 1, acc),
        LevelKind::Max(u, v) => {
            let a1: Vec<Guarded> = norm_aux(u, g, k, acc);
            norm_aux(v, g, k, a1)
        }
        LevelKind::Param(x) => {
            let mut a1: Vec<Guarded> = add_const(g, k, acc);
            a1.push(Guarded::Var(guard_dup(g), name::dup(x), k));
            a1
        }
        LevelKind::Imax(u, r) => match &r.0.kind {
            LevelKind::Zero => add_const(g, k, acc),
            LevelKind::Succ(v) => {
                let a1: Vec<Guarded> = norm_aux(u, g, k, acc);
                norm_aux(v, g, k + 1, a1)
            }
            LevelKind::Max(v, w) => {
                let a1: Vec<Guarded> = norm_aux(&imax(dup(u), dup(v)), g, k, acc);
                norm_aux(&imax(dup(u), dup(w)), g, k, a1)
            }
            LevelKind::Imax(v, w) => norm_aux(&imax(max(dup(u), dup(v)), dup(w)), g, k, acc),
            LevelKind::Param(x) => {
                let mut a1: Vec<Guarded> = add_const(g, k, acc);
                a1.push(Guarded::Var(guard_dup(g), name::dup(x), k));
                let g1: Vec<Name> = add_guard(x, g);
                norm_aux(u, &g1, k, a1)
            }
        },
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:276-277 norm
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::norm_refines, then delete this line
/// `Level.norm`: the guarded normal form of a level.
pub fn norm(l: &Level) -> Vec<Guarded> {
    norm_aux(l, &Vec::new(), 0, Vec::new())
}

/// con-leche: none — `subsetNames h (x :: g)` of `Guarded.le`'s last arm,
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

/// con-leche: ConLeche/Kernel/Level.lean:120-126 Guarded.le
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::guarded_le_refines, then delete this line
/// `Level.Guarded.le`: domination of one piece by another.
pub fn guarded_le(a: &Guarded, b: &Guarded) -> bool {
    match a {
        Guarded::Const(g, k) => match b {
            Guarded::Const(h, m) => *k <= *m && subset_names(h, g),
            Guarded::Var(h, y, m) => *k <= *m + 1 && name::contains(g, y) && subset_names(h, g),
        },
        Guarded::Var(g, x, k) => match b {
            Guarded::Const(_, _) => false,
            Guarded::Var(h, y, m) => name::beq(x, y) && *k <= *m && subset_names_cons_from(h, x, g, 0),
        },
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:279-280 normLe
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::any_le_from_refines, then delete this line
/// `b.any t.le` of `Level.normLe`, from index `j`.
pub fn any_le_from(t: &Guarded, b: &Vec<Guarded>, j: usize) -> bool {
    if j >= b.len() {
        false
    } else if guarded_le(t, &b[j]) {
        true
    } else {
        any_le_from(t, b, j + 1)
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:279-280 normLe
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::norm_le_from_refines, then delete this line
/// `Level.normLe`'s `a.all`, from index `i`.
pub fn norm_le_from(a: &Vec<Guarded>, b: &Vec<Guarded>, i: usize) -> bool {
    if i >= a.len() {
        true
    } else if any_le_from(&a[i], b, 0) {
        norm_le_from(a, b, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Level.lean:279-280 normLe
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::norm_le_refines, then delete this line
/// `Level.normLe`: every piece of `a` is dominated by a piece of `b`.
pub fn norm_le(a: &Vec<Guarded>, b: &Vec<Guarded>) -> bool {
    norm_le_from(a, b, 0)
}

/// con-leche: ConLeche/Kernel/Level.lean:402-406 leq
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::leq_refines, then delete this line
/// `Level.leq`: `l ≤ r` at every assignment, syntactic equality first.
pub fn leq(l: &Level, r: &Level) -> bool {
    beq(l, r) || norm_le(&norm(l), &norm(r))
}

/// con-leche: ConLeche/Kernel/Level.lean:418-424 isEquiv
/// con-leche: CHANGED since 65745f48 — re-port, re-test, re-prove level::is_equiv_refines, then delete this line
/// `Level.isEquiv`: `l = r` at every assignment, syntactic equality first.
pub fn is_equiv(l: &Level, r: &Level) -> bool {
    if beq(l, r) {
        true
    } else {
        let a: Vec<Guarded> = norm(l);
        let b: Vec<Guarded> = norm(r);
        norm_le(&a, &b) && norm_le(&b, &a)
    }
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

    /// The normal form: `imax u 0` has no piece, `imax u v` is `v`'s two
    /// pieces and `u` under the guard `v`.
    #[test]
    fn guarded_normal_form() {
        assert_eq!(level::norm(&level::imax(p("u"), level::zero())).len(), 0);
        assert_eq!(level::norm(&level::zero()).len(), 0);
        let n = level::norm(&level::imax(p("u"), p("v")));
        assert_eq!(n.len(), 2);
        match &n[1] {
            level::Guarded::Var(g, x, k) => {
                assert_eq!(g.len(), 1);
                assert!(name::beq(&g[0], &nm("v")));
                assert!(name::beq(x, &nm("u")));
                assert_eq!(*k, 0);
            }
            _ => panic!("expected the guarded parameter piece"),
        }
        // a chain of n binders is n + 1 pieces, not 2^n
        let mut c = p("x0");
        let mut i = 0;
        while i < 64 {
            c = level::imax(p("y"), c);
            i += 1;
        }
        assert_eq!(level::norm(&c).len(), 65);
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
