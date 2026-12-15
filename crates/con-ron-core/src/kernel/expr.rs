//! Port of `ConLeche/Kernel/Expr.lean` — the checker's term representation.
//!
//! The `Level` half of that file (lines 33-205: the `Level` inductive, its
//! `Hashable`/`BEq` instances, `levelHasParam`, `levelsHaveParam`,
//! `levelHash` and `levelsHash`) was ported at task #3 and lives in
//! `crate::kernel::level`; this module is everything from `Literal` on.
//!
//! Conventions, as in `name.rs` and `level.rs`: an `Expr` is a `P` tree
//! whose node stores the `@[computed_field] data` word, written by the smart
//! constructors below and by nothing else (DESIGN.md §3.2); arguments come in
//! by shared reference and results go out owned; Lean's `List` is a `Vec`
//! walked by an index (§3.3); the `Nat` indices con-leche
//! never lets grow (`bvar i`, `fvar idx`, `proj i`) are `u64` (§3.3).
//!
//! Two naming notes.  `const` is a Rust keyword, so the `.const` smart
//! constructor is `mk_const`; the other nine keep their constructor's name
//! (this is task #6's `modulo` rule).  `Expr.hash` is `hash`, and the stored
//! word itself is `data`.
//!
//! **`Cached/ExprNodes.lean` is this file too** (task #33).  Since
//! con-leche's task #172 B3a the cached engine's `ExprC` *was* `ConLeche.Expr`
//! (`abbrev ExprC := ConLeche.Expr`), and con-leche's task #285 finished the
//! job: the abbreviation, the namespace and `Cached/ExprC.lean` are gone, the
//! file is `Cached/ExprNodes.lean`, and what is left in it is the nine node
//! constructors — `mkApp f a = Expr.app f a` and so on, the file's own
//! `mkApp_eq` &c. being the `rfl` equations.  The port has one spelling of
//! each (§3.1: nothing exists twice), so each constructor here carries the
//! `ExprNodes` name as a second citation; the type itself has no second
//! citation any more, the abbreviation it cited having been retired.  The ten
//! `@[simp] theorem`s of that file are the *spec*, not implementation (§3.1).
//! `mkBVar` went with the rest, and `Expr.mkBvar` (`Kernel/Expr.lean`) is
//! `bvar` (`mkBvar_eq`).
//!
//! The packed word's arithmetic is transliterated with `wrapping_*`, because
//! Lean's `UInt64` `+`/`*` wrap: the port must be bit-exact here, since the
//! word is what `beq` rejects on and what the memo tables bucket by.
//!
//! # The structural-equality pair memo, and why it needs no new hole
//!
//! (con-leche's own argument for the memo is `Expr.lean:678-728`, the
//! `Expr.beq` module note, and `Expr.lean:767-773`, `beqBudget`; the
//! citation lines proper are on the items below, since a `//!` one would
//! cover the whole file and switch the per-item gate off.)
//!
//! `beq_go` carries con-leche's pair memo (`EqPair`, `BeqMap`, `beqKey`,
//! `probeHit` and `beqGo`'s write-back, `Expr.lean:744-949`), which task #11
//! left out and task #28 measured the need for: eight fixture streams compare
//! two pointer-distinct copies of a depth-60 shared tower, where an
//! unmemoised descent is `O(tree)` on `2^60` nodes and does not finish.  One
//! thing changes.  con-leche keys the table by the two **addresses**, which
//! Aeneas cannot model at all; this port keys it by the two stored **hash
//! words** (`beq_key`, a field read each).  The key is a filter either way —
//! a stored pair is verified by *identity* on both components (`ptr_eq`,
//! i.e. `ptr::ptr_eq`), as con-leche verifies it (`probeHit`) — so a collision
//! between distinct pairs costs an entry, never an answer.  A *hash* key
//! collides where an address key does not, and the objects it collides on are
//! the ones the memo exists for, so each key holds a **bucket** of pairs
//! rather than one (task #38; `BeqMap`'s note has the fixture that forced
//! it).
//!
//! **The trust argument (DESIGN.md §3.2).**  `ptr_eq` is modeled as `false`,
//! so `probe_hit` is `false` at *every* probe in the model: the memo is a
//! state that is written and never read, and the model's `beq` is exactly the
//! structural descent `Refine/Expr.lean` proves exact.  In the binary a probe
//! hits only when the stored pair is *the very two objects* being compared —
//! the entry holds them, so their identity stays theirs for the life of the
//! comparison — and that entry was written by a **completed `true`** of this
//! same deterministic walk on those same two objects (a `false` aborts the
//! comparison at every level, so no unequal pair is ever stored).  A hit
//! therefore repeats an answer this walk has already produced for that pair;
//! the binary and the model agree, for the same reason and by the same
//! reflexivity obligation that makes the pointer fast path transparent.
//! Nothing here is opaque: the table is `ron::HashMap`, verified at task #16,
//! and the external holes stay exactly §3.2's four pointer axioms.
//!
//! **`beqBudget` is not ported.**  con-leche materialises the table only
//! after 4 096 nodes, because in Lean the table's allocation and its
//! reference-count traffic cost "a third of `init-prelude`" on the
//! comparisons that a pointer test or the computed word decides outright.
//! Here `beq` performs those two guards *before* it allocates anything
//! (which is what the cited `beqMemo = withPtrEq a b (fun _ => a.data ==
//! b.data && …)` does), so a decided-outright comparison allocates no
//! table at all and the budget has nothing left to buy; task #30's numbers
//! (DESIGN.md) are the measurement that says so.

use crate::ron::hashmap::Eq2;
use crate::ron::hashmap::HashMap;
use crate::ron::hashmap::Hashable;
use crate::kernel::level;
use crate::kernel::level::Level;
use crate::kernel::name;
use crate::kernel::name::Name;
use crate::ron::nat;
use crate::ron::ptr;
use crate::ron::ptr::P;

// ---------------------------------------------------------------------------
// Literals (`Expr.lean:92-96`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Expr.lean:138-144 Literal
/// The three literals.  Deviation (DESIGN.md §3.3): `natVal`'s `Nat` is
/// `crate::ron::nat::Nat`, the crate's own bignum, `strVal`'s `String` is a
/// `Vec<u32>` of code points, and `byteArrayVal`'s `ByteArray` (lean4#16917) a
/// `Vec<u8>`.
///
/// **The payloads are behind a handle** (task #38): a `Vec` header is 24 bytes, so an inline `Literal` was 32
/// and `ExprKind::Lit` was one of the two arms that kept the node wide once
/// the binder datum had shrunk.  Behind handles the literal is two words.  Every
/// *pattern* is unchanged — `P<T>` derefs to `T`, and `P<T>` is modeled as
/// `T` (DESIGN.md §3.2), so `absLiteral` is unchanged up to the erasure;
/// building one goes through `literal_nat`/`literal_str` below.
pub enum Literal {
    NatVal(P<nat::Nat>),
    StrVal(P<Vec<u32>>),
    ByteArrayVal(P<Vec<u8>>),
}

/// con-leche: ConLeche/Kernel/Expr.lean:138-144 Literal
/// `Literal.natVal`, taking its bignum by value as the cited constructor
/// does; the handle of the note above is taken here.
pub fn literal_nat(n: nat::Nat) -> Literal {
    Literal::NatVal(ptr::new(n))
}

/// con-leche: ConLeche/Kernel/Expr.lean:138-144 Literal
/// `Literal.strVal`, taking its code points by value.
pub fn literal_str(s: Vec<u32>) -> Literal {
    Literal::StrVal(ptr::new(s))
}

/// con-leche: ConLeche/Kernel/Expr.lean:138-144 Literal
/// `Literal.byteArrayVal`, taking its bytes by value.
pub fn literal_bytes(b: Vec<u8>) -> Literal {
    Literal::ByteArrayVal(ptr::new(b))
}

/// con-leche: ConLeche/Kernel/Expr.lean:138-144 Literal
/// con-leche: ConLeche/Kernel/Expr.lean:146-156 Literal.decEq
/// con-leche: ConLeche/Kernel/Expr.lean:158-182 Literal.decEqPtr
/// Literal equality: the cited structural `Literal.decEq`, which compiled
/// code runs as `Literal.decEqPtr`.  Deviation: no pointer test on the
/// `Literal` or on its number.  The arena interns literals, so equal
/// literal handles are one handle; this function's one checker caller is
/// the interning probe (`arena::canon`), which compares a literal being
/// interned with a stored one, two objects that a pointer test would not
/// find identical.
pub fn literal_beq(a: &Literal, b: &Literal) -> bool {
    match (a, b) {
        (Literal::NatVal(m), Literal::NatVal(n)) => nat::beq(m, n),
        (Literal::StrVal(s), Literal::StrVal(t)) => name::str_eq(s, t),
        (Literal::ByteArrayVal(s), Literal::ByteArrayVal(t)) => bytes_eq(s, t),
        _ => false,
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:191-198 Literal.hash
/// A literal's hash, by cases on the literal as the cited `Literal.hash`.
/// Deviation: the constructor index is mixed in, and the `Nat`, `String` and
/// `ByteArray` hashes are the crate's own (`nat::hash64`, `name::str_hash`,
/// `bytes_hash`) rather than con-leche's `natHash`, `lean_string_hash` and
/// `lean_byte_array_hash` — a free choice by DESIGN.md
/// §3.2, where a hash need only be a function of the value.  Like `natHash`
/// (lean4#16146), `nat::hash64` reads every limb, so literals that agree in
/// their low 64 bits do not share a hash (lean4#15686; task #161).
pub fn literal_hash(l: &Literal) -> u64 {
    match l {
        Literal::NatVal(n) => name::mix_hash(0, nat::hash64(n)),
        Literal::StrVal(s) => name::mix_hash(1, name::str_hash(s)),
        Literal::ByteArrayVal(b) => name::mix_hash(2, bytes_hash(b)),
    }
}

/// con-leche: none — the value copy that Lean's value semantics hides (DESIGN.md §3.2)
/// Share a literal.  The `Nat` copies its limbs, the string its code points.
pub fn literal_dup(l: &Literal) -> Literal {
    match l {
        Literal::NatVal(n) => Literal::NatVal(ptr::clone(n)),
        Literal::StrVal(s) => Literal::StrVal(ptr::clone(s)),
        Literal::ByteArrayVal(b) => Literal::ByteArrayVal(ptr::clone(b)),
    }
}

/// con-leche: none — `ByteArray`'s `DecidableEq`, a runtime primitive (`ByteArray.decEq`)
/// Two byte arrays are equal: the lengths, then a loop over the bytes.
pub fn bytes_eq(a: &Vec<u8>, b: &Vec<u8>) -> bool {
    if a.len() != b.len() {
        false
    } else {
        let mut i: usize = 0;
        loop {
            if i >= a.len() {
                return true;
            }
            if a[i] != b[i] {
                return false;
            }
            i = i + 1;
        }
    }
}

/// con-leche: none — Lean's `hash : ByteArray → UInt64`, a runtime primitive (`lean_byte_array_hash`); any function of the value will do (`name::str_hash`'s note)
/// A loop, one iteration per byte.
pub fn bytes_hash(b: &Vec<u8>) -> u64 {
    let mut i: usize = 0;
    let mut acc: u64 = 13;
    loop {
        if i >= b.len() {
            return acc;
        }
        acc = name::mix_hash(acc, b[i] as u64);
        i = i + 1;
    }
}

/// con-leche: none — Lean's `String.toUTF8`, a runtime primitive (the port's strings are code points, DESIGN.md §3.3)
/// The UTF-8 encoding of a string's code points, a loop, one iteration per
/// code point, each encoded as `String.utf8EncodeChar` does: one byte below
/// `0x80`, two below `0x800`, three below `0x10000`, four above.
pub fn str_to_utf8(s: &Vec<u32>) -> Vec<u8> {
    let mut o: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    loop {
        if i >= s.len() {
            return o;
        }
        let c: u32 = s[i];
        if c < 128 {
            o.push(c as u8);
        } else if c < 2048 {
            o.push((192 + c / 64) as u8);
            o.push((128 + c % 64) as u8);
        } else if c < 65536 {
            o.push((224 + c / 4096) as u8);
            o.push((128 + (c / 64) % 64) as u8);
            o.push((128 + c % 64) as u8);
        } else {
            o.push((240 + (c / 262144) % 8) as u8);
            o.push((128 + (c / 4096) % 64) as u8);
            o.push((128 + (c / 64) % 64) as u8);
            o.push((128 + c % 64) as u8);
        }
        i = i + 1;
    }
}

/// con-leche: none — a `Vec<u8>` copy; Lean's byte arrays are shared values (DESIGN.md §3.3)
/// The plain copy of a byte array, a loop over its bytes.
pub fn bytes_copy(b: &Vec<u8>) -> Vec<u8> {
    let mut o: Vec<u8> = Vec::new();
    let mut i: usize = 0;
    loop {
        if i >= b.len() {
            return o;
        }
        o.push(b[i]);
        i = i + 1;
    }
}

/// con-leche: none — a `Vec<u32>` copy; Lean's strings are shared values (DESIGN.md §3.3)
/// The entry point of the index recursion below.  Since task #38 put a
/// literal's code points behind a handle, `literal_dup` is a reference bump
/// and this is the crate's plain `Vec<u32>` copy, kept for the callers that
/// own their string (`core_types::str_copy` is the same walk on a message).
pub fn str_copy(s: &Vec<u32>) -> Vec<u32> {
    str_copy_from(s, 0, Vec::new())
}

/// con-leche: none — the index walk behind `str_copy`, a loop over the code
/// points.  The accumulator is passed by value and returned: DESIGN.md §3.4
/// reserves `&mut` for the state parameter (task #6).
pub fn str_copy_from(s: &Vec<u32>, i: usize, out: Vec<u32>) -> Vec<u32> {
    let mut o: Vec<u32> = out;
    let mut i: usize = i;
    loop {
        if i >= s.len() {
            return o;
        }
        o.push(s[i]);
        i = i + 1;
    }
}

// ---------------------------------------------------------------------------
// The packed node word (`Expr.lean:141-206`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Expr.lean:258-260 satRange
/// Saturation value of the two 15-bit range fields: a stored `satRange`
/// reads as "at least `satRange`".
pub fn sat_range() -> u64 {
    32767
}

/// con-leche: none — `max` on `UInt64`; Lean writes `max`, whose `Ord UInt64` instance is not in the Aeneas subset
/// The packed word's range fields join by `max`.
pub fn max_u64(a: u64, b: u64) -> u64 {
    if a < b {
        b
    } else {
        a
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:262-267 packData
/// Assemble the packed word: `hash` (32) ǀ reserved (1) ǀ `bvarB` (15) ǀ
/// `fvarB` (15) ǀ `hasLP` (1).  Deviation: `wrapping_mul`/`wrapping_add`
/// spell Lean's wrapping `UInt64` arithmetic, which plain `*`/`+` would turn
/// into an Aeneas `fail` on an out-of-range field.
pub fn pack_data(h: u64, b: u64, f: u64, lp: bool) -> u64 {
    let t: u64 = if lp { 1 } else { 0 };
    let hs: u64 = h.wrapping_mul(4294967296);
    let bs: u64 = b.wrapping_mul(65536);
    let fs: u64 = f.wrapping_mul(2);
    hs.wrapping_add(bs).wrapping_add(fs).wrapping_add(t)
}

/// con-leche: ConLeche/Kernel/Expr.lean:269-270 hashOfData
/// Hash field of a packed word (bits 63…32).
pub fn hash_of_data(w: u64) -> u64 {
    w / 4294967296
}

/// con-leche: ConLeche/Kernel/Expr.lean:272-273 bvarOfData
/// Loose-bvar-bound field of a packed word (bits 30…16).
pub fn bvar_of_data(w: u64) -> u64 {
    w / 65536 % 32768
}

/// con-leche: ConLeche/Kernel/Expr.lean:275-276 fvarOfData
/// Fvar-range field of a packed word (bits 15…1).
pub fn fvar_of_data(w: u64) -> u64 {
    w / 2 % 32768
}

/// con-leche: ConLeche/Kernel/Expr.lean:278-279 lpOfData
/// Has-level-param field of a packed word (bit 0).
pub fn lp_of_data(w: u64) -> bool {
    w % 2 == 1
}

/// con-leche: ConLeche/Kernel/Expr.lean:281-282 hash32
/// Truncate a mixed hash to the packed word's 32 bits.
pub fn hash32(w: u64) -> u64 {
    w % 4294967296
}

/// con-leche: none — Init's `mixHash32` (lean4#16107), a runtime primitive, not a con-leche definition
/// Init's `mixHash32`, i.e. the runtime's `lean_uint32_mix_hash` (`lean.h`,
/// `static inline`): the block step of MurmurHash3_x86_32 with
/// `k = ROTL32(k, 15)` replaced by `k ^= k >> 15`, operation for operation.
/// With either argument fixed it is a bijection in the other, so on a chain
/// `x ↦ C[x]` with a fixed context (an accumulator `acc + 1`, a successor
/// tower) the node hashes repeat only by returning to the start's (con-leche
/// task #638).  `kernel::name::mix_hash` is the 64-bit `mixHash` beside it.
/// Lean's `UInt32` `*` and `+` wrap, hence `wrapping_mul`/`wrapping_add`;
/// the rotation is the shift pair.
pub fn mix_hash32(h: u32, k: u32) -> u32 {
    let k1: u32 = k.wrapping_mul(0xcc9e2d51);
    let k2: u32 = k1 ^ (k1 >> 15);
    let k3: u32 = k2.wrapping_mul(0x1b873593);
    let h1: u32 = h ^ k3;
    let h2: u32 = (h1 << 13) | (h1 >> 19);
    h2.wrapping_mul(5).wrapping_add(0xe6546b64)
}

/// con-leche: ConLeche/Kernel/Expr.lean:288-289 mix32
/// Combine two 32-bit hashes (held in `u64`s) with Init's `mixHash32`, the
/// combinator that is a bijection in each argument when the other is fixed.
/// `as u32` truncates as `UInt64.toUInt32` does.
pub fn mix32(h: u64, k: u64) -> u64 {
    mix_hash32(h as u32, k as u32) as u64
}

/// con-leche: ConLeche/Kernel/Expr.lean:291-292 satSucc
/// A leaf's range field: `n + 1`, saturating.  Deviation: Lean's
/// `min (n + 1) satRange` is on a `Nat`; on a `u64` the `n + 1` would
/// overflow at `u64::MAX`, so the saturation test comes first — the same
/// function of the same value, for every `u64`.
pub fn sat_succ(n: u64) -> u64 {
    if n >= 32766 {
        32767
    } else {
        n + 1
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:294-298 satPred
/// A binder's range field: the body's bound less one, saturating (a
/// saturated body keeps a saturated bound — the stored value means "at
/// least", and subtracting from it would under-approximate).
pub fn sat_pred(x: u64) -> u64 {
    if x == 32767 {
        32767
    } else if x == 0 {
        0
    } else {
        x - 1
    }
}

// ---------------------------------------------------------------------------
// The term (`Expr.lean:285-403`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// The ten constructors of `inductive Expr`, as the node's payload.
///
/// **Task #97-SWAP-2 put this back in the node.**  Between tasks #94 and
/// #97-SWAP-2 it was a declaration and not a representation: the run-time
/// node was one of `ron::node`'s ten per-kind structs behind a tagged handle,
/// and this enum existed only so that the model kept its shape.  The arena
/// checker holds no `Expr` at all, so the compactness that bought (32 bytes
/// for an `app` against 64) is worth nothing on the few thousand pinned nodes
/// a run interns once at startup — and the `unsafe` it cost is worth
/// retiring.  So the node is a `P<ExprNode>` again, this enum is its `kind`
/// field, and the crate has no `unsafe` in it.
///
/// Deviation from the citation: the `Nat` indices are `u64` (§3.3), and
/// `const`'s `List Level` is a `Vec<Level>` behind a handle (task #38).
pub enum ExprKind {
    Bvar(u64),
    Fvar(u64, Expr),
    Sort(Level),
    Const(Name, P<Vec<Level>>),
    App(Expr, Expr),
    Lam(Expr, Expr),
    ForallE(Expr, Expr),
    LetE(Expr, Expr, Expr),
    Lit(Literal),
    Proj(Name, u64, Expr),
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// The node: the cited `@[computed_field] data` beside the constructor data.
/// One heap cell behind the `P` of [`Expr`], as wide as the widest arm —
/// which is what a startup-only representation may pay (see [`ExprKind`]).
pub struct ExprNode {
    pub data: u64,
    pub kind: ExprKind,
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// A kernel expression: a `P` handle to an immutable [`ExprNode`] — Lean's
/// value semantics made sharing (DESIGN.md §3.2).
///
/// **The counted pointer is back (task #97-SWAP-2).**  Between tasks #94 and
/// #97-SWAP-2 this was a one-word *tagged handle* into one of ten per-kind
/// blocks, which bought 32 bytes for an `app` against 64 and cost the crate
/// its only `unsafe`.  Task #97-SWAP's finding is that the checking path
/// builds no `Expr` at all — the only `Expr` values a run makes are the
/// pinned data (`kernel::{basis_raw,std_axioms,trust_axioms,
/// trust_pins,pins_decode}`), which `arena::intern` walks once at startup —
/// so the compactness is worth nothing here and the `unsafe` is worth
/// retiring.  `P<ExprNode>` is §3.2's rule for every other node type, and is
/// this one's again: four `Arc` holes, no `unsafe`, no tag.
///
/// The field is `pub` because the two unverified crates key a table by a
/// node's *address* (`con_ron::keys::ExprKey`, `con_ron_dump::dag`); nothing
/// in the verified core reads it except through [`view`], [`data`] and the
/// three `ron::ptr` operations.
///
/// Deviation from the citation: the `Nat` indices are `u64` (§3.3), and
/// `const`'s `List Level` is a `Vec<Level>` *behind a handle* (task #38),
/// which `P<Vec<Level>>` models as `Vec Level`.
pub struct Expr(pub P<ExprNode>);

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// The ten constructors as a **borrowed** enum: what a reader matches on.
///
/// Every arm holds references, including the scalar ones (`&u64`), so that a
/// `match view(e)` binds exactly what `match &e.0.kind` binds.  It survives
/// task #97-SWAP-2 because it is what 263 generated reader sites and the
/// refinement tier's `expr_view_eq` speak; [`view`] is the ordinary `match`
/// on the node behind the handle rather than a hole, so the model has one
/// equation per constructor and no axiom.
pub enum ExprView<'a> {
    Bvar(&'a u64),
    Fvar(&'a u64, &'a Expr),
    Sort(&'a Level),
    Const(&'a Name, &'a P<Vec<Level>>),
    App(&'a Expr, &'a Expr),
    Lam(&'a Expr, &'a Expr),
    ForallE(&'a Expr, &'a Expr),
    LetE(&'a Expr, &'a Expr, &'a Expr),
    Lit(&'a Literal),
    Proj(&'a Name, &'a u64, &'a Expr),
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// Look at a term's constructor: the `match` every reader of the core does,
/// through the handle's `Deref`.  The projection of DESIGN.md §3.2's model —
/// `view (app f a) = App f a`, ten equations, one per constructor — and since
/// task #97-SWAP-2 a plain crate function Charon translates, not a hole.
pub fn view<'a>(e: &'a Expr) -> ExprView<'a> {
    match &e.0.kind {
        ExprKind::Bvar(i) => ExprView::Bvar(i),
        ExprKind::Fvar(idx, ty) => ExprView::Fvar(idx, ty),
        ExprKind::Sort(u) => ExprView::Sort(u),
        ExprKind::Const(n, us) => ExprView::Const(n, us),
        ExprKind::App(f, a) => ExprView::App(f, a),
        ExprKind::Lam(ty, body) => ExprView::Lam(ty, body),
        ExprKind::ForallE(ty, body) => ExprView::ForallE(ty, body),
        ExprKind::LetE(ty, value, body) => ExprView::LetE(ty, value, body),
        ExprKind::Lit(l) => ExprView::Lit(l),
        ExprKind::Proj(n, idx, sub) => ExprView::Proj(n, idx, sub),
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// The cached `@[computed_field] data`, an `O(1)` field read.
pub fn data(e: &Expr) -> u64 {
    e.0.data
}

/// con-leche: none — the `P` bump that Lean's value semantics hides (DESIGN.md §3.2)
/// Share a term.
pub fn dup(e: &Expr) -> Expr {
    Expr(ptr::clone(&e.0))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// `Expr.bvar`, with the cited `data` equation
/// `packData (hash32 (mixHash 3 (hash i))) (satSucc i) 0 false`.
pub fn bvar(i: u64) -> Expr {
    let h: u64 = hash32(name::mix_hash(3, name::nat_hash(i)));
    let d: u64 = pack_data(h, sat_succ(i), 0, false);
    Expr(ptr::new(ExprNode { data: d, kind: ExprKind::Bvar(i) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// con-leche: ConLeche/Cached/ExprNodes.lean:89-90 mkFVar
/// `Expr.fvar`: the index's hash (tag 5) and the type's combined with
/// `mix32`; the fvar range is `satSucc idx`, the bvar bound
/// is `0` (a type annotation is never descended by the abstraction walks)
/// and the level-param bit is the type's.
pub fn fvar(idx: u64, ty: Expr) -> Expr {
    let dt: u64 = data(&ty);
    let h: u64 = hash32(mix32(
        hash32(name::mix_hash(5, name::nat_hash(idx))),
        hash_of_data(dt),
    ));
    let d: u64 = pack_data(h, 0, sat_succ(idx), lp_of_data(dt));
    Expr(ptr::new(ExprNode { data: d, kind: ExprKind::Fvar(idx, ty) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// con-leche: ConLeche/Cached/ExprNodes.lean:92 mkSort
/// `Expr.sort`: hash tag 7 over the level's own cached hash; both ranges are
/// `0` and the level-param bit is `levelHasParam u`.
pub fn sort(u: Level) -> Expr {
    let h: u64 = hash32(name::mix_hash(7, level::level_hash(&u)));
    let d: u64 = pack_data(h, 0, 0, level::level_has_param(&u));
    Expr(ptr::new(ExprNode { data: d, kind: ExprKind::Sort(u) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// con-leche: ConLeche/Cached/ExprNodes.lean:94 mkConst
/// `Expr.const`: hash tag 11 over the name's hash and `levelsHash us`.
/// Deviation: `const` is a Rust keyword, so the smart constructor is
/// `mk_const`.
pub fn mk_const(n: Name, us: Vec<Level>) -> Expr {
    let h: u64 = hash32(name::mix_hash(
        11,
        name::mix_hash(name::hash_data(&n), level::levels_hash(&us)),
    ));
    let d: u64 = pack_data(h, 0, 0, level::levels_have_param(&us));
    Expr(ptr::new(ExprNode { data: d, kind: ExprKind::Const(n, ptr::new(us)) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// con-leche: ConLeche/Cached/ExprNodes.lean:96 mkApp
/// `Expr.app`: `mix32` of the two children's hashes, function first (the
/// combinator is a bijection in each argument, so a chain `x ↦ C[x]` with a
/// fixed context never shortens its hash cycle, con-leche task #638); both
/// ranges are the componentwise `max` and the
/// level-param bit the disjunction.
///
/// The order of the `mix_hash` calls is the cited one, in every arm: a
/// 64-bit value (an index, a name's, level's or literal's hash) enters
/// through the `k` slot, each child's 32-bit hash passes through `k` at most
/// once, and the tag comes last.  Truncated to 32 bits, `mix_hash h k` is a
/// bijection in `h`'s low half and lossy in `k`, so on a chain `x ↦ C[x]`
/// (an accumulator `acc + 1`, a successor tower) every lossy pass per step
/// shortens the random-function orbit the hashes run through, after which
/// every memo lookup collides with an older chain element (con-leche task
/// #634).
pub fn app(f: Expr, a: Expr) -> Expr {
    let df: u64 = data(&f);
    let da: u64 = data(&a);
    let h: u64 = hash32(mix32(hash_of_data(df), hash_of_data(da)));
    let d: u64 = pack_data(
        h,
        max_u64(bvar_of_data(df), bvar_of_data(da)),
        max_u64(fvar_of_data(df), fvar_of_data(da)),
        lp_of_data(df) || lp_of_data(da),
    );
    Expr(ptr::new(ExprNode { data: d, kind: ExprKind::App(f, a) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// con-leche: ConLeche/Cached/ExprNodes.lean:98-99 mkLam
/// `Expr.lam`: seed 29, then the type and the body, folded with `mix32`; the bvar bound drops
/// the bound occurrence (`satPred` on the body's), the fvar range does not.
pub fn lam(ty: Expr, body: Expr) -> Expr {
    let dt: u64 = data(&ty);
    let db: u64 = data(&body);
    let h: u64 = hash32(mix32(mix32(29, hash_of_data(dt)), hash_of_data(db)));
    let d: u64 = pack_data(
        h,
        max_u64(bvar_of_data(dt), sat_pred(bvar_of_data(db))),
        max_u64(fvar_of_data(dt), fvar_of_data(db)),
        lp_of_data(dt) || lp_of_data(db),
    );
    Expr(ptr::new(ExprNode { data: d, kind: ExprKind::Lam(ty, body) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// con-leche: ConLeche/Cached/ExprNodes.lean:101-102 mkForallE
/// `Expr.forallE`: `lam`'s equation with seed 31.
pub fn forall_e(ty: Expr, body: Expr) -> Expr {
    let dt: u64 = data(&ty);
    let db: u64 = data(&body);
    let h: u64 = hash32(mix32(mix32(31, hash_of_data(dt)), hash_of_data(db)));
    let d: u64 = pack_data(
        h,
        max_u64(bvar_of_data(dt), sat_pred(bvar_of_data(db))),
        max_u64(fvar_of_data(dt), fvar_of_data(db)),
        lp_of_data(dt) || lp_of_data(db),
    );
    Expr(ptr::new(ExprNode { data: d, kind: ExprKind::ForallE(ty, body) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// con-leche: ConLeche/Cached/ExprNodes.lean:104-105 mkLetE
/// `Expr.letE`: seed 37, then type, value and body, folded with `mix32`; only the body is
/// under the binder, so only its bvar bound is `satPred`ed.
pub fn let_e(ty: Expr, value: Expr, body: Expr) -> Expr {
    let dt: u64 = data(&ty);
    let dv: u64 = data(&value);
    let db: u64 = data(&body);
    let h: u64 = hash32(mix32(
        mix32(mix32(37, hash_of_data(dt)), hash_of_data(dv)),
        hash_of_data(db),
    ));
    let d: u64 = pack_data(
        h,
        max_u64(
            max_u64(bvar_of_data(dt), bvar_of_data(dv)),
            sat_pred(bvar_of_data(db)),
        ),
        max_u64(max_u64(fvar_of_data(dt), fvar_of_data(dv)), fvar_of_data(db)),
        lp_of_data(dt) || lp_of_data(dv) || lp_of_data(db),
    );
    Expr(ptr::new(ExprNode { data: d, kind: ExprKind::LetE(ty, value, body) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// con-leche: ConLeche/Cached/ExprNodes.lean:107 mkLit
/// `Expr.lit`: hash tag 31; a literal is closed, so both ranges are `0` and
/// the level-param bit is `false`.
pub fn lit(l: Literal) -> Expr {
    let h: u64 = hash32(name::mix_hash(31, literal_hash(&l)));
    let d: u64 = pack_data(h, 0, 0, false);
    Expr(ptr::new(ExprNode { data: d, kind: ExprKind::Lit(l) }))
}

/// con-leche: ConLeche/Kernel/Expr.lean:367-495 Expr
/// con-leche: ConLeche/Cached/ExprNodes.lean:109 mkProj
/// `Expr.proj`: the structure name and the field index mixed into one tag
/// word (seed 23, `mixHash`), then the subterm with `mix32`; the ranges and
/// the level-param bit are the subterm's unchanged.
pub fn proj(struct_name: Name, idx: u64, e: Expr) -> Expr {
    let de: u64 = data(&e);
    let h: u64 = hash32(mix32(
        hash32(name::mix_hash(
            name::mix_hash(23, name::hash_data(&struct_name)),
            name::nat_hash(idx),
        )),
        hash_of_data(de),
    ));
    let d: u64 = pack_data(h, bvar_of_data(de), fvar_of_data(de), lp_of_data(de));
    Expr(ptr::new(ExprNode {
        data: d,
        kind: ExprKind::Proj(struct_name, idx, e),
    }))
}

// ---------------------------------------------------------------------------
// The packed word's accessors (`Expr.lean:405-440`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Expr.lean:509-513 Expr.hash
/// The node's 32-bit hash (`O(1)`).
pub fn hash(e: &Expr) -> u64 {
    hash_of_data(data(e))
}

// ---------------------------------------------------------------------------
// Equality (`Expr.lean:678-988`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Expr.lean:819-827 Expr.beqRecursive
/// `true` for the nodes whose comparison recurses, i.e. the pair memo's
/// gate: a `bvar`, `sort`, `const` or `lit` pair is decided without a
/// descent, so an entry for it can never save a walk and every one of them
/// would cost a probe and a write — and leaves are the majority of the nodes
/// of a real term.  `beq_go` consults and writes the memo only here.
pub fn beq_recursive(e: &Expr) -> bool {
    match view(e) {
        ExprView::Fvar(_, _) => true,
        ExprView::App(_, _) => true,
        ExprView::Lam(_, _) => true,
        ExprView::ForallE(_, _) => true,
        ExprView::LetE(_, _, _) => true,
        ExprView::Proj(_, _, _) => true,
        _ => false,
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1311-1316 Expr.beqMemo
/// The pointer test behind the cited `withPtrEq`.  Deviation: modeled as
/// `false` in the generated Lean (DESIGN.md §3.2), where the reflexivity of
/// the walk is what discharges the fast path.
pub fn ptr_eq(a: &Expr, b: &Expr) -> bool {
    ptr::ptr_eq(&a.0, &b.0)
}

/// con-leche: ConLeche/Kernel/Expr.lean:834-844 EqPair
/// A memo entry: the pair of objects a completed descent proved equal.
/// Deviations, both of them things Rust has not got: the two stored
/// *addresses* (con-leche's cheap probe filter — here the key does that job)
/// and the *proof* `fst = snd`.  What is left is the pair itself, which is
/// what `probe_hit` verifies against, and holding it is what keeps the two
/// handles alive, hence their identity theirs, for the life of the comparison.
/// The alias is erased before Charon sees anything (as `cached::core_c`'s
/// `InferLamEntry` is).
pub type EqPair = (Expr, Expr);

/// con-leche: ConLeche/Kernel/Expr.lean:834-844 EqPair
/// All the pairs stored under one key — see `BeqMap`.  A `Vec`, walked by an
/// index like every other list in the port (DESIGN.md §3.4).
pub type BeqBucket = Vec<EqPair>;

/// con-leche: ConLeche/Kernel/Expr.lean:850-851 BeqMap
/// The memo, keyed by `beq_key`, with **a bucket of pairs per key**.
/// `ron::HashMap` is the crate's own table (DESIGN.md §3.3), verified at task
/// #16; the cited `Std.HashMap` holds one entry per key because con-leche's
/// key is the pair of *addresses*, which distinguishes what this port's key
/// cannot.
///
/// **Why a bucket** (task #38, found by task #37).  `beq_key` mixes the two
/// stored *hash words*, so structurally equal but pointer-distinct objects
/// share a key by construction — and those are exactly the objects the memo
/// exists for.  One slot per key then makes a node that is compared against
/// two partners in turn evict its own entry on every visit:
/// `tests/e2e/tower_beqpair.ndjson` (con-leche's own fixture for this,
/// `mk_tower_fixtures.py`'s `mk_beqpair`) compares a shared tower `S` with an
/// alternating pair `P_{k+1} = g P_k Q_k P_k`, `Q_{k+1} = g Q_k P_k Q_k`,
/// which asks `(S,P)`, `(S,Q)`, `(S,P)` at every level; the `(S,Q)` walk
/// overwrote what the `(S,P)` walk had proved, nothing below stayed memoised
/// and the comparison was `3^n` — it does not finish at depth 40
/// (`beq_on_the_beqpair_towers_is_memoised` reproduces it in one function).
/// With a bucket both partners stay, `probe_hit` verifies each candidate by
/// `ptr_eq` on both components exactly as before, and the level costs two
/// entries instead of an eviction.
///
/// **The §3.2 trust argument is untouched**, because nothing about what an
/// entry *means* changed: `ptr_eq` is `false` in the model, so a probe is
/// `false` whatever the bucket holds and the model still writes the table and
/// never reads it; in the binary a candidate is accepted only when it *is*
/// the two objects being compared, and only completed `true`s are appended.
/// A bucket cannot outgrow the walk that fills it: an entry is one
/// proved-equal pair of distinct objects with the same hash word, so the
/// memo's total size is bounded by the comparisons the descent has completed.
pub type BeqMap = HashMap<u64, BeqBucket>;

/// con-leche: ConLeche/Kernel/Expr.lean:853-860 Expr.beqKey
/// The memo key of a pair, packed into one word.
///
/// **Deviation (the one change the port makes to the memo, see the module
/// note).**  con-leche mixes the two *addresses*, which Aeneas cannot model;
/// this mixes the two stored *hash words*, which are field reads.  Either
/// way the packing need not be injective — `probe_hit` verifies the stored
/// pair itself — so a collision between distinct pairs costs an entry, never
/// an answer.  The cited `&&& 0x3FFFFFFFFFFFFFFF` goes with the `Nat` it
/// existed for (Lean wants a tagged scalar below `2^62`; a `u64` is one),
/// and the multiplication wraps as the cited `USize` one does (task #11).
pub fn beq_key(ha: u64, hb: u64) -> u64 {
    ha ^ hb.wrapping_mul(0x9E3779B97F4A7C15)
}

/// con-leche: ConLeche/Kernel/Expr.lean:1020-1035 Expr.probeHit
/// Does the key's bucket hold the pair `(a, b)`?  The stored objects, tested
/// by *identity*, are the verification — con-leche's stored addresses are the
/// filter that the key has become.  A `true` here is `a = b` because the
/// entry was written by a completed `true` of this same walk on these same
/// two objects (the module note's trust argument).
///
/// In the model `ptr_eq` is `false` (DESIGN.md §3.2), so this is `false` at
/// every probe and the memo is never read: the model's descent is the plain
/// structural one, which is the whole point of keying by the hash words.
pub fn probe_hit(m: &BeqMap, key: u64, a: &Expr, b: &Expr) -> bool {
    match m.get(&key) {
        None => false,
        Some(ps) => probe_hit_from(ps, 0, a, b),
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1020-1035 Expr.probeHit
/// The index recursion behind `probe_hit`: the bucket's candidates, each
/// verified by `ptr_eq` on both components (task #38 — con-leche's single
/// entry per key is its addresses' doing, see `BeqMap`).  A bucket holds proved-equal pairs only, so the first
/// candidate whose two components are *these* two objects answers; the scan
/// is over pairs whose hash words collide with theirs, of which a real
/// comparison has a handful.
pub fn probe_hit_from(ps: &Vec<EqPair>, i: usize, a: &Expr, b: &Expr) -> bool {
    if i >= ps.len() {
        false
    } else if pair_is(&ps[i], a, b) {
        true
    } else {
        probe_hit_from(ps, i + 1, a, b)
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1020-1035 Expr.probeHit
/// con-leche: ConLeche/Kernel/Expr.lean:1010-1018 ptrDecStruct
/// One candidate of the bucket: is this stored pair *these* two objects?
/// The cited `probeHit`'s two `ptrDecStruct` identity tests, on the pair
/// rather than on the entry's two address fields.  Its own function so that `probe_hit_from`
/// indexes the bucket once and the model's arm is one `bool` (the
/// `levels_beq_from` shape, task #11).
pub fn pair_is(p: &EqPair, a: &Expr, b: &Expr) -> bool {
    if ptr_eq(&p.0, a) {
        ptr_eq(&p.1, b)
    } else {
        false
    }
}

/// con-leche: none — `List Level` equality (`us == vs` in `beqGo`'s `.const` arm)
/// The entry point of the index recursion below.
pub fn levels_beq(ls: &Vec<Level>, rs: &Vec<Level>) -> bool {
    if ls.len() != rs.len() {
        false
    } else {
        levels_beq_from(ls, rs, 0)
    }
}

/// con-leche: none — the index recursion behind `levels_beq`
/// Lean's `List.beq` over `BEq Level`.
pub fn levels_beq_from(ls: &Vec<Level>, rs: &Vec<Level>, i: usize) -> bool {
    if i >= ls.len() {
        true
    } else if level::beq(&ls[i], &rs[i]) {
        levels_beq_from(ls, rs, i + 1)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// The memoised structural descent, in the cited shape: pointer identity,
/// then the computed word (a mismatch *is* an inequality), then the memo
/// probe, then the constructor cases in the cited arm order, then the
/// write-back of a completed `true` at a recursive node (con-leche's
/// `finish`).  A `false` aborts the comparison at every level, so only
/// proved-equal pairs are ever stored — as in the official kernel's
/// `expr_eq_fn`.
///
/// **Deviations (task #30; the module note holds the trust argument).**
/// The memo is keyed by the two stored hash words rather than by the two
/// addresses (`beq_key`) and a probe verifies the stored pair by identity
/// (`probe_hit`), so in the model — where `ptr_eq` is `false` — the table is
/// written and never read and this is the plain structural descent.  Gone
/// with Lean's proof plumbing: `BeqSt`/`BeqOk`/`BeqOutX` and the `Squash`
/// quotient (the result is a `bool` and the table, not a state carrying its
/// iff),
/// `withAddr`/`ptrDec` (`ptr_eq` above), `EqPair.dflt` (`get` returns an
/// `Option`) and the `fuel`/`beqBudget` pair (the module note: `beq`'s two
/// guards run before the table is allocated, so there is nothing left for a
/// budget to save).  The pointer fast path is kept at every level, as in
/// `name::beq` and `level::beq`, and its transparency is the reflexivity
/// obligation of DESIGN.md §3.2.
///
/// The table goes in and comes back out **by value**, as the cited `map`
/// does and as task #6's accumulator rule says; a `&mut` parameter is the
/// same thing in the generated Lean (`Result (Bool × BeqMap)` either way),
/// but Aeneas cannot join the two branches of an arm's `if` when one of them
/// reborrows the table and the shared borrows of `a` and `b` are still live
/// ("Could not match the contexts", measured on the `fvar` arm).
///
/// **Deviation from the cited formulation, kept on purpose:** each node
/// returns its `(bool, BeqMap)` pair (con-leche threads one state and drops
/// the memo on `false`), and the `.app` arm compares the function before the
/// argument (con-leche's spine loop, official's order, compares the last
/// argument first and never visits a partial application).  The checker
/// does not run this function: it compares hash-consed handles (`arena::*`);
/// the tests and `proof/ConRon/Refine/Expr.lean` do.
pub fn beq_go(m: BeqMap, a: &Expr, b: &Expr) -> (bool, BeqMap) {
    if ptr_eq(a, b) {
        (true, m)
    } else if data(a) != data(b) {
        (false, m)
    } else {
        let rec: bool = beq_recursive(a);
        let key: u64 = beq_key(hash(a), hash(b));
        if rec && probe_hit(&m, key, a, b) {
            (true, m)
        } else {
            let rm: (bool, BeqMap) = beq_arm(m, a, b);
            beq_finish(rm.0, rm.1, rec, key, a, b)
        }
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// `beqGo`'s constructor cases, in the cited arm order: the ten diagonal
/// pairs and the wildcard, each one expression (the helpers below are why —
/// see `beq_when`).  Its own function for two reasons.  It is where the
/// *specification* lives: `beq_go`'s wrapper — identity, the computed word,
/// the probe and the write-back — is a fixed frame around it, so
/// `Refine/Expr.lean` peels the frame once (`beq_go_arm`) and the
/// hundred-case constructor induction is about this function, which is the
/// memo-free descent task #11 proved.  And Aeneas otherwise *duplicates* the
/// whole match, once per branch of `if rec`.
pub fn beq_arm(m: BeqMap, a: &Expr, b: &Expr) -> (bool, BeqMap) {
    match (view(a), view(b)) {
        (ExprView::Bvar(i), ExprView::Bvar(j)) => (i == j, m),
        (ExprView::Fvar(i, t), ExprView::Fvar(j, u)) => beq_when(m, i == j, t, u),
        (ExprView::Sort(u), ExprView::Sort(v)) => (level::beq(u, v), m),
        (ExprView::Const(n, us), ExprView::Const(n2, vs)) => (const_beq(n, us, n2, vs), m),
        (ExprView::App(f, x), ExprView::App(g, y)) => beq_both(m, f, g, x, y),
        (ExprView::Lam(t1, b1), ExprView::Lam(t2, b2)) => beq_both(m, t1, t2, b1, b2),
        (ExprView::ForallE(t1, b1), ExprView::ForallE(t2, b2)) => beq_both(m, t1, t2, b1, b2),
        (ExprView::LetE(t1, v1, b1), ExprView::LetE(t2, v2, b2)) => {
            beq_three(m, t1, t2, v1, v2, b1, b2)
        }
        (ExprView::Lit(l1), ExprView::Lit(l2)) => (literal_beq(l1, l2), m),
        (ExprView::Proj(s1, i1, e1), ExprView::Proj(s2, i2, e2)) => {
            beq_when(m, proj_head_beq(s1, *i1, s2, *i2), e1, e2)
        }
        _ => (false, m),
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// `beqGo`'s `finish`: a completed `true` at a recursive node is recorded,
/// everything else passes through.
///
/// Two shapes this function is deliberately *not*.  It is a tail call rather
/// than a `let` followed by a branch on the arm's `(bool, BeqMap)`, which is
/// what Aeneas's `simplify_let_branching` pass raises an internal error on;
/// and it takes the decision and the table as two parameters rather than the
/// pair, because a pattern-matching `let` on a tuple parameter comes out as a
/// `match` in the generated Lean that no `simp` set of `Refine/Expr.lean`
/// sees through.
pub fn beq_finish(
    r: bool,
    m: BeqMap,
    rec: bool,
    key: u64,
    a: &Expr,
    b: &Expr,
) -> (bool, BeqMap) {
    if r {
        if rec {
            (true, beq_record(m, key, a, b))
        } else {
            (true, m)
        }
    } else {
        (false, m)
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// `beqGo`'s `finish`, the write-back: record a completed `true` at a
/// recursive node in its key's bucket (task #38 — the bucket is `BeqMap`'s
/// note).  Its own function so that the table's `mut` binding is short and
/// `beq_go`'s arms stay expressions (the accumulator goes in and comes back
/// out by value, task #6's rule).
///
/// **The insert comes first on purpose.**  `insert` hands back what the key
/// held, so the common case — a key with no bucket yet, which is almost every
/// write, since a bucket of two needs two proved-equal pairs of distinct
/// objects whose hash words agree — is *one* table operation, exactly as it
/// was before the bucket.  Only when there was a bucket does `beq_extend`
/// below run, and putting the growing case in a table lookup of its own is
/// what keeps the write-back's cost where task #30 measured it (a
/// `remove`-then-`insert` on every write cost 11 % of `core`'s instructions,
/// because `ron::HashMap::remove` rebuilds its chain).
pub fn beq_record(m: BeqMap, key: u64, a: &Expr, b: &Expr) -> BeqMap {
    let mut m: BeqMap = m;
    let mut ps: BeqBucket = Vec::new();
    ps.push((dup(a), dup(b)));
    let old: Option<BeqBucket> = m.insert(key, ps);
    match old {
        None => m,
        Some(v) => beq_extend(m, key, v, a, b),
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// The growing half of the write-back: the key already held `old`, so the
/// bucket becomes `old` with the new pair appended and the one-element bucket
/// `beq_record` has just stored is replaced by it.  `insert` on a key the
/// table holds writes the value in place, so nothing is lost and no chain is
/// rebuilt.
pub fn beq_extend(m: BeqMap, key: u64, old: BeqBucket, a: &Expr, b: &Expr) -> BeqMap {
    let mut m: BeqMap = m;
    let mut ps: BeqBucket = old;
    ps.push((dup(a), dup(b)));
    m.insert(key, ps);
    m
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// The cited `.fvar`/`.proj` arms' shape: a field comparison that decides
/// the arm on its own, then the one recursive call.
///
/// **Why this is a function and not an `if` inside the arm** (the shape task
/// #11 had): Aeneas cannot join the two branches of an `if` inside an arm of
/// the *pair* match when one of them consumes the memo through a call taking
/// borrows out of both `a` and `b` and the other does not — "Could not match
/// the contexts", measured on the `fvar` arm both with `&mut BeqMap` and
/// with the table by value.  With the children as plain parameters the join
/// is between two `(bool, BeqMap)`s and no loan tree of `a` or `b` is live,
/// which Aeneas handles (`state_c::consts_resolve_fc_node` is the
/// single-scrutinee precedent).  The five helpers below are the same
/// `beqGo` arms, one call deeper.
pub fn beq_when(m: BeqMap, cond: bool, x: &Expr, y: &Expr) -> (bool, BeqMap) {
    if cond {
        beq_go(m, x, y)
    } else {
        (false, m)
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// The `.app`, `.lam` and `.forallE` arms: the two children in order,
/// aborting on the first `false` (which is what keeps an unequal pair out of
/// the memo).  At `.app` that is function first, not the cited spine loop's
/// order (`beq_go`'s deviation note).
pub fn beq_both(m: BeqMap, x1: &Expr, y1: &Expr, x2: &Expr, y2: &Expr) -> (bool, BeqMap) {
    let (r1, m1): (bool, BeqMap) = beq_go(m, x1, y1);
    if r1 {
        beq_go(m1, x2, y2)
    } else {
        (false, m1)
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// The cited `.letE` arm: the type, the value, the body.
pub fn beq_three(
    m: BeqMap,
    x1: &Expr,
    y1: &Expr,
    x2: &Expr,
    y2: &Expr,
    x3: &Expr,
    y3: &Expr,
) -> (bool, BeqMap) {
    let (r1, m1): (bool, BeqMap) = beq_go(m, x1, y1);
    if r1 {
        beq_both(m1, x2, y2, x3, y3)
    } else {
        (false, m1)
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// The cited `.const` arm's `n == m && us == vs`, as one `bool` so that the
/// arm is a single expression (see `beq_when`).  Neither conjunct recurses.
pub fn const_beq(n: &Name, us: &Vec<Level>, n2: &Name, vs: &Vec<Level>) -> bool {
    if name::beq(n, n2) {
        levels_beq(us, vs)
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1184-1304 Expr.beqGoX
/// The cited `.proj` arm's `s == s' && i == i'`, the part that decides the
/// arm before its one recursive call (see `beq_when`).
pub fn proj_head_beq(s1: &Name, i1: u64, s2: &Name, i2: u64) -> bool {
    if name::beq(s1, s2) {
        i1 == i2
    } else {
        false
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1306-1309 Expr.beqDec
/// con-leche: ConLeche/Kernel/Expr.lean:1311-1316 Expr.beqMemo
/// con-leche: ConLeche/Kernel/Expr.lean:1355-1359 Expr.beq
/// con-leche: ConLeche/Kernel/Expr.lean:1327-1331 decEqPtr
/// con-leche: ConLeche/Kernel/Expr.lean:893-999 decEq
/// `Expr.beqMemo` is the *executed* `Expr.beq` (`@[csimp]`-substituted):
/// the pointer test, the computed-word test, then `beqDec`, which is the
/// descent from a fresh state.  The memo is therefore **local to this
/// call** — a comparison never sees another one's entries, which is what
/// makes "the entry holds the two objects" true for the life of the
/// comparison (the module note) — and the two guards run *first*, so a
/// comparison decided by identity or by the word allocates no table at all.
/// That placement is the cited `withPtrEq a b (fun _ => if a.data == b.data
/// then … else false)`, and it is what the port has instead of the
/// `beqBudget` con-leche itself retired at its task #319.
pub fn beq(a: &Expr, b: &Expr) -> bool {
    if ptr_eq(a, b) {
        true
    } else if data(a) != data(b) {
        false
    } else {
        let m: BeqMap = HashMap::new();
        let (r, _m): (bool, BeqMap) = beq_go(m, a, b);
        r
    }
}

/* Not ported from `Expr.lean` (DESIGN.md §3.2 and §3.1):
   * what exists only for Lean's proof plumbing or for addresses, now that
     task #30 has ported the memo itself (`EqPair`, `BeqMap`, `beqKey`,
     `probeHit` above, and `beqDec` cited on `beq`): `EqPair.dflt` (:806) —
     `get` returns an `Option`, so a probe needs no default; the descent's
     state and its wrappers (`BeqSt` with `.ok`/`.record`/`.recordEq`,
     `BeqOk`, `BeqOutX` with `.mk`/`.yes`/`.no`/`.cast`, `beqIsApp`) — the
     `Squash`ed state with its iff is a `bool` and the table here, and the
     spine loop `beqIsApp` steers is not followed (`beq_go`'s deviation
     note); `withAddr` (:822), `ptrDecStruct`
     (:937) and `ptrDec` (:1208) — `expr::ptr_eq` is all three, and
     `withPtrAddr`'s subsingleton side condition is what the `Squash`
     existed for.  The budget con-leche retired at its task #319 was never
     ported: `beq`'s two guards run before the table is allocated, so it had
     nothing left to buy (task #30 measured it).
     `bvarPool` and `mkBvar` are not ported either: `mkBvar_eq` says
     `mkBvar i = .bvar i`, so `bvar` is it.
   * every `theorem` — the packing roundtrip, the constructor-wise range and
     `hasLP` equations, `beqMemo_iff` (:1187), `beqMemo_eq` (:1216),
     `mkBvar_eq` (:1282) — plus the `@[csimp]` lemmas `decEq_eq_decEqPtr`
     (:1201) and `beq_eq_beqMemo` (:1229) and the `LawfulBEq Expr` instance
     (:1235).
     These are the *spec* this port will be proved against.
   * `deriving Repr` and the `Repr` instances: rendering only, and §3.1 says
     message strings need not match.
   * `deriving Inhabited` on `Expr`: Lean needs a default for `Array.get!`-style partiality; the port
     does not, since `Vec` indexing is checked in the model.
   * the `Level` half (:33-205) — ported at task #3, in `crate::kernel::level`.
   * the accessors this file's docstring points at but does not contain
     (`Expr.bvarB`, `Expr.fvarB`, `bvarBoundMemo`, `fvarRangeMemo`, and the
     `isApp`/`getAppFn` family) live in `Kernel/ExprOps.lean`, a later
     task. */

// ---------------------------------------------------------------------------
// The hash-map dictionaries (`crate::ron::hashmap`'s own traits, task #7)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Kernel/Expr.lean:543-548 _
/// The cited `instance : Hashable Expr := ⟨Expr.hash⟩`, as the key
/// dictionary of `crate::ron::hashmap` — what `memoE`/`memoB` and every other
/// `Expr`-keyed table will probe with.  Deviation: `Hashable` is our own
/// one-method trait rather than Lean's class (task #7).
impl Hashable for Expr {
    /// con-leche: ConLeche/Kernel/Expr.lean:509-513 Expr.hash
    /// The stored word's hash field, an `O(1)` read.
    fn hash64(&self) -> u64 {
        hash(self)
    }
}

/// con-leche: ConLeche/Kernel/Expr.lean:1366 _
/// The cited `instance : BEq Expr := ⟨Expr.beq⟩`, as the key dictionary of
/// `crate::ron::hashmap`.  Deviation: `Eq2` is our own one-method trait rather
/// than `core::cmp::PartialEq` — which is exactly what lets the instance be
/// `beq` with its pointer and computed-word fast paths (task #7).
impl Eq2 for Expr {
    /// con-leche: ConLeche/Kernel/Expr.lean:1355-1359 Expr.beq
    /// `Expr.beq`, i.e. the `@[csimp]`-substituted `Expr.beqMemo`.
    fn eq2(&self, other: &Self) -> bool {
        beq(self, other)
    }
}

#[cfg(test)]
mod tests {
    use crate::kernel::expr;
    use crate::kernel::expr::Expr;
    use crate::ron::hashmap::Eq2;
    use crate::ron::hashmap::HashMap;
    use crate::ron::hashmap::Hashable;
    use crate::kernel::level;
    use crate::kernel::level::Level;
    use crate::kernel::name;
    use crate::kernel::name::Name;
    use crate::ron::nat;

    #[test]
    fn mix_hash32_agrees_with_the_runtime() {
        // con-leche's `tests/ConLecheTests/ExprHashTests.lean`: values of
        // lean4#16107's `lean_uint32_mix_hash`, Init's `mixHash32`.
        assert_eq!(expr::mix_hash32(0, 0), 3864292196);
        assert_eq!(expr::mix_hash32(1, 2), 3704777237);
        assert_eq!(expr::mix_hash32(29, 0xdeadbeef), 3395699167);
        assert_eq!(expr::mix_hash32(0xffffffff, 0xffffffff), 1284620446);
        assert_eq!(expr::mix_hash32(0x12345678, 0x9abcdef0), 733402588);
    }

    /// The three fields of a node's data word, read back (con-leche's
    /// `Expr.hasLevelParam'`/`bvarBRaw`/`fvarBRaw`; test-only since task #105).
    fn has_lp(e: &Expr) -> bool {
        expr::lp_of_data(expr::data(e))
    }

    fn bvar_b_raw(e: &Expr) -> u64 {
        expr::bvar_of_data(expr::data(e))
    }

    fn fvar_b_raw(e: &Expr) -> u64 {
        expr::fvar_of_data(expr::data(e))
    }

    /// A single `str` component under `anonymous` — `nm("foo")` is `` `foo ``.
    fn nm(s: &str) -> Name {
        let cs: Vec<u32> = s.chars().map(|c| c as u32).collect();
        name::mk_str(name::anonymous(), cs)
    }

    fn cps(s: &str) -> Vec<u32> {
        s.chars().map(|c| c as u32).collect()
    }

    /// A representative battery of terms, each built from scratch.
    fn battery() -> Vec<Expr> {
        let mut v: Vec<Expr> = Vec::new();
        v.push(expr::bvar(0));
        v.push(expr::bvar(7));
        v.push(expr::fvar(3, expr::sort(level::zero())));
        v.push(expr::sort(level::zero()));
        v.push(expr::sort(level::succ(level::param(nm("u")))));
        v.push(expr::mk_const(nm("Nat"), Vec::new()));
        v.push(expr::mk_const(
            nm("List"),
            vec![level::param(nm("u")), level::zero()],
        ));
        v.push(expr::app(
            expr::mk_const(nm("Nat.succ"), Vec::new()),
            expr::bvar(0),
        ));
        v.push(expr::lam(expr::sort(level::zero()), expr::bvar(0)));
        v.push(expr::forall_e(
            expr::sort(level::zero()),
            expr::bvar(1)
        ));
        v.push(expr::let_e(
            expr::sort(level::zero()),
            expr::bvar(2),
            expr::bvar(0),
        ));
        v.push(expr::lit(expr::literal_nat(nat::from_u64(42))));
        v.push(expr::lit(expr::literal_str(cps("hello"))));
        v.push(expr::proj(nm("Prod"), 1, expr::bvar(0)));
        v
    }

    // -----------------------------------------------------------------------
    // The packed word
    // -----------------------------------------------------------------------

    #[test]
    fn the_packed_word_round_trips() {
        // The four fields come back exactly, for every combination of a
        // 32-bit hash, two 15-bit ranges and the flag.
        let hs: [u64; 6] = [0, 1, 65535, 65536, 2147483648, 4294967295];
        let bs: [u64; 6] = [0, 1, 255, 32766, 32767, 12345];
        let fs: [u64; 6] = [0, 1, 4096, 32766, 32767, 777];
        for h in hs.iter() {
            for b in bs.iter() {
                for f in fs.iter() {
                    for lp in [false, true].iter() {
                        let w = expr::pack_data(*h, *b, *f, *lp);
                        assert_eq!(expr::hash_of_data(w), *h);
                        assert_eq!(expr::bvar_of_data(w), *b);
                        assert_eq!(expr::fvar_of_data(w), *f);
                        assert_eq!(expr::lp_of_data(w), *lp);
                        // Bit 31 is reserved and stays clear.
                        assert_eq!(w / 2147483648 % 2, 0);
                    }
                }
            }
        }
    }

    #[test]
    fn hash32_and_pack_data_agree_on_the_hash_field() {
        // `hashOfData (packData h …) = hash32 h`, the cited roundtrip lemma:
        // a wider `h` is truncated by the multiply, exactly as `hash32` does.
        let ws: [u64; 5] = [0, 1, 4294967295, 4294967296, 0x0123456789abcdef];
        for w in ws.iter() {
            let packed = expr::pack_data(expr::hash32(*w), 5, 6, true);
            assert_eq!(expr::hash_of_data(packed), expr::hash32(*w));
            assert_eq!(expr::hash32(*w), *w % 4294967296);
        }
    }

    #[test]
    fn sat_succ_and_sat_pred_saturate_at_32767() {
        assert_eq!(expr::sat_range(), 32767);
        assert_eq!(expr::sat_succ(0), 1);
        assert_eq!(expr::sat_succ(32764), 32765);
        assert_eq!(expr::sat_succ(32765), 32766);
        assert_eq!(expr::sat_succ(32766), 32767);
        assert_eq!(expr::sat_succ(32767), 32767);
        assert_eq!(expr::sat_succ(1000000), 32767);
        assert_eq!(expr::sat_succ(u64::MAX), 32767);
        assert_eq!(expr::sat_pred(0), 0);
        assert_eq!(expr::sat_pred(1), 0);
        assert_eq!(expr::sat_pred(32766), 32765);
        assert_eq!(expr::sat_pred(32767), 32767);
        // Every stored range stays inside its 15-bit field.
        for n in [0u64, 1, 32766, 32767, 99999, u64::MAX].iter() {
            assert!(expr::sat_succ(*n) < 32768);
            assert!(expr::sat_pred(expr::sat_succ(*n)) < 32768);
        }
    }

    #[test]
    fn bvar_b_saturates_at_32767() {
        // A leaf below the bound is exact...
        assert_eq!(bvar_b_raw(&expr::bvar(0)), 1);
        assert_eq!(bvar_b_raw(&expr::bvar(4095)), 4096);
        assert_eq!(bvar_b_raw(&expr::bvar(32765)), 32766);
        // ... and from `satRange - 1` on it pins to `satRange`.
        assert_eq!(bvar_b_raw(&expr::bvar(32766)), 32767);
        assert_eq!(bvar_b_raw(&expr::bvar(32767)), 32767);
        assert_eq!(bvar_b_raw(&expr::bvar(1000000)), 32767);
        // A binder drops one — but a saturated body stays saturated, since
        // the stored value means "at least".
        let ty = expr::sort(level::zero());
        let deep = expr::lam(expr::dup(&ty), expr::bvar(1000000));
        assert_eq!(bvar_b_raw(&deep), 32767);
        let shallow = expr::lam(expr::dup(&ty), expr::bvar(5));
        assert_eq!(bvar_b_raw(&shallow), 5);
        let closed = expr::lam(expr::dup(&ty), expr::bvar(0));
        assert_eq!(bvar_b_raw(&closed), 0);
        // The fvar range saturates the same way, and does not descend into
        // an `fvar`'s type annotation.
        assert_eq!(fvar_b_raw(&expr::fvar(9, expr::dup(&ty))), 10);
        assert_eq!(fvar_b_raw(&expr::fvar(1000000, ty)), 32767);
    }

    #[test]
    fn the_ranges_and_the_level_param_bit_follow_the_recurrence() {
        let u = level::param(nm("u"));
        let s0 = expr::sort(level::zero());
        let su = expr::sort(level::dup(&u));
        // `sort`: both ranges 0, the bit is `levelHasParam`.
        assert_eq!(bvar_b_raw(&s0), 0);
        assert_eq!(fvar_b_raw(&s0), 0);
        assert!(!has_lp(&s0));
        assert!(has_lp(&su));
        // `const`: the bit is `levelsHaveParam`.
        assert!(!has_lp(&expr::mk_const(nm("Nat"), Vec::new())));
        let lu: Vec<Level> = vec![level::dup(&u)];
        assert!(has_lp(&expr::mk_const(nm("List"), lu)));
        // `app`: componentwise max, disjunction.
        let a = expr::app(expr::bvar(2), expr::fvar(4, expr::dup(&s0)));
        assert_eq!(bvar_b_raw(&a), 3);
        assert_eq!(fvar_b_raw(&a), 5);
        assert!(!has_lp(&a));
        assert!(has_lp(&expr::app(expr::dup(&su), expr::bvar(0))));
        // `letE`: only the body is under the binder.
        let l = expr::let_e(expr::bvar(3), expr::bvar(1), expr::bvar(6));
        assert_eq!(bvar_b_raw(&l), 6);
        assert_eq!(fvar_b_raw(&l), 0);
        // `lam`'s bit is its children's.
        let m2 = expr::lam(expr::dup(&s0), expr::bvar(0));
        assert!(!has_lp(&m2));
        // `proj` copies its subterm's fields.
        let p = expr::proj(nm("Prod"), 0, expr::dup(&a));
        assert_eq!(bvar_b_raw(&p), bvar_b_raw(&a));
        assert_eq!(fvar_b_raw(&p), fvar_b_raw(&a));
        assert_eq!(has_lp(&p), has_lp(&a));
        // `lit` is closed.
        let li = expr::lit(expr::literal_nat(nat::from_u64(7)));
        assert_eq!(bvar_b_raw(&li), 0);
        assert_eq!(fvar_b_raw(&li), 0);
        assert!(!has_lp(&li));
    }

    // -----------------------------------------------------------------------
    // Equality and hashing
    // -----------------------------------------------------------------------

    #[test]
    fn beq_on_shared_and_on_unshared_equal_dags() {
        for e in battery().iter() {
            // Shared: the pointer fast path fires at the root.
            let s = expr::dup(e);
            assert!(expr::ptr_eq(e, &s));
            assert!(expr::beq(e, &s));
        }
        // Unshared but equal: every pair of the battery, rebuilt from
        // scratch, compares equal to its twin and unequal to the others.
        let xs = battery();
        let ys = battery();
        for i in 0..xs.len() {
            for j in 0..ys.len() {
                assert!(!expr::ptr_eq(&xs[i], &ys[j]));
                assert_eq!(expr::beq(&xs[i], &ys[j]), i == j);
            }
        }
    }

    #[test]
    fn beq_descends_through_shared_subterms() {
        // A DAG that shares a subterm with itself, against the same term
        // built without any sharing: `beq` must still say `true`, and it
        // must reject a one-node change anywhere in the tree.
        let ty = expr::sort(level::zero());
        let shared = expr::app(expr::bvar(0), expr::bvar(1));
        let dag = expr::lam(
            expr::app(expr::dup(&shared), expr::dup(&shared)),
            expr::app(expr::dup(&shared), expr::bvar(2))
        );
        let tree = expr::lam(
            expr::app(
                expr::app(expr::bvar(0), expr::bvar(1)),
                expr::app(expr::bvar(0), expr::bvar(1)),
            ),
            expr::app(expr::app(expr::bvar(0), expr::bvar(1)), expr::bvar(2))
        );
        assert!(!expr::ptr_eq(&dag, &tree));
        assert!(expr::beq(&dag, &tree));
        assert_eq!(expr::data(&dag), expr::data(&tree));
        // A different body, a different type.
        let other_body = expr::lam(
            expr::app(expr::dup(&shared), expr::dup(&shared)),
            expr::app(expr::dup(&shared), expr::bvar(3))
        );
        assert!(!expr::beq(&dag, &other_body));
        let other_ty = expr::lam(expr::dup(&ty), expr::dup(&shared));
        assert!(!expr::beq(&dag, &other_ty));
    }

    #[test]
    fn beq_separates_every_constructor_and_every_field() {
        let z = level::zero();
        let one = level::succ(level::zero());
        // Same constructor, one field apart.
        assert!(!expr::beq(&expr::bvar(0), &expr::bvar(1)));
        assert!(!expr::beq(
            &expr::fvar(0, expr::sort(level::dup(&z))),
            &expr::fvar(1, expr::sort(level::dup(&z)))
        ));
        assert!(!expr::beq(
            &expr::fvar(0, expr::sort(level::dup(&z))),
            &expr::fvar(0, expr::sort(level::dup(&one)))
        ));
        assert!(!expr::beq(
            &expr::sort(level::dup(&z)),
            &expr::sort(level::dup(&one))
        ));
        assert!(!expr::beq(
            &expr::mk_const(nm("Nat"), Vec::new()),
            &expr::mk_const(nm("Int"), Vec::new())
        ));
        // A `const`'s level list: different lengths, and different entries.
        let l1: Vec<Level> = vec![level::dup(&z)];
        let l2: Vec<Level> = vec![level::dup(&one)];
        let l3: Vec<Level> = vec![level::dup(&z), level::dup(&one)];
        let l4: Vec<Level> = vec![level::dup(&z), level::dup(&one)];
        assert!(!expr::beq(
            &expr::mk_const(nm("List"), l1),
            &expr::mk_const(nm("List"), Vec::new())
        ));
        assert!(!expr::beq(
            &expr::mk_const(nm("List"), vec![level::dup(&z)]),
            &expr::mk_const(nm("List"), l2)
        ));
        assert!(expr::beq(
            &expr::mk_const(nm("List"), l3),
            &expr::mk_const(nm("List"), l4)
        ));
        // Literals.
        assert!(expr::beq(
            &expr::lit(expr::literal_nat(nat::from_u64(5))),
            &expr::lit(expr::literal_nat(nat::from_u64(5)))
        ));
        assert!(!expr::beq(
            &expr::lit(expr::literal_nat(nat::from_u64(5))),
            &expr::lit(expr::literal_nat(nat::from_u64(6)))
        ));
        assert!(!expr::beq(
            &expr::lit(expr::literal_str(cps("a"))),
            &expr::lit(expr::literal_str(cps("b")))
        ));
        assert!(!expr::beq(
            &expr::lit(expr::literal_nat(nat::zero())),
            &expr::lit(expr::literal_str(Vec::new()))
        ));
        // `proj`: the structure name and the field index.
        assert!(!expr::beq(
            &expr::proj(nm("Prod"), 0, expr::bvar(0)),
            &expr::proj(nm("Prod"), 1, expr::bvar(0))
        ));
        assert!(!expr::beq(
            &expr::proj(nm("Prod"), 0, expr::bvar(0)),
            &expr::proj(nm("Sigma"), 0, expr::bvar(0))
        ));
        // `lam` and `forallE` are different constructors with the same
        // fields — the tag (and the hash) must separate them.
        let l = expr::lam(expr::sort(level::dup(&z)), expr::bvar(0));
        let f = expr::forall_e(expr::sort(level::dup(&z)), expr::bvar(0));
        assert!(!expr::beq(&l, &f));
        assert_ne!(expr::hash(&l), expr::hash(&f));
    }

    #[test]
    fn structurally_equal_terms_built_separately_hash_alike() {
        let xs = battery();
        let ys = battery();
        for i in 0..xs.len() {
            assert_eq!(expr::data(&xs[i]), expr::data(&ys[i]));
            assert_eq!(expr::hash(&xs[i]), expr::hash(&ys[i]));
            assert_eq!(has_lp(&xs[i]), has_lp(&ys[i]));
            assert_eq!(bvar_b_raw(&xs[i]), bvar_b_raw(&ys[i]));
            assert_eq!(fvar_b_raw(&xs[i]), fvar_b_raw(&ys[i]));
        }
        // The hash is 32 bits and the ten tags are distinct, so the battery
        // has no collision — not required of a hash, but a mistyped tag or a
        // forgotten field would show up here first.
        for i in 0..xs.len() {
            for j in 0..xs.len() {
                if i != j {
                    assert_ne!(expr::hash(&xs[i]), expr::hash(&xs[j]));
                }
            }
        }
        // A shared subterm and its rebuilt twin give the same word, which is
        // what makes the word a function of the value and not of the DAG.
        let sub = expr::app(expr::bvar(0), expr::bvar(1));
        let a = expr::app(expr::dup(&sub), expr::dup(&sub));
        let b = expr::app(
            expr::app(expr::bvar(0), expr::bvar(1)),
            expr::app(expr::bvar(0), expr::bvar(1)),
        );
        assert_eq!(expr::data(&a), expr::data(&b));
    }

    #[test]
    fn the_hash_map_dictionaries_are_hash_and_beq() {
        let a = expr::app(expr::mk_const(nm("f"), Vec::new()), expr::bvar(0));
        let b = expr::app(expr::mk_const(nm("f"), Vec::new()), expr::bvar(0));
        let c = expr::app(expr::mk_const(nm("f"), Vec::new()), expr::bvar(1));
        assert!(a.eq2(&b));
        assert!(!a.eq2(&c));
        assert_eq!(a.hash64(), expr::hash(&b));
    }

    /// A shared "tower": `d 0 = bvar 0`, `d (k+1) = app (d k) (d k)` with
    /// *one* node per level, so `d k` is `2^k` nodes as a tree and `k+1`
    /// nodes as a DAG.  These are task #28's eight blow-up fixtures in one
    /// line, and the reason the pair memo exists.
    fn tower(k: u64) -> Expr {
        if k == 0 {
            expr::bvar(0)
        } else {
            let d = tower(k - 1);
            expr::app(expr::dup(&d), d)
        }
    }

    #[test]
    fn beq_on_two_rebuilt_dag_towers_is_memoised() {
        // Two independently built towers: pointer-distinct at every level,
        // so the pointer fast path never fires and only the memo keeps the
        // descent off the 2^60-node tree.  Without it this test does not
        // finish (task #28 measured 300 s+ on the same shape).
        let a = tower(60);
        let b = tower(60);
        assert!(!expr::ptr_eq(&a, &b));
        assert_eq!(expr::data(&a), expr::data(&b));
        assert!(expr::beq(&a, &b));
        // The `Eq2` dictionary is the memoised `beq`, so a hash-map key
        // comparison is memoised too.
        assert!(a.eq2(&b));
        // A one-node change at the *root* of the tower is rejected by the
        // word guard; a change at the bottom aborts the descent at the
        // first mismatching child, which is why `false` needs no memo.
        let a1 = tower(59);
        let perturbed = expr::app(expr::dup(&a1), expr::app(expr::bvar(1), expr::bvar(0)));
        assert!(!expr::beq(&a, &perturbed));
        let mut deep: Expr = expr::bvar(1);
        let mut i: u64 = 0;
        while i < 60 {
            deep = expr::app(expr::dup(&deep), deep);
            i += 1;
        }
        assert!(!expr::beq(&a, &deep));
    }

    /// `g x y z` as `vendor/con-leche/scripts/mk_tower_fixtures.py`'s
    /// `g3` builds it: a three-argument application spine.
    fn g3(x: Expr, y: Expr, z: Expr) -> Expr {
        let g = expr::mk_const(nm("G"), Vec::new());
        expr::app(expr::app(expr::app(g, x), y), z)
    }

    /// `vendor/con-leche/tests/e2e/tower_beqpair.ndjson`, in Rust
    /// (task #38).  Three structurally equal towers: a **shared** chain
    /// `S_{k+1} = g S_k S_k S_k` (one object per level) and an
    /// **alternating** pair `P_{k+1} = g P_k Q_k P_k`,
    /// `Q_{k+1} = g Q_k P_k Q_k`.  Comparing `S_n` with `P_n` asks
    /// `(S,P)`, `(S,Q)`, `(S,P)` one level down — and it is the *third*
    /// query that decides whether the memo works: with one pair per key
    /// (all three towers hash alike, so all three pairs share a key) the
    /// `(S,Q)` walk evicts the `(S,P)` entry the first walk left, nothing
    /// below stays memoised, and the comparison is `3^n`.  With a bucket
    /// both partners stay and it is two entries a level.
    fn beqpair_towers(k: u64) -> (Expr, Expr, Expr) {
        let mut s: Expr = expr::mk_const(nm("Nat.zero"), Vec::new());
        let mut p: Expr = expr::mk_const(nm("Nat.zero"), Vec::new());
        let mut q: Expr = expr::mk_const(nm("Nat.zero"), Vec::new());
        let mut i: u64 = 0;
        while i < k {
            let s2 = g3(expr::dup(&s), expr::dup(&s), expr::dup(&s));
            let p2 = g3(expr::dup(&p), expr::dup(&q), expr::dup(&p));
            let q2 = g3(expr::dup(&q), expr::dup(&p), expr::dup(&q));
            s = s2;
            p = p2;
            q = q2;
            i += 1;
        }
        (s, p, q)
    }

    #[test]
    fn beq_on_the_beqpair_towers_is_memoised() {
        let (s, p, q) = beqpair_towers(40);
        assert!(!expr::ptr_eq(&s, &p));
        assert_eq!(expr::data(&s), expr::data(&p));
        assert_eq!(expr::data(&s), expr::data(&q));
        // Both orientations, as the fixture carries both: which side the
        // checker keys on is not the fixture's business.
        assert!(expr::beq(&s, &p));
        assert!(expr::beq(&p, &s));
        assert!(expr::beq(&p, &q));
    }

    #[test]
    fn probe_hit_verifies_by_identity_not_by_structure() {
        // The trust argument in one test: an entry is read back only for
        // the very objects it was stored for.  A structurally equal but
        // pointer-distinct rebuild does *not* hit, which is why the model —
        // where `ptr_eq` is `false` — never reads the table at all.
        let a = expr::app(expr::bvar(0), expr::bvar(1));
        let b = expr::app(expr::bvar(0), expr::bvar(1));
        let key = expr::beq_key(expr::hash(&a), expr::hash(&b));
        let mut m: expr::BeqMap = HashMap::new();
        assert!(!expr::probe_hit(&m, key, &a, &b));
        m.insert(key, vec![(expr::dup(&a), expr::dup(&b))]);
        assert!(expr::probe_hit(&m, key, &a, &b));
        // Same key (the word is the same), different objects: no hit.
        let a2 = expr::app(expr::bvar(0), expr::bvar(1));
        assert_eq!(expr::hash(&a2), expr::hash(&a));
        assert!(!expr::probe_hit(&m, key, &a2, &b));
        assert!(!expr::probe_hit(&m, key, &a, &a2));
        // Swapped sides: the stored pair is ordered, as con-leche's is.
        assert!(!expr::probe_hit(&m, key, &b, &a));
        // A key nothing was stored under: no hit.
        assert!(!expr::probe_hit(&m, key ^ 1, &a, &b));
        // The bucket (task #38): a second pair under the same key does not
        // displace the first, and both are found — which is what keeps a
        // node compared against two partners in turn memoised.
        let m2 = expr::beq_record(m, key, &a2, &b);
        assert_eq!(m2.len(), 1, "one key");
        assert!(expr::probe_hit(&m2, key, &a2, &b));
        assert!(expr::probe_hit(&m2, key, &a, &b));
        assert!(!expr::probe_hit(&m2, key, &a2, &a2));
        // `beq_key` is a function of the two words and mixes them, so the
        // two sides are not interchangeable.
        assert_eq!(expr::beq_key(3, 5), expr::beq_key(3, 5));
        assert_ne!(expr::beq_key(3, 5), expr::beq_key(5, 3));
    }

    #[test]
    fn beq_go_records_only_recursive_nodes_and_only_true() {
        // `beq_recursive` is the memo's gate and a `false` is never stored.
        // (Task #97-SWAP-2 retired the exclusivity half of the gate with the
        // handle that could read a count; the model always memoised anyway.)
        let m: expr::BeqMap = HashMap::new();
        let l1 = expr::bvar(7);
        let l2 = expr::bvar(7);
        let (r, m) = expr::beq_go(m, &l1, &l2);
        assert!(r);
        assert_eq!(m.len(), 0, "a leaf pair is never recorded");
        let a = expr::app(expr::bvar(0), expr::bvar(1));
        let b = expr::app(expr::bvar(0), expr::bvar(1));
        let (r, m) = expr::beq_go(m, &a, &b);
        assert!(r);
        assert_eq!(m.len(), 1, "one entry: the `app` pair, not its leaves");
        assert!(expr::probe_hit(
            &m,
            expr::beq_key(expr::hash(&a), expr::hash(&b)),
            &a,
            &b
        ));
        // A completed `false` stores nothing.
        let m2: expr::BeqMap = HashMap::new();
        let c = expr::app(expr::bvar(0), expr::bvar(2));
        let (r2, m2) = expr::beq_go(m2, &a, &c);
        assert!(!r2);
        assert_eq!(m2.len(), 0);
    }

    // -----------------------------------------------------------------------
    // The rest
    // -----------------------------------------------------------------------

    #[test]
    fn beq_recursive_is_the_six_descending_constructors() {
        let ty = expr::sort(level::zero());
        assert!(expr::beq_recursive(&expr::fvar(0, expr::dup(&ty))));
        assert!(expr::beq_recursive(&expr::app(expr::bvar(0), expr::bvar(0))));
        assert!(expr::beq_recursive(&expr::lam(
            expr::dup(&ty),
            expr::bvar(0)
        )));
        assert!(expr::beq_recursive(&expr::forall_e(
            expr::dup(&ty),
            expr::bvar(0)
        )));
        assert!(expr::beq_recursive(&expr::let_e(
            expr::dup(&ty),
            expr::bvar(0),
            expr::bvar(0)
        )));
        assert!(expr::beq_recursive(&expr::proj(nm("P"), 0, expr::bvar(0))));
        assert!(!expr::beq_recursive(&expr::bvar(0)));
        assert!(!expr::beq_recursive(&ty));
        assert!(!expr::beq_recursive(&expr::mk_const(nm("Nat"), Vec::new())));
        assert!(!expr::beq_recursive(&expr::lit(expr::literal_nat(nat::zero()))));
    }

    #[test]
    fn literal_helpers() {
        let l = expr::literal_str(cps("héllo"));
        let l2 = expr::literal_dup(&l);
        assert!(expr::literal_beq(&l, &l2));
        assert_eq!(expr::literal_hash(&l), expr::literal_hash(&l2));
        let n = expr::literal_nat(nat::from_u64(1 << 40));
        let n2 = expr::literal_dup(&n);
        assert!(expr::literal_beq(&n, &n2));
        assert_eq!(expr::literal_hash(&n), expr::literal_hash(&n2));
        assert_eq!(expr::str_copy(&cps("abc")), cps("abc"));
    }

    /// A million code points copied on a thread with a 1 MiB stack (task
    /// #169): a walk with one frame per code point overflows it.
    #[test]
    fn str_copy_of_a_long_string() {
        std::thread::Builder::new()
            .stack_size(1 << 20)
            .spawn(|| {
                let s: Vec<u32> = (0..(1u32 << 20)).collect();
                assert_eq!(expr::str_copy(&s), s);
            })
            .unwrap()
            .join()
            .unwrap();
    }

    /// Task #90's size table (task #119: the binder datum is gone from the
    /// node).  Printed so a further repacking announces its own saving here,
    /// next to `con-ron-dump`'s fuller `node_sizes` table.
    #[test]
    fn task_90_sizes() {
        eprintln!("PropWhen        {}", std::mem::size_of::<crate::kernel::prop_when::PropWhen>());
        eprintln!("Expr (handle)   {}", std::mem::size_of::<Expr>());
        eprintln!("ExprKind        {}", std::mem::size_of::<super::ExprKind>());
        eprintln!("ExprNode        {}", std::mem::size_of::<super::ExprNode>());
    }
}
