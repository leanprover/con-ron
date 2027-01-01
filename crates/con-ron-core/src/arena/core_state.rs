//! `arena::core_state` — the checker-level caches of (C).
//!
//! The Rust twin of `proof/ConRon/Arena/CoreState.lean`, field for field.
//! `arena::monad`'s `Memos` holds the **per-call** tables of the `ExprOps`
//! twins — cleared at every top-level entry, because their answers depend on
//! the substituted term.  This module holds the **per-declaration** ones,
//! which the checker keeps for the whole of one declaration's check and drops
//! at its boundary (DESIGN.md §8.3, "Caches", second and third bullets):
//!
//! * the unary entry-point memos `whnf_core`, `whnf`, `infer`, `infer_io` :
//!   `EIdx ↦ EIdx` — *two separate infer grades*, because con-leche's lesson
//!   9 is that a hit in one grade must never serve another (task #119: the
//!   annotation pass's memo is gone with the pass);
//! * `defeq` on the ORDERED pair with the `bool` verdict, both signs;
//! * the two level-verdict caches (`(LIdx, LIdx)`, `(LsIdx, LsIdx)`);
//! * the three lazy instantiated-constant caches (`const_ty_at` /
//!   `const_val_at` / `rule_body_at`, con-leche's arena task #26).
//!
//! **No cap** (task #115), as in con-leche, whose `memoEI`/`memoBI` insert
//! unconditionally.  Until then a table past `CACHE_CAP = 2^22` entries was
//! dropped whole (DESIGN.md §8.3's former "lesson 10"), and on
//! `perf/magma-list-deep-n36` that drop re-ran the β work of an 11-times
//! emptied `whnf_core` memo: 391.7 G instructions against 147.1 G.  The
//! tables bound nothing worth bounding (their terms live in the store
//! regardless), and a runaway run dies at its `ulimit -v` anyway.
//!
//! ## The one deviation from the twin, and it is the RESET
//!
//! The twin's per-declaration bracket assigns `Caches.empty`; the port calls
//! `Caches::reset`, which empties every table **in place**
//! (`reset_map`, below) and keeps their bucket arrays.  Same value, one
//! allocation fewer per declaration — task #97-P6-1's first lever, and the
//! reason is measured in `reset_map`'s own note.
//!
//! Until task #97-P6-1 each table also carried a **journal** of the keys
//! whose row was not keepable, so that `Caches::drop_scratch_entries` could
//! spell DESIGN.md §8.3's survivor policy with a `ron::HashMap` that has no
//! `retain`.  Task #97f replaced that policy with con-leche's own `flushC`
//! (the caches go whole at the declaration boundary), which left the journals
//! and the walk dead: eleven `Vec`s carried through every `astate_dup`, a
//! `keep_*` test and a `dup2` and a push per cache write, and no reader.
//! They are gone.  The survivor predicate itself stays below — `keep_e` and
//! its five siblings are the SPECIFICATION of a surviving row, which is what
//! P3 needs to state that flushing is sound (`flushed ⊑ dropScratchEntries`),
//! and the twin's `Caches.dropScratchEntries` is where it is stated.

use crate::arena::env::IRecRule;
use crate::arena::handle::{EIdx, LIdx, LsIdx, NIdx};
use crate::arena::monad::EIdxNat;
use crate::ron::hashmap::{Dup, Eq2, Hashable};
// The arena's tables are the epoch-stamped open-addressed map
// (DESIGN.md's `Task #97-P6-4b`), aliased so that every use site below
// reads as it did.  `ron::hashmap::HashMap` is still what `crates/con-ron`
// uses, and is still the one with proofs.
use crate::ron::hashmap2::HashMap2 as HashMap;
use crate::kernel::name;
use crate::kernel::level::Level;
use crate::kernel::name::Name;
use crate::ron::ptr::P;
use std::vec::Vec;

// ---------------------------------------------------------------------------
// The composite keys
//
// Lean's `Prod` carries derived `BEq`/`Hashable` instances; the port writes
// the dictionaries by hand, exactly as `arena::monad`'s `EIdxNat` does for
// `(EIdx × Nat)` and `con_ron_core::kernel::expr_ops::ExprNatKey` for
// `(Expr × Nat)`.  A handle IS its own hash (DESIGN.md §8.3's identity
// hashing), mixed pairwise as Lean's `instHashableProd` mixes.
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/StateC.lean:350-396 CState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:204-206 Caches.defeqC` — the
/// ORDERED pair of expression handles the `defeq` verdict is stored at.
pub struct EIdxPair {
    pub a: EIdx,
    pub b: EIdx,
}

/// con-leche: none — Lean's `instHashableProd`, `mixHash` over the components
impl Hashable for EIdxPair {
    /// con-leche: none — Lean's `instHashableProd`
    fn hash64(&self) -> u64 {
        name::mix_hash(self.a.hash64(), self.b.hash64())
    }
}

/// con-leche: none — Lean's `instBEqProd`, componentwise
impl Eq2 for EIdxPair {
    /// con-leche: none — Lean's `instBEqProd`
    fn eq2(&self, other: &EIdxPair) -> bool {
        if self.a.eq2(&other.a) {
            self.b.eq2(&other.b)
        } else {
            false
        }
    }
}

/// con-leche: none — arena infrastructure; Lean twin: proof/ConRon/Arena/CoreState.lean:204-206 Caches.defeqC
/// Build a `defeq` key, copying the two handle words.
pub fn eidx_pair(a: &EIdx, b: &EIdx) -> EIdxPair {
    EIdxPair { a: a.dup2(), b: b.dup2() }
}

/// con-leche: ConLeche/Kernel/Level.lean:408-414 isEquiv
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:207-208 Caches.lvlEqC` — the
/// pair of level handles a `Level.isEquiv` verdict is cached at.
pub struct LIdxPair {
    pub a: LIdx,
    pub b: LIdx,
}

/// con-leche: none — Lean's `instHashableProd`, `mixHash` over the components
impl Hashable for LIdxPair {
    /// con-leche: none — Lean's `instHashableProd`
    fn hash64(&self) -> u64 {
        name::mix_hash(self.a.hash64(), self.b.hash64())
    }
}

/// con-leche: none — Lean's `instBEqProd`, componentwise
impl Eq2 for LIdxPair {
    /// con-leche: none — Lean's `instBEqProd`
    fn eq2(&self, other: &LIdxPair) -> bool {
        if self.a.eq2(&other.a) {
            self.b.eq2(&other.b)
        } else {
            false
        }
    }
}

/// con-leche: none — arena infrastructure; Lean twin: proof/ConRon/Arena/CoreState.lean:207-208 Caches.lvlEqC
/// Build a level-verdict key.
pub fn lidx_pair(a: &LIdx, b: &LIdx) -> LIdxPair {
    LIdxPair { a: a.dup2(), b: b.dup2() }
}

/// con-leche: ConLeche/Kernel/Level.lean:416-421 isEquivList
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:209-210 Caches.lvlsEqC` — the
/// pair of universe-argument lists a pairwise verdict is cached at.
pub struct LsIdxPair {
    pub a: LsIdx,
    pub b: LsIdx,
}

/// con-leche: none — Lean's `instHashableProd`, `mixHash` over the components
impl Hashable for LsIdxPair {
    /// con-leche: none — Lean's `instHashableProd`
    fn hash64(&self) -> u64 {
        name::mix_hash(self.a.hash64(), self.b.hash64())
    }
}

/// con-leche: none — Lean's `instBEqProd`, componentwise
impl Eq2 for LsIdxPair {
    /// con-leche: none — Lean's `instBEqProd`
    fn eq2(&self, other: &LsIdxPair) -> bool {
        if self.a.eq2(&other.a) {
            self.b.eq2(&other.b)
        } else {
            false
        }
    }
}

/// con-leche: none — arena infrastructure; Lean twin: proof/ConRon/Arena/CoreState.lean:209-210 Caches.lvlsEqC
/// Build a level-list-verdict key.
pub fn lsidx_pair(a: &LsIdx, b: &LsIdx) -> LsIdxPair {
    LsIdxPair { a: a.dup2(), b: b.dup2() }
}

/// con-leche: ConLeche/Cached/StateC.lean:350-396 CState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:211-212 Caches.constTyC` — a
/// stored constant's name together with a universe-argument list: the key of
/// the two instantiated-constant caches.
pub struct NLsKey {
    pub n: NIdx,
    pub us: LsIdx,
}

/// con-leche: none — Lean's `instHashableProd`, `mixHash` over the components
impl Hashable for NLsKey {
    /// con-leche: none — Lean's `instHashableProd`
    fn hash64(&self) -> u64 {
        name::mix_hash(self.n.hash64(), self.us.hash64())
    }
}

/// con-leche: none — Lean's `instBEqProd`, componentwise
impl Eq2 for NLsKey {
    /// con-leche: none — Lean's `instBEqProd`
    fn eq2(&self, other: &NLsKey) -> bool {
        if self.n.eq2(&other.n) {
            self.us.eq2(&other.us)
        } else {
            false
        }
    }
}

/// con-leche: none — arena infrastructure; Lean twin: proof/ConRon/Arena/CoreState.lean:211-212 Caches.constTyC
/// Build an instantiated-constant key.
pub fn nls_key(n: &NIdx, us: &LsIdx) -> NLsKey {
    NLsKey { n: n.dup2(), us: us.dup2() }
}

/// con-leche: ConLeche/Cached/StateC.lean:350-396 CState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:220-223 Caches.ruleBodyC` — the
/// TRIPLE a rule's peeled body is determined by: the recursor, the rule's
/// constructor and the levels.
pub struct NNLsKey {
    pub rec_name: NIdx,
    pub ctor: NIdx,
    pub us: LsIdx,
}

/// con-leche: none — Lean's `instHashableProd`, `mixHash` over the components
impl Hashable for NNLsKey {
    /// con-leche: none — Lean's `instHashableProd`
    fn hash64(&self) -> u64 {
        name::mix_hash(
            self.rec_name.hash64(),
            name::mix_hash(self.ctor.hash64(), self.us.hash64()),
        )
    }
}

/// con-leche: none — Lean's `instBEqProd`, componentwise
impl Eq2 for NNLsKey {
    /// con-leche: none — Lean's `instBEqProd`
    fn eq2(&self, other: &NNLsKey) -> bool {
        if self.rec_name.eq2(&other.rec_name) {
            if self.ctor.eq2(&other.ctor) {
                self.us.eq2(&other.us)
            } else {
                false
            }
        } else {
            false
        }
    }
}

/// con-leche: none — arena infrastructure; Lean twin: proof/ConRon/Arena/CoreState.lean:220-223 Caches.ruleBodyC
/// Build an iota-rule right-hand-side key.
pub fn nnls_key(rec_name: &NIdx, ctor: &NIdx, us: &LsIdx) -> NNLsKey {
    NNLsKey {
        rec_name: rec_name.dup2(),
        ctor: ctor.dup2(),
        us: us.dup2(),
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:350-396 CState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:215-219 Caches.constBodyC` — a
/// stored definition's name, a universe-argument list and a count of leading
/// λs: the key of the bodies an unfolding with its β steps substitutes into.
pub struct NLsNKey {
    pub n: NIdx,
    pub us: LsIdx,
    pub j: u64,
}

/// con-leche: none — Lean's `instHashableProd`, `mixHash` over the components
impl Hashable for NLsNKey {
    /// con-leche: none — Lean's `instHashableProd`
    fn hash64(&self) -> u64 {
        name::mix_hash(
            self.n.hash64(),
            name::mix_hash(self.us.hash64(), name::nat_hash(self.j)),
        )
    }
}

/// con-leche: none — Lean's `instBEqProd`, componentwise
impl Eq2 for NLsNKey {
    /// con-leche: none — Lean's `instBEqProd`
    fn eq2(&self, other: &NLsNKey) -> bool {
        if self.n.eq2(&other.n) {
            if self.us.eq2(&other.us) {
                self.j == other.j
            } else {
                false
            }
        } else {
            false
        }
    }
}

/// con-leche: none — arena infrastructure; Lean twin: proof/ConRon/Arena/CoreState.lean:215-219 Caches.constBodyC
/// Build a definition-body key.
pub fn nlsn_key(n: &NIdx, us: &LsIdx, j: u64) -> NLsNKey {
    NLsNKey {
        n: n.dup2(),
        us: us.dup2(),
        j: j,
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:112-153 ILoopState` — a specialised recursor's
/// number, a name and a count: the key of the projected recursors (`proj_ix`: the structure and
/// the field) and of the normalised rules (`rule_c`: the constructor and the number of extra
/// arguments).
pub struct SpecKey {
    pub i: u64,
    pub n: NIdx,
    pub j: u64,
}

/// con-leche: none — Lean's `instHashableProd`, `mixHash` over the components
impl Hashable for SpecKey {
    /// con-leche: none — Lean's `instHashableProd`
    fn hash64(&self) -> u64 {
        name::mix_hash(self.i, name::mix_hash(self.n.hash64(), self.j))
    }
}

/// con-leche: none — Lean's `instBEqProd`, componentwise
impl Eq2 for SpecKey {
    /// con-leche: none — Lean's `instBEqProd`
    fn eq2(&self, other: &SpecKey) -> bool {
        if self.i == other.i {
            if self.n.eq2(&other.n) {
                self.j == other.j
            } else {
                false
            }
        } else {
            false
        }
    }
}

/// con-leche: none — arena infrastructure; Lean twin: proof/ConRon/Arena/CoreState.lean:112-153 ILoopState
/// Build a key of the specialised recursors' tables.
pub fn spec_key(i: u64, n: &NIdx, j: u64) -> SpecKey {
    SpecKey { i, n: n.dup2(), j }
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:112-153 ILoopState` — a specialised recursor's
/// number and a constructor: the key of the rules that have fired (`fired`).
pub struct FiredKey {
    pub i: u64,
    pub n: NIdx,
}

/// con-leche: none — Lean's `instHashableProd`, `mixHash` over the components
impl Hashable for FiredKey {
    /// con-leche: none — Lean's `instHashableProd`
    fn hash64(&self) -> u64 {
        name::mix_hash(self.i, self.n.hash64())
    }
}

/// con-leche: none — Lean's `instBEqProd`, componentwise
impl Eq2 for FiredKey {
    /// con-leche: none — Lean's `instBEqProd`
    fn eq2(&self, other: &FiredKey) -> bool {
        if self.i == other.i {
            self.n.eq2(&other.n)
        } else {
            false
        }
    }
}

/// con-leche: none — arena infrastructure; Lean twin: proof/ConRon/Arena/CoreState.lean:112-153 ILoopState
/// Build a key of the rules that have fired.
pub fn fired_key(i: u64, n: &NIdx) -> FiredKey {
    FiredKey { i, n: n.dup2() }
}

// ---------------------------------------------------------------------------
// The loops' state (con-leche's `Cached/StateC.lean`, "The loops' state")
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/StateC.lean:125-160 SpecRec
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:79-110 ISpecRec` — **a specialised recursor**: the
/// recursor `rec_n.{us}` at a fixed prefix, and projections of its result.  With `R` its constant
/// (`arena::loop_spec::spec_const`), `R p₁ … p_k i⃗ x = (rec_n.{us} prefix[p⃗] i⃗ x).projs`: the
/// prefix is over `k` loose bound variables (the parameters, the last one `#0`).  A marker has a
/// constant of the same kind, and is in the same vector (`mark`).
pub struct SpecRec {
    pub rec_n: NIdx,
    pub us: LsIdx,
    /// The number of parameters.
    pub k: u64,
    /// The recursor's prefix, over the parameters.
    pub pre: Vec<EIdx>,
    /// The recursor at its prefix, `rec_n.{us} pre`, with the specialised recursors in the prefix
    /// unfolded.
    pub out: EIdx,
    /// The recursor's record: the position of its major premise, the length of its prefix, its K
    /// flag and its rules.
    pub m_i: u64,
    pub r_p: u64,
    pub is_k: bool,
    pub rules: Vec<IRecRule>,
    /// The number of parameters of the rules' constructors, one type's (`ctor_params`).
    pub n_p: u64,
    /// The rules are those for `Nat.zero` and `Nat.succ`, in this order (`is_nat_rules`).
    pub is_nat: bool,
    /// The projections of the recursor's result, innermost first.
    pub projs: Vec<(NIdx, u64)>,
    /// The specialised recursor without the projections (its own number if it has none).
    pub root: u64,
    /// The term that a marker (`arena::loop_spec::mark_of`) stands for, over the parameters; `None`
    /// for a recursor.  A marker has one rule, this term, and no major premise: the recursor's
    /// fields say nothing.
    pub mark: Option<EIdx>,
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:112-153 ILoopState` — **the loops of a declaration**:
/// what the core has found to loop and has specialised so far.  Whether loops are looked for at all
/// (con-leche's `enabled`) is the run's constant here (`arena::pins::Pins::loop_partial_eval`).
pub struct LoopState {
    /// The induction hypotheses that ι steps have produced, each with the constructor whose rule has
    /// produced it: reducing one of them is a loop, in which that rule has fired.
    pub hyps: HashMap<EIdx, NIdx>,
    /// There is one.
    pub has_hyps: bool,
    /// The specialised recursors, by number.  A shared record: a firing holds the one it runs
    /// across the state's changes.
    pub specs: Vec<P<SpecRec>>,
    /// Their numbers, by the recursor at its prefix and the number of its parameters.
    pub spec_ix: HashMap<EIdxNat, u64>,
    /// The projected ones, by number and projection.
    pub proj_ix: HashMap<SpecKey, u64>,
    /// The markers, by the term they stand for and the number of its parameters.
    pub mark_ix: HashMap<EIdxNat, u64>,
    /// The memo of `arena::loop_spec::mark_arg`, during one walk (`mark_stored`).
    pub mark_c: HashMap<EIdx, EIdx>,
    /// The normalised rules, by number, constructor and number of extra arguments: the λ-closed
    /// body over the parameters and the constructor's fields.  A marker's has the anonymous name
    /// for the constructor.
    pub rule_c: HashMap<SpecKey, EIdx>,
    /// The rules that have fired, by the number of the recursor without projections
    /// (`SpecRec::root`) and the constructor.
    pub fired: HashMap<FiredKey, bool>,
    /// The memos of `whnf_core` and `whnf` inside `whnf`'s loop once a recursor is specialised:
    /// their terms can mention specialised recursors (`Caches::whnf_core_c` and
    /// `Caches::whnf_c` have none).
    pub core_c: HashMap<EIdx, EIdx>,
    pub whnf_c: HashMap<EIdx, EIdx>,
    /// While the body of a rule is normalised: the memos for the terms with loose bound
    /// variables, which mean something for that body only, and the variable that is the field of the
    /// rule for `Nat.succ`, if the body is that rule's (`arena::core::open_major_view`).
    pub open_core_c: HashMap<EIdx, EIdx>,
    pub open_whnf_c: HashMap<EIdx, EIdx>,
    pub nat_var: Option<u64>,
    /// The memo of `arena::loop_spec::unspec`: a term with its specialised recursors unfolded,
    /// `None` where it has none.
    pub out_c: HashMap<EIdx, Option<EIdx>>,
    /// The way back: the terms with a specialised recursor that `unspec` has unfolded, by what it
    /// made of them.
    pub in_c: HashMap<EIdx, EIdx>,
}

/// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:155-156 ILoopState.empty` — no loop yet.
impl LoopState {
    /// con-leche: ConLeche/Cached/StateC.lean:187-226 LoopState
    /// Lean twin: `proof/ConRon/Arena/CoreState.lean:155-156 ILoopState.empty`.
    pub fn empty() -> LoopState {
        LoopState {
            hyps: HashMap::new(),
            has_hyps: false,
            specs: Vec::new(),
            spec_ix: HashMap::new(),
            proj_ix: HashMap::new(),
            mark_ix: HashMap::new(),
            mark_c: HashMap::new(),
            rule_c: HashMap::new(),
            fired: HashMap::new(),
            core_c: HashMap::new(),
            whnf_c: HashMap::new(),
            open_core_c: HashMap::new(),
            open_whnf_c: HashMap::new(),
            nat_var: None,
            out_c: HashMap::new(),
            in_c: HashMap::new(),
        }
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:617-625 CState.flushed
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:155-156 ILoopState.empty` — the per-declaration
/// flush, in place.  A declaration without a loop has written none of the tables but `hyps`.
impl LoopState {
    /// con-leche: ConLeche/Cached/StateC.lean:617-625 CState.flushed
    /// Lean twin: `proof/ConRon/Arena/CoreState.lean:155-156 ILoopState.empty`.
    pub fn reset(&mut self) {
        reset_map(&mut self.hyps);
        self.has_hyps = false;
        self.specs = Vec::new();
        reset_map(&mut self.spec_ix);
        reset_map(&mut self.proj_ix);
        reset_map(&mut self.mark_ix);
        reset_map(&mut self.mark_c);
        reset_map(&mut self.rule_c);
        reset_map(&mut self.fired);
        reset_map(&mut self.core_c);
        reset_map(&mut self.whnf_c);
        reset_map(&mut self.open_core_c);
        reset_map(&mut self.open_whnf_c);
        self.nat_var = None;
        reset_map(&mut self.out_c);
        reset_map(&mut self.in_c)
    }
}

// ---------------------------------------------------------------------------
// The record (`CoreState.lean:50-85`)
// ---------------------------------------------------------------------------

/// con-leche: ConLeche/Cached/StateC.lean:228-240 ModeMemos
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:160-175 ModeMemos` — **the
/// mode-dependent memos**: the six entry-point tables, whose entries are
/// results of the knot at ONE mode.  The level verdicts, the stored-constant
/// caches and the readback memos are functions of their keys alone and are
/// not among them.  `Caches` holds the plain tower's set in its own six
/// fields and the eager tower's set in `Caches::eager_memos`; the knot's
/// eager slot (`arena::core::knot_defeq_e`) swaps the two for the length of an
/// eager comparison (`arena::core::enter_eager`/`leave_eager`).
pub struct ModeMemos {
    /// `Caches::whnf_core_c`.
    pub whnf_core_c: HashMap<EIdx, EIdx>,
    /// `Caches::whnf_core_cheap_c`.
    pub whnf_core_cheap_c: HashMap<EIdx, EIdx>,
    /// `Caches::whnf_c`.
    pub whnf_c: HashMap<EIdx, EIdx>,
    /// `Caches::infer_c`.
    pub infer_c: HashMap<EIdx, EIdx>,
    /// `Caches::infer_io_c`.
    pub infer_io_c: HashMap<EIdx, EIdx>,
    /// `Caches::defeq_c`.
    pub defeq_c: HashMap<EIdxPair, bool>,
    /// `Caches::loops`.
    pub loops: LoopState,
}

/// con-leche: ConLeche/Cached/StateC.lean:228-240 ModeMemos
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:177-179 ModeMemos.empty` — the empty
/// set (each of con-leche's six fields defaults to `{}`).
impl ModeMemos {
    /// con-leche: ConLeche/Cached/StateC.lean:228-240 ModeMemos
    /// Lean twin: `proof/ConRon/Arena/CoreState.lean:177-179 ModeMemos.empty`.
    pub fn empty() -> ModeMemos {
        ModeMemos {
            whnf_core_c: HashMap::new(),
            whnf_core_cheap_c: HashMap::new(),
            whnf_c: HashMap::new(),
            infer_c: HashMap::new(),
            infer_io_c: HashMap::new(),
            defeq_c: HashMap::new(),
            loops: LoopState::empty(),
        }
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:617-625 CState.flushed
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:177-179 ModeMemos.empty` — the
/// per-declaration flush of a set, in place.
impl ModeMemos {
    /// con-leche: ConLeche/Cached/StateC.lean:617-625 CState.flushed
    /// Lean twin: `proof/ConRon/Arena/CoreState.lean:177-179 ModeMemos.empty`.
    pub fn reset(&mut self) {
        reset_map(&mut self.whnf_core_c);
        reset_map(&mut self.whnf_core_cheap_c);
        reset_map(&mut self.whnf_c);
        reset_map(&mut self.infer_c);
        reset_map(&mut self.infer_io_c);
        reset_map(&mut self.defeq_c);
        self.loops.reset()
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:350-396 CState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:181-243 Caches` — the
/// per-declaration caches of the arena checker, in one record beside
/// `arena::monad`'s per-call `Memos`.  Keeping the two apart is deliberate:
/// the per-call clear and the per-declaration drop are different operations
/// on different lifetimes.
pub struct Caches {
    /// `whnfCore` at the node (con-leche `CState.whnfCoreC`).  The depth is
    /// NOT in the key: a handle carries its own typing context, because an
    /// `fvar` node carries its type (DESIGN.md §8.3, "Free variables").
    pub whnf_core_c: HashMap<EIdx, EIdx>,
    /// `whnfCore` at the node in the CHEAP-projection mode (con-leche
    /// `CState.whnfCoreCheapC`, official `cheap_proj`): a separate table,
    /// since the two modes' answers differ on a stuck projection.
    pub whnf_core_cheap_c: HashMap<EIdx, EIdx>,
    /// The full reduction loop at the node (`CState.whnfC`).
    pub whnf_c: HashMap<EIdx, EIdx>,
    /// Full-grade inference (`CState.inferC`).
    pub infer_c: HashMap<EIdx, EIdx>,
    /// **The io grade's own table** (`CState.inferIOC`): a hit here never
    /// serves a full-`infer` query, and a full-`infer` hit never serves this
    /// one.
    pub infer_io_c: HashMap<EIdx, EIdx>,
    /// Definitional equality at the ORDERED pair, with the verdict — both
    /// signs, as con-leche's `defeqC` stores them.
    pub defeq_c: HashMap<EIdxPair, bool>,
    /// `Level.isEquiv`'s verdict at a pair of level handles.
    pub lvl_eq_c: HashMap<LIdxPair, bool>,
    /// `Level.isEquivList`'s verdict at a pair of universe-argument lists.
    pub lvls_eq_c: HashMap<LsIdxPair, bool>,
    /// A stored constant's TYPE at a universe instantiation.
    pub const_ty_c: HashMap<NLsKey, EIdx>,
    /// A stored definition's VALUE at a universe instantiation.
    pub const_val_c: HashMap<NLsKey, EIdx>,
    /// A stored definition's value's BODY under its first `j` leading λs at
    /// a universe instantiation, the levels instantiated in that body only
    /// (con-leche `CState.constBodyAt`): what an unfolding that takes its β
    /// steps at `j` of them substitutes into.
    pub const_body_c: HashMap<NLsNKey, EIdx>,
    /// An iota rule's body under its `rulePrefix + nfields` λs at the
    /// recursor's universe instantiation, keyed by the recursor, the rule's
    /// constructor and the levels — the three data that determine it.
    pub rule_body_c: HashMap<NNLsKey, EIdx>,
    /// con-leche: none — arena infrastructure (task #97-P6-13)
    /// **The readback memo DESIGN.md §8.3 promised** and nobody had built:
    /// "`Level` ops … run on transient `Level` trees read back from `LIdx`
    /// (*memoised readback per declaration*; levels are small)".  A level
    /// handle's denotation is a function of the handle and of the tier it
    /// names, so it is stable for exactly as long as the other tables
    /// are, and `Caches::reset` is what makes that true.  The value is an
    /// `Arc` tree, so a hit is one reference bump where a miss rebuilds the
    /// whole tree node by node.
    pub read_l_c: HashMap<LIdx, Level>,
    /// con-leche: none — arena infrastructure (task #97-P6-13)
    /// The same for a NAME handle (`readName`).
    pub read_n_c: HashMap<NIdx, Name>,
    /// con-leche: none — arena infrastructure (task #97-P6-13)
    /// The same for an interned universe-argument LIST (`readLevels`).  A hit
    /// is one `Vec` allocation and `n` reference bumps.
    pub read_ls_c: HashMap<LsIdx, Vec<Level>>,
    /// **The eager tower's mode memos** (con-leche `CState.eagerMemos`): the
    /// six entry-point tables of the eager tower (the knot at `eager` true,
    /// the `defeqE` slot), stored here between eager comparisons and swapped
    /// in for each one (`arena::core::enter_eager`).  Kept for the declaration
    /// like the plain ones, and apart from them: an eager entry never serves a
    /// plain query, nor the other way round.
    pub eager_memos: ModeMemos,
    /// The declaration's loops (con-leche `CState.loops`).
    pub loops: LoopState,
}

/// con-leche: ConLeche/Cached/StateC.lean:350-396 CState
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:245-248 Caches.empty` — the
/// empty cache set: what a fresh run and every capped table start from.
/// `ron::HashMap::new` allocates nothing (task #35), so the empty tables
/// cost one header each.  This is what a fresh run and every capped table
/// start from; the per-declaration flush is `Caches::reset` below, which
/// reaches the same value without freeing the buckets.
impl Caches {
    /// con-leche: ConLeche/Cached/StateC.lean:350-396 CState
    /// Lean twin: `proof/ConRon/Arena/CoreState.lean:245-248 Caches.empty`.
    pub fn empty() -> Caches {
        Caches {
            whnf_core_c: HashMap::new(),
            whnf_core_cheap_c: HashMap::new(),
            whnf_c: HashMap::new(),
            infer_c: HashMap::new(),
            infer_io_c: HashMap::new(),
            defeq_c: HashMap::new(),
            lvl_eq_c: HashMap::new(),
            lvls_eq_c: HashMap::new(),
            const_ty_c: HashMap::new(),
            const_val_c: HashMap::new(),
            const_body_c: HashMap::new(),
            rule_body_c: HashMap::new(),
            read_l_c: HashMap::new(),
            read_n_c: HashMap::new(),
            read_ls_c: HashMap::new(),
            eager_memos: ModeMemos::empty(),
            loops: LoopState::empty(),
        }
    }
}

// ---------------------------------------------------------------------------
// The scratch-tier drop (`CoreState.lean:101-153`)
// ---------------------------------------------------------------------------







// ---------------------------------------------------------------------------
// The per-declaration reset (`CoreState.lean:87-89 Caches.empty`), in place
// ---------------------------------------------------------------------------

/// con-leche: none — arena infrastructure (task #97-P6-1, rewritten by #97-P6-4b)
/// Lean twin: none — the RESULT is `Std.HashMap.empty`, which is what the
/// twin's `Caches.empty`/`Memos.empty` assign; this is a representation
/// choice with the same denotation (DESIGN.md §3.2).
///
/// **It is one line again, because the map's `clear` is O(1) now.**  The
/// checker empties these tables per declaration (`flush_caches`,
/// `enter_scratch`, `drop_scratch`) and per top-level call (`inst1_clear` and
/// its ten siblings) — 36 053 620 times on `Init`.  Against
/// `ron::hashmap`'s chained map that cost `O(capacity)` a call, and task
/// #97-P6-1 had to buy the lever back with three guards (leave an empty table
/// alone; hand the array back when the last round used less than a sixteenth
/// of it; and not below 64 buckets) to get −5.7 % out of it at all.
///
/// `ron::hashmap2::HashMap2::clear` is an **epoch bump** (DESIGN.md's `Task
/// #97-P6-4b`), so there is nothing left to weigh: the walk it used to save
/// does not exist, and the shrink it used to perform is now pure loss,
/// because giving the array back means allocating it again.  Measured on
/// `Init` with `HashMap2` underneath, the same binary either way:
///
/// | `reset_map` | instructions:u | cycles:u | wall |
/// |---|---:|---:|---:|
/// | task #97-P6-1's three guards | 642.16 G | 305.4 G | 69.4 / 69.6 s |
/// | **`m.clear()`** | **525.22 G** | 291.4 / 303.4 G | 66.2 / 69.0 s |
///
/// `RESET_KEEP_FLOOR` and `RESET_KEEP_SLACK` are gone with the guards; the
/// numbers task #97-P6-1's section records for them stand as the measurement
/// of the map they were measured against.
///
/// **And the shrink came back at task #97-P6-7, from the other end.**  An
/// epoch-stamped `clear` keeps the slot vector at the high-water mark of the
/// largest round the table has ever seen, and on Mathlib — where `Init` has
/// no outliers to speak of and the prefix has several — that mark is set by a
/// handful of declarations and paid for by every other one: `instantiate1`'s
/// memo averages **98 185 slots holding 7.84 entries**.  `HashMap2::clear_fit`
/// is `clear` with a capacity policy (its own note has the measurements and
/// the two constants); the value it leaves is still the empty map, which is
/// still the twin's `:= ∅`.
pub fn reset_map<K, V>(m: &mut HashMap<K, V>) {
    m.clear_fit()
}

/// con-leche: none — arena infrastructure (task #97-PERF-WALKMEMO)
/// The slot count past which `take_walk_memo` hands back a FRESH table
/// instead of a cleared one; see its note for how the value was chosen.
pub const WALK_MEMO_KEEP: usize = 1 << 16;

/// con-leche: ConLeche/Cached/ExprOpsC.lean:2607-2611 allLevelParamsDefinedC
/// con-leche: ConLeche/Cached/StateC.lean:785-787 constsResolveFC
/// Lean twin: the `∅` that `proof/ConRon/Arena/CheckerBase.lean`'s
/// `allLevelParamsDefined` and `constsResolveFFast` start their walk from —
/// **the parked walk memo, moved out of the state and emptied** (task
/// #97-PERF-WALKMEMO).  The slot is left holding `HashMap::new()` (which
/// allocates nothing) for the length of the walk, and the entry puts the
/// grown table back afterwards; either way the table this returns is empty,
/// so the walk starts where the twin's does.
///
/// **nanoda's guard** (`nanoda_lib/src/expr.rs`, `inst`): a table past
/// `WALK_MEMO_KEEP` slots is dropped rather than kept, so that one huge walk
/// does not leave a huge table behind for every later call.  `reset_map`'s
/// `clear_fit` already decays such a table, one eighth of its high-water mark
/// a call, so the guard only decides which of the two is cheaper for an
/// outlier: re-growing from nothing, or `clear_fit`'s re-make at the decayed
/// size.  The threshold, measured on `Init` (`--verified --jobs=1`, one
/// `perf stat -e instructions:u` run each, all accepting 57 977):
///
/// | `WALK_MEMO_KEEP` | instructions:u |
/// |---|---:|
/// | fresh `HashMap::new()` per call (before) | 211 976 016 505 |
/// | 2^10 slots (nanoda's 1024) | 208 379 555 799 |
/// | 2^12 | 206 572 063 910 |
/// | 2^14 | 205 851 105 938 |
/// | **2^16** | **205 785 515 243** |
/// | no guard (2^60) | 205 783 023 575 |
///
/// A guard low enough to trip on ordinary calls gives the saving back — at
/// nanoda's 1024 more than half of it — because those calls re-grow by
/// doubling, which is exactly the cost this table exists to avoid.  2^16 is
/// the smallest power tried that costs nothing measurable on `Init` (2.5 M
/// instructions over no guard), so it only ever fires on an outlier.
pub fn take_walk_memo<K, V>(slot: &mut HashMap<K, V>) -> HashMap<K, V> {
    let m: HashMap<K, V> = core::mem::replace(slot, HashMap::new());
    if m.capacity() > WALK_MEMO_KEEP {
        HashMap::new()
    } else {
        let mut m2: HashMap<K, V> = m;
        reset_map(&mut m2);
        m2
    }
}

/// con-leche: ConLeche/Cached/StateC.lean:617-625 CState.flushed
/// Lean twin: `proof/ConRon/Arena/CoreState.lean:245-248 Caches.empty` — the
/// per-declaration flush, as an in-place reset of the tables rather
/// than fresh records.  `Caches::empty` stays for `AState::init`.
impl Caches {
    /// con-leche: ConLeche/Cached/StateC.lean:617-625 CState.flushed
    /// Lean twin: `proof/ConRon/Arena/CoreState.lean:245-248 Caches.empty`.
    pub fn reset(&mut self) {
        reset_map(&mut self.whnf_core_c);
        reset_map(&mut self.whnf_core_cheap_c);
        reset_map(&mut self.whnf_c);
        reset_map(&mut self.infer_c);
        reset_map(&mut self.infer_io_c);
        reset_map(&mut self.defeq_c);
        reset_map(&mut self.lvl_eq_c);
        reset_map(&mut self.lvls_eq_c);
        reset_map(&mut self.const_ty_c);
        reset_map(&mut self.const_val_c);
        reset_map(&mut self.const_body_c);
        reset_map(&mut self.rule_body_c);
        reset_map(&mut self.read_l_c);
        reset_map(&mut self.read_n_c);
        reset_map(&mut self.read_ls_c);
        self.eager_memos.reset();
        self.loops.reset()
    }
}
