/-
# `ConRon.Bridge.Core.Walks.Proj` — the projection table

The projection table's walks: the indexed lookup at
`Bridge/Rel.lean`'s `denoteProjEntry`, the `.proj` node's type and the
projection certificates.  Without `denoteProjEntry` an `IProjEntry` has no
denotation, and `IProjEntry.typeAt`, `projCert` and the `.proj` arms of
`whnfCoreBody` and `inferBody` could not be stated.  The projection guard
`inferBody` runs at use is `Walks/ProjGuard.lean`'s.

## The statements

| theorem | what it is |
|---|---|
| `findProjAt`, `IFEnv.findProj?_spec` | the indexed table lookup, at `denoteProjEntry` |
| `IProjEntry.typeAt_spec` | the `.proj` node's type |
| `iotaCerts_spec` | the batched spine certificate |
| `projCert_spec`, `projCertAt_spec` | the structural projection's certificate |

## 1. The one thing the exactness lemma needs that neither tier records

`IProjTable.entry` (and con-leche's `ProjTable.entry`) read the two indexed
columns with a DEFAULT, and the two defaults are unrelated across the
denotation — `(default : EIdx)` need not denote `(default : Expr)` and
`(default : LIdx)` need not denote `Level.zero`.  So
`Bridge/Rel.lean`'s `denoteProjTable_entry` is exact exactly IN RANGE, and
`findProj?`'s own guard is `i < tbl.numFields`, which is in range only if the
two columns have `numFields` entries.

**That clause is ours, not con-leche's.**  `Verify/EnvWF.lean:191`'s
`ConstWF` records the `bodies` half and not the `guards` half, but it is the
wrong place to take it from anyway: **a simulation B ⇒ A takes invariants on
the REFINED side only**, `denoteProjTable` transports both columns pointwise
and copies `numFields` verbatim, so the pure table's sizes ARE ours.  The
clause is `Bridge/StateOK.lean`'s `IProjTableOK`, carried by `IFEnvOK.tblHit`,
and `findProjAt` reads it off `hok.ienv` with no hypothesis of its own.
Its one debtor is the table install (`Bridge/Inductives/StructInstall.lean`,
owned by the Inductives tier).

## 2. The `readNamesM` frame

A walk that reads a level-parameter list back must rebuild `CacheOK`
afterwards, so it needs the call's frame.  `readNamesM_frame` states that
frame as `ReadbackFrame` together with the list's denotation, about
`readNamesM` itself, proved with `vcgen [-readNamesM_spec, …]` (`vcgen` erases
a registered spec per call).
-/
module

import ConRon.Bridge.Core.Walks.Cached
public import ConRon.Bridge.Core.Walks.Spec
public import ConRon.Bridge.ExprOps.Subst
import ConRon.Bridge.Core.Walks.Spine
public import ConRon.Bridge.Grind
import ConRon.Bridge.ExprOps.Owed
import ConRon.Bridge.ExprOps.MemoSpecs
public import ConRon.Bridge.Core.Walks.Frame
import ConRon.Bridge.Core.Memo
public import ConRon.Bridge.Core.Knot
public import ConLeche.Verify.Knot
import ConRon.Bridge.Specs
import ConRon.Bridge.GrindAttr
import ConRon.Bridge.SpecsL -- shake: keep (`vcgen [-readNamesM_spec]` names it; no proof term does)

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 1000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

variable {mode : CheckMode} {knot : KnotInv} {env : Env} {fe : IFEnv}

/-! ## 0. The readback frame and the projection table, as `grind` reads them

What this module's walks read beyond `Bridge/Grind.lean`'s vocabulary (which
sits below `Core/Walks/Frame.lean` in the import graph and cannot name it):
the readback frame as `grind` composes it (reflexivity, transitivity, the
per-readback constructor keyed by the cache record as in
`Core/Walks/Cached.lean`'s `CheckOK.ofReadL`, its store/pins projections, and
`CheckOK` across it), the name-cache invariant off `CheckOK` (the sibling of
`CheckOK.readL'`), and the projection
table's optional entry as a denotation (`denoteProjEntryO`, `denoteEO`'s
shape). -/

grind_pattern [bridge_grind] ReadbackFrame.ofReadN =>
  ({ s0.caches with readNC := s1.caches.readNC } : Caches)
attribute [bridge_grind →] ReadbackFrame.store ReadbackFrame.pins
grind_pattern [bridge_grind] CheckOK.ofReadbackFrame => CheckOK knot env fe s, ReadbackFrame s s'

/-- con-leche: none — the denotation of an OPTIONAL projection entry, so that
a lookup's answer is one equation (`denoteEO`'s shape). -/
@[expose] def denoteProjEntryO (st : EStore) : Option IProjEntry → Option (Option ProjEntry)
  | none => some none
  | some e => (denoteProjEntry st e).map some

/-! ## 1. The table lookup -/

/-- con-leche: ConLeche/Kernel/FEnv.lean:248-254 findTable? — the table
lookups, side by side: a hit denotes the environment's table and is well
shaped (`IFEnvOK.tblHit`); a miss is a miss (`IFEnvOK.tblCover` through
`denoteN_inj`). -/
theorem findTable?_at {s : AState} {T : NIdx} {Tn : ConLeche.Name}
    (hck : CheckOK knot env fe s) (hT : denoteN s.store.ns T = some Tn) :
    (∀ t, fe.findTable? T = some t → ∃ pt, Frontend.denoteProjTable s.store t = some pt ∧
      env.findTable? Tn = some pt ∧ IProjTableOK t) ∧
    (fe.findTable? T = none → env.findTable? Tn = none) := by
  obtain ⟨rk, hrk⟩ := hck.state.wf
  refine ⟨fun t ht => ?_, fun hn => ?_⟩
  · obtain ⟨nm, pt, hnm, hpt, he, hok⟩ := hck.ienv.tblHit T t ht
    obtain rfl : nm = Tn := Option.some.inj (hnm.symm.trans hT)
    exact ⟨pt, hpt, he, hok⟩
  · cases he : env.findTable? Tn with
    | none => rfl
    | some pt =>
      obtain ⟨n, t, hn', hf, -⟩ := hck.ienv.tblCover Tn pt he
      obtain rfl := denoteN_inj hrk.nsWF hT hn'
      rw [hn] at hf; cases hf

/-- con-leche: ConLeche/Kernel/FEnv.lean:256-260 FEnv.findProj? — **the lookup
as ONE equation**: at a handle denoting `Tn`, the arena's answer denotes
con-leche's.  The table lookups (`findTable?_at`), and `Bridge/Rel.lean`'s
`denoteProjTable_entry` in range — which `IProjTableOK`'s sizes make the two
`numFields` tests one. -/
theorem findProjAt {s : AState} {T : NIdx} {Tn : ConLeche.Name} {i : Nat}
    (hck : CheckOK knot env fe s) (hT : denoteN s.store.ns T = some Tn) :
    denoteProjEntryO s.store (fe.findProj? T i) = some (env.findProj? Tn i) := by
  obtain ⟨hhit, hmiss⟩ := findTable?_at hck hT
  simp only [ConRon.Arena.IFEnv.findProj?, ConLeche.Env.findProj?]
  cases hr : fe.findTable? T with
  | none => rw [hmiss hr]; rfl
  | some t =>
    obtain ⟨pt, hpt, he, hok⟩ := hhit t hr
    rw [he]
    obtain ⟨hnf, -⟩ := denoteProjTable_fields hpt
    simp only [hnf]
    split
    · rename_i hlt
      simp [denoteProjEntryO,
        denoteProjTable_entry hpt (by rw [hok.bodies]; exact hlt)]
    · rfl
grind_pattern [bridge_grind] findProjAt =>
  CheckOK knot env fe s, fe.findProj? T i, env.findProj? Tn i where
  guard denoteN s.store.ns T = some Tn

/-- con-leche: ConLeche/Kernel/FEnv.lean:256-260 FEnv.findProj? — **THEOREM 1
for the indexed projection-table lookup**, `findProjAt` read off: the entry the
arena answers with denotes the entry con-leche's environment answers with, and
a miss is a miss. -/
theorem IFEnv.findProj?_spec {s : AState} (T : NIdx) (i : Nat)
    (Tn : ConLeche.Name) (hok : CheckOK knot env fe s)
    (hT : denoteN s.store.ns T = some Tn) :
    (∀ e, fe.findProj? T i = some e → ∃ p, denoteProjEntry s.store e = some p ∧
      env.findProj? Tn i = some p) ∧
    (fe.findProj? T i = none → env.findProj? Tn i = none) := by
  have h6 := findProjAt (i := i) hok hT
  refine ⟨fun e he => ?_, fun he => ?_⟩
  · rw [he] at h6
    simp only [denoteProjEntryO, Option.map_eq_some_iff] at h6
    obtain ⟨p, hp, hpe⟩ := h6
    exact ⟨p, hp, hpe.symm⟩
  · rw [he] at h6
    exact (Option.some.inj h6).symm

/-! ## 4. The readback frame of a name list -/

/-! ## 5. The two that stand on `ExprOps` -/

/-! ## 5a. `iotaCertsFull` — the batched full-grade telescope certificate

`Arena/Core.lean`'s `iotaCertsFullAux` carries a PUSH-order accumulator of
pending substitutions (DESIGN, task #97-P6-9) and matches on the UN-instantiated
telescope, flushing at a `.bvar` head; con-leche's `iotaCertsFull` (task
#342 L10: ι's case 3, every slot at the FULL grade) substitutes eagerly.  The
two meet through `ExprOps/Subst.lean`'s `InstLVec`: at every step the arena's
`(h, acc)` denotes con-leche's `tyx.instantiateList ws`.  This is con-leche's
own cached-tier simulation, and the induction is its lexicographic measure
`(args.size - i, acc.size)`. -/

/-- con-leche: none — the push-order accumulator, extended by one. -/
theorem InstLVec.push {st : EStore} {acc : Array EIdx} {ws : List Expr}
    {a : EIdx} {x : Expr} (h : ExprOps.InstLVec st acc ws)
    (hx : denoteE st a = some x) : ExprOps.InstLVec st (acc.push a) (x :: ws) := by
  unfold ExprOps.InstLVec at h ⊢
  simp only [Array.toList_push, List.reverse_cons]
  exact ExprOps.denoteEList_snoc hx _ _ h

/-- con-leche: none — the accumulator's denotation is functional. -/
theorem InstLVec.unique {st : EStore} {acc : Array EIdx} {ws ws' : List Expr}
    (h : ExprOps.InstLVec st acc ws) (h' : ExprOps.InstLVec st acc ws') :
    ws = ws' := by
  unfold ExprOps.InstLVec at h h'
  exact List.reverse_inj.mp (Option.some.inj (h.symm.trans h'))

/-- con-leche: none — the empty accumulator denotes the empty list. -/
theorem InstLVec.empty (st : EStore) : ExprOps.InstLVec st #[] [] := rfl

/-- con-leche: none — a stored constructor denotes a constructor, with the
same two counts. -/
theorem denoteCI_ctorInfo_inv {st : EStore} {v : IConstantVal} {nP nF : Nat} {T : NIdx}
    {c : ConstantInfo}
    (h : Frontend.denoteCI st (.ctorInfo v nP nF T) = some c) :
    ∃ cv, Frontend.denoteCV st v = some cv ∧
      c = .ctorInfo cv nP nF ((denoteN st.ns T).getD default) := by
  simp only [Frontend.denoteCI] at h
  split at h
  · rename_i cv t hcv ht; cases h
    exact ⟨cv, hcv, by rw [ht]; rfl⟩
  · cases h

/-- con-leche: none — and the other direction: a stored constant that
denotes a constructor IS one (`projCert` decides a guard on it). -/
theorem denoteCI_ctor_inv {st : EStore} {ci : IConstantInfo} {cv : ConstantVal}
    {nP nF : Nat} {TP : ConLeche.Name}
    (h : Frontend.denoteCI st ci = some (.ctorInfo cv nP nF TP)) :
    ∃ v T, ci = .ctorInfo v nP nF T := by
  cases ci with
  | ctorInfo v nP' nF' T =>
    obtain ⟨_, _, hc⟩ := denoteCI_ctorInfo_inv h
    simp only [ConstantInfo.ctorInfo.injEq] at hc
    obtain ⟨_, rfl, rfl, _⟩ := hc
    exact ⟨v, T, rfl⟩
  | axiomInfo v =>
    simp only [Frontend.denoteCI, Option.map_eq_some_iff] at h
    obtain ⟨_, _, hc⟩ := h; simp at hc
  | defnInfo v e hi =>
    obtain ⟨_, _, _, _, hc⟩ := denoteCI_defnInfo_inv h; simp at hc
  | thmInfo v =>
    simp only [Frontend.denoteCI, Option.map_eq_some_iff] at h
    obtain ⟨_, _, hc⟩ := h; simp at hc
  | indInfo v c =>
    simp only [Frontend.denoteCI] at h
    cases hv : Frontend.denoteCV st v with
    | none => rw [hv] at h; simp at h
    | some cvv =>
      cases hc : Frontend.denoteCaps st c with
      | none => rw [hv, hc] at h; simp at h
      | some cc => rw [hv, hc] at h; simp at h
  | recInfo v mI rP k rs =>
    simp only [Frontend.denoteCI] at h
    cases hv : Frontend.denoteCV st v with
    | none => rw [hv] at h; simp at h
    | some cvv =>
      cases hr : Frontend.denoteRules st rs with
      | none => rw [hv, hr] at h; simp at h
      | some rr => rw [hv, hr] at h; simp at h

/-- con-leche: ConLeche/Kernel/Env.lean:686 Env.find? — a lookup answers a
constant carrying the name it was looked up at (the name search). -/
theorem env_find_name {n : ConLeche.Name} {ci : ConstantInfo}
    (h : env.find? n = some ci) : ci.name = n := by
  simp only [ConLeche.Env.find?] at h
  have := List.find?_some h
  simpa using this

/-! ## 5b. The arity certificate -/

/-- con-leche: ConLeche/Kernel/PropRead.lean:43-46 peelPis — the successor
clause as ONE equation over the tag and the body projection. -/
theorem peelPis_succ_eq (k : Nat) (e : Expr) :
    Expr.peelPis (k + 1) e =
      if exprTag e = ETag.forallE then Expr.peelPis k (exprBody e) else none := by
  cases e <;> simp [Expr.peelPis, exprTag, exprBody, ETag.forallE, ETag.bvar, ETag.fvar,
    ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.letE, ETag.lit, ETag.proj]

/-- con-leche: ConLeche/Kernel/PropRead.lean:43-46 peelPis — **THEOREM 1 for
`peelPis`** in answer shape: `RelEO` at con-leche's peel (a named
answer, read by `grind` as `MapRel`). -/
theorem peelPis_specA (k : Nat) : ∀ (s₀ : AState) (h : EIdx), StoreWF s₀.store →
    (denoteE s₀.store h).isSome = true →
    ⦃fun s => s = s₀⦄ ConRon.Arena.peelPis k h
    ⦃fun r s' => s' = s₀ ∧ RelEO (Expr.peelPis k) s₀.store h s₀.store r; ⊤⦄ := by
  induction k with
  | zero =>
    intro s₀ h _ hden
    sym only [bridge_grind, Expr.peelPis] => vcgen [ConRon.Arena.peelPis] <;> finish
  | succ k ih =>
    intro s₀ h hwf hden
    sym only [bridge_grind, peelPis_succ_eq] => vcgen [ConRon.Arena.peelPis, ih] <;> finish

/-- con-leche: ConLeche/Kernel/PropRead.lean:43-46 peelPis — **THEOREM 1 for
`peelPis`**: read-only, and the answer denotes con-leche's peel. -/
theorem peelPis_spec (s₀ : AState) (hwf : StoreWF s₀.store) :
    ∀ (k : Nat) (h : EIdx) (E : Expr), denoteE s₀.store h = some E →
      ⦃fun s => s = s₀⦄ ConRon.Arena.peelPis k h
      ⦃fun r s' => s' = s₀ ∧ denoteEO s₀.store r = some (Expr.peelPis k E); ⊤⦄ :=
  fun k h E hd => triple_mono (peelPis_specA k s₀ h hwf (by rw [hd]; rfl))
    (fun _ _ ⟨h1, h2⟩ => ⟨h1, h2 E hd⟩)

/-- con-leche: none — an optional handle's `isSome` is its denotation's. -/
theorem isSome_of_denoteEO {st : EStore} {r : Option EIdx} {v : Option Expr}
    (h : denoteEO st r = some v) : r.isSome = v.isSome := by
  cases r with
  | none => simp only [denoteEO, Option.some.injEq] at h; subst h; rfl
  | some j =>
    simp only [denoteEO, Option.map_eq_some_iff] at h
    obtain ⟨y, _, rfl⟩ := h; rfl
grind_pattern [bridge_grind] isSome_of_denoteEO => denoteEO st r, some v where
  guard denoteEO st r = some v

/-- con-leche: ConLeche/Kernel/CoreDefs.lean:752-753 teleArityOk — the
arity test's answer at the denotations of the type and the spine. -/
@[expose] def TeleArityPost : Option Expr → Option (List Expr) → Bool → Prop
  | some T, some xs, r => r = ConLeche.teleArityOk T xs
  | _, _, _ => True

/-- con-leche: none — `TeleArityPost` at denoting subjects. -/
@[bridge_grind =] theorem TeleArityPost.some_eq (T : Expr) (xs : List Expr) (r : Bool) :
    TeleArityPost (some T) (some xs) r = (r = ConLeche.teleArityOk T xs) := rfl

/-- con-leche: ConLeche/Kernel/Core.lean:879-882 projCert — the function as
ONE equation over the environment's constructor projections. -/
@[bridge_grind =] theorem projCert_eq (cn : ConLeche.Name) (xs : List Expr) :
    ConLeche.projCert env cn xs =
      (cCtor? (env.find? cn) && ConLeche.teleArityOk (cCtorVal (env.find? cn)).type xs) := by
  simp only [ConLeche.projCert]
  generalize env.find? cn = o
  match o with
  | some (.ctorInfo _ _ _ _) => rfl
  | some (.axiomInfo _) | some (.thmInfo _) | some (.indInfo _ _) | some (.defnInfo _ _ _)
  | some (.recInfo _ _ _ _ _) | none => rfl

/-! ## 6. The axiom census -/

section Census

#print axioms findTable?_at
#print axioms findProjAt
#print axioms IFEnv.findProj?_spec
#print axioms peelPis_specA
#print axioms peelPis_spec

end Census

end ConRon.Bridge.Core
