/-
# `ConRon.Bridge.Checker.Fold` — THEOREM 1, per declaration

DESIGN.md §8.2's per-declaration statement:

    theorem Arena.checkDecl_bridge
        (hok : FoldOK lim env fe s) (hpins : PinsDenote s.store pins pinsP)
        (hd : Frontend.denoteDecl s.store pd = some d)
        (hrun : Arena.checkDecl .verified pins fe pd s = .ok (fe', s')) :
        DeclOut lim pinsP env d s s'

`DeclOut`'s last clause is con-leche's `checkDecl` accepting the denoted record at
`env`, the environment the index `fe` answers for (`IFEnvOK`).  It is the string
literal's gate before the declaration (`strGateBefore_bridge`), the
declaration's own checks — `Arena.checkDeclKind_bridge`, `cases pd` over
`Bridge/Checker/Arms.lean`'s six arms — the gate after them
(`strGateAfter_bridge`), then the reserved names' check (`basisNamesOk_run`).  Its consumer is
`Bridge/Checker/Pool.lean`'s `recordSpec`: a record's job at its view of the stream's
index.
-/
module

import ConRon.Bridge.Checker.Arms
import ConRon.Bridge.Checker.StrCert
import ConRon.Bridge.Frontend.Rel
public import ConRon.Bridge.Checker.Decl
public import ConRon.Bridge.Checker.Hyp

public section

open ConLeche ConRon.Arena

namespace ConRon.Bridge

set_option autoImplicit false

variable {lim : Nat}

/-! ## Running an `AM` do-block

Three `rfl` equations; the bind's inversion (`AM.bind_ok`) lives in
`Bridge/Pers.lean`, because `Bridge/Checker/Base.lean` needs it too
and sits below this module.  After them no proof in this module mentions
`StateT`. -/

/-! ## THE PER-DECLARATION BRIDGE -/

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind
**A declaration's own checks.**  One `cases` over `Bridge/Checker/Arms.lean`'s
six arms; the arms are where the content is. -/
theorem Arena.checkDeclKind_bridge
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {pd : IDeclaration} {d : Declaration}
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    (hok : FoldOK lim env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hd : Frontend.denoteDecl s.store pd = some d)
    (hrun : Arena.checkDeclKind .verified pins fe pd s = .ok (fe', s')) :
    DeclKindOut lim pinsP env d fe' s s' := by
  cases pd with
  | axiomDecl v =>
    simp only [Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨cv, hcv, rfl⟩ := hd
    exact checkDeclKind_bridge_axiom hk hok hpins hcv hrun
  | quotDecl k v =>
    simp only [Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨cv, hcv, rfl⟩ := hd
    exact checkDeclKind_bridge_quot hok hcv hrun
  | indDecl block nP =>
    simp only [Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨b, hb, rfl⟩ := hd
    exact checkDeclKind_bridge_ind hind hok hb hrun
  | defnDecl v e hint =>
    simp only [Frontend.denoteDecl] at hd
    cases hcv : Frontend.denoteCV s.store v with
    | none => rw [hcv] at hd; simp at hd
    | some cv =>
      cases he : denoteE s.store e with
      | none => rw [hcv, he] at hd; simp at hd
      | some x =>
        rw [hcv, he] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        exact checkDeclKind_bridge_defn hk hok hpins hcv he hrun
  | thmDecl v e =>
    simp only [Frontend.denoteDecl] at hd
    cases hcv : Frontend.denoteCV s.store v with
    | none => rw [hcv] at hd; simp at hd
    | some cv =>
      cases he : denoteE s.store e with
      | none => rw [hcv, he] at hd; simp at hd
      | some x =>
        rw [hcv, he] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        exact checkDeclKind_bridge_thm hk hok hcv he hrun
  | opaqueDecl v e =>
    simp only [Frontend.denoteDecl] at hd
    cases hcv : Frontend.denoteCV s.store v with
    | none => rw [hcv] at hd; simp at hd
    | some cv =>
      cases he : denoteE s.store e with
      | none => rw [hcv, he] at hd; simp at hd
      | some x =>
        rw [hcv, he] at hd
        simp only [Option.some.injEq] at hd
        subst hd
        exact checkDeclKind_bridge_opaque hk hok hcv he hrun

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:198-205 checkDecl
con-leche: ConLeche/Verify/Cached/BridgeC.lean:358 checkDeclStepC_run
**DESIGN §8.2's Theorem 1, per declaration.**  The string literal's gate before
the declaration (`strGateBefore_bridge`), its own checks
(`Arena.checkDeclKind_bridge`), the gate after it at the index those hand back
(`strGateAfter_bridge`, which reads `String`'s table there: `DeclKindOut`'s
`IFEnvOK` clause), then, past the flush, the reserved names' check
(`basisNamesOk_run`, at the empty readback memo the flush leaves).

`Ext` and not `PExt`: `checkDecl` runs inside a job's bracket and drops nothing,
so the total extension holds here; the job's `dropScratch` weakens it one level
up (`Bridge/Checker/Pooled.lean`'s `job_spec`). -/
theorem Arena.checkDecl_bridge
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {pd : IDeclaration} {d : Declaration}
    (hk : CoreSpec Arena.checkFuel) (hind : IndSpec)
    (hok : FoldOK lim env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hd : Frontend.denoteDecl s.store pd = some d)
    (hrun : Arena.checkDecl .verified pins fe pd s = .ok (fe', s')) :
    DeclOut lim pinsP env d s s' := by
  simp only [Arena.checkDecl] at hrun
  -- the UTF-8 certificates, before the declaration storing `String`
  obtain ⟨u0, s0, h0, k0⟩ := AM.bind_ok hrun
  obtain ⟨c0, hB⟩ := strGateBefore_bridge hk hok.envWF hok.check hpins hd h0
  have hok0 : FoldOK lim env fe s0 := hok.ofCore c0
  -- the declaration's own checks
  obtain ⟨fe₂, s1, h1, h2⟩ := AM.bind_ok k0
  have o1 := Arena.checkDeclKind_bridge hk hind hok0 (PinsDenote.mono c0.ext _ _ hpins)
    (Frontend.denoteDecl_ext c0.ext hd) h1
  have hx1 : Ext s.store s1.store := c0.ext.trans o1.ext
  have hp1 : s1.pins = s.pins := by rw [o1.pins, c0.pins]
  have hd1 : Frontend.denoteDecl s1.store pd = some d := Frontend.denoteDecl_ext hx1 hd
  obtain ⟨env', hF, hie⟩ := o1.run
  rw [c0.pins] at hF
  -- `String`'s table, after it
  obtain ⟨u2, s2, h3, h4⟩ := AM.bind_ok h2
  obtain ⟨rfl, hA⟩ := strGateAfter_bridge o1.state (hok.check.pins.mono hx1 hp1) hie hd1 h3
  -- the flush, then the reserved names
  obtain ⟨u, s3, h5, h6⟩ := AM.bind_ok h4
  have e5 : flushCaches s2 = .ok ((), { s2 with caches := Caches.empty }) := rfl
  rw [e5] at h5
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Except.ok.inj h5)
  obtain ⟨b, s4, h7, h8⟩ := AM.bind_ok h6
  have hrd : ReadOK { s2 with caches := Caches.empty } :=
    ⟨by intro k x hk; simp [Caches.empty] at hk, by intro k x hk; simp [Caches.empty] at hk,
      by intro k x hk; simp [Caches.empty] at hk⟩
  have hst2 : StateOK { s2 with caches := Caches.empty } := ⟨o1.state.wf⟩
  have hp2 : PinsOK { s2 with caches := Caches.empty } := hok.check.pins.mono hx1 hp1
  obtain ⟨hs4, hb⟩ := basisNamesOk_run hst2 hrd hp2 hd1 h7
  rcases AM.ite_ok h8 with ⟨hy, k⟩ | ⟨-, k⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok k
    refine ⟨hs4.ok, hx1.trans hs4.ext, by rw [hs4.pins]; exact hp1, env', ?_⟩
    have hbn : ConLeche.basisNamesOk d = true := by rw [← hb]; exact hy
    simp only [ConLeche.checkDecl, hB, hF, hA, hbn, bind, Except.bind, pure, Except.pure]
    simp
  · exact absurd k (AM.Never.bind (fun _ => AM.Never.fail _) _ _ _)

end ConRon.Bridge
