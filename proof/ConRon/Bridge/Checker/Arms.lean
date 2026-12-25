/-
# `ConRon.Bridge.Checker.Arms` — `checkDeclKind`'s six arms

`Bridge/Checker/Decl.lean` states what an arm concludes (`DeclKindOut`) and what relates the two
pin lists (`PinsDenote`); this module is the six arms themselves.  Every one is an ASSEMBLY, a chain
of `AM.bind_ok` inversions over statements that live one tier down, closed by a pure step lemma
about con-leche's own `checkDeclKind` clause (`ConLeche/Kernel/CheckDecl.lean`).

| arm | what it needs |
|---|---|
| `defn` | `checkConstantVal_bridge`, `checkDefnVal_bridge`, the structural-`Nat`, byte array, `Nat.div`/`Nat.mod` and `String.ofList`/`Char.ofNat` gates (`Bridge/Checker/DeclVal.lean`, `ByteOp.lean`, `DivMod.lean`, `OfList.lean`) |
| `thm` / `opaque` | the front door, the value check; `opaque` also the `reduce*` gate |
| `axiom` | the pinned-name tests, `checkQuotRecord_bridge` at `Quot.sound`, the shape tests (`Bridge/Checker/Basis.lean`) |
| `ind` | `IndSpec` (the uniform route at every block, the pinned basis blocks included) |
| `quot` | `checkDeclKind_bridge_quot` (`Bridge/Checker/Basis.lean`) |

A value arm checks the value, getting the record back unpushed; the gates run at the index with
the record pushed and popped again (`IFEnv.SameView`); the arm pushes last.  What the record pushes
is not this module's concern: `DeclKindOut` concludes con-leche's step, and that the index the arm
hands back answers the environment the step built (`IFEnvOK`) where the declaration stores `String`
(read by the string literal's gate after it).  A value arm's index is the push of its record
(`FoldOK.push_ienv`); a block's is `IndSpec`'s.
-/
module

import ConRon.Bridge.Checker.DivMod
import ConRon.Bridge.Checker.ByteOp
import ConRon.Bridge.Checker.OfList
public import ConRon.Bridge.Checker.DeclVal
import ConLeche.Verify.Extend.Inversions
public import ConRon.Bridge.Checker.Decl
import ConRon.Bridge.Checker.Base
import ConRon.Bridge.Checker.Basis
import ConRon.Bridge.Checker.Readback
import ConRon.Bridge.Checker.Names
import ConRon.Bridge.Checker.NatOpNames
public import ConRon.Bridge.Checker.Hyp
import ConRon.Bridge.EnvDenote

public section

open ConLeche ConRon.Arena

namespace ConRon.Bridge

set_option autoImplicit false

variable {lim : Nat}

/-! ## Carrying the invariant across a step -/

/-- con-leche: none — `FoldOK` across a `CoreStep`, which is what every core consumer hands
back. -/
theorem FoldOK.ofCore {env : Env} {fe : IFEnv} {s s' : AState}
    (h : FoldOK lim env fe s) (hc : CoreStep lim env fe s s') :
    FoldOK lim env fe s' := h.step hc.ok hc.pins

/-- con-leche: none — `FoldOK` at an index with the same view: the own index row for row, the
lookups, the table map, the frozen layer and the list. -/
theorem FoldOK.sameView {env : Env} {fe fe' : IFEnv} {s : AState}
    (h : FoldOK lim env fe s) (hsv : ConRon.Bridge.IFEnv.SameView fe' fe) : FoldOK lim env fe' s where
  check := h.check.congr_find hsv.find hsv.tbls hsv.base (hsv.flags h.check.ienv.flags)
  envWF := h.envWF
  tblShape := by rw [hsv.env]; exact h.tblShape
  persPins := h.persPins
  coh := ⟨fun n => by rw [hsv.idx n, hsv.env]; exact h.coh.idx n,
    fun n => by rw [hsv.tbls, hsv.env]; exact h.coh.tbls n⟩
  gate := fun n t ht => by
    have hr : fe'.rawTable? n = fe.rawTable? n := by simp only [IFEnv.rawTable?, hsv.tbls, hsv.base]
    rw [hsv.find n]; exact h.gate n t (hr ▸ ht)

/-- con-leche: none — **the index a value arm hands back answers the environment it built**: the
record pushed on an index that answers `env` (`IFEnvOK.pushStored`). -/
theorem FoldOK.push_ienv {env : Env} {fe : IFEnv} {s : AState} {ci : IConstantInfo}
    {c : ConstantInfo} (h : FoldOK lim env fe s) (hci : Frontend.denoteCI s.store ci = some c) :
    IFEnvOK ⟨c :: env.consts, env.tables⟩ (fe.push ci) s :=
  h.check.ienv.pushStored h.check.state h.gate (TablesStored.of_envWF h.envWF) hci

/-! ## The pure side's step lemmas

One lemma per clause of con-leche's `checkDeclKind`, in the shape the arm's last step produces. -/

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind (the `.thmDecl`
arm). -/
theorem checkDecl_thm_pure {cfg : CoreConfig} {allow : Bool}
    {pinsP : List NatOpPinSet} {env env' : Env} {c : ConstantVal} {x : Expr}
    (h1 : ConLeche.checkConstantVal (ConLeche.pureOps cfg) env c = .ok ())
    (h2 : ConLeche.checkThmVal (ConLeche.pureOps cfg) env c x = .ok env') :
    ConLeche.checkDeclKind (ConLeche.pureOps cfg) allow pinsP env (.thmDecl c x)
      = .ok env' := by
  simp only [ConLeche.checkDeclKind, h1, h2, bind, Except.bind]

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind (the
`.opaqueDecl` arm) with the compiler-trust gate NOT taken. -/
theorem checkDecl_opaque_pure {cfg : CoreConfig} {allow : Bool}
    {pinsP : List NatOpPinSet} {env env2 : Env} {c : ConstantVal} {x : Expr}
    (h1 : ConLeche.checkConstantVal (ConLeche.pureOps cfg) env c false true = .ok ())
    (h2 : ConLeche.checkOpaqueVal (ConLeche.pureOps cfg) env c x = .ok env2)
    (h3 : ConLeche.reduceOpNames.contains c.name = false) :
    ConLeche.checkDeclKind (ConLeche.pureOps cfg) allow pinsP env (.opaqueDecl c x)
      = .ok env2 := by
  simp only [ConLeche.checkDeclKind, h1, h2, h3, Bool.false_eq_true, ite_false, bind,
    Except.bind, pure, Except.pure]

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind (the
`.opaqueDecl` arm) with the compiler-trust gate TAKEN. -/
theorem checkDecl_opaque_pin_pure {cfg : CoreConfig} {allow : Bool}
    {pinsP : List NatOpPinSet} {env env2 : Env} {c : ConstantVal} {x : Expr}
    (h1 : ConLeche.checkConstantVal (ConLeche.pureOps cfg) env c false true = .ok ())
    (h2 : ConLeche.checkOpaqueVal (ConLeche.pureOps cfg) env c x = .ok env2)
    (h3 : ConLeche.reduceOpNames.contains c.name = true)
    (h4 : ConLeche.checkReducePin (ConLeche.pureOps cfg) env env2 c.name x
      = .ok ()) :
    ConLeche.checkDeclKind (ConLeche.pureOps cfg) allow pinsP env (.opaqueDecl c x)
      = .ok env2 := by
  simp only [ConLeche.checkDeclKind, h1, h2, h3, h4, ite_true, bind, Except.bind,
    pure, Except.pure]

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind (the `.defnDecl` arm) — the four
gates: the structural-`Nat`, byte array and `Nat.div`/`Nat.mod` gates, each taken exactly when its
name list contains the definition's name, then the `String.ofList`/`Char.ofNat` gate at every
definition. -/
theorem checkDecl_defn_pure {allow : Bool} {pinsP : List NatOpPinSet} {env env2 : Env}
    {c : ConstantVal} {x : Expr} {hint : ReducibilityHint}
    (h1 : ConLeche.checkConstantVal (ConLeche.pureOps (.verified lim)) env c true = .ok ())
    (h2 : ConLeche.checkDefnVal (ConLeche.pureOps (.verified lim)) env c x hint = .ok env2)
    (h3 : ConLeche.natOpNames.contains c.name = true →
      (ConLeche.natOpGuard env2 c.name && ConLeche.natOpStoredOk env2 c.name) = true ∧
      ∃ cv' v' hint', env2.find? c.name = some (.defnInfo cv' v' hint') ∧
        ConLeche.certifyEqs ((ConLeche.pureOps (.verified lim)).isDefEq env) 2
          ((ConLeche.natOpEquations 0 c.name).map fun eq =>
            (Expr.substConst0 c.name v' eq.1, Expr.substConst0 c.name v' eq.2)) = .ok true)
    (h4 : ConLeche.byteOpNames.contains c.name = true →
      ConLeche.checkByteOp (ConLeche.pureOps (.verified lim)) env env2 c.name = .ok ())
    (h5 : ConLeche.natDivModNames.contains c.name = true →
      ConLeche.checkDivModPin (ConLeche.pureOps (.verified lim)) pinsP env env2 c.name = .ok ())
    (h6 : ConLeche.checkOfListGate (ConLeche.pureOps (.verified lim)) pinsP env env2 c.name = .ok ()) :
    ConLeche.checkDeclKind (ConLeche.pureOps (.verified lim)) allow pinsP env (.defnDecl c x hint)
      = .ok env2 := by
  simp only [ConLeche.checkDeclKind, h1, h2, bind, Except.bind, h6]
  cases hn : ConLeche.natOpNames.contains c.name <;>
    cases hb : ConLeche.byteOpNames.contains c.name <;>
    cases hd : ConLeche.natDivModNames.contains c.name <;>
    simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    (try simp only [h4 hb]) <;> (try simp only [h5 hd]) <;>
    (try (obtain ⟨hg, cv', v', hint', hf, hc⟩ := h3 hn; simp only [hg, hf, hc, ite_true])) <;>
    rfl

/-! ### The `.axiomDecl` arm's six exits -/

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind — the
`Quot.sound` record: the quotient package's own record, compared with its pin and
installed at its names. -/
theorem checkDecl_axiom_quotSound_pure {cfg : CoreConfig} {allow : Bool}
    {pinsP : List NatOpPinSet} {env env' : Env} {c : ConstantVal}
    (hnm : c.name = ConLeche.quotSoundName)
    (h : ConLeche.checkQuotRecord (m := CheckM) env .sound c = .ok env') :
    ConLeche.checkDeclKind (ConLeche.pureOps cfg) allow pinsP env (.axiomDecl c)
      = .ok env' := by
  simp only [ConLeche.checkDeclKind, hnm, ite_true]; exact h

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind — a standard
axiom, installed. -/
theorem checkDecl_axiom_std_pure {cfg : CoreConfig} {allow : Bool}
    {pinsP : List NatOpPinSet} {env : Env} {c : ConstantVal}
    (hnm : ¬ (c.name = ConLeche.quotSoundName))
    (h1 : ConLeche.checkConstantVal (ConLeche.pureOps cfg) env c false false true = .ok ())
    (h2 : ConLeche.stdAxiomOk env c = true) :
    ConLeche.checkDeclKind (ConLeche.pureOps cfg) allow pinsP env (.axiomDecl c)
      = .ok ⟨.axiomInfo c :: env.consts, env.tables⟩ := by
  simp only [ConLeche.checkDeclKind, ite_eq_right hnm, h1, h2, ite_true, bind, Except.bind,
    pure, Except.pure]

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind —
`Lean.trustCompiler`, installed. -/
theorem checkDecl_axiom_trust_pure {cfg : CoreConfig} {allow : Bool}
    {pinsP : List NatOpPinSet} {env : Env} {c : ConstantVal}
    (hnm : ¬ (c.name = ConLeche.quotSoundName))
    (h1 : ConLeche.checkConstantVal (ConLeche.pureOps cfg) env c false false true = .ok ())
    (h2 : ConLeche.stdAxiomOk env c = false)
    (h3 : c.name = ConLeche.trustCompilerName)
    (h4 : ConLeche.trustCompilerOk env c = true) :
    ConLeche.checkDeclKind (ConLeche.pureOps cfg) allow pinsP env (.axiomDecl c)
      = .ok ⟨.axiomInfo c :: env.consts, env.tables⟩ := by
  have hnm' : ¬ (ConLeche.trustCompilerName = ConLeche.quotSoundName) := h3 ▸ hnm
  simp only [ConLeche.checkDeclKind, h1, h2, h3, h4, ite_eq_right hnm', Bool.false_eq_true,
    ite_false, ite_true, bind, Except.bind, pure, Except.pure]

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind — an
`ofReduce*` axiom, installed. -/
theorem checkDecl_axiom_ofReduce_pure {cfg : CoreConfig} {allow : Bool}
    {pinsP : List NatOpPinSet} {env : Env} {c : ConstantVal}
    (hnm : ¬ (c.name = ConLeche.quotSoundName))
    (h1 : ConLeche.checkConstantVal (ConLeche.pureOps cfg) env c false false true = .ok ())
    (h2 : ConLeche.stdAxiomOk env c = false)
    (h3 : ¬ (c.name = ConLeche.trustCompilerName))
    (h4 : c.name = ConLeche.ofReduceNatName ∨
      c.name = ConLeche.ofReduceBoolName)
    (h5 : ConLeche.ofReduceAxOk env c = true) :
    ConLeche.checkDeclKind (ConLeche.pureOps cfg) allow pinsP env (.axiomDecl c)
      = .ok ⟨.axiomInfo c :: env.consts, env.tables⟩ := by
  simp only [ConLeche.checkDeclKind, ite_eq_right hnm, h1, h2, h5, Bool.false_eq_true,
    ite_false, ite_true, ite_eq_right h3, ite_eq_left h4, bind, Except.bind, pure,
    Except.pure]

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:28-36 checkOtherAxiom — any other axiom: the
non-standard axioms' arm (`sorryAx`'s record among them) decides. -/
theorem checkDecl_axiom_other_pure {cfg : CoreConfig} {allow : Bool}
    {pinsP : List NatOpPinSet} {env env' : Env} {c : ConstantVal}
    (hnm : ¬ (c.name = ConLeche.quotSoundName))
    (h1 : ConLeche.checkConstantVal (ConLeche.pureOps cfg) env c false false true = .ok ())
    (h2 : ConLeche.stdAxiomOk env c = false)
    (h3 : ¬ (c.name = ConLeche.trustCompilerName))
    (h4 : ¬ (c.name = ConLeche.ofReduceNatName ∨
      c.name = ConLeche.ofReduceBoolName))
    (h5 : ¬ (c.name = ConLeche.propextName ∨ c.name = ConLeche.choiceName))
    (h6 : ConLeche.checkOtherAxiom (m := CheckM) allow env c = .ok env') :
    ConLeche.checkDeclKind (ConLeche.pureOps cfg) allow pinsP env (.axiomDecl c)
      = .ok env' := by
  simp only [ConLeche.checkDeclKind, ite_eq_right hnm, h1, h2,
    Bool.false_eq_true, ite_false, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5,
    h6, bind, Except.bind]

/-! ## The arms -/

/-- con-leche: ConLeche/Kernel/TrustAxioms.lean:212-217 computedName — the name test, as a run. -/
theorem computedName_run {env : Env} {fe : IFEnv} {s s' : AState} {n : NIdx} {nm : ConLeche.Name}
    {b : Bool} (hck : CheckOK lim env fe s) (hn : denoteN s.store.ns n = some nm)
    (h : Arena.computedName n s = .ok (b, s')) : s' = s ∧ b = ConLeche.computedName nm := by
  unfold Arena.computedName at h
  obtain ⟨b1, s₁, h1, k1⟩ := AM.bind_ok h
  obtain ⟨rfl, hb1⟩ := AM.of_run (P := fun t => t = s) rfl h1 (natOpName_run s n nm hck hn)
  rcases AM.ite_ok k1 with ⟨hy1, k1⟩ | ⟨hn1, k1⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok k1
    exact ⟨rfl, by simp [ConLeche.computedName, ← hb1, hy1]⟩
  obtain ⟨ns, s₂, h2, k2⟩ := AM.bind_ok k1
  obtain ⟨rfl, hns⟩ := reduceOpNames_run hck.pins h2
  have hcont : ns.contains n = ConLeche.reduceOpNames.contains nm :=
    denoteNList_contains hck.state.wf _ _ (denoteNL_toList _ _ hns) _ _ hn
  rcases AM.ite_ok k2 with ⟨hy2, k2⟩ | ⟨hn2, k2⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok k2
    exact ⟨rfl, by unfold ConLeche.computedName; rw [← hcont, hy2]; simp⟩
  obtain ⟨sn, s₃, h3, k3⟩ := AM.bind_ok k2
  obtain ⟨rfl, d3⟩ := pinAt_run (x := ConLeche.stringName) hck.pins rfl h3
  obtain ⟨rfl, rfl⟩ := AM.pure_ok k3
  refine ⟨rfl, ?_⟩
  unfold ConLeche.computedName
  rw [← hcont, ← hb1, (Bool.not_eq_true _).mp hn1, (Bool.not_eq_true _).mp hn2, Bool.eq_iff_iff,
    beq_handle_iff hck.state.wf hn d3]
  simp

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:28-36 checkOtherAxiom — **a non-standard axiom's
record**: the state as it was, con-leche's answer at the run's flag, and the index at the
environment it built, but for `sorryAx`'s record, which may build none. -/
theorem checkOtherAxiom_run {env : Env} {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal}
    {c : ConstantVal} (hok : FoldOK lim env fe s) (hcv : Frontend.denoteCV s.store cv = some c)
    (h : Arena.checkOtherAxiom fe cv s = .ok (fe', s')) :
    s' = s ∧ ∃ env', ConLeche.checkOtherAxiom (m := CheckM) s.pins.allowAxioms env c = .ok env' ∧
      (¬ c.name = ConLeche.sorryAxName → IFEnvOK env' fe' s) := by
  obtain ⟨hnm, -, -⟩ := denoteCV_inv hcv
  have hci : Frontend.denoteCI s.store (.axiomInfo cv) = some (.axiomInfo c) := by
    simp only [Frontend.denoteCI, hcv, Option.map_some]
  unfold Arena.checkOtherAxiom at h
  obtain ⟨al, s₁, h1, k1⟩ := AM.bind_ok h
  obtain ⟨rfl, rfl⟩ := allowAxiomsM_run h1
  rcases AM.ite_ok k1 with ⟨hal, k1⟩ | ⟨hal, k1⟩
  · obtain ⟨b, s₂, h2, k2⟩ := AM.bind_ok k1
    obtain ⟨rfl, hb⟩ := computedName_run hok.check hnm h2
    rcases AM.ite_ok k2 with ⟨-, hbad⟩ | ⟨hnb, k2⟩
    · exact absurd hbad (AM.Never.bind (fun _ => AM.Never.fail _) _ _ _)
    obtain ⟨rfl, rfl⟩ := AM.pure_ok k2
    refine ⟨rfl, ⟨.axiomInfo c :: env.consts, env.tables⟩, ?_, fun _ => hok.push_ienv hci⟩
    simp [ConLeche.checkOtherAxiom, hal, ← hb, hnb, pure, Except.pure]
  · obtain ⟨sa, s₂, h2, k2⟩ := AM.bind_ok k1
    obtain ⟨rfl, d2⟩ := pinAt_run (x := ConLeche.sorryAxName) hok.check.pins rfl h2
    have hsa : (cv.name == sa) = true ↔ c.name = ConLeche.sorryAxName :=
      beq_handle_iff hok.check.state.wf hnm d2
    rcases AM.ite_ok k2 with ⟨hy, k2⟩ | ⟨-, hbad⟩
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok k2
      refine ⟨rfl, env, ?_, fun hns => absurd (hsa.mp hy) hns⟩
      simp [ConLeche.checkOtherAxiom, hal, hsa.mp hy, pure, Except.pure]
    · -- the decline reads the name back for its message, then fails
      exact absurd hbad (AM.Never.bind (fun _ => AM.Never.fail _) _ _ _)

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind (the `.thmDecl` arm): the front
door and the value check. -/
theorem checkDeclKind_bridge_thm
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {value : EIdx}
    {c : ConstantVal} {x : Expr}
    (hk : CoreSpec Arena.checkFuel)
    (hok : FoldOK lim env fe s)
    (hcv : Frontend.denoteCV s.store cv = some c)
    (hv : denoteE s.store value = some x)
    (hrun : Arena.checkDeclKind .verified pins fe (.thmDecl cv value) s = .ok (fe', s')) :
    DeclKindOut lim pinsP env (.thmDecl c x) fe' s s' := by
  simp only [Arena.checkDeclKind] at hrun
  obtain ⟨_, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hpure1⟩ := checkConstantVal_bridge_of_fold hk hok hcv g1
  have hcA : Frontend.denoteCV s1.store cv = some c := denoteCV_ext hcv hstep1.ext
  have hok1 : FoldOK lim env fe s1 := hok.ofCore hstep1
  have hv1 : denoteE s1.store value = some x := denote_ext hv hstep1.ext
  obtain ⟨ci, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hstep2, rfl, hci2, -, -, hpure2⟩ :=
    checkThmVal_bridge hk hok1 hcA (checkConstantVal_typeWF hpure1) hv1 g2
  obtain ⟨rfl, rfl⟩ := AM.pure_ok r2
  exact ⟨hstep2.ok.state, hstep1.ext.trans hstep2.ext, by rw [hstep2.pins, hstep1.pins], _,
    checkDecl_thm_pure hpure1 hpure2, fun _ => (hok1.ofCore hstep2).push_ienv hci2⟩

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind (the `.opaqueDecl` arm), with the
compiler-trust `reduce*` gate behind it. -/
theorem checkDeclKind_bridge_opaque
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {value : EIdx}
    {c : ConstantVal} {x : Expr}
    (hk : CoreSpec Arena.checkFuel)
    (hok : FoldOK lim env fe s)
    (hcv : Frontend.denoteCV s.store cv = some c)
    (hv : denoteE s.store value = some x)
    (hrun : Arena.checkDeclKind .verified pins fe (.opaqueDecl cv value) s = .ok (fe', s')) :
    DeclKindOut lim pinsP env (.opaqueDecl c x) fe' s s' := by
  simp only [Arena.checkDeclKind] at hrun
  obtain ⟨_, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hpure1⟩ := checkConstantVal_bridge_of_fold hk hok hcv g1
  have hcA : Frontend.denoteCV s1.store cv = some c := denoteCV_ext hcv hstep1.ext
  have hok1 : FoldOK lim env fe s1 := hok.ofCore hstep1
  have hv1 : denoteE s1.store value = some x := denote_ext hv hstep1.ext
  obtain ⟨ci, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hstep2, rfl, hci2, hcw2, hsh2, hpure2⟩ :=
    checkOpaqueVal_bridge hk hok1 hcA (checkConstantVal_typeWF hpure1) hv1 g2
  have hx2 : Ext s1.store s2.store := hstep2.ext
  have hok2 : FoldOK lim env fe s2 := hok1.ofCore hstep2
  have hnm2 : denoteN s2.store.ns cv.name = some c.name :=
    denoteN_ext (denoteCV_inv hcA).1 hx2
  have hv2 : denoteE s2.store value = some x := denote_ext hv1 hx2
  -- the compiler-trust gate
  obtain ⟨ns, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨rfl, hns⟩ := reduceOpNames_run hok2.check.pins g3
  have hcont : ns.contains cv.name = ConLeche.reduceOpNames.contains c.name :=
    denoteNList_contains hok2.check.state.wf ns ConLeche.reduceOpNames
      (denoteNL_toList ns ConLeche.reduceOpNames hns) cv.name c.name hnm2
  rcases AM.ite_ok r3 with ⟨hyes, hgood⟩ | ⟨hno, hgood⟩
  · obtain ⟨fe4, s4, g4, r4⟩ := AM.bind_ok hgood
    have hok2' : StepOK ⟨.axiomInfo c :: env.consts, env.tables⟩ (fe.push (.axiomInfo cv)) s3 :=
      hok2.toStepOK.push hok2.check.state hci2 hsh2 hcw2
    obtain ⟨hstep4, hsv4, hpure4⟩ :=
      checkReducePin_bridge hk hok2.check hok2.envWF hok2' rfl hnm2 hv2
        (ConLeche.Expr.WScoped.of_not_hasFvar (checkOpaqueVal_noFvar hpure2)) g4
    obtain ⟨rfl, rfl⟩ := AM.pure_ok r4
    exact ⟨hstep4.ok.state, (hstep1.ext.trans hx2).trans hstep4.ext,
      by rw [hstep4.pins, hstep2.pins, hstep1.pins], _,
      checkDecl_opaque_pin_pure hpure1 hpure2 (hcont ▸ hyes) hpure4,
      fun _ => ((hok2.ofCore hstep4).sameView hsv4).push_ienv (denoteCI_ext hci2 hstep4.ext)⟩
  · replace hgood := AM.pure_bind_ok hgood
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hgood
    have hnoP : ConLeche.reduceOpNames.contains c.name = false := by
      rw [← hcont]
      cases hb : ns.contains cv.name with
      | false => rfl
      | true => rw [hb] at hno; exact absurd rfl hno
    exact ⟨hstep2.ok.state, hstep1.ext.trans hx2, by rw [hstep2.pins, hstep1.pins], _,
      checkDecl_opaque_pure hpure1 hpure2 hnoP, fun _ => hok2.push_ienv hci2⟩

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind (the `.defnDecl` arm): the front
door with a certified operation's name allowed, the value check, then the four gates — the
structural-`Nat`, byte array and `Nat.div`/`Nat.mod` gates where the name is theirs, the
`String.ofList`/`Char.ofNat` gate at every definition — each at the index with the record pushed
and popped, and the push.

The gates are taken in turn by four continuations, the last first: each takes the index and state
the gate before it handed back (`FoldOK` there, the same view of `fe`) and what con-leche's earlier
gates concluded. -/
theorem checkDeclKind_bridge_defn
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {value : EIdx}
    {hint : ReducibilityHint} {c : ConstantVal} {x : Expr}
    (hk : CoreSpec Arena.checkFuel)
    (hok : FoldOK lim env fe s) (hpins : PinsDenote s.store pins pinsP)
    (hcv : Frontend.denoteCV s.store cv = some c)
    (hv : denoteE s.store value = some x)
    (hrun : Arena.checkDeclKind .verified pins fe (.defnDecl cv value hint) s = .ok (fe', s')) :
    DeclKindOut lim pinsP env (.defnDecl c x hint) fe' s s' := by
  simp only [Arena.checkDeclKind] at hrun
  obtain ⟨_, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨hstep1, hpure1⟩ := checkConstantVal_bridge_of_fold hk hok hcv g1
  have hcA : Frontend.denoteCV s1.store cv = some c := denoteCV_ext hcv hstep1.ext
  have hok1 : FoldOK lim env fe s1 := hok.ofCore hstep1
  have hv1 : denoteE s1.store value = some x := denote_ext hv hstep1.ext
  obtain ⟨ci, s2, g2, r2⟩ := AM.bind_ok r1
  obtain ⟨hstep2, rfl, hci2, hcw2, hsh2, hpure2⟩ :=
    checkDefnVal_bridge hk hok1 hcA (checkConstantVal_typeWF hpure1) hv1 g2
  have hok2 : FoldOK lim env fe s2 := hok1.ofCore hstep2
  have hnm2 : denoteN s2.store.ns cv.name = some c.name :=
    denoteN_ext (denoteCV_inv hcA).1 hstep2.ext
  have hx2 : Ext s.store s2.store := hstep1.ext.trans hstep2.ext
  have hp2 : s2.pins = s.pins := by rw [hstep2.pins, hstep1.pins]
  -- what every gate reads at a later state of a view of `fe`
  have at_ : ∀ {fe₄ : IFEnv} {s₄ : AState}, FoldOK lim env fe₄ s₄ → Ext s2.store s₄.store →
      denoteN s₄.store.ns cv.name = some c.name ∧
      StepOK ⟨.defnInfo c x hint :: env.consts, env.tables⟩
        (fe₄.push (.defnInfo cv value hint)) s₄ ∧ PinsDenote s₄.store pins pinsP := by
    intro fe₄ s₄ hok₄ hx₄
    exact ⟨denoteN_ext hnm2 hx₄,
      hok₄.toStepOK.push hok₄.check.state (denoteCI_ext hci2 hx₄) hsh2 hcw2,
      PinsDenote.mono (hx2.trans hx₄) _ _ hpins⟩
  -- (4) the `String.ofList`/`Char.ofNat` gate, at every definition, then the push
  have tailO : ∀ (fe₆ : IFEnv) (s₆ : AState), FoldOK lim env fe₆ s₆ → Ext s2.store s₆.store →
      s₆.pins = s2.pins →
      (ConLeche.natOpNames.contains c.name = true →
        (ConLeche.natOpGuard ⟨.defnInfo c x hint :: env.consts, env.tables⟩ c.name &&
          ConLeche.natOpStoredOk ⟨.defnInfo c x hint :: env.consts, env.tables⟩ c.name) = true ∧
        ∃ cv' v' hint', (⟨.defnInfo c x hint :: env.consts, env.tables⟩ : Env).find? c.name =
            some (.defnInfo cv' v' hint') ∧
          ConLeche.certifyEqs ((ConLeche.pureOps (.verified lim)).isDefEq env) 2
            ((ConLeche.natOpEquations 0 c.name).map fun eq =>
              (Expr.substConst0 c.name v' eq.1, Expr.substConst0 c.name v' eq.2)) = .ok true) →
      (ConLeche.byteOpNames.contains c.name = true →
        ConLeche.checkByteOp (ConLeche.pureOps (.verified lim)) env
          ⟨.defnInfo c x hint :: env.consts, env.tables⟩ c.name = .ok ()) →
      (ConLeche.natDivModNames.contains c.name = true →
        ConLeche.checkDivModPin (ConLeche.pureOps (.verified lim)) pinsP env
          ⟨.defnInfo c x hint :: env.consts, env.tables⟩ c.name = .ok ()) →
      (do
          let y ← Arena.checkOfListGate .verified pins fe₆ (.defnInfo cv value hint) cv.name
          pure (y.push (.defnInfo cv value hint))) s₆ = .ok (fe', s') →
      DeclKindOut lim pinsP env (.defnDecl c x hint) fe' s s' := by
    intro fe₆ s₆ hok₆ hx₆ hp₆ hG hB hD r₆
    obtain ⟨hnm₆, hok₆', hpins₆⟩ := at_ hok₆ hx₆
    obtain ⟨fe₇, s₇, g₇, r₇⟩ := AM.bind_ok r₆
    obtain ⟨rfl, hs₇⟩ := AM.pure_ok r₇
    rw [hs₇]
    obtain ⟨hstep₇, hsv₇, hO⟩ :=
      checkOfListGate_bridge hk hok₆.check hok₆.envWF hok₆' rfl hpins₆ hnm₆ g₇
    have hok₇ : FoldOK lim env fe₇ s₇ := (hok₆.ofCore hstep₇).sameView hsv₇
    exact ⟨hstep₇.ok.state, (hx2.trans hx₆).trans hstep₇.ext, by rw [hstep₇.pins, hp₆, hp2], _,
      checkDecl_defn_pure hpure1 hpure2 hG hB hD hO,
      fun _ => hok₇.push_ienv (denoteCI_ext hci2 (hx₆.trans hstep₇.ext))⟩
  -- (3) the `Nat.div`/`Nat.mod` gate
  have tailD : ∀ (fe₅ : IFEnv) (s₅ : AState), FoldOK lim env fe₅ s₅ → Ext s2.store s₅.store →
      s₅.pins = s2.pins →
      (ConLeche.natOpNames.contains c.name = true →
        (ConLeche.natOpGuard ⟨.defnInfo c x hint :: env.consts, env.tables⟩ c.name &&
          ConLeche.natOpStoredOk ⟨.defnInfo c x hint :: env.consts, env.tables⟩ c.name) = true ∧
        ∃ cv' v' hint', (⟨.defnInfo c x hint :: env.consts, env.tables⟩ : Env).find? c.name =
            some (.defnInfo cv' v' hint') ∧
          ConLeche.certifyEqs ((ConLeche.pureOps (.verified lim)).isDefEq env) 2
            ((ConLeche.natOpEquations 0 c.name).map fun eq =>
              (Expr.substConst0 c.name v' eq.1, Expr.substConst0 c.name v' eq.2)) = .ok true) →
      (ConLeche.byteOpNames.contains c.name = true →
        ConLeche.checkByteOp (ConLeche.pureOps (.verified lim)) env
          ⟨.defnInfo c x hint :: env.consts, env.tables⟩ c.name = .ok ()) →
      (do
          let d ← Arena.natDivModNames
          if d.contains cv.name = true then do
            let y ← Arena.checkDivModPin .verified pins fe₅ (.defnInfo cv value hint) cv.name
            let y ← Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
            pure (y.push (.defnInfo cv value hint))
          else do
            let y ← pure fe₅
            let y ← Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
            pure (y.push (.defnInfo cv value hint))) s₅ = .ok (fe', s') →
      DeclKindOut lim pinsP env (.defnDecl c x hint) fe' s s' := by
    intro fe₅ s₅ hok₅ hx₅ hp₅ hG hB r₅
    obtain ⟨hnm₅, hok₅', hpins₅⟩ := at_ hok₅ hx₅
    obtain ⟨ds, s₅', g₅, k₅⟩ := AM.bind_ok r₅
    obtain ⟨e₅, hds⟩ := natDivModNames_run hok₅.check.pins g₅
    rw [e₅] at k₅
    have hcont : ds.contains cv.name = ConLeche.natDivModNames.contains c.name :=
      denoteNList_contains hok₅.check.state.wf ds ConLeche.natDivModNames
        (denoteNL_toList ds ConLeche.natDivModNames hds) cv.name c.name hnm₅
    rcases AM.ite_ok k₅ with ⟨hyes, k₆⟩ | ⟨hno, k₆⟩
    · obtain ⟨fe₆, s₆, g₆, r₆⟩ := AM.bind_ok k₆
      obtain ⟨hstep₆, hsv₆, hDp⟩ :=
        checkDivModPin_bridge hk hok₅.check hok₅.envWF hok₅' rfl hpins₅ hnm₅ g₆
      exact tailO fe₆ s₆ ((hok₅.ofCore hstep₆).sameView hsv₆) (hx₅.trans hstep₆.ext)
        (by rw [hstep₆.pins, hp₅]) hG hB (fun _ => hDp) r₆
    · exact tailO fe₅ s₅ hok₅ hx₅ hp₅ hG hB (fun h => absurd (hcont ▸ h) hno)
        (AM.pure_bind_ok k₆)
  -- (2) the byte array gate
  have tailB : ∀ (fe₄ : IFEnv) (s₄ : AState), FoldOK lim env fe₄ s₄ → Ext s2.store s₄.store →
      s₄.pins = s2.pins →
      (ConLeche.natOpNames.contains c.name = true →
        (ConLeche.natOpGuard ⟨.defnInfo c x hint :: env.consts, env.tables⟩ c.name &&
          ConLeche.natOpStoredOk ⟨.defnInfo c x hint :: env.consts, env.tables⟩ c.name) = true ∧
        ∃ cv' v' hint', (⟨.defnInfo c x hint :: env.consts, env.tables⟩ : Env).find? c.name =
            some (.defnInfo cv' v' hint') ∧
          ConLeche.certifyEqs ((ConLeche.pureOps (.verified lim)).isDefEq env) 2
            ((ConLeche.natOpEquations 0 c.name).map fun eq =>
              (Expr.substConst0 c.name v' eq.1, Expr.substConst0 c.name v' eq.2)) = .ok true) →
      (do
          let b ← Arena.byteOpNames
          if b.contains cv.name = true then do
            let y ← Arena.checkByteOp .verified fe₄ (.defnInfo cv value hint) cv.name
            let d ← Arena.natDivModNames
            if d.contains cv.name = true then do
              let y ← Arena.checkDivModPin .verified pins y (.defnInfo cv value hint) cv.name
              let y ← Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
              pure (y.push (.defnInfo cv value hint))
            else do
              let y ← pure y
              let y ← Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
              pure (y.push (.defnInfo cv value hint))
          else do
            let y ← pure fe₄
            let d ← Arena.natDivModNames
            if d.contains cv.name = true then do
              let y ← Arena.checkDivModPin .verified pins y (.defnInfo cv value hint) cv.name
              let y ← Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
              pure (y.push (.defnInfo cv value hint))
            else do
              let y ← pure y
              let y ← Arena.checkOfListGate .verified pins y (.defnInfo cv value hint) cv.name
              pure (y.push (.defnInfo cv value hint))) s₄ = .ok (fe', s') →
      DeclKindOut lim pinsP env (.defnDecl c x hint) fe' s s' := by
    intro fe₄ s₄ hok₄ hx₄ hp₄ hG r₄
    obtain ⟨hnm₄, hok₄', -⟩ := at_ hok₄ hx₄
    obtain ⟨bs, s₄', g₄, k₄⟩ := AM.bind_ok r₄
    obtain ⟨e₄, hbs⟩ := byteOpNames_run hok₄.check.pins g₄
    rw [e₄] at k₄
    have hcont : bs.contains cv.name = ConLeche.byteOpNames.contains c.name :=
      denoteNList_contains hok₄.check.state.wf bs ConLeche.byteOpNames
        (denoteNL_toList bs ConLeche.byteOpNames hbs) cv.name c.name hnm₄
    rcases AM.ite_ok k₄ with ⟨hyes, k₅⟩ | ⟨hno, k₅⟩
    · obtain ⟨fe₅, s₅, g₅, r₅⟩ := AM.bind_ok k₅
      obtain ⟨hstep₅, hsv₅, hBp⟩ :=
        checkByteOp_bridge hk hok₄.check hok₄.envWF hok₄' rfl hnm₄ g₅
      exact tailD fe₅ s₅ ((hok₄.ofCore hstep₅).sameView hsv₅) (hx₄.trans hstep₅.ext)
        (by rw [hstep₅.pins, hp₄]) hG (fun _ => hBp) r₅
    · exact tailD fe₄ s₄ hok₄ hx₄ hp₄ hG (fun h => absurd (hcont ▸ h) hno) (AM.pure_bind_ok k₅)
  -- (1) the structural-`Nat` gate
  obtain ⟨ns, s3, g3, r3⟩ := AM.bind_ok r2
  obtain ⟨e3, hns⟩ := natOpNames_run hok2.check.pins g3
  rw [e3] at r3
  have hcont : ns.contains cv.name = ConLeche.natOpNames.contains c.name :=
    denoteNList_contains hok2.check.state.wf ns ConLeche.natOpNames
      (denoteNL_toList ns ConLeche.natOpNames hns) cv.name c.name hnm2
  rcases AM.ite_ok r3 with ⟨hyes, k3⟩ | ⟨hno, k3⟩
  · obtain ⟨fe3, s4, g4, r4⟩ := AM.bind_ok k3
    obtain ⟨-, hok2', -⟩ := at_ hok2 (Ext.refl _)
    obtain ⟨hs, hsv, hgd, cv', v', hint', hf, hc⟩ :=
      checkStructuralNatPin_bridge hk hok2.check hok2.envWF hok2' rfl hnm2 g4
    exact tailB fe3 s4 ((hok2.ofCore hs).sameView hsv) hs.ext hs.pins
      (fun _ => ⟨hgd, cv', v', hint', hf, hc⟩) r4
  · exact tailB fe s2 hok2 (Ext.refl _) rfl (fun h => absurd (hcont ▸ h) hno) (AM.pure_bind_ok k3)

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind (the `.indDecl` arm): the
uniform route at every block, which is `IndSpec`. -/
theorem checkDeclKind_bridge_ind
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {block : List IConstantInfo}
    {b : List ConstantInfo} {nP : Nat}
    (hind : IndSpec) (hok : FoldOK lim env fe s)
    (hb : Frontend.denoteCIList s.store block = some b)
    (hrun : Arena.checkDeclKind .verified pins fe (.indDecl block nP) s = .ok (fe', s')) :
    DeclKindOut lim pinsP env (.indDecl b nP) fe' s s' := by
  simp only [Arena.checkDeclKind] at hrun
  obtain ⟨hst, hx, hp, env', hrun', hie⟩ := hind.run (pinsP := pinsP) hok hb hrun
  exact ⟨hst, hx, hp, env', hrun', fun _ => hie⟩

/-- con-leche: ConLeche/Kernel/CheckDecl.lean:27-164 checkDeclKind (the `.axiomDecl` arm):
`Quot.sound`'s own comparison, else the front door and the pinned-name tests. -/
theorem checkDeclKind_bridge_axiom
    {pins : List INatOpPinSet} {pinsP : List NatOpPinSet} {env : Env}
    {fe fe' : IFEnv} {s s' : AState} {cv : IConstantVal} {c : ConstantVal}
    (hk : CoreSpec Arena.checkFuel)
    (hok : FoldOK lim env fe s) (_hpins : PinsDenote s.store pins pinsP)
    (hcv : Frontend.denoteCV s.store cv = some c)
    (hrun : Arena.checkDeclKind .verified pins fe (.axiomDecl cv) s = .ok (fe', s')) :
    DeclKindOut lim pinsP env (.axiomDecl c) fe' s s' := by
  simp only [Arena.checkDeclKind] at hrun
  obtain ⟨hnm, hlps, hty⟩ := denoteCV_inv hcv
  -- the `Quot.sound` record's own comparison, first
  obtain ⟨qs, s1, g1, r1⟩ := AM.bind_ok hrun
  obtain ⟨e1, d1⟩ :=
    pinAt_run (x := ConLeche.quotSoundName) hok.check.pins rfl g1
  rw [e1] at r1
  have hqs : (cv.name == qs) = true ↔ c.name = ConLeche.quotSoundName :=
    beq_handle_iff hok.check.state.wf hnm d1
  rcases AM.ite_ok r1 with ⟨hyes, hgood⟩ | ⟨hno, hgood⟩
  · -- the quotient package's own record
    obtain ⟨hst2, hx2, hp2, env', hq⟩ := checkQuotRecord_bridge hok hcv hgood
    refine ⟨hst2, hx2, hp2, env', checkDecl_axiom_quotSound_pure (hqs.mp hyes) hq, fun h => ?_⟩
    simp only [ConLeche.declStoresString, hqs.mp hyes] at h
    exact absurd h (by decide)
  · -- the ordinary axiom route
    have hnmP : ¬ (c.name = ConLeche.quotSoundName) := fun h => hno (hqs.mpr h)
    obtain ⟨_, s2, g2, r2⟩ := AM.bind_ok hgood
    obtain ⟨hstep2, hpure2⟩ :=
      checkConstantVal_bridge_of_fold hk hok hcv g2
    have hcA : Frontend.denoteCV s2.store cv = some c := denoteCV_ext hcv hstep2.ext
    have hok2 : FoldOK lim env fe s2 := hok.ofCore hstep2
    -- the standard-axiom shape test
    obtain ⟨b3, s3, g3, r3⟩ := AM.bind_ok r2
    obtain ⟨hst3, hx3, hc3, hp3, he3⟩ := stdAxiomOk_run hok2 hcA g3
    have hok3 : FoldOK lim env fe s3 :=
      hok2.step (hok2.check.mono hst3 hx3 hc3 hp3) hp3
    have hcA3 : Frontend.denoteCV s3.store cv = some c := denoteCV_ext hcA hx3
    have hnmA3 : denoteN s3.store.ns cv.name = some c.name :=
      (denoteCV_inv hcA3).1
    have hciA3 : Frontend.denoteCI s3.store (.axiomInfo cv)
        = some (.axiomInfo c) := by
      simp only [Frontend.denoteCI, hcA3, Option.map_some]
    have hext02 : Ext s.store s3.store := hstep2.ext.trans hx3
    have hpin02 : s3.pins = s.pins := by rw [hp3, hstep2.pins]
    rcases AM.ite_ok r3 with ⟨hy3, hg3⟩ | ⟨hn3, hg3⟩
    · -- a standard axiom, installed
      have hpureS := checkDecl_axiom_std_pure (allow := s.pins.allowAxioms) (pinsP := pinsP) hnmP hpure2
        (he3 ▸ hy3)
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hg3
      exact ⟨hst3, hext02, hpin02, ⟨.axiomInfo c :: env.consts, env.tables⟩, hpureS,
        fun _ => hok3.push_ienv hciA3⟩
    · -- not a standard axiom: the three named families, then `sorryAx`
      have hstdP : ConLeche.stdAxiomOk env c = false := by
        rw [← he3]
        cases hbb : b3 with
        | false => rfl
        | true => rw [hbb] at hn3; exact absurd rfl hn3
      obtain ⟨tc, s4, g4, r4⟩ := AM.bind_ok hg3
      obtain ⟨e4, d4⟩ :=
        pinAt_run (x := ConLeche.trustCompilerName) hok3.check.pins rfl g4
      rw [e4] at r4
      have htc : (cv.name == tc) = true ↔ c.name = ConLeche.trustCompilerName :=
        beq_handle_iff hst3.wf hnmA3 d4
      rcases AM.ite_ok r4 with ⟨hy4, hg4⟩ | ⟨hn4, hg4⟩
      · -- `Lean.trustCompiler`
        obtain ⟨b5, s5, g5, r5⟩ := AM.bind_ok hg4
        obtain ⟨hst5, hx5, hc5, hp5, he5⟩ := trustCompilerOk_run hok3 hcA3 g5
        rcases AM.ite_ok r5 with ⟨hy5, hg5⟩ | ⟨_, hbad5⟩
        · have hext : Ext s.store s5.store := hext02.trans hx5
          have hpins5 : s5.pins = s.pins := by rw [hp5, hpin02]
          have hpureT := checkDecl_axiom_trust_pure (allow := s.pins.allowAxioms) (pinsP := pinsP) hnmP
            hpure2 hstdP (htc.mp hy4) (he5 ▸ hy5)
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hg5
          exact ⟨hst5, hext, hpins5, ⟨.axiomInfo c :: env.consts, env.tables⟩, hpureT,
            fun _ => (hok3.push_ienv hciA3).mono hx5⟩
        · exact absurd hbad5 (by first | exact AM.Never.fail _ _ _ _ | exact AM.Never.fail_any _ _ _)
      · -- not `trustCompiler`
        have htcP : ¬ (c.name = ConLeche.trustCompilerName) :=
          fun h => hn4 (htc.mpr h)
        obtain ⟨rn, s6, g6, r6⟩ := AM.bind_ok hg4
        obtain ⟨e6, d6⟩ :=
          pinAt_run (x := ConLeche.ofReduceNatName) hok3.check.pins rfl g6
        rw [e6] at r6
        obtain ⟨bn, s7, g7, r7⟩ := AM.bind_ok r6
        obtain ⟨e7, d7⟩ :=
          pinAt_run (x := ConLeche.ofReduceBoolName) hok3.check.pins rfl g7
        rw [e7] at r7
        have hrn : (cv.name == rn) = true ↔ c.name = ConLeche.ofReduceNatName :=
          beq_handle_iff hst3.wf hnmA3 d6
        have hbn : (cv.name == bn) = true ↔ c.name = ConLeche.ofReduceBoolName :=
          beq_handle_iff hst3.wf hnmA3 d7
        rcases AM.ite_ok r7 with ⟨hy7, hg7⟩ | ⟨hn7, hg7⟩
        · -- an `ofReduce*` axiom
          have hor : c.name = ConLeche.ofReduceNatName ∨
              c.name = ConLeche.ofReduceBoolName := by
            rcases Bool.or_eq_true _ _ |>.mp hy7 with h | h
            · exact Or.inl (hrn.mp h)
            · exact Or.inr (hbn.mp h)
          obtain ⟨b8, s8, g8, r8⟩ := AM.bind_ok hg7
          obtain ⟨hst8, hx8, hc8, hp8, he8⟩ := ofReduceAxOk_run hok3 hcA3 g8
          rcases AM.ite_ok r8 with ⟨hy8, hg8⟩ | ⟨_, hbad8⟩
          · have hext : Ext s.store s8.store := hext02.trans hx8
            have hpins8 : s8.pins = s.pins := by rw [hp8, hpin02]
            have hpureR := checkDecl_axiom_ofReduce_pure (allow := s.pins.allowAxioms) (pinsP := pinsP) hnmP
              hpure2 hstdP htcP hor (he8 ▸ hy8)
            obtain ⟨rfl, rfl⟩ := AM.pure_ok hg8
            exact ⟨hst8, hext, hpins8, ⟨.axiomInfo c :: env.consts, env.tables⟩, hpureR,
              fun _ => (hok3.push_ienv hciA3).mono hx8⟩
          · exact absurd hbad8 (by first | exact AM.Never.fail _ _ _ _ | exact AM.Never.fail_any _ _ _)
        · -- neither: `propext`/`choice` decline, `sorryAx` skip, else decline
          have horP : ¬ (c.name = ConLeche.ofReduceNatName ∨
              c.name = ConLeche.ofReduceBoolName) := by
            intro h
            refine hn7 ?_
            rcases h with h | h
            · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (hrn.mpr h))
            · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (hbn.mpr h))
          obtain ⟨pe, s9, g9, r9⟩ := AM.bind_ok hg7
          obtain ⟨e9, d9⟩ :=
            pinAt_run (x := ConLeche.propextName) hok3.check.pins rfl g9
          rw [e9] at r9
          obtain ⟨ch, s10, g10, r10⟩ := AM.bind_ok r9
          obtain ⟨e10, d10⟩ :=
            pinAt_run (x := ConLeche.choiceName) hok3.check.pins rfl g10
          rw [e10] at r10
          have hpe : (cv.name == pe) = true ↔ c.name = ConLeche.propextName :=
            beq_handle_iff hst3.wf hnmA3 d9
          have hch : (cv.name == ch) = true ↔ c.name = ConLeche.choiceName :=
            beq_handle_iff hst3.wf hnmA3 d10
          rcases AM.ite_ok r10 with ⟨_, hbad10⟩ | ⟨hn10, hg10⟩
          · exact absurd hbad10 (by first | exact AM.Never.fail _ _ _ _ | exact AM.Never.fail_any _ _ _)
          · have hstdShape : ¬ (c.name = ConLeche.propextName ∨
                c.name = ConLeche.choiceName) := by
              intro h
              refine hn10 ?_
              rcases h with h | h
              · exact Bool.or_eq_true _ _ |>.mpr (Or.inl (hpe.mpr h))
              · exact Bool.or_eq_true _ _ |>.mpr (Or.inr (hch.mpr h))
            obtain ⟨rfl, env', hO, hie⟩ := checkOtherAxiom_run hok3 hcA3 hg10
            rw [hpin02] at hO
            refine ⟨hst3, hext02, hpin02, env', checkDecl_axiom_other_pure hnmP
              hpure2 hstdP htcP horP hstdShape hO, fun h => ?_⟩
            exact hie (by
              intro hsa
              simp only [ConLeche.declStoresString, hsa] at h
              exact absurd h (by decide))

