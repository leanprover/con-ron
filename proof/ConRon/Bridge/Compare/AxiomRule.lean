/-
# `ConRon.Bridge.Compare.AxiomRule` — what the axioms' check shows

Theorem 1 for the twin's `Arena/AxiomRule.lean`.  Where axioms are allowed, the twin asks after a check
phase that no constant the checker computes with depends on a non-standard axiom.  The specification is a
closure and then a test (`axiomBehind`), in no order: an accepted walk of the twin leaves a set of names
closed under what their records mention, none a non-standard axiom's (`WalkInv`), so it holds what is
reachable, and `axiomBehind` finds nothing (`axiomRule_run`).

A theorem's value is read by a function, `val`; `ValueSpec` says what it answers: `storedValue` the value
as it stands, `oleanValue` the value at a reference (`oleanValue_spec`).
-/
module

public import ConRon.Bridge.Compare.Needs
public import ConRon.Bridge.Checker.PooledOleans
public import ConRon.Arena.AxiomRule
public import ConRon.Arena.OleanJobs
public import ConLeche.Verify.AxiomRule
import ConRon.Bridge.Checker.BuiltinNames
import ConRon.Bridge.Checker.NatOpNames
import ConRon.Bridge.Checker.DivMod
import ConRon.Bridge.Checker.OfList
import ConRon.Bridge.Checker.DeclVal
import ConRon.Bridge.Checker.Readback
import ConRon.Bridge.Compare.Justify
import ConRon.Bridge.Frontend.Prepare
import ConRon.Bridge.Frontend.Olean.Value
import ConRon.Bridge.Inductives.StreamRecs
import ConRon.Bridge.Inductives.Rel
import ConRon.Bridge.Specs
import ConLeche.Verify.Driver.Oleans
import ConRon.Bridge.Frontend.Olean.Records
import ConRon.Bridge.Frontend.Olean.OtherValues

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge.Frontend

/-! ## Small facts about denoting lists -/

private theorem denoteEList_single {st : EStore} {e : EIdx} {x : Expr} (h : denoteE st e = some x) :
    Arena.Frontend.denoteEList st [e] = some [x] := by
  simp [Arena.Frontend.denoteEList, h]

private theorem denoteCIs_cons {st : EStore} {a : IConstantInfo} {as : List IConstantInfo}
    {zs : List ConstantInfo} (h : Arena.Frontend.denoteCIList st (a :: as) = some zs) :
    ∃ x xs, Arena.Frontend.denoteCI st a = some x ∧ Arena.Frontend.denoteCIList st as = some xs ∧
      zs = x :: xs := by
  simp only [Arena.Frontend.denoteCIList] at h
  split at h
  · next x xs h1 h2 => exact ⟨x, xs, h1, h2, (Option.some.inj h).symm⟩
  · exact nomatch h

private theorem denoteDeclArray_size {st : EStore} {ds : Array IDeclaration}
    {xs : Array Declaration} (h : denoteDeclArray st ds = some xs) :
    ds.size = xs.size :=
  denoteDecls_length _ _ (denoteDeclArray_iff.mp h)

private theorem denoteNList_mem {st : NStore} :
    ∀ {hs : List NIdx} {xs : List ConLeche.Name}, Arena.Frontend.denoteNList st hs = some xs →
      ∀ y ∈ xs, ∃ h ∈ hs, denoteN st h = some y
  | [], xs, h, y, hy => by
    simp only [Arena.Frontend.denoteNList, Option.some.injEq] at h
    subst h; cases hy
  | a :: hs, xs, h, y, hy => by
    simp only [Arena.Frontend.denoteNList] at h
    split at h
    · next x xs' h1 h2 =>
      obtain rfl := Option.some.inj h
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨a, List.mem_cons_self, h1⟩
      · obtain ⟨k, hk, h3⟩ := denoteNList_mem h2 y hy
        exact ⟨k, List.mem_cons_of_mem _ hk, h3⟩
    · exact nomatch h

private theorem NeedsInvT.empty (st : EStore) :
    NeedsInvT st Arena.NeedsSt.empty.seen Arena.NeedsSt.empty.acc := fun _ _ h => by
  simp [Arena.NeedsSt.empty] at h

private theorem NamesCover.of_mem {st : EStore} {hs : List NIdx} {L L' : List ConLeche.Name}
    (h : NamesCover st hs L) (hsub : ∀ m ∈ L', m ∈ L) : NamesCover st hs L' :=
  fun m hm => h m (hsub m hm)

/-! ## The names the checks read -/

/-- con-leche: ConLeche/Cached/AxiomRule.lean:31-39 certExprs — a type pin's two expressions. -/
theorem typePinExprs_run : ∀ (l : List (NIdx × EIdx)) {L : List (ConLeche.Name × Expr)}
    {out r : List EIdx} {O : List Expr} {s s' : AState}, StateOK s → PinsOK s →
    TypePinsDenote s.store l L → Arena.Frontend.denoteEList s.store out = some O →
    typePinExprs l out s = .ok (r, s') →
    ParseStep s s' ∧ Arena.Frontend.denoteEList s'.store r =
      some (O ++ L.flatMap fun p => [.const p.1 [], p.2])
  | [], [], out, r, O, s, s', hok, _, _, hO, h => by
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨ParseStep.refl hok, by simpa using hO⟩
  | [], _ :: _, _, _, _, _, _, _, _, hl, _, _ => hl.elim
  | _ :: _, [], _, _, _, _, _, _, _, hl, _, _ => hl.elim
  | p :: l, q :: L, out, r, O, s, s', hok, hp, hl, hO, h => by
    obtain ⟨h1, h2, h3⟩ := hl
    simp only [typePinExprs] at h
    replace h := AM.bind_ok h
    obtain ⟨c, s1, g1, h⟩ := h
    obtain ⟨hst, hc⟩ := constE_run hok hp h1 g1
    have hst := hst.toParse'
    have hO1 := Inductives.denoteEList_append (Inductives.denoteEList_append (denoteEList_ext hst.ext _ _ hO)
      (denoteEList_single hc)) (denoteEList_single (denote_ext h2 hst.ext))
    obtain ⟨hst2, hr⟩ := typePinExprs_run l hst.ok (hp.mono hst.ext hst.pins)
      (TypePinsDenote.mono hst.ext _ _ h3) hO1 h
    exact ⟨hst.trans hst2, by simpa using hr⟩

/-- con-leche: ConLeche/Cached/AxiomRule.lean:31-39 certExprs — **what a pin set holds for an
operation**. -/
theorem certExprs_run {ps : INatOpPinSet} {psP : NatOpPinSet} {n : NIdx} {nm : ConLeche.Name}
    {r : List EIdx} {s s' : AState} (hok : StateOK s) (hp : PinsOK s)
    (hps : PinSetDenote s.store ps psP) (hn : denoteN s.store.ns n = some nm)
    (h : Arena.certExprs ps n s = .ok (r, s')) :
    ParseStep s s' ∧
      Arena.Frontend.denoteEList s'.store r = some (ConLeche.certExprs psP nm) := by
  unfold Arena.certExprs at h
  replace h := AM.bind_ok h
  obtain ⟨dms, s1, g1, h⟩ := h
  obtain ⟨rfl, d1⟩ := natDivModNames_run hp g1
  have c1 := denoteNL_contains hok.wf d1 hn
  rw [ConLeche.certExprs]
  replace h := AM.ite_ok h
  rcases h with ⟨y, h⟩ | ⟨y, h⟩
  · replace h := AM.bind_ok h
    obtain ⟨pin, s2, g2, h⟩ := h
    obtain ⟨rfl, d2⟩ := divModDeclPin_run hok hp hps hn g2
    replace h := AM.bind_ok h
    obtain ⟨prf, s3, g3, h⟩ := h
    obtain ⟨rfl, d3⟩ := divModCertProofs_run hok hp hps hn g3
    replace h := AM.bind_ok h
    obtain ⟨tps, s4, g4, h⟩ := h
    obtain ⟨rfl, d4⟩ := divModTypePins_run hok hp hps hn g4
    obtain ⟨hst, hr⟩ := typePinExprs_run _ hok hp d4 (Inductives.denoteEList_append (denoteEList_single d2) d3) h
    rw [ite_eq_left (by rw [← c1]; exact y)]
    exact ⟨hst, by simpa using hr⟩
  rw [ite_eq_right (by rw [← c1]; exact y)]
  replace h := AM.bind_ok h
  obtain ⟨sn, s2, g2, h⟩ := h
  obtain ⟨rfl, d2⟩ := pinAt_run (x := ConLeche.stringName) hp rfl g2
  have b2 := beq_handle_iff hok.wf hn d2
  replace h := AM.ite_ok h
  rcases h with ⟨y2, h⟩ | ⟨y2, h⟩
  · obtain ⟨hst, hr⟩ := typePinExprs_run _ hok hp hps.stringTypePins
      (Inductives.denoteEList_append (denoteEList_single hps.stringPin) hps.stringProofs) h
    rw [ite_eq_left (b2.mp y2)]
    exact ⟨hst, by simpa using hr⟩
  rw [ite_eq_right (fun e => y2 (b2.mpr e))]
  replace h := AM.bind_ok h
  obtain ⟨gs, s3, g3, h⟩ := h
  obtain ⟨rfl, d3⟩ := ofListGateNames_run hp g3
  have c3 := denoteNL_contains hok.wf d3 hn
  replace h := AM.ite_ok h
  rcases h with ⟨y3, h⟩ | ⟨y3, h⟩
  · replace h := AM.bind_ok h
    obtain ⟨so, s4, g4, h⟩ := h
    obtain ⟨rfl, d4⟩ := pinAt_run (x := ConLeche.stringOfListName) hp rfl g4
    have b4 := beq_handle_iff hok.wf hn d4
    obtain ⟨hst, hr⟩ := typePinExprs_run _ hok hp (ofListTypePinsOf_denote hps b4)
      (Inductives.denoteEList_append (denoteEList_single hps.ofListPin) (ofListProofsOf_denote hps b4)) h
    rw [ite_eq_left (by rw [← c3]; exact y3)]
    exact ⟨hst, by simpa using hr⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    rw [ite_eq_right (by rw [← c3]; exact y3)]
    exact ⟨ParseStep.refl hok, rfl⟩

/-- con-leche: ConLeche/Cached/AxiomRule.lean:41-47 certFootprint — **what the check at an operation
looks up beside its pins**. -/
theorem certFootprint_run {n : NIdx} {nm : ConLeche.Name} {r : List NIdx} {s s' : AState}
    (hok : StateOK s) (hp : PinsOK s) (hn : denoteN s.store.ns n = some nm)
    (h : Arena.certFootprint n s = .ok (r, s')) :
    s' = s ∧ NamesCover s.store r (ConLeche.certFootprint nm) := by
  unfold Arena.certFootprint at h
  rw [ConLeche.certFootprint]
  replace h := AM.bind_ok h
  obtain ⟨p1, s1, g1, h⟩ := h
  obtain ⟨rfl, d1⟩ := pinAt_run (x := ConLeche.propextName) hp rfl g1
  have b1 := beq_handle_iff hok.wf hn d1
  replace h := AM.ite_ok h
  rcases h with ⟨y, h⟩ | ⟨y, h⟩
  · replace h := AM.bind_ok h
    obtain ⟨a, t1, e1, h⟩ := h
    obtain ⟨rfl, k1⟩ := pinAt_run (x := ConLeche.eqName) hp rfl e1
    replace h := AM.bind_ok h
    obtain ⟨b, t2, e2, h⟩ := h
    obtain ⟨rfl, k2⟩ := pinAt_run (x := ConLeche.iffName) hp rfl e2
    replace h := AM.bind_ok h
    obtain ⟨c, t3, e3, h⟩ := h
    obtain ⟨rfl, k3⟩ := pinAt_run (x := ConLeche.iffIntroName) hp rfl e3
    replace h := AM.bind_ok h
    obtain ⟨d, t4, e4, h⟩ := h
    obtain ⟨rfl, k4⟩ := pinAt_run (x := ConLeche.iffRecName) hp rfl e4
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    rw [ite_eq_left (b1.mp y)]
    exact ⟨rfl, .of_denoteNL ⟨k1, k2, k3, k4, trivial⟩⟩
  rw [ite_eq_right (fun e => y (b1.mpr e))]
  replace h := AM.bind_ok h
  obtain ⟨p2, s2, g2, h⟩ := h
  obtain ⟨rfl, d2⟩ := pinAt_run (x := ConLeche.choiceName) hp rfl g2
  have b2 := beq_handle_iff hok.wf hn d2
  replace h := AM.ite_ok h
  rcases h with ⟨y, h⟩ | ⟨y, h⟩
  · replace h := AM.bind_ok h
    obtain ⟨a, t1, e1, h⟩ := h
    obtain ⟨rfl, k1⟩ := pinAt_run (x := ConLeche.nonemptyName) hp rfl e1
    replace h := AM.bind_ok h
    obtain ⟨b, t2, e2, h⟩ := h
    obtain ⟨rfl, k2⟩ := pinAt_run (x := ConLeche.nonemptyIntroName) hp rfl e2
    replace h := AM.bind_ok h
    obtain ⟨c, t3, e3, h⟩ := h
    obtain ⟨rfl, k3⟩ := pinAt_run (x := ConLeche.nonemptyRecName) hp rfl e3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    rw [ite_eq_left (b2.mp y)]
    exact ⟨rfl, .of_denoteNL ⟨k1, k2, k3, trivial⟩⟩
  rw [ite_eq_right (fun e => y (b2.mpr e))]
  replace h := AM.bind_ok h
  obtain ⟨p3, s3, g3, h⟩ := h
  obtain ⟨rfl, d3⟩ := pinAt_run (x := ConLeche.quotSoundName) hp rfl g3
  have b3 := beq_handle_iff hok.wf hn d3
  replace h := AM.ite_ok h
  rcases h with ⟨y, h⟩ | ⟨y, h⟩
  · replace h := AM.bind_ok h
    obtain ⟨a, t1, e1, h⟩ := h
    obtain ⟨rfl, k1⟩ := pinAt_run (x := ConLeche.eqName) hp rfl e1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    rw [ite_eq_left (b3.mp y)]
    exact ⟨rfl, .of_denoteNL ⟨k1, trivial⟩⟩
  rw [ite_eq_right (fun e => y (b3.mpr e))]
  replace h := AM.bind_ok h
  obtain ⟨p4, s4, g4, h⟩ := h
  obtain ⟨rfl, d4⟩ := pinAt_run (x := ConLeche.trustCompilerName) hp rfl g4
  have b4 := beq_handle_iff hok.wf hn d4
  replace h := AM.ite_ok h
  rcases h with ⟨y, h⟩ | ⟨y, h⟩
  · replace h := AM.bind_ok h
    obtain ⟨a, t1, e1, h⟩ := h
    obtain ⟨rfl, k1⟩ := pinAt_run (x := ConLeche.trueName) hp rfl e1
    replace h := AM.bind_ok h
    obtain ⟨b, t2, e2, h⟩ := h
    obtain ⟨rfl, k2⟩ := pinAt_run (x := ConLeche.trueIntroName) hp rfl e2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    rw [ite_eq_left (b4.mp y)]
    exact ⟨rfl, .of_denoteNL ⟨k1, k2, trivial⟩⟩
  rw [ite_eq_right (fun e => y (b4.mpr e))]
  exact pinFootprint_run hok hp hn h

/-- con-leche: ConLeche/Cached/AxiomRule.lean:49-52 certReads — the pin sets' expressions. -/
theorem certNeeds_run {n : NIdx} {nm : ConLeche.Name} : ∀ (ps : List INatOpPinSet)
    {psP : List NatOpPinSet} {x y : Arena.NeedsSt} {s s' : AState}, StateOK s → PinsOK s →
    denoteN s.store.ns n = some nm → PinsDenote s.store ps psP →
    NeedsInvT s.store x.seen x.acc → certNeeds n ps x s = .ok (y, s') →
    ParseStep s s' ∧ TOut s'.store x y
      ((psP.flatMap (ConLeche.certExprs · nm)).flatMap Expr.needs)
  | [], [], x, y, s, s', hok, _, _, _, hx, h => by
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨ParseStep.refl hok, TOut.refl hx⟩
  | [], _ :: _, _, _, _, _, _, _, _, hl, _, _ => hl.elim
  | _ :: _, [], _, _, _, _, _, _, _, hl, _, _ => hl.elim
  | p :: ps, q :: psP, x, y, s, s', hok, hp, hn, hl, hx, h => by
    simp only [certNeeds] at h
    replace h := AM.bind_ok h
    obtain ⟨es, s1, g1, h⟩ := h
    obtain ⟨hst, hes⟩ := certExprs_run hok hp hl.1 hn g1
    have hp1 := hp.mono hst.ext hst.pins
    replace h := AM.bind_ok h
    obtain ⟨x2, s2, g2, h⟩ := h
    obtain ⟨rfl, o1⟩ := exprs_runT hst.ok hp1 es _ x (hx.mono hst.ext) hes g2
    obtain ⟨hst2, o2⟩ := certNeeds_run ps hst.ok hp1 (denoteN_ext hn hst.ext)
      (PinsDenote.mono hst.ext _ _ hl.2) o1.1 h
    refine ⟨hst.trans hst2, ?_⟩
    simpa only [List.flatMap_cons, List.flatMap_append] using (o1.mono hst2.ext).trans o2

/-- con-leche: ConLeche/Cached/AxiomRule.lean:49-52 certReads — **the names the checker reads for an
operation**, covered. -/
theorem certReads_run {n : NIdx} {nm : ConLeche.Name} {ps : List INatOpPinSet}
    {psP : List NatOpPinSet} {r : List NIdx} {s s' : AState} (hok : StateOK s) (hp : PinsOK s)
    (hn : denoteN s.store.ns n = some nm) (hps : PinsDenote s.store ps psP)
    (h : Arena.certReads ps n s = .ok (r, s')) :
    ParseStep s s' ∧ NamesCover s'.store r (ConLeche.certReads psP nm) := by
  unfold Arena.certReads at h
  replace h := AM.bind_ok h
  obtain ⟨fp, s1, g1, h⟩ := h
  obtain ⟨rfl, hfp⟩ := certFootprint_run hok hp hn g1
  replace h := AM.bind_ok h
  obtain ⟨y, s2, g2, h⟩ := h
  obtain ⟨rfl, rfl⟩ := AM.pure_ok h
  have o0 := (name_runT (x := .empty) (NeedsInvT.empty _) hn)
  have o1 := o0.trans (names_runT o0.1 hfp)
  obtain ⟨hst, o2⟩ := certNeeds_run ps hok hp hn hps o1.1 g2
  refine ⟨hst, ((o1.mono hst.ext).trans o2).2.2.of_mem fun m hm => ?_⟩
  simpa [ConLeche.certReads] using hm

/-! ## What a record mentions -/

/-- con-leche: ConLeche/Cached/AxiomRule.lean:59-61 nonStdAxiomName — con-leche's test. -/
theorem nonStdAxiomName_run {n : NIdx} {nm : ConLeche.Name} {r : Bool} {s s' : AState}
    (hok : StateOK s) (hp : PinsOK s) (hn : denoteN s.store.ns n = some nm)
    (h : Arena.nonStdAxiomName n s = .ok (r, s')) :
    s' = s ∧ r = ConLeche.nonStdAxiomName nm := by
  unfold Arena.nonStdAxiomName at h
  replace h := AM.bind_ok h
  obtain ⟨b, s1, g1, h⟩ := h
  obtain ⟨rfl, hb⟩ := builtinAxiomName_run hok hp hn g1
  rw [ConLeche.nonStdAxiomName, ← hb]
  replace h := AM.ite_ok h
  rcases h with ⟨y, h⟩ | ⟨y, h⟩
  · replace h := AM.bind_ok h
    obtain ⟨sa, s2, g2, h⟩ := h
    obtain ⟨rfl, d⟩ := pinAt_run hp pinNames_eq_sorryAxName g2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, by rw [denoteN_beqS hok.wf hn d]; simp [y]⟩
  · obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, by simp [y]⟩

/-- con-leche: ConLeche/Cached/AxiomRule.lean:68-73 NeedsSt.record — the rules. -/
theorem recordRules_runT {s : AState} (hok : StateOK s) (hp : PinsOK s) :
    ∀ (rs : List IRecRule) (Rs : List RecRule) (x : Arena.NeedsSt) {y : Arena.NeedsSt}
      {s' : AState}, NeedsInvT s.store x.seen x.acc → Arena.Frontend.denoteRules s.store rs = some Rs →
      x.recordRules rs s = .ok (y, s') →
      s' = s ∧ TOut s.store x y (Rs.flatMap fun r => r.ctor :: r.rhs.needs)
  | [], Rs, x, y, s', hx, hRs, h => by
    simp only [Arena.Frontend.denoteRules, Option.some.injEq] at hRs
    subst hRs
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, TOut.refl hx⟩
  | r :: rs, Rs, x, y, s', hx, hRs, h => by
    obtain ⟨R, Rs', hR, hRs', rfl⟩ := denoteRules_cons hRs
    obtain ⟨hc, -, hrhs, -⟩ := denoteRule_inv hR
    simp only [Arena.NeedsSt.recordRules] at h
    replace h := AM.bind_ok h
    obtain ⟨x1, s1, g1, h⟩ := h
    obtain ⟨rfl, o1⟩ := expr_runT hok hp hx hrhs g1
    have o2 := (o1.trans (name_runT o1.1 hc)).of_mem (L' := R.ctor :: R.rhs.needs) fun m hm => by
      simpa [or_comm] using hm
    obtain ⟨rfl, o3⟩ := recordRules_runT hok hp rs Rs' _ o2.1 hRs' h
    exact ⟨rfl, by simpa only [List.flatMap_cons] using o2.trans o3⟩

/-- con-leche: ConLeche/Cached/AxiomRule.lean:68-73 NeedsSt.record — **a constant of a block**. -/
theorem record_runT {s s' : AState} (hok : StateOK s) (hp : PinsOK s) {x y : Arena.NeedsSt}
    {ci : IConstantInfo} {c : ConstantInfo} (hx : NeedsInvT s.store x.seen x.acc)
    (hc : Arena.Frontend.denoteCI s.store ci = some c) (h : x.record ci s = .ok (y, s')) :
    s' = s ∧ TOut s.store x y c.reads := by
  obtain ⟨-, -, hty⟩ := denoteCV_inv (denoteCI_toConstantVal hc)
  simp only [Arena.NeedsSt.record] at h
  replace h := AM.bind_ok h
  obtain ⟨x1, s1, g1, h⟩ := h
  obtain ⟨rfl, o1⟩ := expr_runT hok hp hx hty g1
  have plain : (pure x1 : AM Arena.NeedsSt) s1 = .ok (y, s') →
      s' = s1 ∧ TOut s1.store x y (c.toConstantVal.type.needs ++ []) := fun h => by
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, by simpa using o1⟩
  cases ci with
  | recInfo v mI rP k rs =>
    obtain ⟨cv, Rs, rfl, -, hRs⟩ := denoteCI_rec_inv hc
    obtain ⟨rfl, o2⟩ := recordRules_runT hok hp rs Rs x1 o1.1 hRs h
    exact ⟨rfl, o1.trans o2⟩
  | axiomInfo v => obtain ⟨cv, rfl, -⟩ := denoteCI_axiom_inv hc; exact plain h
  | defnInfo v e hh => obtain ⟨cv, z, rfl, -, -⟩ := denoteCI_defn_inv hc; exact plain h
  | thmInfo v => obtain ⟨cv, rfl, -⟩ := denoteCI_thm_inv hc; exact plain h
  | indInfo v cap => obtain ⟨cv, d, rfl, -, -⟩ := denoteCI_ind_inv hc; exact plain h
  | ctorInfo v nP nF T => obtain ⟨cv, rfl, -⟩ := denoteCI_ctor_inv hc; exact plain h

/-- con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads — a block's constants. -/
theorem records_runT {s : AState} (hok : StateOK s) (hp : PinsOK s) :
    ∀ (cs : List IConstantInfo) (Cs : List ConstantInfo) (x : Arena.NeedsSt) {y : Arena.NeedsSt}
      {s' : AState}, NeedsInvT s.store x.seen x.acc → Arena.Frontend.denoteCIList s.store cs = some Cs →
      x.records cs s = .ok (y, s') → s' = s ∧ TOut s.store x y (Cs.flatMap ConstantInfo.reads)
  | [], Cs, x, y, s', hx, hCs, h => by
    simp only [Arena.Frontend.denoteCIList, Option.some.injEq] at hCs
    subst hCs
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, TOut.refl hx⟩
  | c :: cs, Cs, x, y, s', hx, hCs, h => by
    obtain ⟨C, Cs', hC, hCs', rfl⟩ := denoteCIs_cons hCs
    simp only [Arena.NeedsSt.records] at h
    replace h := AM.bind_ok h
    obtain ⟨x1, s1, g1, h⟩ := h
    obtain ⟨rfl, o1⟩ := record_runT hok hp hx hC g1
    obtain ⟨rfl, o2⟩ := records_runT hok hp cs Cs' _ o1.1 hCs' h
    exact ⟨rfl, by simpa only [List.flatMap_cons] using o1.trans o2⟩

/-! ## The values -/

section Walk

variable {σ : Type} (val : ValueOf σ) (st0 : EStore) (Inv : σ → Prop) (f : Expr → Expr)

/-- con-leche: ConLeche/Driver/CheckMain.lean:184-195 recordRead — **what a source of values
answers**: at a handle of `x`, one of `f x`, from a state that extends `st0`. -/
@[expose] def ValueSpec : Prop :=
  ∀ {c c' : σ} {v v' : EIdx} {x : Expr} {s s' : AState}, Inv c → Ext st0 s.store → StateOK s →
    denoteE s.store v = some x → val c v s = .ok ((c', v'), s') →
    ParseStep s s' ∧ Inv c' ∧ denoteE s'.store v' = some (f x)

variable {val st0 Inv f}

/-- con-leche: ConLeche/Cached/AxiomRule.lean:80-85 declReads — **what a record mentions**, its value
filled in, covered. -/
theorem declReads_run (hval : ValueSpec val st0 Inv f) {c c' : σ} {d : IDeclaration}
    {dP : Declaration} {r : List NIdx} {s s' : AState} (hc : Inv c) (hx : Ext st0 s.store)
    (hok : StateOK s) (hp : PinsOK s) (hd : Arena.Frontend.denoteDecl s.store d = some dP)
    (h : declReads val c d s = .ok ((c', r), s')) :
    ParseStep s s' ∧ Inv c' ∧
      NamesCover s'.store r (ConLeche.Cached.fillDecl f dP).reads := by
  have ty : ∀ {t : EIdx} {T : Expr} {r : List NIdx} {s s' : AState}, StateOK s → PinsOK s →
      denoteE s.store t = some T → declReadsType t s = .ok (r, s') →
      s' = s ∧ NamesCover s.store r T.needs := by
    intro t T r s s' hok hp ht h
    unfold declReadsType at h
    replace h := AM.bind_ok h
    obtain ⟨x, s1, g1, h⟩ := h
    obtain ⟨rfl, o⟩ := expr_runT hok hp (NeedsInvT.empty _) ht g1
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, o.2.2⟩
  have tv : ∀ {t v : EIdx} {T V : Expr} {r : List NIdx} {s s' : AState}, StateOK s → PinsOK s →
      denoteE s.store t = some T → denoteE s.store v = some V → declReadsVal t v s = .ok (r, s') →
      s' = s ∧ NamesCover s.store r (T.needs ++ V.needs) := by
    intro t v T V r s s' hok hp ht hv h
    unfold declReadsVal at h
    replace h := AM.bind_ok h
    obtain ⟨x, s1, g1, h⟩ := h
    obtain ⟨rfl, o⟩ := expr_runT hok hp (NeedsInvT.empty _) ht g1
    replace h := AM.bind_ok h
    obtain ⟨y, s2, g2, h⟩ := h
    obtain ⟨rfl, o2⟩ := expr_runT hok hp o.1 hv g2
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, (o.trans o2).2.2⟩
  cases d with
  | axiomDecl cv | quotDecl k cv =>
    simp only [Arena.Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨C, hC, rfl⟩ := hd
    simp only [declReads] at h
    replace h := AM.bind_ok h
    obtain ⟨r1, s1, g1, h⟩ := h
    obtain ⟨rfl, o⟩ := ty hok hp (denoteCV_inv hC).2.2 g1
    obtain ⟨h1, rfl⟩ := AM.pure_ok h
    cases h1
    exact ⟨ParseStep.refl hok, hc, o⟩
  | defnDecl cv v k | opaqueDecl cv v =>
    simp only [Arena.Frontend.denoteDecl] at hd
    split at hd
    · next C V hC hV =>
      obtain rfl := Option.some.inj hd
      simp only [declReads] at h
      replace h := AM.bind_ok h
      obtain ⟨r1, s1, g1, h⟩ := h
      obtain ⟨rfl, o⟩ := tv hok hp (denoteCV_inv hC).2.2 hV g1
      obtain ⟨h1, rfl⟩ := AM.pure_ok h
      cases h1
      exact ⟨ParseStep.refl hok, hc, o⟩
    · exact nomatch hd
  | thmDecl cv v =>
    simp only [Arena.Frontend.denoteDecl] at hd
    split at hd
    · next C V hC hV =>
      obtain rfl := Option.some.inj hd
      simp only [declReads] at h
      replace h := AM.bind_ok h
      obtain ⟨⟨c1, v1⟩, s1, g1, h⟩ := h
      obtain ⟨hst, hc1, hv1⟩ := hval hc hx hok hV g1
      replace h := AM.bind_ok h
      obtain ⟨r1, s2, g2, h⟩ := h
      obtain ⟨rfl, o⟩ := tv hst.ok (hp.mono hst.ext hst.pins)
        (denote_ext (denoteCV_inv hC).2.2 hst.ext) hv1 g2
      obtain ⟨h1, rfl⟩ := AM.pure_ok h
      cases h1
      exact ⟨hst, hc1, o⟩
    · exact nomatch hd
  | indDecl b nP =>
    simp only [Arena.Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨B, hB, rfl⟩ := hd
    simp only [declReads] at h
    replace h := AM.bind_ok h
    obtain ⟨x, s1, g1, h⟩ := h
    obtain ⟨rfl, o⟩ := records_runT hok hp b B _ (NeedsInvT.empty _) hB g1
    obtain ⟨h1, rfl⟩ := AM.pure_ok h
    cases h1
    exact ⟨ParseStep.refl hok, hc, o.2.2⟩

/-- con-leche: ConLeche/Cached/AxiomRule.lean:63-66 nonStdAxiom — con-leche's test. -/
theorem nonStdAxiom_run {d : IDeclaration} {dP : Declaration} {r : Bool} {s s' : AState}
    (hok : StateOK s) (hp : PinsOK s) (hd : Arena.Frontend.denoteDecl s.store d = some dP)
    (h : Arena.nonStdAxiom d s = .ok (r, s')) :
    s' = s ∧ r = ConLeche.nonStdAxiom (ConLeche.Cached.fillDecl f dP) := by
  cases d with
  | axiomDecl cv =>
    simp only [Arena.Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨C, hC, rfl⟩ := hd
    exact nonStdAxiomName_run hok hp (denoteCV_inv hC).1 h
  | quotDecl _ _ | indDecl _ _ =>
    simp only [Arena.Frontend.denoteDecl, Option.map_eq_some_iff] at hd
    obtain ⟨C, hC, rfl⟩ := hd
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h
    exact ⟨rfl, rfl⟩
  | defnDecl _ _ _ | opaqueDecl _ _ | thmDecl _ _ =>
    simp only [Arena.Frontend.denoteDecl] at hd
    split at hd
    · obtain rfl := Option.some.inj hd
      obtain ⟨rfl, rfl⟩ := AM.pure_ok h
      exact ⟨rfl, rfl⟩
    · exact nomatch hd

/-! ## The index -/

/-- con-leche: ConLeche/Cached/AxiomRule.lean:49-54 declIndex — one record's names: a name keeps the
entry it has. -/
theorem insertNames_mem (i : Nat) : ∀ (ns : List NIdx) (idx : Std.HashMap NIdx Nat) (n : NIdx),
    (∀ j, (Arena.Frontend.insertNames idx i ns)[n]? = some j →
      idx[n]? = some j ∨ idx[n]? = none ∧ j = i ∧ n ∈ ns) ∧
      ((idx[n]?.isSome = true ∨ n ∈ ns) →
        (Arena.Frontend.insertNames idx i ns)[n]?.isSome = true)
  | [], idx, n => ⟨fun j h => .inl h, fun h => h.resolve_right (by simp)⟩
  | m :: ns, idx, n => by
    obtain ⟨h1, h2⟩ := insertNames_mem i ns (if idx.contains m then idx else idx.insert m i) n
    rw [Arena.Frontend.insertNames]
    constructor
    · intro j h
      replace h := h1 j h
      by_cases hc : idx.contains m = true
      · rw [ite_eq_left hc] at h
        exact h.imp id fun h => ⟨h.1, h.2.1, List.mem_cons_of_mem _ h.2.2⟩
      · rw [ite_eq_right hc, Std.HashMap.getElem?_insert] at h
        split at h
        · next he =>
          obtain rfl := eq_of_beq he
          have hn : idx[m]? = none := by
            rw [Std.HashMap.contains_eq_isSome_getElem?] at hc; simpa using hc
          rcases h with h | h
          · exact .inr ⟨hn, (Option.some.inj h).symm, by simp⟩
          · exact nomatch h.1
        · exact h.imp id fun h => ⟨h.1, h.2.1, List.mem_cons_of_mem _ h.2.2⟩
    · intro h
      apply h2
      rcases h with h | h
      · left
        split
        · exact h
        · rw [Std.HashMap.getElem?_insert]; split <;> simp [h]
      · rcases List.mem_cons.mp h with rfl | h
        · left
          split
          · next hc => rw [Std.HashMap.contains_eq_isSome_getElem?] at hc; exact hc
          · simp
        · exact .inr h

/-- con-leche: ConLeche/Verify/Cached/AxiomRuleC.lean declIndex_spec — **the name index**: an entry is
the position of the first record that declares the name, and every declared name has one. -/
theorem nameIndex_mem (ds : Array IDeclaration) : ∀ (m k : Nat) (idx : Std.HashMap NIdx Nat),
    ds.size - k = m →
    (∀ (n : NIdx) (j : Nat), idx[n]? = some j → ∃ d : IDeclaration, ds[j]? = some d ∧ n ∈ d.names ∧
      ∀ i < j, ∀ d' : IDeclaration, ds[i]? = some d' → n ∉ d'.names) →
    (∀ (j : Nat) (d : IDeclaration), j < k → ds[j]? = some d → ∀ n ∈ d.names, idx[n]?.isSome = true) →
    (∀ (n : NIdx) (j : Nat), (Arena.Frontend.nameIndex ds idx k)[n]? = some j →
      ∃ d : IDeclaration, ds[j]? = some d ∧ n ∈ d.names ∧
        ∀ i < j, ∀ d' : IDeclaration, ds[i]? = some d' → n ∉ d'.names) ∧
      ∀ d ∈ ds, ∀ n ∈ d.names, (Arena.Frontend.nameIndex ds idx k)[n]?.isSome = true
  | 0, k, idx, hm, h1, h2 => by
    rw [Arena.Frontend.nameIndex, dite_eq_right (by omega)]
    refine ⟨h1, fun d hd n hn => ?_⟩
    obtain ⟨j, hj, rfl⟩ := Array.getElem_of_mem hd
    exact h2 j _ (by omega) (Array.getElem?_eq_getElem hj) n hn
  | m + 1, k, idx, hm, h1, h2 => by
    have hk : k < ds.size := by omega
    rw [Arena.Frontend.nameIndex, dite_eq_left hk]
    refine nameIndex_mem ds m (k + 1) _ (by omega) (fun n j h => ?_) fun j d hj hd n hn => ?_
    · rcases (insertNames_mem k _ idx n).1 j h with h | ⟨h0, rfl, h⟩
      · exact h1 n j h
      · refine ⟨_, Array.getElem?_eq_getElem hk, h, fun i hi d' hd' hn => ?_⟩
        have := h2 i d' hi hd' n hn
        rw [h0] at this; exact nomatch this
    · refine (insertNames_mem k _ idx n).2 ?_
      by_cases he : j = k
      · subst he
        rw [Array.getElem?_eq_getElem hk] at hd
        exact .inr (Option.some.inj hd ▸ hn)
      · exact .inl (h2 j d (by omega) hd n hn)

/-- con-leche: ConLeche/Kernel/AxiomRule.lean declOf — **the name index finds the declaration of a
name**: the first that declares it, whatever the values that are filled in. -/
theorem nameIndex_declOf {st : EStore} (hwf : StoreWF st) (f : Expr → Expr) {ds : Array IDeclaration}
    {dsP : Array Declaration} (hds : denoteDeclArray st ds = some dsP) {h : NIdx}
    {n : ConLeche.Name} (hh : denoteN st.ns h = some n) :
    declOf (dsP.toList.map (ConLeche.Cached.fillDecl f)) n =
      ((Arena.Frontend.nameIndex ds ∅ 0)[h]?.bind (dsP[·]?)).map (ConLeche.Cached.fillDecl f) := by
  obtain ⟨hsound, hcomplete⟩ := nameIndex_mem ds _ 0 ∅ rfl (by simp) (by simp)
  have hsz := denoteDeclArray_size hds
  -- a record declares `n` exactly if the twin's declares the handle
  have hnames : ∀ (i : Nat) (hi : i < ds.size) (hi' : i < dsP.size),
      h ∈ ds[i].names ↔ (ConLeche.Cached.fillDecl f dsP[i]).names.contains n = true := by
    intro i hi hi'
    have h1 := declNames_denote (declAt_denote hds hi)
    rw [getElem!_pos dsP i hi'] at h1
    rw [ConLeche.Driver.names_fillDecl, ← denoteNList_contains hwf _ _ h1 _ _ hh]
    exact List.elem_iff.symm
  unfold declOf
  cases hk : (Arena.Frontend.nameIndex ds ∅ 0)[h]? with
  | none =>
    refine List.find?_eq_none.mpr fun d hd hn => ?_
    obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp hd
    obtain ⟨i, hi, rfl⟩ := Array.getElem_of_mem (Array.mem_toList_iff.mp hd0)
    have hi' : i < ds.size := hsz ▸ hi
    have := hcomplete _ (Array.getElem_mem hi') h ((hnames i hi' hi).mpr hn)
    rw [hk] at this; exact nomatch this
  | some k =>
    obtain ⟨d, hd, hm, hfirst⟩ := hsound h k hk
    obtain ⟨hk', rfl⟩ := Array.getElem?_eq_some_iff.mp hd
    have hkP : k < dsP.size := hsz ▸ hk'
    rw [Option.bind_some, Array.getElem?_eq_getElem hkP, Option.map_some]
    refine List.find?_eq_some_iff_getElem.mpr ⟨(hnames k hk' hkP).mp hm, k, by simpa using hkP,
      by simp, fun j hj => ?_⟩
    have hj' : j < ds.size := by omega
    have hjP : j < dsP.size := by omega
    have := fun hc => hfirst j hj _ (Array.getElem?_eq_getElem hj') ((hnames j hj' hjP).mpr hc)
    simpa using this

/-! ## The walk -/

/-- con-leche: ConLeche/Verify/AxiomRule.lean Walked — **what the walk has read so far**, `seen`, with
`pend` still to read: every name read has its record, which is no axiom's, and what the record mentions
is read, to be read, or declared by nothing. -/
@[expose] def WalkInv (f : Expr → Expr) (st : EStore) (idx : Std.HashMap NIdx Nat)
    (dsP : Array Declaration) (seen : Std.HashMap NIdx Bool) (pend : List NIdx) : Prop :=
  ∀ n, seen.contains n = true → ∃ k dP, idx[n]? = some k ∧ dsP[k]? = some dP ∧
    ConLeche.nonStdAxiom (ConLeche.Cached.fillDecl f dP) = false ∧
    ∀ m ∈ (ConLeche.Cached.fillDecl f dP).reads, ∃ h, denoteN st.ns h = some m ∧
      (seen.contains h = true ∨ h ∈ pend ∨ idx[h]? = none)

theorem WalkInv.mono {st st' : EStore} {idx : Std.HashMap NIdx Nat} {dsP : Array Declaration}
    {seen : Std.HashMap NIdx Bool} {pend : List NIdx} (h : WalkInv f st idx dsP seen pend)
    (hx : Ext st st') : WalkInv f st' idx dsP seen pend := fun n hn =>
  have ⟨k, dP, h1, h2, h3, h4⟩ := h n hn
  ⟨k, dP, h1, h2, h3, fun m hm => have ⟨h, h5, h6⟩ := h4 m hm; ⟨h, denoteN_ext h5 hx, h6⟩⟩

/-- con-leche: ConLeche/Verify/AxiomRule.lean axiomWalk_sound — **the walk of a worklist**: it reads
everything in the list that a record declares. -/
theorem axiomWalk_run (hval : ValueSpec val st0 Inv f) {idx : Std.HashMap NIdx Nat}
    {ds : Array IDeclaration} {dsP : Array Declaration} {op : NIdx} :
    ∀ (fuel : Nat) {ns : List NIdx} {c c' : σ} {seen seen' : Std.HashMap NIdx Bool}
      {s s' : AState}, Inv c → Ext st0 s.store → StateOK s → PinsOK s →
      denoteDeclArray s.store ds = some dsP → WalkInv f s.store idx dsP seen ns →
      axiomWalk val idx ds op fuel c ns seen s = .ok ((c', seen'), s') →
      ParseStep s s' ∧ Inv c' ∧ WalkInv f s'.store idx dsP seen' [] ∧
        (∀ n, seen.contains n = true → seen'.contains n = true) ∧
        ∀ n ∈ ns, seen'.contains n = true ∨ idx[n]? = none := by
  intro fuel
  have done : ∀ {c c' : σ} {seen seen' : Std.HashMap NIdx Bool} {s s' : AState}, Inv c → StateOK s →
      WalkInv f s.store idx dsP seen [] →
      (pure (c, seen) : AM (σ × Std.HashMap NIdx Bool)) s = .ok ((c', seen'), s') →
      ParseStep s s' ∧ Inv c' ∧ WalkInv f s'.store idx dsP seen' [] ∧
        (∀ n, seen.contains n = true → seen'.contains n = true) ∧
        ∀ n ∈ ([] : List NIdx), seen'.contains n = true ∨ idx[n]? = none := by
    intro c c' seen seen' s s' hc hok hw h
    obtain ⟨h1, rfl⟩ := AM.pure_ok h
    cases h1
    exact ⟨ParseStep.refl hok, hc, hw, fun _ h => h, by simp⟩
  induction fuel with
  | zero =>
    intro ns c c' seen seen' s s' hc hx hok hp hds hw h
    cases ns with
    | nil => rw [axiomWalk] at h; exact done hc hok hw h
    | cons n ns => rw [axiomWalk] at h; exact (AM.fail_ok h).elim
  | succ fuel ih =>
    intro ns c c' seen seen' s s' hc hx hok hp hds hw h
    cases ns with
    | nil => rw [axiomWalk] at h; exact done hc hok hw h
    | cons n ns =>
    rw [axiomWalk] at h
    -- a name read before, or one nothing declares
    have skip : (seen.contains n = true ∨ idx[n]? = none) →
        axiomWalk val idx ds op fuel c ns seen s = .ok ((c', seen'), s') →
        ParseStep s s' ∧ Inv c' ∧ WalkInv f s'.store idx dsP seen' [] ∧
          (∀ m, seen.contains m = true → seen'.contains m = true) ∧
          ∀ m ∈ n :: ns, seen'.contains m = true ∨ idx[m]? = none := fun hn h => by
      have hw' : WalkInv f s.store idx dsP seen ns := fun m hm => by
        obtain ⟨k, dP, h1, h2, h3, h4⟩ := hw m hm
        refine ⟨k, dP, h1, h2, h3, fun m hm => ?_⟩
        obtain ⟨h, h5, h6⟩ := h4 m hm
        refine ⟨h, h5, ?_⟩
        rcases h6 with h6 | h6 | h6
        · exact .inl h6
        · rcases List.mem_cons.mp h6 with rfl | h6
          · exact hn.imp id .inr
          · exact .inr (.inl h6)
        · exact .inr (.inr h6)
      obtain ⟨g1, g2, g3, g4, g5⟩ := ih hc hx hok hp hds hw' h
      exact ⟨g1, g2, g3, g4, fun m hm => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hn.imp (g4 _) id
        · exact g5 m hm⟩
    replace h := AM.ite_ok h
    rcases h with ⟨y, h⟩ | ⟨y, h⟩
    · exact skip (.inl y) h
    cases hi : idx[n]? with
    | none => rw [hi] at h; exact skip (.inr hi) h
    | some k =>
    simp only [hi] at h
    cases hd : ds[k]? with
    | none => simp only [hd] at h; exact (AM.fail_ok h).elim
    | some d =>
    simp only [hd] at h
    obtain ⟨hk, rfl⟩ := Array.getElem?_eq_some_iff.mp hd
    have hdP := declAt_denote hds hk
    have hkP : k < dsP.size := denoteDeclArray_size hds ▸ hk
    rw [getElem!_pos dsP k hkP] at hdP
    replace h := AM.bind_ok h
    obtain ⟨⟨c1, rs⟩, s1, g1, h⟩ := h
    unfold axiomWalkAt at g1
    replace g1 := AM.bind_ok g1
    obtain ⟨b, s2, g2, g1⟩ := g1
    obtain ⟨rfl, hb⟩ := nonStdAxiom_run (f := f) hok hp hdP g2
    replace g1 := AM.ite_ok g1
    rcases g1 with ⟨y1, g1⟩ | ⟨y1, g1⟩
    · replace g1 := AM.bind_ok g1
      obtain ⟨_, _, -, g1⟩ := g1
      exact (AM.fail_ok g1).elim
    obtain ⟨hst, hc1, hcov⟩ := declReads_run hval hc hx hok hp hdP g1
    have hw' : WalkInv f s1.store idx dsP (seen.insert n true) (ns ++ rs) := by
      intro m hm
      rw [Std.HashMap.contains_insert] at hm
      by_cases he : n = m
      · subst he
        refine ⟨k, _, hi, Array.getElem?_eq_getElem hkP, ?_,
          fun m hm => ?_⟩
        · rw [← hb]; simpa using y1
        · obtain ⟨h, h1, h2⟩ := hcov m hm
          exact ⟨h, h2, .inr (.inl (List.mem_append_right _ h1))⟩
      · have hm : seen.contains m = true := by simpa [he] using hm
        obtain ⟨j, dP, h1, h2, h3, h4⟩ := (hw.mono hst.ext) m hm
        refine ⟨j, dP, h1, h2, h3, fun m hm => ?_⟩
        obtain ⟨h, h5, h6⟩ := h4 m hm
        refine ⟨h, h5, ?_⟩
        rcases h6 with h6 | h6 | h6
        · exact .inl (by simp [h6])
        · rcases List.mem_cons.mp h6 with rfl | h6
          · exact .inl (by simp)
          · exact .inr (.inl (List.mem_append_left _ h6))
        · exact .inr (.inr h6)
    obtain ⟨g1, g2, g3, g4, g5⟩ := ih hc1 (hx.trans hst.ext) hst.ok (hp.mono hst.ext hst.pins)
      (denoteDeclArray_ext hst.ext hds) hw' h
    refine ⟨hst.trans g1, g2, g3, fun m hm => g4 m (by simp [hm]), fun m hm => ?_⟩
    rcases List.mem_cons.mp hm with rfl | hm
    · exact .inl (g4 _ (by simp))
    · exact g5 m (List.mem_append_left _ hm)

/-- con-leche: ConLeche/Verify/AxiomRule.lean axiomRuleGo_sound — **the walks from every
operation**. -/
theorem axiomRuleGo_run (hval : ValueSpec val st0 Inv f) {idx : Std.HashMap NIdx Nat}
    {ds : Array IDeclaration} {dsP : Array Declaration} {ps : List INatOpPinSet}
    {psP : List NatOpPinSet} : ∀ {ops : List NIdx} {opsP : List ConLeche.Name} {c : σ}
      {seen : Std.HashMap NIdx Bool} {s s' : AState}, Inv c → Ext st0 s.store → StateOK s →
      PinsOK s → denoteNL s.store ops opsP → PinsDenote s.store ps psP →
      denoteDeclArray s.store ds = some dsP → WalkInv f s.store idx dsP seen [] →
      axiomRuleGo val idx ps ds ops c seen s = .ok ((), s') →
      ParseStep s s' ∧ ∃ seen', WalkInv f s'.store idx dsP seen' [] ∧
        (∀ n, seen.contains n = true → seen'.contains n = true) ∧
        ∀ m ∈ opsP.flatMap (ConLeche.certReads psP), ∃ h, denoteN s'.store.ns h = some m ∧
          (seen'.contains h = true ∨ idx[h]? = none)
  | [], [], c, seen, s, s', _, _, hok, _, _, _, _, hw, h => by
    obtain ⟨-, rfl⟩ := AM.pure_ok h
    exact ⟨ParseStep.refl hok, seen, hw, fun _ h => h, by simp⟩
  | [], _ :: _, _, _, _, _, _, _, _, _, hl, _, _, _, _ => hl.elim
  | _ :: _, [], _, _, _, _, _, _, _, _, hl, _, _, _, _ => hl.elim
  | op :: ops, o :: opsP, c, seen, s, s', hc, hx, hok, hp, hl, hps, hds, hw, h => by
    simp only [axiomRuleGo] at h
    replace h := AM.bind_ok h
    obtain ⟨ns, s1, g1, h⟩ := h
    obtain ⟨hst, hcov⟩ := certReads_run hok hp hl.1 hps g1
    have hp1 := hp.mono hst.ext hst.pins
    replace h := AM.bind_ok h
    obtain ⟨⟨c1, seen1⟩, s2, g2, h⟩ := h
    obtain ⟨hst2, hc1, hw1, hg, hr⟩ := axiomWalk_run hval _ hc (hx.trans hst.ext) hst.ok hp1
      (denoteDeclArray_ext hst.ext hds) (fun n hn => by
        obtain ⟨k, dP, h1, h2, h3, h4⟩ := (hw.mono hst.ext) n hn
        exact ⟨k, dP, h1, h2, h3, fun m hm => have ⟨h, h5, h6⟩ := h4 m hm
          ⟨h, h5, h6.imp id (·.elim (by simp) .inr)⟩⟩) g2
    have hx2 := hst.ext.trans hst2.ext
    obtain ⟨hst3, seen2, hw2, hg2, hr2⟩ := axiomRuleGo_run hval hc1 (hx.trans hx2) hst2.ok
      (hp1.mono hst2.ext hst2.pins) (denoteNL_ext hx2 _ _ hl.2) (PinsDenote.mono hx2 _ _ hps)
      (denoteDeclArray_ext hx2 hds) hw1 h
    refine ⟨(hst.trans hst2).trans hst3, seen2, hw2, fun n hn => hg2 n (hg n hn), fun m hm => ?_⟩
    rw [List.flatMap_cons] at hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨h, h1, h2⟩ := hcov m hm
      exact ⟨h, denoteN_ext h2 (hst2.ext.trans hst3.ext), (hr h h1).imp (hg2 h) id⟩
    · exact hr2 m hm

/-- con-leche: ConLeche/Kernel/AxiomRule.lean axiomBehind — **THEOREM 1 for the axioms' check**: the
state moves as a read moves it, and where axioms are allowed, the specification finds no axiom behind
what the checker computes with, in the records with their values filled in by `f`. -/
theorem axiomRule_run (hval : ValueSpec val st0 Inv f) {ds : Array IDeclaration}
    {dsP : List Declaration} {ps : List INatOpPinSet} {psP : List NatOpPinSet} {c : σ}
    {allow : Bool} {s s' : AState} (hc : Inv c) (hx : Ext st0 s.store) (hok : StateOK s)
    (hoff : s.store.scratchOn = false) (hp : PinsOK s) (hps : PinsDenote s.store ps psP)
    (hds : denoteDecls s.store ds.toList = some dsP)
    (h : Arena.axiomRule val c allow ps ds s = .ok ((), s')) :
    ParseStep s s' ∧ (allow = true →
      axiomBehind psP (dsP.map (ConLeche.Cached.fillDecl f)) = none) := by
  cases allow with
  | false =>
    obtain ⟨-, rfl⟩ := AM.pure_ok h
    exact ⟨ParseStep.refl hok, fun h => nomatch h⟩
  | true =>
  obtain ⟨dsP, rfl⟩ : ∃ a : Array Declaration, a.toList = dsP := ⟨dsP.toArray, rfl⟩
  replace hds := denoteDeclArray_iff.mpr hds
  simp only [Arena.axiomRule, ↓reduceIte] at h
  replace h := AM.bind_ok h
  obtain ⟨ops, s1, g1, h⟩ := h
  obtain ⟨hst, hops⟩ := builtinNames_run hok hoff hp g1
  obtain ⟨hst2, seen, hw, -, hr⟩ := axiomRuleGo_run hval hc (hx.trans hst.ext) hst.ok
    (hp.mono hst.ext hst.pins) hops (PinsDenote.mono hst.ext _ _ hps)
    (denoteDeclArray_ext hst.ext hds) (fun n hn => by simp at hn) h
  have hds' := denoteDeclArray_ext (hst.ext.trans hst2.ext) hds
  have hdecl := fun {h : NIdx} {n} (hh : denoteN s'.store.ns h = some n) =>
    nameIndex_declOf hst2.ok.wf f hds' hh
  refine ⟨hst.trans hst2, fun _ => ConLeche.Verify.axiomBehind_eq_none.mpr fun n hn d hd => ?_⟩
  -- what is reachable was read, or nothing declares it
  have hT := hn.closed (T := fun m => (∃ h, seen.contains h = true ∧ denoteN s'.store.ns h = some m) ∨
      declOf (dsP.toList.map (ConLeche.Cached.fillDecl f)) m = none)
    (fun m hm => ?_) fun m hm k hk => ?_
  · obtain ⟨h, hs, hh⟩ := hT.resolve_right (by rw [hd]; exact nofun)
    obtain ⟨k, dP, k1, k2, k3, -⟩ := hw h hs
    rw [hdecl hh, k1, Option.bind_some, k2, Option.map_some] at hd
    exact Option.some.inj hd ▸ k3
  · obtain ⟨h, h1, h2⟩ := hr m hm
    exact h2.imp (fun h2 => ⟨h, h2, h1⟩) fun h2 => by rw [hdecl h1, h2]; rfl
  · unfold declReadsOf at hk
    rcases hm with ⟨h, hs, hh⟩ | hm
    · obtain ⟨j, dP, k1, k2, -, k4⟩ := hw h hs
      rw [hdecl hh, k1, Option.bind_some, k2, Option.map_some] at hk
      obtain ⟨h', h5, h6⟩ := k4 k hk
      rcases h6 with h6 | h6 | h6
      · exact .inl ⟨h', h6, h5⟩
      · simp at h6
      · exact .inr (by rw [hdecl h5, h6]; rfl)
    · rw [hm] at hk; exact nomatch hk

end Walk

/-- con-leche: ConLeche/Cached/AxiomRule.lean:137-145 axiomRule — a run that allows no axioms is not
asked. -/
theorem axiomRule_off {σ : Type} {val : ValueOf σ} {c : σ} {cfg : ConLeche.Cached.Config}
    (h : cfg.allowAxioms = false) {ps : List INatOpPinSet} {ds : Array IDeclaration} {s : AState} :
    Arena.axiomRule val c cfg.allowAxioms ps ds s = .ok ((), s) := by
  rw [h]; rfl

/-- con-leche: ConLeche/Cached/AxiomRule.lean:137-145 axiomRule — `axiomRule_off`, from an accept. -/
theorem axiomRule_off_eq {σ : Type} {val : ValueOf σ} {c : σ} {cfg : ConLeche.Cached.Config}
    (hcfg : cfg.allowAxioms = false) {ps : List INatOpPinSet} {ds : Array IDeclaration} {s s' : AState}
    (h : Arena.axiomRule val c cfg.allowAxioms ps ds s = .ok ((), s')) : s' = s := by
  rw [axiomRule_off hcfg] at h
  cases h; rfl

/-- con-leche: ConLeche/Verify/Cached/Fill.lean:22 fillDecl — a stream's records hold their values. -/
theorem fillDecl_id : ConLeche.Cached.fillDecl id = id :=
  funext fun d => by cases d <;> rfl

/-! ## The two sources -/

/-- con-leche: ConLeche/Cached/AxiomRule.lean:137-145 axiomRule — a stream's values stand in their
records. -/
theorem storedValue_spec (st0 : EStore) : ValueSpec storedValue st0 (fun _ => True) id := by
  intro c c' v v' x s s' _ _ hok hv h
  obtain ⟨h1, rfl⟩ := AM.pure_ok h
  cases h1
  exact ⟨ParseStep.refl hok, trivial, hv⟩

/-- con-leche: ConLeche/Driver/CheckMain.lean:184-195 recordRead — **an `.olean` run's values are the
files'**, at the references the records hold. -/
theorem oleanValue_spec {F : FS} {pk : ConRon.Arena.Frontend.Olean.OleanPins}
    {sp : ConLeche.Frontend.Olean.Roots} {values : Array ConRon.Arena.Frontend.Olean.ModRef}
    {valuesP : Array ConLeche.Frontend.Olean.ModRef} (hsp : sp.bare = sp) {st0 : EStore}
    (hnu : Olean.NullsRel st0 pk) (hv : Olean.ValuesRel sp F st0 values valuesP) :
    ValueSpec (oleanValue (Olean.modelFs F) pk sp values) st0 (Olean.CacheOK sp F valuesP)
      (fillRef (valueOf sp F valuesP)) := by
  intro c c' v v' x s s' hc hx hok hvx h
  unfold oleanValue at h
  replace h := AM.bind_ok h
  obtain ⟨t, s1, g1, h⟩ := h
  obtain ⟨rfl, rfl⟩ := AM.get_ok g1
  have hcode := refTest_iff hok.wf hvx
  cases hn : ConRon.Arena.Frontend.Olean.valueCode s1.store v with
  | none =>
    simp only [hn] at h
    obtain ⟨h1, rfl⟩ := AM.pure_ok h
    cases h1
    refine ⟨ParseStep.refl hok, hc, ?_⟩
    cases x with
    | bvar code => exact nomatch hn.symm.trans ((hcode code).mpr rfl)
    | _ => exact hvx
  | some code =>
    simp only [hn] at h
    replace h := AM.bind_ok h
    obtain ⟨⟨c1, y⟩, s2, g2, h⟩ := h
    rcases y with e | w
    · exact (AM.fail_ok h).elim
    obtain ⟨hst, hc1, z, hz, hat⟩ := Olean.readValue_run hsp hok (hnu.ext hx) (Olean.ValuesRel.ext hv hx) hc g2
    obtain ⟨h1, rfl⟩ := AM.pure_ok h
    cases h1
    refine ⟨hst, hc1, ?_⟩
    obtain rfl := (hcode code).mp hn
    rw [fillRef, valueOf_eq hat]; exact hz

end ConRon.Bridge
