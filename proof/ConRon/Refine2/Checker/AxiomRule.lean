/-
# `ConRon.Refine2.Checker.AxiomRule` — Theorem 2 for the axioms' check

`arena::axiom_rule` against `Arena/AxiomRule.lean` (con-leche's `Cached/AxiomRule.lean`): what the
checker reads for a name it knows (`cert_reads`), what a record mentions (`decl_reads`), and the
walk from the one through the other (`axiom_walk`, `axiom_rule`).  Up to the walk's step the two
sides are in lockstep, errors included.  The walk and the whole check, whose error names a record's
position, are proved for an accept, as every function with a position is.  Where a theorem's value
is, is a parameter on both sides (`ValueSource`, `ValueOf`), related by `ValueRel`.
-/
import ConRon.Refine2.Checker.BuiltinNames
import ConRon.Refine2.Checker.Justify
import ConRon.Refine2.Checker.LitCerts
import ConRon.Refine2.Frontend.NatOpGround
import ConRon.Arena.AxiomRule

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2

open ConRon.Arena

/-! ## What a pin set holds for a name -/

open Lockstep in
/-- `type_pin_exprs` ⊑ `typePinExprs`, from the cursor on. -/
@[lockstep] theorem type_pin_exprs_ls {pers}
    (l : alloc.vec.Vec (arena.handle.NIdx × arena.handle.EIdx)) (i : Std.Usize) :
    ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st)
      (out : alloc.vec.Vec arena.handle.EIdx),
      LS pers (fun a b => b = absEIdxL a) (arena.axiom_rule.type_pin_exprs pers st l i out) lst
        (typePinExprs ((l.val.drop i.val).map fun q => (absNIdx q.1, absEIdx q.2))
          (absEIdxL out)) := by
  refine cursor_induction (fun i : Std.Usize => i.val) l.val.length
    (fun i (_ : Unit) => ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st)
      (out : alloc.vec.Vec arena.handle.EIdx),
      LS pers (fun a b => b = absEIdxL a) (arena.axiom_rule.type_pin_exprs pers st l i out) lst
        (typePinExprs ((l.val.drop i.val).map fun q => (absNIdx q.1, absEIdx q.2))
          (absEIdxL out))) ?_ ?_ i ()
  · intro i _ hn st lst hrel hinv out
    rw [arena.axiom_rule.type_pin_exprs.eq_def,
      ite_eq_left (show i ≥ alloc.vec.Vec.len l by scalar_tac),
      List.drop_eq_nil_of_le hn, List.map_nil, typePinExprs]
    exact LS.pure rfl hrel hinv
  · intro i _ hlt ih st lst hrel hinv out
    have ih' : ∀ j : Std.Usize, j.val = i.val + 1 → ∀ {st lst} (_hrel : AStateRel₀ pers st lst)
        (_hinv : AStateInv pers st) (out : alloc.vec.Vec arena.handle.EIdx),
        LS pers (fun a b => b = absEIdxL a) (arena.axiom_rule.type_pin_exprs pers st l j out) lst
          (typePinExprs ((l.val.drop j.val).map fun q => (absNIdx q.1, absEIdx q.2))
            (absEIdxL out)) :=
      fun j hj => ih j () hj
    clear ih
    rw [arena.axiom_rule.type_pin_exprs.eq_def,
      ite_eq_right (show ¬ i ≥ alloc.vec.Vec.len l by scalar_tac),
      List.drop_eq_getElem_cons hlt, List.map_cons, typePinExprs]
    lockstep

open Lockstep in
/-- `eidx_append` is `++`, from the cursor to the end. -/
@[lockstep] theorem eidx_append_spec (acc es : alloc.vec.Vec arena.handle.EIdx)
    (i stop : Std.Usize) (hstop : stop.val = es.val.length) :
    LSP (arena.axiom_rule.eidx_append acc es i stop)
      (fun r => absEIdxL r = absEIdxL acc ++ (es.val.drop i.val).map absEIdx) := by
  revert acc
  refine cursor_induction (fun i : Std.Usize => i.val) es.val.length
    (fun i (_ : Unit) => ∀ acc, LSP (arena.axiom_rule.eidx_append acc es i stop)
      (fun r => absEIdxL r = absEIdxL acc ++ (es.val.drop i.val).map absEIdx)) ?_ ?_ i ()
  · intro i _ hn acc r h
    rw [arena.axiom_rule.eidx_append.eq_def,
      ite_eq_left (show i ≥ stop by scalar_tac)] at h
    cases Result.ok_injective h
    simp [List.drop_eq_nil_of_le hn]
  · intro i _ hlt ih acc r h
    rw [arena.axiom_rule.eidx_append.eq_def, ite_eq_right (show ¬ i ≥ stop by scalar_tac),
      ite_eq_right (show ¬ i ≥ alloc.vec.Vec.len es by scalar_tac)] at h
    obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨x1, hx1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨acc1, ha, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨j, hj, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hjv : j.val = i.val + 1 := ConRon.Refine.Nat.uadd_val hj
    have hxv := vec_index_some hx
    have hxe : es.val[i.val] = x := (List.getElem?_eq_some_iff.mp hxv).2
    rw [ih j () hjv acc1 r h, List.drop_eq_getElem_cons hlt, hxe, hjv]
    simp [absEIdxL, ConRon.Refine.vec_push_val ha, dup2_eidx _ _ hx1]

open Lockstep in
/-- `pin_exprs`: a pin, its certificates and its type pins, as the twin lists them. -/
@[lockstep] theorem pin_exprs_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (pin : arena.handle.EIdx)
    (proofs : alloc.vec.Vec arena.handle.EIdx)
    (tps : alloc.vec.Vec (arena.handle.NIdx × arena.handle.EIdx)) :
    LS pers (fun a b => b = absEIdxL a) (arena.axiom_rule.pin_exprs pers st pin proofs tps) lst
      (typePinExprs (absTypePinsI tps) ([absEIdx pin] ++ absEIdxL proofs)) := by
  rw [arena.axiom_rule.pin_exprs]
  intro o st' h
  obtain ⟨p1, hp1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨out, hout, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have e := eidx_append_spec out proofs 0#usize _ (by simp [alloc.vec.Vec.len]) _ hout1
  have := type_pin_exprs_ls tps 0#usize hrel hinv out1 o st' h
  rw [e] at this
  simpa [absTypePinsI, absEIdxL, ConRon.Refine.vec_push_val hout, dup2_eidx _ _ hp1] using this

/-- `certExprs`'s arms past the division family, as a twin of their own. -/
def certExprsLits (ps : INatOpPinSet) (op : NIdx) : AM (List EIdx) := do
  if op == (← pinString) then
    typePinExprs ps.stringTypePins ([ps.stringPin] ++ ps.stringProofs)
  else if (← ofListGateNames).contains op then
    let b := op == (← pinStringOfList)
    typePinExprs (ofListTypePinsOf ps b) ([ps.ofListPin] ++ ofListProofsOf ps b)
  else pure []

theorem certExprs_split (ps : INatOpPinSet) (op : NIdx) :
    certExprs ps op = (do
      if (← natDivModNames).contains op then
        let pin ← divModDeclPin ps op
        let proofs ← divModCertProofs ps op
        let tps ← divModTypePins ps op
        typePinExprs tps ([pin] ++ proofs)
      else certExprsLits ps op) := rfl

open Lockstep in
/-- `cert_exprs_lits` ⊑ `certExprsLits`. -/
@[lockstep] theorem cert_exprs_lits_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (ps : arena.nat_op_pin_set.INatOpPinSet) (op : arena.handle.NIdx) :
    LS pers (fun a b => b = absEIdxL a) (arena.axiom_rule.cert_exprs_lits pers st ps op) lst
      (certExprsLits (absINatOpPinSet ps) (absNIdx op)) := by
  rw [arena.axiom_rule.cert_exprs_lits, certExprsLits]
  lockstep

open Lockstep in
/-- `cert_exprs` ⊑ `certExprs`. -/
@[lockstep] theorem cert_exprs_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (ps : arena.nat_op_pin_set.INatOpPinSet) (op : arena.handle.NIdx) :
    LS pers (fun a b => b = absEIdxL a) (arena.axiom_rule.cert_exprs pers st ps op) lst
      (certExprs (absINatOpPinSet ps) (absNIdx op)) := by
  rw [arena.axiom_rule.cert_exprs, certExprs_split]
  lockstep

/-! ## What the check at a name looks up -/

/-- `certFootprint`'s arms, as twins of their own. -/
def certFootprintPropext : AM (List NIdx) := do
  let a ← pinEq
  let b ← iffName
  let c ← iffIntroName
  let d ← iffRecName
  pure [a, b, c, d]

def certFootprintChoice : AM (List NIdx) := do
  let a ← nonemptyName
  let b ← nonemptyIntroName
  let c ← nonemptyRecName
  pure [a, b, c]

def certFootprintRest (op : NIdx) : AM (List NIdx) := do
  if op == (← pinQuotSound) then
    let a ← pinEq
    pure [a]
  else if op == (← trustCompilerName) then
    let a ← trueName
    let b ← trueIntroName
    pure [a, b]
  else pinFootprint op

theorem certFootprint_split (op : NIdx) :
    certFootprint op = (do
      if op == (← propextName) then certFootprintPropext
      else if op == (← choiceName) then certFootprintChoice
      else certFootprintRest op) := rfl

open Lockstep in
@[lockstep] theorem cert_footprint_propext_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.axiom_rule.cert_footprint_propext st) lst
      certFootprintPropext := by
  rw [arena.axiom_rule.cert_footprint_propext, certFootprintPropext]
  lockstep

open Lockstep in
@[lockstep] theorem cert_footprint_choice_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.axiom_rule.cert_footprint_choice st) lst
      certFootprintChoice := by
  rw [arena.axiom_rule.cert_footprint_choice, certFootprintChoice]
  lockstep

open Lockstep in
@[lockstep] theorem cert_footprint_rest_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (op : arena.handle.NIdx) :
    LS pers (fun a b => b = absNIdxList a) (arena.axiom_rule.cert_footprint_rest st op) lst
      (certFootprintRest (absNIdx op)) := by
  rw [arena.axiom_rule.cert_footprint_rest, certFootprintRest]
  lockstep

open Lockstep in
/-- `cert_footprint` ⊑ `certFootprint`. -/
@[lockstep] theorem cert_footprint_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (op : arena.handle.NIdx) :
    LS pers (fun a b => b = absNIdxList a) (arena.axiom_rule.cert_footprint st op) lst
      (certFootprint (absNIdx op)) := by
  rw [arena.axiom_rule.cert_footprint, certFootprint_split]
  lockstep

/-! ## What the checker reads for a name -/

open Lockstep in
/-- `cert_needs` ⊑ `certNeeds`, from the cursor on. -/
@[lockstep] theorem cert_needs_ls {pers}
    (pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet) (op : arena.handle.NIdx)
    (i : Std.Usize) :
    ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st)
      {x : arena.needs.NeedsSt} {y : NeedsSt} (_hm : NSRel x y),
      LS pers NSRel (arena.axiom_rule.cert_needs pers st pins op i x) lst
        (certNeeds (absNIdx op) ((pins.val.drop i.val).map absINatOpPinSet) y) := by
  refine cursor_induction (fun i : Std.Usize => i.val) pins.val.length
    (fun i (_ : Unit) => ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st)
      {x : arena.needs.NeedsSt} {y : NeedsSt} (_hm : NSRel x y),
      LS pers NSRel (arena.axiom_rule.cert_needs pers st pins op i x) lst
        (certNeeds (absNIdx op) ((pins.val.drop i.val).map absINatOpPinSet) y)) ?_ ?_ i ()
  · intro i _ hn st lst hrel hinv x y hm
    rw [arena.axiom_rule.cert_needs.eq_def,
      ite_eq_left (show i ≥ alloc.vec.Vec.len pins by scalar_tac),
      List.drop_eq_nil_of_le hn, List.map_nil, certNeeds]
    exact LS.pure hm hrel hinv
  · intro i _ hlt ih st lst hrel hinv x y hm
    have ih' : ∀ j : Std.Usize, j.val = i.val + 1 → ∀ {st lst} (_hrel : AStateRel₀ pers st lst)
        (_hinv : AStateInv pers st) {x : arena.needs.NeedsSt} {y : NeedsSt} (_hm : NSRel x y),
        LS pers NSRel (arena.axiom_rule.cert_needs pers st pins op j x) lst
          (certNeeds (absNIdx op) ((pins.val.drop j.val).map absINatOpPinSet) y) :=
      fun j hj => ih j () hj
    clear ih
    rw [arena.axiom_rule.cert_needs.eq_def,
      ite_eq_right (show ¬ i ≥ alloc.vec.Vec.len pins by scalar_tac),
      List.drop_eq_getElem_cons hlt, List.map_cons, certNeeds]
    lockstep

open Lockstep in
/-- `cert_reads` ⊑ `certReads`. -/
@[lockstep] theorem cert_reads_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet)
    (op : arena.handle.NIdx) :
    LS pers (fun a b => b = absNIdxList a) (arena.axiom_rule.cert_reads pers st pins op) lst
      (certReads (absINatOpPinSetL pins) (absNIdx op)) := by
  rw [arena.axiom_rule.cert_reads, certReads]
  lockstep
  exact LS.pure (NSRel.acc ‹_›) ‹_› ‹_›

/-! ## What a record mentions -/

open Lockstep in
/-- `non_std_axiom_name` ⊑ `nonStdAxiomName`. -/
@[lockstep] theorem non_std_axiom_name_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (n : arena.handle.NIdx) :
    LS pers (fun a b => b = a) (arena.axiom_rule.non_std_axiom_name st n) lst
      (nonStdAxiomName (absNIdx n)) := by
  rw [arena.axiom_rule.non_std_axiom_name, nonStdAxiomName]
  lockstep

open Lockstep in
/-- `non_std_axiom` ⊑ `nonStdAxiom`. -/
@[lockstep] theorem non_std_axiom_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (d : arena.env.IDeclaration) :
    LS pers (fun a b => b = a) (arena.axiom_rule.non_std_axiom st d) lst
      (nonStdAxiom (absIDeclaration d)) := by
  cases d <;> simp only [arena.axiom_rule.non_std_axiom, nonStdAxiom, absIDeclaration] <;> lockstep

open Lockstep in
/-- `record_rules` ⊑ `NeedsSt.recordRules`, from the cursor on. -/
@[lockstep] theorem record_rules_ls {pers} (rs : alloc.vec.Vec arena.env.IRecRule) (i : Std.Usize) :
    ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st)
      {x : arena.needs.NeedsSt} {y : NeedsSt} (_hm : NSRel x y),
      LS pers NSRel (arena.axiom_rule.record_rules pers st x rs i) lst
        (y.recordRules ((rs.val.drop i.val).map absIRecRule)) := by
  refine cursor_induction (fun i : Std.Usize => i.val) rs.val.length
    (fun i (_ : Unit) => ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st)
      {x : arena.needs.NeedsSt} {y : NeedsSt} (_hm : NSRel x y),
      LS pers NSRel (arena.axiom_rule.record_rules pers st x rs i) lst
        (y.recordRules ((rs.val.drop i.val).map absIRecRule))) ?_ ?_ i ()
  · intro i _ hn st lst hrel hinv x y hm
    rw [arena.axiom_rule.record_rules.eq_def,
      ite_eq_left (show i ≥ alloc.vec.Vec.len rs by scalar_tac),
      List.drop_eq_nil_of_le hn, List.map_nil, NeedsSt.recordRules]
    exact LS.pure hm hrel hinv
  · intro i _ hlt ih st lst hrel hinv x y hm
    have ih' : ∀ j : Std.Usize, j.val = i.val + 1 → ∀ {st lst} (_hrel : AStateRel₀ pers st lst)
        (_hinv : AStateInv pers st) {x : arena.needs.NeedsSt} {y : NeedsSt} (_hm : NSRel x y),
        LS pers NSRel (arena.axiom_rule.record_rules pers st x rs j) lst
          (y.recordRules ((rs.val.drop j.val).map absIRecRule)) :=
      fun j hj => ih j () hj
    clear ih
    rw [arena.axiom_rule.record_rules.eq_def,
      ite_eq_right (show ¬ i ≥ alloc.vec.Vec.len rs by scalar_tac),
      List.drop_eq_getElem_cons hlt, List.map_cons, NeedsSt.recordRules]
    lockstep

open Lockstep in
/-- `record_const` ⊑ `NeedsSt.record`. -/
@[lockstep] theorem record_const_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) {x : arena.needs.NeedsSt} {y : NeedsSt} (hm : NSRel x y)
    (ci : arena.env.IConstantInfo) :
    LS pers NSRel (arena.axiom_rule.record_const pers st x ci) lst
      (y.record (absIConstantInfo ci)) := by
  rw [arena.axiom_rule.record_const, NeedsSt.record]
  cases ci <;> simp only [absIConstantInfo] <;> lockstep

open Lockstep in
/-- `record_consts` ⊑ `NeedsSt.records`, from the cursor on. -/
@[lockstep] theorem record_consts_ls {pers} (b : alloc.vec.Vec arena.env.IConstantInfo)
    (i : Std.Usize) :
    ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st)
      {x : arena.needs.NeedsSt} {y : NeedsSt} (_hm : NSRel x y),
      LS pers NSRel (arena.axiom_rule.record_consts pers st x b i) lst
        (y.records ((b.val.drop i.val).map absIConstantInfo)) := by
  refine cursor_induction (fun i : Std.Usize => i.val) b.val.length
    (fun i (_ : Unit) => ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st)
      {x : arena.needs.NeedsSt} {y : NeedsSt} (_hm : NSRel x y),
      LS pers NSRel (arena.axiom_rule.record_consts pers st x b i) lst
        (y.records ((b.val.drop i.val).map absIConstantInfo))) ?_ ?_ i ()
  · intro i _ hn st lst hrel hinv x y hm
    rw [arena.axiom_rule.record_consts.eq_def,
      ite_eq_left (show i ≥ alloc.vec.Vec.len b by scalar_tac),
      List.drop_eq_nil_of_le hn, List.map_nil, NeedsSt.records]
    exact LS.pure hm hrel hinv
  · intro i _ hlt ih st lst hrel hinv x y hm
    have ih' : ∀ j : Std.Usize, j.val = i.val + 1 → ∀ {st lst} (_hrel : AStateRel₀ pers st lst)
        (_hinv : AStateInv pers st) {x : arena.needs.NeedsSt} {y : NeedsSt} (_hm : NSRel x y),
        LS pers NSRel (arena.axiom_rule.record_consts pers st x b j) lst
          (y.records ((b.val.drop j.val).map absIConstantInfo)) :=
      fun j hj => ih j () hj
    clear ih
    rw [arena.axiom_rule.record_consts.eq_def,
      ite_eq_right (show ¬ i ≥ alloc.vec.Vec.len b by scalar_tac),
      List.drop_eq_getElem_cons hlt, List.map_cons, NeedsSt.records]
    lockstep

open Lockstep in
/-- `decl_reads_val` ⊑ `declReadsVal`. -/
@[lockstep] theorem decl_reads_val_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (ty v : arena.handle.EIdx) :
    LS pers (fun a b => b = absNIdxList a) (arena.axiom_rule.decl_reads_val pers st ty v) lst
      (declReadsVal (absEIdx ty) (absEIdx v)) := by
  rw [arena.axiom_rule.decl_reads_val, declReadsVal]
  lockstep
  exact LS.pure (NSRel.acc ‹_›) ‹_› ‹_›

open Lockstep in
/-- `decl_reads_type` ⊑ `declReadsType`. -/
@[lockstep] theorem decl_reads_type_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (ty : arena.handle.EIdx) :
    LS pers (fun a b => b = absNIdxList a) (arena.axiom_rule.decl_reads_type pers st ty) lst
      (declReadsType (absEIdx ty)) := by
  rw [arena.axiom_rule.decl_reads_type, declReadsType]
  lockstep
  exact LS.pure (NSRel.acc ‹_›) ‹_› ‹_›

/-! ## The walk -/

/-- **Where a theorem's value is, related**: an accepted read of the Rust's `ValueSource` is the
twin's `val`, from related sources, which stay related. -/
def ValueRel {V σ : Type} (inst : arena.axiom_rule.ValueSource V) (val : ValueOf σ)
    (Src : V → σ → Prop) (pers : arena.store.PersTier) : Prop :=
  ∀ {src src' c st st' lst v v'}, Src src c → AStateRel₀ pers st lst → AStateInv pers st →
    inst.value src pers st v = ok (.Ok v', src', st') →
    ∃ c' lst', (val c (absEIdx v)).run lst = .ok ((c', absEIdx v'), lst') ∧ Src src' c' ∧
      AStateRel₀ pers st' lst' ∧ AStateInv pers st'

/-- **The stream's source**: every value as the record holds it. -/
theorem stored_value_rel {pers : arena.store.PersTier} :
    ValueRel arena.axiom_rule.StoredValues.Insts.Con_ron_coreArenaAxiom_ruleValueSource storedValue
      (fun _ _ => True) pers := by
  intro src src' c st st' lst v v' _ hrel hinv h
  simp only [arena.axiom_rule.StoredValues.Insts.Con_ron_coreArenaAxiom_ruleValueSource.value] at h
  obtain ⟨v1, hv1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
  obtain ⟨-, rfl⟩ := Prod.mk.inj h2
  cases h1
  exact ⟨c, lst, by rw [Lockstep.dup2_eidx _ _ hv1]; rfl, trivial, hrel, hinv⟩

section Walk

variable {V σ : Type} {inst : arena.axiom_rule.ValueSource V} {val : ValueOf σ}
  {Src : V → σ → Prop} {pers : arena.store.PersTier}

/-- **`decl_reads`'s accept is `declReads`'s.** -/
theorem decl_reads_refines (hval : ValueRel inst val Src pers) {src src' : V} {c : σ}
    {st st' : arena.monad.AState} {lst : AState} {d : arena.env.IDeclaration}
    {rs : alloc.vec.Vec arena.handle.NIdx} (hs : Src src c) (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st)
    (h : arena.axiom_rule.decl_reads inst src pers st d = ok (.Ok rs, src', st')) :
    ∃ c' lst', (declReads val c (absIDeclaration d)).run lst = .ok ((c', absNIdxList rs), lst') ∧
      Src src' c' ∧ AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
  have ty : ∀ (t : arena.handle.EIdx),
      (do let (r, st1) ← arena.axiom_rule.decl_reads_type pers st t; ok (r, src, st1)) =
        ok (.Ok rs, src', st') →
      ∃ c' lst', (do pure (c, ← declReadsType (absEIdx t)) : AM (σ × List NIdx)).run lst =
          .ok ((c', absNIdxList rs), lst') ∧
        Src src' c' ∧ AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
    intro t h
    obtain ⟨⟨r, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    obtain ⟨_, lst1, hx, rfl, hrel1, hinv1⟩ := decl_reads_type_ls hrel hinv t _ _ h1
    exact ⟨c, lst1, by rw [am_run_bind', hx]; rfl, hs, hrel1, hinv1⟩
  have vl : ∀ (t v : arena.handle.EIdx),
      (do let (r, st1) ← arena.axiom_rule.decl_reads_val pers st t v; ok (r, src, st1)) =
        ok (.Ok rs, src', st') →
      ∃ c' lst', (do pure (c, ← declReadsVal (absEIdx t) (absEIdx v)) : AM (σ × List NIdx)).run lst =
          .ok ((c', absNIdxList rs), lst') ∧
        Src src' c' ∧ AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
    intro t v h
    obtain ⟨⟨r, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    obtain ⟨_, lst1, hx, rfl, hrel1, hinv1⟩ := decl_reads_val_ls hrel hinv t v _ _ h1
    exact ⟨c, lst1, by rw [am_run_bind', hx]; rfl, hs, hrel1, hinv1⟩
  rw [arena.axiom_rule.decl_reads.eq_def] at h
  cases d with
  | AxiomDecl cv => exact ty _ h
  | QuotDecl k cv => exact ty _ h
  | DefnDecl cv v hint => exact vl _ _ h
  | OpaqueDecl cv v => exact vl _ _ h
  | ThmDecl cv v =>
    obtain ⟨⟨r, src1, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases r with
    | Err e => (have h3 := congrArg Prod.fst (Result.ok_injective h); simp at h3)
    | Ok v2 =>
      obtain ⟨c1, lst1, hx1, hs1, hrel1, hinv1⟩ := hval hs hrel hinv h1
      obtain ⟨⟨r, st2⟩, h2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨rfl, h3⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      obtain ⟨_, lst2, hx2, rfl, hrel2, hinv2⟩ := decl_reads_val_ls hrel1 hinv1 _ _ _ _ h2
      refine ⟨c1, lst2, ?_, hs1, hrel2, hinv2⟩
      simp only [declReads, absIDeclaration, am_run_bind', hx1, except_ok_bind]
      exact congrArg (· >>= _) hx2
  | IndDecl b nP =>
    obtain ⟨x0, h0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨⟨r, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases r with
    | Err e => (have h3 := congrArg Prod.fst (Result.ok_injective h); simp at h3)
    | Ok x =>
      obtain ⟨h2, h3⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
      cases h2
      obtain ⟨y, lst1, hx, hy, hrel1, hinv1⟩ :=
        record_consts_ls b 0#usize hrel hinv (needs_st_empty_spec _ h0) _ _ h1
      refine ⟨c, lst1, ?_, hs, hrel1, hinv1⟩
      simp only [List.drop_zero, show (0#usize : Std.Usize).val = 0 from rfl] at hx
      simp only [declReads, absIDeclaration, am_run_bind', hx, except_ok_bind, hy.acc]
      rfl

/-- **`axiom_walk_at`'s accept is `axiomWalkAt`'s.** -/
theorem axiom_walk_at_refines (hval : ValueRel inst val Src pers) {src src' : V} {c : σ}
    {st st' : arena.monad.AState} {lst : AState} {op n : arena.handle.NIdx}
    {d : arena.env.IDeclaration} {rs : alloc.vec.Vec arena.handle.NIdx} (hs : Src src c)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (h : arena.axiom_rule.axiom_walk_at inst src pers st op n d = ok (.Ok rs, src', st')) :
    ∃ c' lst', (axiomWalkAt val c (absNIdx op) (absNIdx n) (absIDeclaration d)).run lst =
        .ok ((c', absNIdxList rs), lst') ∧
      Src src' c' ∧ AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
  rw [arena.axiom_rule.axiom_walk_at] at h
  obtain ⟨⟨r, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases r with
  | Err e => (have h3 := congrArg Prod.fst (Result.ok_injective h); simp at h3)
  | Ok b =>
    obtain ⟨b', lst1, hx, hb', hrel1, hinv1⟩ := non_std_axiom_ls hrel hinv d _ _ h1
    rw [hb'] at hx
    cases b with
    | true =>
      obtain ⟨⟨r, st2⟩, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      cases r with
      | Err e => (have h3 := congrArg Prod.fst (Result.ok_injective h); simp at h3)
      | Ok e =>
        obtain ⟨r2, h2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        rw [arena.monad.fail] at h2
        cases Result.ok_injective h2
        (have h3 := congrArg Prod.fst (Result.ok_injective h); simp at h3)
    | false =>
      obtain ⟨c', lst2, hx2, hrest⟩ := decl_reads_refines hval hs hrel1 hinv1 h
      refine ⟨c', lst2, ?_, hrest⟩
      simp only [axiomWalkAt, am_run_bind', hx, except_ok_bind]
      exact hx2

/-- `names_append` is `++`. -/
theorem names_append_eq {ns rs r : alloc.vec.Vec arena.handle.NIdx}
    (h : arena.axiom_rule.names_append ns rs = ok r) : r.val = ns.val ++ rs.val := by
  have key : ∀ (k : Std.Usize) (_ : Unit) (ns r : alloc.vec.Vec arena.handle.NIdx),
      arena.axiom_rule.names_append_loop rs ns k = ok r → r.val = ns.val ++ rs.val.drop k.val := by
    refine cursor_induction (fun k : Std.Usize => k.val) rs.val.length
      (fun k _ => ∀ ns r, arena.axiom_rule.names_append_loop rs ns k = ok r →
        r.val = ns.val ++ rs.val.drop k.val) ?_ ?_
    · intro k _ hn ns r h
      rw [arena.axiom_rule.names_append_loop.eq_def,
        ite_eq_right (show ¬ k < alloc.vec.Vec.len rs by scalar_tac)] at h
      cases Result.ok_injective h
      rw [List.drop_eq_nil_of_le hn, List.append_nil]
    · intro k _ hk ih ns r h
      rw [arena.axiom_rule.names_append_loop.eq_def,
        ite_eq_left (show k < alloc.vec.Vec.len rs by scalar_tac)] at h
      obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨x1, hx1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨ns1, hns, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨j, hj, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hjv : j.val = k.val + 1 := ConRon.Refine.Nat.uadd_val hj
      have hxe : rs.val[k.val] = x := (List.getElem?_eq_some_iff.mp (vec_index_some hx)).2
      rw [ih j () hjv ns1 r h, hjv, List.drop_eq_getElem_cons hk, hxe,
        ConRon.Refine.vec_push_val hns, dupId_nidx _ _ hx1]
      simp
  simpa using key 0#usize () ns r h

/-- **`axiom_walk`'s accept is `axiomWalk`'s**: the Rust's cursor into the names so far against
the twin's list of those still to read. -/
theorem axiom_walk_loop_refines (hval : ValueRel inst val Src pers)
    {idx : ron.hashmap2.HashMap2 arena.handle.NIdx Std.U64} {lidx : Std.HashMap NIdx Nat}
    (hidx : Frontend.NameIdxRel idx lidx) {ds : alloc.vec.Vec arena.env.IDeclaration}
    (hb : ∀ (x : NIdx) m, lidx[x]? = some m → m < ds.val.length) (op : arena.handle.NIdx) :
    ∀ (F : Nat) (fuel : Std.U64), fuel.val = F →
    ∀ {src src' : V} {c : σ} {st st' : arena.monad.AState} {lst : AState}
      {seen seen' : ron.hashmap2.HashMap2 arena.handle.NIdx Bool} {lm : Std.HashMap NIdx Bool}
      {ns : alloc.vec.Vec arena.handle.NIdx} {i : Std.Usize},
      Src src c → AStateRel₀ pers st lst → AStateInv pers st → Lockstep.NMemoRel seen lm →
      arena.axiom_rule.axiom_walk_loop inst src pers st idx ds op seen ns fuel i =
        ok (.Ok (), src', st', seen') →
      ∃ c' lst' lm', (axiomWalk val lidx (Frontend.absIDeclArr ds) (absNIdx op) F c
          ((ns.val.drop i.val).map absNIdx) lm).run lst = .ok ((c', lm'), lst') ∧
        Src src' c' ∧ Lockstep.NMemoRel seen' lm' ∧ AStateRel₀ pers st' lst' ∧
          AStateInv pers st' := by
  intro F
  induction F with
  | zero =>
    intro fuel hF src src' c st st' lst seen seen' lm ns i hs hrel hinv hm h
    rw [arena.axiom_rule.axiom_walk_loop.eq_def] at h
    by_cases hi : i < alloc.vec.Vec.len ns
    · rw [ite_eq_left (show i < alloc.vec.Vec.len ns from hi), ite_eq_left (show fuel = 0#u64 by scalar_tac)] at h
      obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨_, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      (have h3 := congrArg Prod.fst (Result.ok_injective h); simp at h3)
    · rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len ns from hi)] at h
      obtain ⟨-, h3⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rfl, h4⟩ := Prod.mk.inj h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      rw [List.drop_eq_nil_of_le (by scalar_tac)]
      exact ⟨c, lst, lm, by simp only [List.map_nil, axiomWalk]; rfl, hs, hm, hrel, hinv⟩
  | succ F ih =>
    intro fuel hF src src' c st st' lst seen seen' lm ns i hs hrel hinv hm h
    rw [arena.axiom_rule.axiom_walk_loop.eq_def] at h
    by_cases hi : i < alloc.vec.Vec.len ns
    · have hi' : i.val < ns.val.length := by scalar_tac
      rw [ite_eq_left (show i < alloc.vec.Vec.len ns from hi), ite_eq_right (show ¬ fuel = 0#u64 by scalar_tac)] at h
      obtain ⟨fuel1, hf1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hf1v : fuel1.val = F := by
        have := (ConRon.Refine.Nat.usub_val hf1).2; scalar_tac
      obtain ⟨n, hn, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      rw [dupId_nidx _ _ hn1] at h
      obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hi2v : i2.val = i.val + 1 := ConRon.Refine.Nat.uadd_val hi2
      have hne : ns.val[i.val] = n := (List.getElem?_eq_some_iff.mp (vec_index_some hn)).2
      rw [List.drop_eq_getElem_cons hi', hne, List.map_cons]
      obtain ⟨b, hb1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hbv := Lockstep.hashmap2_contains_key_nidx_bool_spec hm n b hb1
      simp only [axiomWalk]
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        rw [← hbv, ite_eq_left rfl, ← hi2v]
        exact ih fuel1 hf1v hs hrel hinv hm h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        rw [← hbv, ite_eq_right (by simp)]
        obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        have hov := Frontend.idx_get_refines hidx ho
        cases o with
        | none =>
          simp only [Option.map_none] at hov
          rw [← hov, ← hi2v]
          exact ih fuel1 hf1v hs hrel hinv hm h
        | some k =>
          simp only [Option.map_some] at hov
          have hk : k.val < ds.val.length := hb _ _ hov.symm
          rw [← hov]
          simp only at h ⊢
          obtain ⟨i3, hi3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hi3v : i3.val = k.val := by
            rw [← ConRon.Refine.ExprOps.u64_cast_usize_val
              (le_of_lt (lt_of_lt_of_le hk ds.property))]
            exact congrArg Aeneas.Std.UScalar.val (Result.ok_injective hi3).symm
          rw [ite_eq_left (show i3 < alloc.vec.Vec.len ds by scalar_tac)] at h
          obtain ⟨i5, hi5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          rw [show i5 = i3 from Result.ok_injective (hi5.symm.trans hi3)] at h
          obtain ⟨d, hd, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          have hdv : (Frontend.absIDeclArr ds)[absU k]? = some (absIDeclaration d) := by
            have := vec_index_some hd
            rw [hi3v] at this
            simp [Frontend.absIDeclArr, absU, List.getElem?_map, this]
          rw [hdv]
          simp only
          obtain ⟨⟨r, src1, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          cases r with
          | Err e => (have h3 := congrArg Prod.fst (Result.ok_injective h); simp at h3)
          | Ok rs =>
            obtain ⟨c1, lst1, hx1, hs1, hrel1, hinv1⟩ :=
              axiom_walk_at_refines hval hs hrel hinv h1
            obtain ⟨⟨old, seen1⟩, hins, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            have hm1 := Lockstep.hashmap2_insert_nidx_bool_spec hm n true _ hins
            obtain ⟨ns1, hns1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
            have hnsv := names_append_eq hns1
            obtain ⟨c2, lst2, lm2, hx2, hrest⟩ := ih fuel1 hf1v hs1 hrel1 hinv1 hm1 h
            refine ⟨c2, lst2, lm2, ?_, hrest⟩
            rw [am_run_bind', hx1]
            simp only [except_ok_bind]
            rw [hnsv, hi2v, List.drop_append_of_le_length (by omega), List.map_append] at hx2
            exact hx2
    · rw [ite_eq_right (show ¬ i < alloc.vec.Vec.len ns from hi)] at h
      obtain ⟨-, h3⟩ := Prod.mk.inj (Result.ok_injective h)
      obtain ⟨rfl, h4⟩ := Prod.mk.inj h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
      rw [List.drop_eq_nil_of_le (by scalar_tac)]
      exact ⟨c, lst, lm, by simp only [List.map_nil, axiomWalk]; rfl, hs, hm, hrel, hinv⟩

/-- **`axiom_rule_go`'s accept is `axiomRuleGo`'s**, from the cursor on. -/
theorem axiom_rule_go_loop_refines (hval : ValueRel inst val Src pers)
    {idx : ron.hashmap2.HashMap2 arena.handle.NIdx Std.U64} {lidx : Std.HashMap NIdx Nat}
    (hidx : Frontend.NameIdxRel idx lidx) {ds : alloc.vec.Vec arena.env.IDeclaration}
    (hb : ∀ (x : NIdx) m, lidx[x]? = some m → m < ds.val.length)
    (pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet)
    (ops : alloc.vec.Vec arena.handle.NIdx) :
    ∀ (i : Std.Usize) (_ : Unit) {src src' : V} {c : σ} {st st' : arena.monad.AState}
      {lst : AState} {seen seen' : ron.hashmap2.HashMap2 arena.handle.NIdx Bool}
      {lm : Std.HashMap NIdx Bool},
      Src src c → AStateRel₀ pers st lst → AStateInv pers st → Lockstep.NMemoRel seen lm →
      arena.axiom_rule.axiom_rule_go_loop inst src pers st idx pins ds ops seen i =
        ok (.Ok (), src', st', seen') →
      ∃ lst', (axiomRuleGo val lidx (absINatOpPinSetL pins) (Frontend.absIDeclArr ds)
          ((ops.val.drop i.val).map absNIdx) c lm).run lst = .ok ((), lst') ∧
        AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
  refine cursor_induction (fun i : Std.Usize => i.val) ops.val.length
    (fun i _ => ∀ {src src' : V} {c : σ} {st st' : arena.monad.AState}
      {lst : AState} {seen seen' : ron.hashmap2.HashMap2 arena.handle.NIdx Bool}
      {lm : Std.HashMap NIdx Bool},
      Src src c → AStateRel₀ pers st lst → AStateInv pers st → Lockstep.NMemoRel seen lm →
      arena.axiom_rule.axiom_rule_go_loop inst src pers st idx pins ds ops seen i =
        ok (.Ok (), src', st', seen') →
      ∃ lst', (axiomRuleGo val lidx (absINatOpPinSetL pins) (Frontend.absIDeclArr ds)
          ((ops.val.drop i.val).map absNIdx) c lm).run lst = .ok ((), lst') ∧
        AStateRel₀ pers st' lst' ∧ AStateInv pers st') ?_ ?_
  · intro i _ hn src src' c st st' lst seen seen' lm hs hrel hinv hm h
    rw [arena.axiom_rule.axiom_rule_go_loop.eq_def,
      ite_eq_right (show ¬ i < alloc.vec.Vec.len ops by scalar_tac)] at h
    obtain ⟨-, h3⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, h4⟩ := Prod.mk.inj h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h4
    rw [List.drop_eq_nil_of_le hn]
    exact ⟨lst, by simp only [List.map_nil, axiomRuleGo]; rfl, hrel, hinv⟩
  · intro i _ hi ih src src' c st st' lst seen seen' lm hs hrel hinv hm h
    rw [arena.axiom_rule.axiom_rule_go_loop.eq_def,
      ite_eq_left (show i < alloc.vec.Vec.len ops by scalar_tac)] at h
    obtain ⟨op, hop, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hope : ops.val[i.val] = op := (List.getElem?_eq_some_iff.mp (vec_index_some hop)).2
    obtain ⟨⟨r, src1, st1, seen1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases r with
    | Err e => (have h3 := congrArg Prod.fst (Result.ok_injective h); simp at h3)
    | Ok u =>
    obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hi2v : i2.val = i.val + 1 := ConRon.Refine.Nat.uadd_val hi2
    rw [arena.axiom_rule.axiom_rule_at] at h1
    obtain ⟨⟨r, st2⟩, h2, h1⟩ := ConRon.Refine.bind_eq_ok_iff.mp h1
    cases r with
    | Err e => simp at h1
    | Ok ns =>
    obtain ⟨_, lst2, hx2, rfl, hrel2, hinv2⟩ := cert_reads_ls hrel hinv pins op _ _ h2
    obtain ⟨c1, lst1, lm1, hx1, hs1, hm1, hrel1, hinv1⟩ :=
      axiom_walk_loop_refines hval hidx hb op _ _ rfl hs hrel2 hinv2 hm h1
    obtain ⟨lst3, hx3, hrest⟩ := ih i2 () hi2v hs1 hrel1 hinv1 hm1 h
    refine ⟨lst3, ?_, hrest⟩
    rw [List.drop_eq_getElem_cons hi, hope, List.map_cons, axiomRuleGo, am_run_bind', hx2]
    simp only [except_ok_bind]
    simp only [List.drop_zero, show (0#usize : Std.Usize).val = 0 from rfl] at hx1
    rw [show coreWalkFuel = arena.core.CORE_WALK_FUEL.val from core_walk_fuel_abs.symm,
      am_run_bind', show absNIdxList ns = ns.val.map absNIdx from rfl, hx1]
    simp only [except_ok_bind]
    rw [← hi2v]
    exact hx3

/-- **`axiom_rule`'s accept is `axiomRule`'s**, at every source of the theorems' values. -/
theorem axiom_rule_refines (hval : ValueRel inst val Src pers) {src src' : V} {c : σ}
    {st st' : arena.monad.AState} {lst : AState} {allow : Bool}
    {pins : alloc.vec.Vec arena.nat_op_pin_set.INatOpPinSet}
    {ds : alloc.vec.Vec arena.env.IDeclaration} (hs : Src src c)
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (h : arena.axiom_rule.axiom_rule inst src pers st allow pins ds = ok (.Ok (), src', st')) :
    ∃ lst', (axiomRule val c allow (absINatOpPinSetL pins) (Frontend.absIDeclArr ds)).run lst =
        .ok ((), lst') ∧ AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
  rw [arena.axiom_rule.axiom_rule] at h
  cases allow with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨-, h3⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    exact ⟨lst, rfl, hrel, hinv⟩
  | true =>
    simp only [↓reduceIte] at h
    obtain ⟨⟨r, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases r with
    | Err e => (have h3 := congrArg Prod.fst (Result.ok_injective h); simp at h3)
    | Ok ops =>
    obtain ⟨_, lst1, hx1, rfl, hrel1, hinv1⟩ := builtin_names_ls hrel hinv _ _ h1
    obtain ⟨idx, hidx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨seen, hseen, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨⟨r, src1, st2, seen1⟩, h5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    have hb := Frontend.nameIndex_lt' (Frontend.absIDeclArr ds) _ 0 ∅ rfl (by simp)
    rw [show (Frontend.absIDeclArr ds).size = ds.val.length by simp [Frontend.absIDeclArr]] at hb
    obtain ⟨lst2, hx2, hrest⟩ := axiom_rule_go_loop_refines hval
      (Frontend.hoist_name_index_refines hidx) hb pins ops 0#usize () hs hrel1 hinv1
      (Lockstep.hashmap2_new_nidx_bool_spec _ hseen) h5
    refine ⟨lst2, ?_, hrest⟩
    simp only [axiomRule, ↓reduceIte, am_run_bind', hx1, except_ok_bind]
    simpa using hx2

end Walk

end ConRon.Refine2
