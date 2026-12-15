/-
# `ConRon.Bridge.Frontend.Lines` — one scanned line, applied

The scanner is **reused, not twinned** (`Arena/Frontend/ExportC.lean` imports
`ConLeche.Frontend.Scan.Scanner` and calls `scanLineFwd`), so a line's `LineRec`
is con-leche's own value on both sides and there is nothing to relate about
it.  What this module states is the SEMANTIC layer: what the twin does with
that record, against what con-leche does with the same record.

Every theorem has one shape, and it is the shape the monad seam forces
(`Bridge/Frontend/Rel.lean`'s module note): **the twin succeeding implies
con-leche succeeding**, with the twin's answer denoting con-leche's, plus the
store frame.  A twin `fail` claims nothing.

    theorem f_run (hok : StateOK s) (hoff : s.store.scratchOn = false)
        (hrel : StateDRel s.store sd sc) (hp : PersStateD sd)
        (hrun : Arena.Frontend.f … sd … s = .ok (x, s')) :
      StateOK s' ∧ Ext s.store s'.store ∧ s'.store.scratchOn = false ∧
        s'.memos = s.memos ∧ s'.caches = s.caches ∧ s'.pins = s.pins ∧
        ∃ y, ConLeche.Frontend.f … sc … = .ok y ∧ …Rel s'.store x y

The five frame conjuncts are what every caller needs and what nothing in the
frontend breaks: **the parse interns and does nothing else.**  It never
enters the scratch tier (`Arena/Main.lean` runs `internReservedPins` first and
the fold's bracket has not started), never writes a per-declaration cache and
never touches the pin table — which is what makes `PersStateD` free and what
makes the fold theorems' `FoldOK` (`Arena.pooledAccepts_bridge`'s `hok`)
reachable at the post-parse state.
-/
module

import ConRon.Bridge.Frontend.Shared
public import ConRon.Bridge.Frontend.Rel
import ConRon.Bridge.Specs

public section

namespace ConRon.Bridge.Frontend

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Arena.Frontend
open ConLeche.Frontend (nameOf nameOfF levelOf levelOfF exprOf exprOfF cvOfF ruleOfF
  validateIndF indBlockOfF declOf declOfF)

/-! ## The verdict, and the sum -/

/-- con-leche: ConLeche/Frontend/Export.lean:77-81 RecordVerdict — two record
verdicts agree in KIND.  The twin's verdict STRINGS are con-leche's wherever
the string is a literal, and are not where it names a block (a handle renders
differently from a `Name`), so the relation is the constructor and not the
text: what every consumer reads is `RecordVerdict.toError`'s KIND, hence the
exit code, and `Arena/Frontend/Types.lean`'s own note says the same. -/
def VerdictRel : RecordVerdict → ConLeche.Frontend.RecordVerdict → Prop
  | .declined _, .declined _ => True
  | .invalid _, .invalid _ => True
  | _, _ => False

/-- con-leche: ConLeche/Frontend/ExportC.lean:629 processLineCoreD — the
`StateD ⊕ RecordVerdict` the record's semantics returns, related. -/
def SumRel (st : EStore) : StateD ⊕ RecordVerdict →
    ConLeche.Frontend.StateD ⊕ ConLeche.Frontend.RecordVerdict → Prop
  | .inl sd, .inl sc => StateDRel st sd sc
  | .inr v, .inr w => VerdictRel v w
  | _, _ => False

/-- con-leche: none — **the one direction the capstone consumes**: a line the
twin APPLIES is a line con-leche applies, with the two states related.  A
verdict on the twin's side is a verdict on con-leche's and the chunk driver
errors on both, which is why the chunk theorems need nothing else about the
`.inr` arm. -/
theorem SumRel.inl_left {st : EStore} {x : StateD ⊕ RecordVerdict}
    {y : ConLeche.Frontend.StateD ⊕ ConLeche.Frontend.RecordVerdict}
    (h : SumRel st x y) {sd : StateD} (hx : x = .inl sd) :
    ∃ sc, y = .inl sc ∧ StateDRel st sd sc := by
  cases y with
  | inl sc => subst hx; exact ⟨sc, rfl, h⟩
  | inr w => subst hx; exact absurd h (by simp [SumRel])

/-- con-leche: none — the `SumRel` of two related states, which is what every
`.inl` arm of `processLineCoreD` produces. -/
theorem SumRel.of_state {st : EStore} {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (h : StateDRel st sd sc) :
    SumRel st (.inl sd) (.inl sc) := h

/-! ## The three table reads

`StateD.name` / `.level` / `.expr` are `IdTableRel` read off, and they are the
tier's smallest theorems: one `OptRel.some_left`. -/

/-- con-leche: ConLeche/Frontend/ExportC.lean:164-167 StateD.name. -/
theorem StateD_name_run {s s' : AState} {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc) {i : Nat}
    {h : NIdx} (hrun : sd.name i s = .ok (h, s')) :
    s' = s ∧ ∃ n, ConLeche.Frontend.StateD.name sc i = .ok n ∧
      denoteN s.store.ns h = some n := by
  simp only [ConRon.Arena.Frontend.StateD.name] at hrun
  cases hg : sd.names.get? i with
  | none =>
    rw [hg] at hrun
    exact nomatch hrun
  | some h' =>
    rw [hg] at hrun
    obtain ⟨n, hn, hd⟩ := (hrel.names i).some_left hg
    injection hrun with e1
    injection e1 with e2 e3
    subst e2; subst e3
    refine ⟨rfl, n, ?_, hd⟩
    simp only [ConLeche.Frontend.StateD.name, hn]
    rfl

/-- con-leche: ConLeche/Frontend/ExportC.lean:169-172 StateD.level. -/
theorem StateD_level_run {s s' : AState} {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc) {i : Nat}
    {l : LIdx} (hrun : sd.level i s = .ok (l, s')) :
    s' = s ∧ ∃ u, ConLeche.Frontend.StateD.level sc i = .ok u ∧
      denoteL s.store.ls l = some u := by
  simp only [ConRon.Arena.Frontend.StateD.level] at hrun
  cases hg : sd.levels.get? i with
  | none =>
    rw [hg] at hrun
    exact nomatch hrun
  | some h' =>
    rw [hg] at hrun
    obtain ⟨u, hn, hd⟩ := (hrel.levels i).some_left hg
    injection hrun with e1
    injection e1 with e2 e3
    subst e2; subst e3
    refine ⟨rfl, u, ?_, hd⟩
    simp only [ConLeche.Frontend.StateD.level, hn]
    rfl

/-- con-leche: ConLeche/Frontend/ExportC.lean:174-177 StateD.expr. -/
theorem StateD_expr_run {s s' : AState} {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc) {i : Nat}
    {h : EIdx} (hrun : sd.expr i s = .ok (h, s')) :
    s' = s ∧ ∃ e, ConLeche.Frontend.StateD.expr sc i = .ok e ∧
      denoteE s.store h = some e := by
  simp only [ConRon.Arena.Frontend.StateD.expr] at hrun
  cases hg : sd.exprs.get? i with
  | none =>
    rw [hg] at hrun
    exact nomatch hrun
  | some h' =>
    rw [hg] at hrun
    obtain ⟨e, hn, hd⟩ := (hrel.exprs i).some_left hg
    injection hrun with e1
    injection e1 with e2 e3
    subst e2; subst e3
    refine ⟨rfl, e, ?_, hd⟩
    simp only [ConLeche.Frontend.StateD.expr, hn]
    rfl

/-- con-leche: ConLeche/Frontend/ExportC.lean:188 getDeclD — the
declaration-level expression lookup is `StateD.expr` on both sides. -/
theorem getDeclD_run {s s' : AState} {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc) {i : Nat}
    {h : EIdx} (hrun : getDeclD sd i s = .ok (h, s')) :
    s' = s ∧ ∃ e, sc.expr i = .ok e ∧
      denoteE s.store h = some e :=
  StateD_expr_run hrel hrun

/-- con-leche: ConLeche/Kernel/Name.lean:34-37 Name — `readName` as a run.
`Bridge/Specs.lean` states it as a Hoare triple (it is `vcgen`'s vocabulary);
`Bridge/Rel.lean`'s `AM.of_run` is the four-line bridge back to the shape
every theorem of this tier is stated in. -/
theorem readName_run {s s' : AState} {h : NIdx} {x : ConLeche.Name}
    (hrun : readName h s = .ok (x, s')) :
    s' = s ∧ denoteN s.store.ns h = some x :=
  AM.of_run (P := fun t => t = s) rfl hrun (readName_spec s h)

/-- con-leche: ConLeche/Frontend/ExportC.lean:164-167 StateD.name — the name
table read at a LIST of stream indices: `parseCVD`'s level-parameter list.  `List.mapM_cons` at `AM` on one side and at
`Except String` on the other; neither side moves anything. -/
theorem StateD_names_run {s : AState} {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc) :
    ∀ (is : List Nat) {hs : List NIdx} {s' : AState},
      (is.mapM sd.name) s = .ok (hs, s') →
        s' = s ∧ ∃ xs, is.mapM (ConLeche.Frontend.StateD.name sc) = .ok xs ∧
          denoteNList s.store.ns hs = some xs := by
  intro is
  induction is with
  | nil =>
    intro hs s' hrun
    simp only [List.mapM_nil] at hrun
    obtain ⟨hv, hst⟩ := AM.pure_ok hrun
    subst hv; subst hst
    exact ⟨rfl, [], rfl, rfl⟩
  | cons i is ih =>
    intro hs s' hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨h, s₁, hone, hrest⟩ := AM.bind_ok hrun
    obtain ⟨hs1, n, hcln, hdn⟩ := StateD_name_run hrel hone
    subst hs1
    obtain ⟨hs', s₂, hmany, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs2, xs, hclxs, hdxs⟩ := ih hmany
    subst hs2
    obtain ⟨hv, hst⟩ := AM.pure_ok hrest2
    subst hv; subst hst
    refine ⟨rfl, n :: xs, ?_, by simp only [denoteNList, hdn, hdxs]⟩
    simp only [List.mapM_cons, hcln, hclxs]
    rfl

/-! ## The three rebinding guards

Each is `if table.bound i then fail else pure ()`, so a successful run is the
guard's own answer — and `IdTableRel.bound` makes con-leche's guard answer the
same thing at the same index. -/

/-- con-leche: ConLeche/Frontend/ExportC.lean:211-220 StateD.freshName. -/
theorem freshName_run {s s' : AState} {sd : StateD} {i : Nat} {u : Unit}
    (hrun : sd.freshName i s = .ok (u, s')) :
    s' = s ∧ sd.names.bound i = false := by
  rw [ConRon.Arena.Frontend.StateD.freshName] at hrun
  by_cases hb : sd.names.bound i = true
  · rw [ite_eq_left hb] at hrun; exact absurd (AM.fail_ok hrun) (by simp)
  · rw [ite_eq_right hb] at hrun
    exact ⟨(AM.pure_ok hrun).2, by simpa using hb⟩

/-- con-leche: ConLeche/Frontend/ExportC.lean:221-222 StateD.freshLevel. -/
theorem freshLevel_run {s s' : AState} {sd : StateD} {i : Nat} {u : Unit}
    (hrun : sd.freshLevel i s = .ok (u, s')) :
    s' = s ∧ sd.levels.bound i = false := by
  rw [ConRon.Arena.Frontend.StateD.freshLevel] at hrun
  by_cases hb : sd.levels.bound i = true
  · rw [ite_eq_left hb] at hrun; exact absurd (AM.fail_ok hrun) (by simp)
  · rw [ite_eq_right hb] at hrun
    exact ⟨(AM.pure_ok hrun).2, by simpa using hb⟩

/-- con-leche: ConLeche/Frontend/ExportC.lean:223-224 StateD.freshExpr. -/
theorem freshExpr_run {s s' : AState} {sd : StateD} {i : Nat} {u : Unit}
    (hrun : sd.freshExpr i s = .ok (u, s')) :
    s' = s ∧ sd.exprs.bound i = false := by
  rw [ConRon.Arena.Frontend.StateD.freshExpr] at hrun
  by_cases hb : sd.exprs.bound i = true
  · rw [ite_eq_left hb] at hrun; exact absurd (AM.fail_ok hrun) (by simp)
  · rw [ite_eq_right hb] at hrun
    exact ⟨(AM.pure_ok hrun).2, by simpa using hb⟩

/-! ## The three table writes

`PersStateD` at an inserted index, once per table: the new handle is the
intern's (persistent because the scratch tier is closed), and every other
index is the old table's. -/

theorem PersStateD.insertName {sd : StateD} (hp : PersStateD sd) {i : Nat}
    {h : NIdx} (hh : PersN h) :
    PersStateD { sd with names := sd.names.insert i h } where
  names := by
    intro j x hx
    rw [ConLeche.Frontend.IdTable.get?_insert] at hx
    split at hx
    · rw [← Option.some.inj hx]; exact hh
    · exact hp.names j x hx
  levels := hp.levels
  exprs := hp.exprs
  decls := hp.decls

theorem PersStateD.insertLevel {sd : StateD} (hp : PersStateD sd) {i : Nat}
    {l : LIdx} (hl : PersL l) :
    PersStateD { sd with levels := sd.levels.insert i l } where
  names := hp.names
  levels := by
    intro j x hx
    rw [ConLeche.Frontend.IdTable.get?_insert] at hx
    split at hx
    · rw [← Option.some.inj hx]; exact hl
    · exact hp.levels j x hx
  exprs := hp.exprs
  decls := hp.decls

theorem PersStateD.insertExpr {sd : StateD} (hp : PersStateD sd) {i : Nat}
    {e : EIdx} (he : PersE e) :
    PersStateD { sd with exprs := sd.exprs.insert i e } where
  names := hp.names
  levels := hp.levels
  exprs := by
    intro j x hx
    rw [ConLeche.Frontend.IdTable.get?_insert] at hx
    split at hx
    · rw [← Option.some.inj hx]; exact he
    · exact hp.exprs j x hx
  decls := hp.decls

/-- con-leche: none — every handle of a level-handle list that denotes,
denotes: `internLsNode`'s `ViewOK` at the `const` arm. -/
theorem denoteLList_mem {st : LStore} :
    ∀ {vs : List LIdx} {xs : List Level}, denoteLList st vs = some xs →
      ∀ c ∈ vs, ∃ u, denoteL st c = some u := by
  intro vs
  induction vs with
  | nil => intro xs h c hc; exact absurd hc (by simp)
  | cons a as ih =>
    intro xs h c hc
    rw [denoteLList, opt2_eq_some_iff] at h
    obtain ⟨u, us, hu, hus, -⟩ := h
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact ⟨u, hu⟩
    · exact ih hus c hc'

/-- con-leche: ConLeche/Frontend/ExportC.lean:169-172 StateD.level — the level
table read at a LIST of stream indices: `parseExprEntryD`'s `const` arm.  The
`StateD_names_run` shape at the level table. -/
theorem StateD_levels_run {s : AState} {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc) :
    ∀ (is : List Nat) {hs : List LIdx} {s' : AState},
      (is.mapM sd.level) s = .ok (hs, s') →
        s' = s ∧ ∃ us, is.mapM (ConLeche.Frontend.StateD.level sc) = .ok us ∧
          denoteLList s.store.ls hs = some us := by
  intro is
  induction is with
  | nil =>
    intro hs s' hrun
    simp only [List.mapM_nil] at hrun
    obtain ⟨hv, hst⟩ := AM.pure_ok hrun
    subst hv; subst hst
    exact ⟨rfl, [], rfl, rfl⟩
  | cons i is ih =>
    intro hs s' hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨l, s₁, hone, hrest⟩ := AM.bind_ok hrun
    obtain ⟨hs1, u, hclu, hdu⟩ := StateD_level_run hrel hone
    rw [hs1] at hrest
    obtain ⟨ls, s₂, hmany, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs2, us, hclus, hdus⟩ := ih hmany
    rw [hs2] at hrest2
    obtain ⟨hv, hst⟩ := AM.pure_ok hrest2
    subst hv; subst hst
    refine ⟨rfl, u :: us, ?_, ?_⟩
    · simp only [List.mapM_cons, hclu, hclus]
      rfl
    · simp only [denoteLList, opt2_eq_some_iff]
      exact ⟨u, us, hdu, hdus, rfl⟩

/-! ## The three entry parsers -/

/-- con-leche: ConLeche/Frontend/ExportC.lean:229 parseNameEntryD — a name
entry: the rebinding guard (`IdTableRel.bound` makes it fire on the same
indices), the parent read, the intern, the table insert.

Two arms, and they are the same four moves: `StateD_name_run` at the parent,
`freshName_run` and `IdTableRel.bound` for the guard, `internNNode_istep`
(`Bridge/Frontend/Shared.lean`) for the node, and `IdTableRel.insert` for the
write — the whole of the rest of the relation moving across the append by
`StateDRel.ext`. -/
theorem parseNameEntryD_run {s s' : AState} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) {sd sd' : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {i : Nat} {r : ConLeche.Frontend.NameRec}
    (hrun : parseNameEntryD sd i r s = .ok (sd', s')) :
    ParseStep s s' ∧ PersStateD sd' ∧
      ∃ sc', ConLeche.Frontend.parseNameEntryD sc i r = .ok sc' ∧
        StateDRel s'.store sd' sc' := by
  cases r with
  | str pre str =>
    rw [ConRon.Arena.Frontend.parseNameEntryD] at hrun
    obtain ⟨p, s₁, hname, hrest⟩ := AM.bind_ok hrun
    obtain ⟨rfl, n, hcln, hdn⟩ := StateD_name_run hrel hname
    obtain ⟨un, s₂, hfresh, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨rfl, hbound⟩ := freshName_run hfresh
    obtain ⟨h, s₃, hin, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨histep, hpn, hdh⟩ :=
      internNNode_istep hok hoff
        (by intro c hc
            simp only [NNodeView.children, List.mem_singleton] at hc
            subst hc; exact nview_isSome_of_denote hdn) hin
    have hdh' : denoteN s₃.store.ns h = some (n.str str) := by
      rw [hdh]
      simp only [denoteNView, denoteN_ext hdn histep.ext, Option.map_some]
    obtain ⟨hv, hs⟩ := AM.pure_ok hrest3
    subst hs; subst hv
    refine ⟨histep.toParse hoff, hp.insertName hpn,
      { sc with names := sc.names.insert i (ConLeche.Name.str n str) }, ?_, ?_⟩
    · simp only [ConLeche.Frontend.parseNameEntryD, nameOf, nameOfF,
        ConLeche.Frontend.StateD.lk]
      simp only [hcln, ConLeche.Frontend.StateD.freshName,
        ← hrel.names.bound i, hbound, Bool.false_eq_true, ite_false]
      rfl
    · exact { StateDRel.ext histep.ext hrel with
        names := (StateDRel.ext histep.ext hrel).names.insert hdh' }
  | num pre k =>
    rw [ConRon.Arena.Frontend.parseNameEntryD] at hrun
    obtain ⟨p, s₁, hname, hrest⟩ := AM.bind_ok hrun
    obtain ⟨rfl, n, hcln, hdn⟩ := StateD_name_run hrel hname
    obtain ⟨un, s₂, hfresh, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨rfl, hbound⟩ := freshName_run hfresh
    obtain ⟨h, s₃, hin, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨histep, hpn, hdh⟩ :=
      internNNode_istep hok hoff
        (by intro c hc
            simp only [NNodeView.children, List.mem_singleton] at hc
            subst hc; exact nview_isSome_of_denote hdn) hin
    have hdh' : denoteN s₃.store.ns h = some (n.num k) := by
      rw [hdh]
      simp only [denoteNView, denoteN_ext hdn histep.ext, Option.map_some]
    obtain ⟨hv, hs⟩ := AM.pure_ok hrest3
    subst hs; subst hv
    refine ⟨histep.toParse hoff, hp.insertName hpn,
      { sc with names := sc.names.insert i (ConLeche.Name.num n k) }, ?_, ?_⟩
    · simp only [ConLeche.Frontend.parseNameEntryD, nameOf, nameOfF,
        ConLeche.Frontend.StateD.lk]
      simp only [hcln, ConLeche.Frontend.StateD.freshName,
        ← hrel.names.bound i, hbound, Bool.false_eq_true, ite_false]
      rfl
    · exact { StateDRel.ext histep.ext hrel with
        names := (StateDRel.ext histep.ext hrel).names.insert hdh' }

/-- con-leche: ConLeche/Frontend/ExportC.lean:240 parseLevelEntryD — a level
entry: four arms, each one `internLNode`.

The twin builds a level NODE where con-leche builds a `Level` constructor, so
each arm is one `internLNode_istep` (`Bridge/Frontend/Shared.lean`) and one
`denoteLView` unfolding; the children are table reads, and the guard is
`IdTableRel.bound` as in `parseNameEntryD_run`. -/
theorem parseLevelEntryD_run {s s' : AState} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) {sd sd' : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {i : Nat} {r : ConLeche.Frontend.LevelRec}
    (hrun : parseLevelEntryD sd i r s = .ok (sd', s')) :
    ParseStep s s' ∧ PersStateD sd' ∧
      ∃ sc', ConLeche.Frontend.parseLevelEntryD sc i r = .ok sc' ∧
        StateDRel s'.store sd' sc' := by
  rw [ConRon.Arena.Frontend.parseLevelEntryD.eq_def] at hrun
  obtain ⟨uf, s₀, hfresh, hrest⟩ := AM.bind_ok hrun
  obtain ⟨hs0, hbound⟩ := freshLevel_run hfresh
  rw [hs0] at hrest
  -- the four arms differ only in the node they intern
  have hcl : ∀ (l : LIdx) (s₃ : AState) (uP : Level), IStep s s₃ → PersL l →
      denoteL s₃.store.ls l = some uP →
      ∀ {x : StateD} {t : AState},
        (pure { sd with levels := sd.levels.insert i l } : AM StateD) s₃
          = .ok (x, t) →
      (∃ lP, ConLeche.Frontend.parseLevelEntryD sc i r = .ok
          { sc with levels := sc.levels.insert i lP } ∧ lP = uP) →
      ParseStep s t ∧ PersStateD x ∧
        ∃ sc', ConLeche.Frontend.parseLevelEntryD sc i r = .ok sc' ∧
          StateDRel t.store x sc' := by
    intro l s₃ uP histep hpl hdl x t hpure hcl
    obtain ⟨hv, hs⟩ := AM.pure_ok hpure
    subst hs; subst hv
    obtain ⟨lP, hclP, rfl⟩ := hcl
    exact ⟨histep.toParse hoff, hp.insertLevel hpl,
      { sc with levels := sc.levels.insert i lP }, hclP,
      { StateDRel.ext histep.ext hrel with
        levels := (StateDRel.ext histep.ext hrel).levels.insert hdl }⟩
  have hguard : ConLeche.Frontend.StateD.freshLevel sc i = .ok () := by
    simp only [ConLeche.Frontend.StateD.freshLevel, ← hrel.levels.bound i,
      hbound, Bool.false_eq_true, ite_false]
    rfl
  cases r with
  | succ u =>
    obtain ⟨lu, s₁, hlu, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, uP, hclu, hdlu⟩ := StateD_level_run hrel hlu
    rw [hs1] at hrest2
    obtain ⟨l, s₂, hin, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨histep, hpl, hdl⟩ :=
      internLNode_istep hok hoff
        (⟨by intro c hc
             simp only [LNodeView.lchildren, List.mem_singleton] at hc
             subst hc; exact lview_isSome_of_denote hdlu,
          by intro c hc; simp only [LNodeView.nchildren] at hc; exact absurd hc (by simp)⟩) hin
    refine hcl l s₂ uP.succ histep hpl ?_ hrest3 ⟨uP.succ, ?_, rfl⟩
    · rw [hdl]
      simp only [denoteLView, denoteL_ext hdlu histep.ext, Option.map_some]
    · simp only [ConLeche.Frontend.parseLevelEntryD, levelOf, levelOfF,
        ConLeche.Frontend.StateD.lk]
      simp only [hguard, hclu]
      rfl
  | max a b =>
    obtain ⟨la, s₁, hla, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, aP, hcla, hdla⟩ := StateD_level_run hrel hla
    rw [hs1] at hrest2
    obtain ⟨lb, s₂, hlb, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨hs2, bP, hclb, hdlb⟩ := StateD_level_run hrel hlb
    rw [hs2] at hrest3
    obtain ⟨l, s₃, hin, hrest4⟩ := AM.bind_ok hrest3
    obtain ⟨histep, hpl, hdl⟩ :=
      internLNode_istep hok hoff
        (⟨by intro c hc
             simp only [LNodeView.lchildren, List.mem_cons,
               List.not_mem_nil, or_false] at hc
             rcases hc with rfl | rfl
             · exact lview_isSome_of_denote hdla
             · exact lview_isSome_of_denote hdlb,
          by intro c hc; simp only [LNodeView.nchildren] at hc; exact absurd hc (by simp)⟩) hin
    refine hcl l s₃ (Level.max aP bP) histep hpl ?_ hrest4 ⟨Level.max aP bP, ?_, rfl⟩
    · rw [hdl]
      simp only [denoteLView, opt2_eq_some_iff]
      exact ⟨aP, bP, denoteL_ext hdla histep.ext, denoteL_ext hdlb histep.ext, rfl⟩
    · simp only [ConLeche.Frontend.parseLevelEntryD, levelOf, levelOfF,
        ConLeche.Frontend.StateD.lk]
      simp only [hguard, hcla, hclb]
      rfl
  | imax a b =>
    obtain ⟨la, s₁, hla, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, aP, hcla, hdla⟩ := StateD_level_run hrel hla
    rw [hs1] at hrest2
    obtain ⟨lb, s₂, hlb, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨hs2, bP, hclb, hdlb⟩ := StateD_level_run hrel hlb
    rw [hs2] at hrest3
    obtain ⟨l, s₃, hin, hrest4⟩ := AM.bind_ok hrest3
    obtain ⟨histep, hpl, hdl⟩ :=
      internLNode_istep hok hoff
        (⟨by intro c hc
             simp only [LNodeView.lchildren, List.mem_cons,
               List.not_mem_nil, or_false] at hc
             rcases hc with rfl | rfl
             · exact lview_isSome_of_denote hdla
             · exact lview_isSome_of_denote hdlb,
          by intro c hc; simp only [LNodeView.nchildren] at hc; exact absurd hc (by simp)⟩) hin
    refine hcl l s₃ (Level.imax aP bP) histep hpl ?_ hrest4 ⟨Level.imax aP bP, ?_, rfl⟩
    · rw [hdl]
      simp only [denoteLView, opt2_eq_some_iff]
      exact ⟨aP, bP, denoteL_ext hdla histep.ext, denoteL_ext hdlb histep.ext, rfl⟩
    · simp only [ConLeche.Frontend.parseLevelEntryD, levelOf, levelOfF,
        ConLeche.Frontend.StateD.lk]
      simp only [hguard, hcla, hclb]
      rfl
  | param n =>
    obtain ⟨hn, s₁, hnm, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, nP, hcln, hdn⟩ := StateD_name_run hrel hnm
    rw [hs1] at hrest2
    obtain ⟨l, s₂, hin, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨histep, hpl, hdl⟩ :=
      internLNode_istep hok hoff
        (⟨by intro c hc; simp only [LNodeView.lchildren] at hc; exact absurd hc (by simp),
          by intro c hc
             simp only [LNodeView.nchildren, List.mem_singleton] at hc
             subst hc; exact nview_isSome_of_denote hdn⟩) hin
    refine hcl l s₂ (Level.param nP) histep hpl ?_ hrest3 ⟨Level.param nP, ?_, rfl⟩
    · rw [hdl]
      have hdn' : denoteN s₂.store.ls.ns hn = some nP := denoteN_ext hdn histep.ext
      simp only [denoteLView, hdn', Option.map_some]
    · simp only [ConLeche.Frontend.parseLevelEntryD, levelOf, levelOfF,
        ConLeche.Frontend.StateD.lk]
      simp only [hguard, hcln]
      rfl

/-- con-leche: ConLeche/Frontend/ExportC.lean:259 parseExprEntryD — **the
expression entry, and the tier's real work**: ten constructors, each resolving
its children through the three tables and interning one node.  This is where
DESIGN §8.3's "the export's sharing is preserved exactly (lesson 25)" becomes
a theorem: the table hit is the same shared node on both sides, so the
denotation of the interned handle is con-leche's own `Expr` with con-leche's
own sharing.

Ten arms, each the same four moves — read the children out of the three
tables, intern the node (`internE_istep`, `internLsNode_istep` for the `const`
arm's one level-list node), transport the children's denotations across the
append, and write the table.  The `lam`/`forallE` arms are the `app` arm's
moves: a binder carries its type and its body and nothing else. -/
theorem parseExprEntryD_run {s s' : AState} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) {sd sd' : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {i : Nat} {r : ConLeche.Frontend.ExprRec}
    (hrun : parseExprEntryD sd i r s = .ok (sd', s')) :
    ParseStep s s' ∧ PersStateD sd' ∧
      ∃ sc', ConLeche.Frontend.parseExprEntryD sc i r = .ok sc' ∧
        StateDRel s'.store sd' sc' := by
  rw [ConRon.Arena.Frontend.parseExprEntryD.eq_def] at hrun
  obtain ⟨uf, s₀, hfresh, hrest⟩ := AM.bind_ok hrun
  obtain ⟨hs0, hbound⟩ := freshExpr_run hfresh
  rw [hs0] at hrest
  have hguard : ConLeche.Frontend.StateD.freshExpr sc i = .ok () := by
    simp only [ConLeche.Frontend.StateD.freshExpr, ← hrel.exprs.bound i,
      hbound, Bool.false_eq_true, ite_false]
    rfl
  -- the ten arms differ only in the node they intern and its children
  have hcl : ∀ (e : EIdx) (s₃ : AState) (eP : Expr), IStep s s₃ → PersE e →
      denoteE s₃.store e = some eP →
      ∀ {x : StateD} {t : AState},
        (pure { sd with exprs := sd.exprs.insert i e } : AM StateD) s₃
          = .ok (x, t) →
      ConLeche.Frontend.parseExprEntryD sc i r
          = .ok { sc with exprs := sc.exprs.insert i eP } →
      ParseStep s t ∧ PersStateD x ∧
        ∃ sc', ConLeche.Frontend.parseExprEntryD sc i r = .ok sc' ∧
          StateDRel t.store x sc' := by
    intro e s₃ eP histep hpe hde x t hpure hclP
    obtain ⟨hv, hs⟩ := AM.pure_ok hpure
    subst hs; subst hv
    exact ⟨histep.toParse hoff, hp.insertExpr hpe,
      { sc with exprs := sc.exprs.insert i eP }, hclP,
      { StateDRel.ext histep.ext hrel with
        exprs := (StateDRel.ext histep.ext hrel).exprs.insert hde }⟩
  cases r with
  | bvar k =>
    obtain ⟨e, s₁, hin, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨histep, hpe, hde⟩ := internE_istep hok hoff viewOK_bvar hin
    refine hcl e s₁ (.bvar k) histep hpe (by rw [hde]; rfl) hrest2 ?_
    simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF, hguard, ConLeche.Expr.mkBvar_eq]
    rfl
  | natVal k =>
    obtain ⟨e, s₁, hin, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨histep, hpe, hde⟩ := internE_istep hok hoff viewOK_lit hin
    refine hcl e s₁ (.lit (.natVal k)) histep hpe (by rw [hde]; rfl) hrest2 ?_
    simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF, hguard]
    rfl
  | strVal str =>
    obtain ⟨e, s₁, hin, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨histep, hpe, hde⟩ := internE_istep hok hoff viewOK_lit hin
    refine hcl e s₁ (.lit (.strVal str)) histep hpe (by rw [hde]; rfl) hrest2 ?_
    simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF, hguard]
    rfl
  | byteArrayVal b =>
    obtain ⟨e, s₁, hin, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨histep, hpe, hde⟩ := internE_istep hok hoff viewOK_lit hin
    refine hcl e s₁ (.lit (.byteArrayVal b)) histep hpe (by rw [hde]; rfl) hrest2 ?_
    simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF, hguard]
    rfl
  | sort u =>
    obtain ⟨lu, s₁, hlu, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, uP, hclu, hdlu⟩ := StateD_level_run hrel hlu
    rw [hs1] at hrest2
    obtain ⟨e, s₂, hin, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨histep, hpe, hde⟩ :=
      internE_istep hok hoff (viewOK_sort (lview_isSome_of_denote hdlu)) hin
    refine hcl e s₂ (.sort uP) histep hpe ?_ hrest3 ?_
    · rw [hde]
      simp only [denoteEView, denoteL_ext hdlu histep.ext, Option.map_some]
    · simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF,
      ConLeche.Frontend.StateD.lk]
      simp only [hguard, hclu]
      rfl
  | const n us =>
    obtain ⟨nm, s₁, hnm, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, nP, hcln, hdn⟩ := StateD_name_run hrel hnm
    rw [hs1] at hrest2
    obtain ⟨ls, s₂, hls, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨hs2, usP, hclus, hdls⟩ := StateD_levels_run hrel us hls
    rw [hs2] at hrest3
    obtain ⟨lsh, s₃, hlsn, hrest4⟩ := AM.bind_ok hrest3
    obtain ⟨histep1, hdlsh⟩ :=
      internLsNode_istep hok hoff
        (by intro c hc
            obtain ⟨u, hu⟩ := denoteLList_mem hdls c hc
            exact lview_isSome_of_denote
              (show denoteL s.store.lss.ls c = some u from hu)) hlsn
    obtain ⟨e, s₄, hin, hrest5⟩ := AM.bind_ok hrest4
    have hdlsh' : denoteLs s₃.store.lss lsh = some usP := by
      rw [hdlsh]
      exact denoteLListE_ext histep1.ext _ _ hdls
    obtain ⟨histep2, hpe, hde⟩ :=
      internE_istep histep1.ok histep1.off
        (viewOK_const (nview_isSome_of_denote (denoteN_ext hdn histep1.ext))
          (by obtain ⟨w, hw, -⟩ := Arena.denoteLs_view hdlsh'; rw [hw]; rfl)) hin
    refine hcl e s₄ (.const nP usP) (histep1.trans histep2) hpe ?_ hrest5 ?_
    · rw [hde]
      simp only [denoteEView, opt2_eq_some_iff]
      exact ⟨nP, usP, denoteN_ext hdn (histep1.ext.trans histep2.ext),
        histep2.ext.lss.lst lsh usP hdlsh', rfl⟩
    · simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF,
      ConLeche.Frontend.StateD.lk]
      simp only [hguard, hcln, hclus]
      rfl
  | app f a =>
    obtain ⟨hf, s₁, hef, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, fP, hclf, hdf⟩ := StateD_expr_run hrel hef
    rw [hs1] at hrest2
    obtain ⟨ha, s₂, hea, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨hs2, aP, hcla, hda⟩ := StateD_expr_run hrel hea
    rw [hs2] at hrest3
    obtain ⟨e, s₃, hin, hrest4⟩ := AM.bind_ok hrest3
    obtain ⟨histep, hpe, hde⟩ :=
      internE_istep hok hoff
        (viewOK_app (by rw [hdf]; rfl) (by rw [hda]; rfl)) hin
    refine hcl e s₃ (.app fP aP) histep hpe ?_ hrest4 ?_
    · rw [hde]
      simp only [denoteEView, opt2_eq_some_iff]
      exact ⟨fP, aP, denote_ext hdf histep.ext, denote_ext hda histep.ext, rfl⟩
    · simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF,
      ConLeche.Frontend.StateD.lk]
      simp only [hguard, hclf, hcla]
      rfl
  | lam ty bd =>
    obtain ⟨hty, s₁, hety, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, tyP, hclty, hdty⟩ := StateD_expr_run hrel hety
    rw [hs1] at hrest2
    obtain ⟨hbd, s₂, hebd, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨hs2, bdP, hclbd, hdbd⟩ := StateD_expr_run hrel hebd
    rw [hs2] at hrest3
    obtain ⟨e, s₄, hin, hrest5⟩ := AM.bind_ok hrest3
    obtain ⟨histep, hpe, hde⟩ :=
      internE_istep hok hoff
        (viewOK_lam (by rw [hdty]; rfl) (by rw [hdbd]; rfl)) hin
    refine hcl e s₄ (.lam tyP bdP) histep hpe ?_ hrest5 ?_
    · rw [hde]
      simp only [denoteEView, opt2_eq_some_iff]
      exact ⟨tyP, bdP, denote_ext hdty histep.ext, denote_ext hdbd histep.ext,
        rfl⟩
    · simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF,
      ConLeche.Frontend.StateD.lk]
      simp only [hguard, hclty, hclbd]
      rfl
  | forallE ty bd =>
    obtain ⟨hty, s₁, hety, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, tyP, hclty, hdty⟩ := StateD_expr_run hrel hety
    rw [hs1] at hrest2
    obtain ⟨hbd, s₂, hebd, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨hs2, bdP, hclbd, hdbd⟩ := StateD_expr_run hrel hebd
    rw [hs2] at hrest3
    obtain ⟨e, s₄, hin, hrest5⟩ := AM.bind_ok hrest3
    obtain ⟨histep, hpe, hde⟩ :=
      internE_istep hok hoff
        (viewOK_forallE (by rw [hdty]; rfl) (by rw [hdbd]; rfl)) hin
    refine hcl e s₄ (.forallE tyP bdP) histep hpe ?_ hrest5 ?_
    · rw [hde]
      simp only [denoteEView, opt2_eq_some_iff]
      exact ⟨tyP, bdP, denote_ext hdty histep.ext, denote_ext hdbd histep.ext,
        rfl⟩
    · simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF,
      ConLeche.Frontend.StateD.lk]
      simp only [hguard, hclty, hclbd]
      rfl
  | letE ty vl bd =>
    obtain ⟨hty, s₁, hety, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, tyP, hclty, hdty⟩ := StateD_expr_run hrel hety
    rw [hs1] at hrest2
    obtain ⟨hvl, s₂, hevl, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨hs2, vlP, hclvl, hdvl⟩ := StateD_expr_run hrel hevl
    rw [hs2] at hrest3
    obtain ⟨hbd, s₃, hebd, hrest4⟩ := AM.bind_ok hrest3
    obtain ⟨hs3, bdP, hclbd, hdbd⟩ := StateD_expr_run hrel hebd
    rw [hs3] at hrest4
    obtain ⟨e, s₄, hin, hrest5⟩ := AM.bind_ok hrest4
    obtain ⟨histep, hpe, hde⟩ :=
      internE_istep hok hoff
        (viewOK_letE (by rw [hdty]; rfl) (by rw [hdvl]; rfl)
          (by rw [hdbd]; rfl)) hin
    refine hcl e s₄ (.letE tyP vlP bdP) histep hpe ?_ hrest5 ?_
    · rw [hde]
      simp only [denoteEView, opt3_eq_some_iff]
      exact ⟨tyP, vlP, bdP, denote_ext hdty histep.ext,
        denote_ext hdvl histep.ext, denote_ext hdbd histep.ext, rfl⟩
    · simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF,
      ConLeche.Frontend.StateD.lk]
      simp only [hguard, hclty, hclvl, hclbd]
      rfl
  | proj tn ix sub =>
    obtain ⟨hn, s₁, hnm, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs1, nP, hcln, hdn⟩ := StateD_name_run hrel hnm
    rw [hs1] at hrest2
    obtain ⟨hs, s₂, hes, hrest3⟩ := AM.bind_ok hrest2
    obtain ⟨hs2, subP, hclsub, hdsub⟩ := StateD_expr_run hrel hes
    rw [hs2] at hrest3
    obtain ⟨e, s₃, hin, hrest4⟩ := AM.bind_ok hrest3
    obtain ⟨histep, hpe, hde⟩ :=
      internE_istep hok hoff
        (viewOK_proj (nview_isSome_of_denote hdn) (by rw [hdsub]; rfl)) hin
    refine hcl e s₃ (.proj nP ix subP) histep hpe ?_ hrest4 ?_
    · rw [hde]
      simp only [denoteEView, opt2_eq_some_iff]
      exact ⟨nP, subP, denoteN_ext hdn histep.ext,
        denote_ext hdsub histep.ext, rfl⟩
    · simp only [ConLeche.Frontend.parseExprEntryD, exprOf, exprOfF,
      ConLeche.Frontend.StateD.lk]
      simp only [hguard, hcln, hclsub]
      rfl

/-! ## The declaration records -/

/-- con-leche: ConLeche/Frontend/ExportC.lean:284 parseCVD — a constant's
header: a name, a level-parameter list and a type.

Three reads plus `StateD_names_run`'s list induction; nothing moves. -/
theorem parseCVD_run {s s' : AState} (hok : StateOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    {cvr : ConLeche.Frontend.CVRec} {cv : IConstantVal}
    (hrun : parseCVD sd cvr s = .ok (cv, s')) :
    s' = s ∧ ∃ c, cvOfF sc.name sc.level sc.expr cvr = .ok c ∧
      denoteCV s.store cv = some c := by
  rw [parseCVD] at hrun
  obtain ⟨nm, s₁, hname, h1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, n, hcln, hdn⟩ := StateD_name_run hrel hname
  subst hs1
  obtain ⟨ty, s₂, hty, h2⟩ := AM.bind_ok h1
  obtain ⟨hs2, e, hclty, hdty⟩ := getDeclD_run hrel hty
  subst hs2
  obtain ⟨lps, s₃, hlps, h3⟩ := AM.bind_ok h2
  obtain ⟨hs3, xs, hcllps, hdlps⟩ := StateD_names_run hrel cvr.levelParams hlps
  subst hs3
  obtain ⟨hv, hst⟩ := AM.pure_ok h3
  subst hv; subst hst
  refine ⟨rfl, ⟨n, xs, e⟩, ?_, by simp only [denoteCV, hdn, hdlps, hdty]⟩
  rw [cvOfF]
  simp only [hcln, hclty, hcllps]
  rfl

/-- con-leche: ConLeche/Frontend/ExportC.lean:65-72 pushDecl — one parsed
record, appended.  `pushDecl` is a plain state update, so the whole frame is
`s' = s`. -/
theorem pushDecl_run {s s' : AState} {sd sd' : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {d : IDeclaration} {dP : Declaration}
    (hpd : PersDecl d)
    (hd : ConRon.Arena.Frontend.denoteDecl s.store d = some dP)
    (hrun : pushDecl sd d s = .ok (sd', s')) :
    s' = s ∧ PersStateD sd' ∧
      StateDRel s.store sd' (ConLeche.Frontend.pushDecl sc dP) := by
  rw [pushDecl] at hrun
  obtain ⟨hv, hst⟩ := AM.pure_ok hrun
  subst hv; subst hst
  rw [ConLeche.Frontend.pushDecl]
  have hone : denoteDeclArray s'.store #[d] = some #[dP] := by
    rw [denoteDeclArray_iff]
    simp only [denoteDecls, hd]
  have hdecls : denoteDeclArray s'.store (sd.decls.push d)
      = some (sc.decls.push dP) := by
    have h := denoteDeclArray_append hrel.decls hone
    simpa only [Array.push_eq_append] using h
  refine ⟨rfl, ?_,
    { hrel with decls := hdecls }⟩
  refine { hp with decls := ?_ }
  intro x hx
  rcases Array.mem_push.mp hx with h | h
  · exact hp.decls x h
  · subst h; exact hpd

/-- con-leche: ConLeche/Frontend/ExportC.lean:347 parseRuleD — one recursor
rule.

`StateD_name_run` and `getDeclD_run`; the install-computed fields carry
con-leche's own parse placeholders on both sides. -/
theorem parseRuleD_run {s s' : AState} (hok : StateOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    {ru : ConLeche.Frontend.RuleRec} {rl : IRecRule}
    (hrun : parseRuleD sd ru s = .ok (rl, s')) :
    s' = s ∧ ∃ r, ruleOfF sc.name sc.level sc.expr ru = .ok r ∧
      denoteRule s.store rl = some r := by
  rw [parseRuleD] at hrun
  obtain ⟨c, s₁, hname, h1⟩ := AM.bind_ok hrun
  obtain ⟨hs1, n, hcln, hdn⟩ := StateD_name_run hrel hname
  subst hs1
  obtain ⟨rh, s₂, hrhs, h2⟩ := AM.bind_ok h1
  obtain ⟨hs2, e, hclr, hde⟩ := getDeclD_run hrel hrhs
  subst hs2
  obtain ⟨hv, hst⟩ := AM.pure_ok h2
  subst hv; subst hst
  refine ⟨rfl, RecRule.mk n ru.nfields .plain e, ?_,
    by simp only [denoteRule, hdn, hde, denoteFire]⟩
  rw [ruleOfF]
  simp only [hcln, hclr]
  rfl

/-- con-leche: ConLeche/Frontend/ExportC.lean:346-349 parseRuleD — the rule
list, `mapM`ed: an inductive record's recursors carry one apiece
(`installIndD_run`). -/
theorem parseRules_run {s : AState} (hok : StateOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc) :
    ∀ (rus : List ConLeche.Frontend.RuleRec) {rls : List IRecRule}
      {s' : AState}, (rus.mapM (parseRuleD sd)) s = .ok (rls, s') →
      s' = s ∧ ∃ rs, rus.mapM (ruleOfF sc.name sc.level sc.expr) = .ok rs ∧
        denoteRules s.store rls = some rs := by
  intro rus
  induction rus with
  | nil =>
    intro rls s' hrun
    simp only [List.mapM_nil] at hrun
    obtain ⟨hv, hst⟩ := AM.pure_ok hrun
    subst hv; subst hst
    exact ⟨rfl, [], rfl, rfl⟩
  | cons ru rus ih =>
    intro rls s' hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨rl, s₁, hone, hrest⟩ := AM.bind_ok hrun
    obtain ⟨hs1, r, hclr, hdr⟩ := parseRuleD_run hok hrel hone
    rw [hs1] at hrest
    obtain ⟨rls', s₂, hmany, hrest2⟩ := AM.bind_ok hrest
    obtain ⟨hs2, rs, hclrs, hdrs⟩ := ih hmany
    rw [hs2] at hrest2
    obtain ⟨hv, hst⟩ := AM.pure_ok hrest2
    subst hv; subst hst
    refine ⟨rfl, r :: rs, ?_, ?_⟩
    · simp only [List.mapM_cons, hclr, hclrs]
      rfl
    · simp only [denoteRules, hdr, hdrs]

/-- con-leche: none — the accumulator's own step: a name pushed on both
sides.  (`Bridge/Frontend/Prepare.lean`'s `usedConsts` accumulator and
`installIndD`'s `inModelled` both read it, so it lives here, below both.) -/
theorem denoteNList_snoc {st : NStore} :
    ∀ {l : List NIdx} {lP : List ConLeche.Name} {n : NIdx}
      {nP : ConLeche.Name}, denoteNList st l = some lP →
      denoteN st n = some nP → denoteNList st (l ++ [n]) = some (lP ++ [nP]) := by
  intro l
  induction l with
  | nil =>
    intro lP n nP hl hn
    simp only [denoteNList, Option.some.injEq] at hl
    subst hl
    simp only [List.nil_append, denoteNList, hn]
  | cons a as ih =>
    intro lP n nP hl hn
    rw [denoteNList] at hl
    cases ha : denoteN st a with
    | none => rw [ha] at hl; simp at hl
    | some x =>
      cases has : denoteNList st as with
      | none => rw [ha, has] at hl; simp at hl
      | some xs =>
        rw [ha, has] at hl
        simp only [Option.some.injEq] at hl
        subst hl
        simp only [List.cons_append, denoteNList, ha, ih has hn]

/-! ## `validateIndD`'s machinery

`validateIndD` is the tier's one function written with `for` loops and early
`return`s, on both sides.  The two loops are not the same term — the twin's
reads names through the store and its early exits carry its own messages —
so the proof never compares loop terms (both states are `Prod`s, `(none,
ordered, j)`, since task #201 dropped `backward.do.legacy`): `forIn_sim`
relates a read-only `AM` loop to an `Except String` one through ANY relation on
the two states, and every step is proved by splitting the twin's branch and
taking con-leche's same branch.  The steps are written once as the tactic
macros below. -/

/-- con-leche: none — `Except`'s bind at a success, as a rewrite. -/
theorem except_ok_bind {ε α β : Type} (a : α) (f : α → Except ε β) :
    (Except.ok a >>= f) = f a := rfl

/-- con-leche: none — `ListRel` at equality, on one list. -/
theorem ListRel.refl_eq {α : Type} : ∀ (xs : List α), ListRel (fun a b => a = b) xs xs
  | [] => ListRel.nil
  | _ :: xs => ListRel.cons rfl (ListRel.refl_eq xs)

/-- con-leche: none — a message readback in a verdict branch moves nothing:
the run continues at the same state with whatever name came back. -/
theorem readName_bind {α : Type} {h : NIdx} {f : ConLeche.Name → AM α} {s : AState}
    {p : α × AState} (hrun : (readName h >>= f) s = .ok p) :
    ∃ x, f x s = .ok p := by
  obtain ⟨x, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, -⟩ := readName_run h1
  exact ⟨x, h2⟩

/-- con-leche: none — `except_bind_of` with the answer left existential, the
shape a loop step's obligation has. -/
theorem except_bind_ex {ε α β : Type} {m : Except ε α} {k : α → Except ε β}
    {Q : α → Prop} {P : Prop} {T : β → Prop} (hm : ∃ a, m = .ok a ∧ Q a)
    (hk : ∀ a, Q a → P ∧ ∃ v, k a = .ok v ∧ T v) :
    P ∧ ∃ v, (m >>= k) = .ok v ∧ T v := by
  obtain ⟨a, rfl, hq⟩ := hm
  exact hk a hq

/-- con-leche: ConLeche/Frontend/ExportC.lean:235-373 validateIndF — the
validated constructors, each with the type that lists it (its `induct`): the
same records, the family handle denoting the family's name. -/
def CtsRel (st : NStore) (a : List (ConLeche.Frontend.IndCtorRec × NIdx))
    (b : List (ConLeche.Frontend.IndCtorRec × ConLeche.Name)) : Prop :=
  ListRel (fun p q => p.1 = q.1 ∧ denoteN st p.2 = some q.2) a b

/-- con-leche: none — `CtsRel` at one more pushed constructor. -/
theorem CtsRel.snoc {st : NStore} :
    ∀ {a : List (ConLeche.Frontend.IndCtorRec × NIdx)}
      {b : List (ConLeche.Frontend.IndCtorRec × ConLeche.Name)},
      CtsRel st a b → ∀ (c : ConLeche.Frontend.IndCtorRec) {t : NIdx} {T : ConLeche.Name},
      denoteN st t = some T → CtsRel st (a ++ [(c, t)]) (b ++ [(c, T)]) := by
  intro a b h
  induction h with
  | nil => intro c t T ht; exact ListRel.cons ⟨rfl, ht⟩ ListRel.nil
  | cons hab _ ih => intro c t T ht; exact ListRel.cons hab (ih c ht)

/-- con-leche: none — `CtsRel.snoc` at the two loops' arrays. -/
theorem CtsRel.push {st : NStore} {a : Array (ConLeche.Frontend.IndCtorRec × NIdx)}
    {b : Array (ConLeche.Frontend.IndCtorRec × ConLeche.Name)}
    (h : CtsRel st a.toList b.toList) (c : ConLeche.Frontend.IndCtorRec) {t : NIdx}
    {T : ConLeche.Name} (ht : denoteN st t = some T) :
    CtsRel st (a.push (c, t)).toList (b.push (c, T)).toList := by
  simp only [Array.toList_push]
  exact CtsRel.snoc h c ht

/-- con-leche: ConLeche/Frontend/ExportC.lean:412-413 validateIndD — the two
answers agree: a verdict against a verdict of the same KIND (`VerdictRel`, the
relation the capstone reads), the validated constructors and count against
the same ones (`CtsRel`: the family handles denote the family names). -/
def VRes (st : NStore) : RecordVerdict ⊕ (List (ConLeche.Frontend.IndCtorRec × NIdx) × Nat) →
    ConLeche.Frontend.RecordVerdict ⊕ (List (ConLeche.Frontend.IndCtorRec × ConLeche.Name) × Nat) →
    Prop
  | .inl v, .inl w => VerdictRel v w
  | .inr p, .inr q => CtsRel st p.1 q.1 ∧ p.2 = q.2
  | _, _ => False

/-- con-leche: none — what a loop of `validateIndD` carries in its early-exit
slot: nothing, or an `.invalid` verdict, on each side.  Every `return` inside
the two loops is an `.invalid`, and this is what lets the two answers be
related without the verdict strings (which name handles on one side and names
on the other). -/
def VInv (o : Option (RecordVerdict ⊕ (List (ConLeche.Frontend.IndCtorRec × NIdx) × Nat)))
    (p : Option (ConLeche.Frontend.RecordVerdict ⊕
      (List (ConLeche.Frontend.IndCtorRec × ConLeche.Name) × Nat))) :
    Prop :=
  (∀ x, o = some x → ∃ m, x = .inl (.invalid m)) ∧
    (∀ y, p = some y → ∃ m, y = .inl (.invalid m))

theorem VInv.nil : VInv none none :=
  ⟨(fun _ h => by cases h), (fun _ h => by cases h)⟩

theorem VInv.inv {m m' : String} :
    VInv (some (.inl (.invalid m))) (some (.inl (.invalid m'))) :=
  ⟨(fun _ h => by cases h; exact ⟨_, rfl⟩), (fun _ h => by cases h; exact ⟨_, rfl⟩)⟩

theorem VInv.res {st : NStore}
    {a : RecordVerdict ⊕ (List (ConLeche.Frontend.IndCtorRec × NIdx) × Nat)}
    {w : ConLeche.Frontend.RecordVerdict ⊕ (List (ConLeche.Frontend.IndCtorRec × ConLeche.Name) × Nat)}
    (h : VInv (some a) (some w)) : VRes st a w := by
  obtain ⟨m, rfl⟩ := h.1 a rfl
  obtain ⟨m', rfl⟩ := h.2 w rfl
  trivial

/-- con-leche: none — two `ForInStep`s agree in kind and relate. -/
def StepRel {β γ : Type} (R : β → γ → Prop) : ForInStep β → ForInStep γ → Prop
  | .yield b, .yield c => R b c
  | .done b, .done c => R b c
  | _, _ => False

/-- con-leche: none — a read-only `AM` loop against an `Except String` one. -/
theorem forIn_sim {α α' β γ : Type} {P : α → α' → Prop} {R : β → γ → Prop}
    {f : α → β → AM (ForInStep β)} {g : α' → γ → Except String (ForInStep γ)}
    {s : AState}
    (hstep : ∀ x y b c s' r, P x y → R b c → f x b s = .ok (r, s') →
        s' = s ∧ ∃ r', g y c = .ok r' ∧ StepRel R r r') :
    ∀ {xs : List α} {ys : List α'}, ListRel P xs ys →
      ∀ {b : β} {c : γ} {s' : AState} {b' : β}, R b c →
        forIn xs b f s = .ok (b', s') →
        ∃ c', forIn ys c g = .ok c' ∧ (s' = s ∧ R b' c') := by
  intro xs ys hxy
  induction hxy with
  | nil =>
    intro b c s' b' hR hrun
    rw [List.forIn_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨c, by rw [List.forIn_nil]; rfl, rfl, hR⟩
  | @cons x y xs ys hP _ ih =>
    intro b c s' b' hR hrun
    rw [List.forIn_cons] at hrun
    obtain ⟨r, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hs1, r', hg, hsr⟩ := hstep x y b c s₁ r hP hR h1
    rw [hs1] at h2
    rw [List.forIn_cons, hg]
    cases r with
    | done b1 =>
      cases r' with
      | done c1 =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok h2
        exact ⟨c1, rfl, rfl, hsr⟩
      | yield c1 => exact absurd hsr (by simp [StepRel])
    | yield b1 =>
      cases r' with
      | yield c1 => exact ih hsr h2
      | done c1 => exact absurd hsr (by simp [StepRel])

/-- con-leche: none — a read-only `AM` `mapM` against an `Except String` one. -/
theorem mapM_sim {α β γ : Type} {P : β → γ → Prop}
    {f : α → AM β} {g : α → Except String γ} {s : AState}
    (hf : ∀ x b s', f x s = .ok (b, s') → s' = s ∧ ∃ c, g x = .ok c ∧ P b c) :
    ∀ (xs : List α) {bs : List β} {s' : AState}, xs.mapM f s = .ok (bs, s') →
      s' = s ∧ ∃ cs, xs.mapM g = .ok cs ∧ ListRel P bs cs := by
  intro xs
  induction xs with
  | nil =>
    intro bs s' hrun
    simp only [List.mapM_nil] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, [], rfl, ListRel.nil⟩
  | cons x xs ih =>
    intro bs s' hrun
    simp only [List.mapM_cons] at hrun
    obtain ⟨b, s₁, h1, h2⟩ := AM.bind_ok hrun
    obtain ⟨hs1, c, hc, hbc⟩ := hf x b s₁ h1
    rw [hs1] at h2
    obtain ⟨bs', s₂, h3, h4⟩ := AM.bind_ok h2
    obtain ⟨hs2, cs, hcs, hrel⟩ := ih h3
    rw [hs2] at h4
    obtain ⟨rfl, rfl⟩ := AM.pure_ok h4
    refine ⟨rfl, c :: cs, ?_, ListRel.cons hbc hrel⟩
    simp only [List.mapM_cons, hc, hcs]
    rfl

/-- con-leche: none — `storeFuel` reads the store and moves nothing. -/
theorem storeFuel_run {s s' : AState} {n : Nat} (hrun : storeFuel s = .ok (n, s')) :
    s' = s := by
  rw [storeFuel] at hrun
  obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, rfl⟩ := AM.get_ok h1
  exact (AM.pure_ok h2).2

/-- con-leche: none — `viewN` in run form, off `Bridge/Specs.lean`'s
triple. -/
theorem viewN_run {s s' : AState} {h : NIdx} {v : NNodeView}
    (hrun : viewN h s = .ok (v, s')) : s' = s ∧ s.store.ns.view h = some v :=
  AM.of_run (P := fun t => t = s) rfl hrun (viewN_spec s h)

/-- con-leche: none — the name-side counterpart of `Bridge/Rel.lean`'s
denote-inversion layer, at the one constructor `validateIndD_run'` reads: a
handle whose view is `.str p t` denotes `.str q t` with `p` denoting `q`.
`Arena/WFProofs.lean` has the two halves (`denoteN_unfold`, `denoteNView_str`);
this is their composition. -/
theorem denoteN_str_inv {st : NStore} {rk : NIdx → Nat} (hw : Arena.NWFAt st rk)
    {i p : NIdx} {t : String} (hv : st.view i = some (.str p t))
    {x : ConLeche.Name} (hd : denoteN st i = some x) :
    ∃ q, x = .str q t ∧ denoteN st p = some q := by
  rw [denoteN_unfold hw hv, denoteNView, Option.map_eq_some_iff] at hd
  obtain ⟨q, hq, hx⟩ := hd
  exact ⟨q, hx.symm, hq⟩

/-- con-leche: none — the same inversion the other way round: the DENOTED name
is a `.str`, so the handle's view is, whatever the view was known to be.
`Arena/WFProofs.lean`'s `denoteNView_str` under `denoteN_unfold`. -/
theorem view_str_of_denoteN {st : NStore} {rk : NIdx → Nat}
    (hw : Arena.NWFAt st rk) {i : NIdx} {v : NNodeView}
    (hv : st.view i = some v) {q : ConLeche.Name} {t : String}
    (hd : denoteN st i = some (.str q t)) :
    ∃ p, v = .str p t ∧ denoteN st p = some q := by
  rw [denoteN_unfold hw hv] at hd
  exact denoteNView_str hd

/-- con-leche: ConLeche/Frontend/ExportC.lean:342-344 indPiTeleLen — the
constructor's own `∀`-telescope length, a read-only fuel walk. -/
theorem indPiTeleLen_run {s : AState} (hok : StateOK s) :
    ∀ (fuel : Nat) {h : EIdx} {e : Expr} (_ : denoteE s.store h = some e)
      {n : Nat} {s' : AState} (_ : indPiTeleLen fuel h s = .ok (n, s')),
      s' = s ∧ n = ConLeche.Frontend.indPiTeleLen e := by
  intro fuel
  induction fuel with
  | zero =>
    intro h e he n s' hrun
    rw [indPiTeleLen] at hrun
    exact absurd (AM.fail_ok hrun) (by simp)
  | succ fuel ih =>
    intro h e he n s' hrun
    rw [indPiTeleLen] at hrun
    obtain ⟨v, s₁, hv, hrest⟩ := AM.bind_ok hrun
    obtain ⟨hs1, hview⟩ := view_run hv
    rw [hs1] at hrest
    have hde : denoteEView s.store v = some e := by
      rw [denoteE_view_eq hok.wf hview] at he; exact he
    cases v
    case forallE ty body =>
      obtain ⟨et, eb, rfl, -, hb⟩ := denote_forallE_inv hok.wf hview he
      obtain ⟨k, s₂, hgo, hrest2⟩ := AM.bind_ok hrest
      obtain ⟨rfl, rfl⟩ := ih hb hgo
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrest2
      exact ⟨rfl, rfl⟩
    all_goals
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrest
      refine ⟨rfl, ?_⟩
      cases e with
      | forallE x y =>
        obtain ⟨_, _, hc, -, -⟩ := denoteEView_forallE hde
        exact absurd hc (by simp)
      | _ => rfl

/-- con-leche: ConLeche/Kernel/Env.lean:583-586 Expr.piSortTeleLen? — the
read-only walk in this tier's `s' = s` frame (`Bridge/Inductives/Rel.lean`'s
`piSortTeleLen?_spec` states it at `PStep`, which is weaker than the walk). -/
theorem piSortTeleLen?_run {s : AState} (hok : StateOK s) :
    ∀ (fuel : Nat) {h : EIdx} {e : Expr} (_ : denoteE s.store h = some e)
      {o : Option Nat} {s' : AState} (_ : piSortTeleLen? fuel h s = .ok (o, s')),
      s' = s ∧ o = e.piSortTeleLen? := by
  intro fuel
  induction fuel with
  | zero =>
    intro h e he o s' hrun
    rw [piSortTeleLen?] at hrun
    exact absurd (AM.fail_ok hrun) (by simp)
  | succ fuel ih =>
    intro h e he o s' hrun
    rw [piSortTeleLen?] at hrun
    obtain ⟨v, s₁, hv, hrest⟩ := AM.bind_ok hrun
    obtain ⟨hs1, hview⟩ := view_run hv
    rw [hs1] at hrest
    have hde : denoteEView s.store v = some e := by
      rw [denoteE_view_eq hok.wf hview] at he; exact he
    cases v
    case forallE ty body =>
      obtain ⟨et, eb, rfl, -, hb⟩ := denote_forallE_inv hok.wf hview he
      obtain ⟨k, s₂, hgo, hrest2⟩ := AM.bind_ok hrest
      obtain ⟨rfl, rfl⟩ := ih hb hgo
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrest2
      exact ⟨rfl, rfl⟩
    case sort u =>
      obtain ⟨l, rfl, -⟩ := denote_sort_inv hok.wf hview he
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrest
      exact ⟨rfl, rfl⟩
    all_goals
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrest
      refine ⟨rfl, ?_⟩
      cases e with
      | forallE x y =>
        obtain ⟨_, _, hc, -, -⟩ := denoteEView_forallE hde
        exact absurd hc (by simp)
      | sort l =>
        obtain ⟨_, hc, -⟩ := denoteEView_sort hde
        exact absurd hc (by simp)
      | _ => rfl

/-- con-leche: none — a handle in a denoting list is there exactly when its
name is in the denoted list: the function half one way, `denoteN_inj` the
other. -/
theorem ListRel.mem_iff_denoteN {st : NStore} (hw : NStoreWF st) :
    ∀ {hs : List NIdx} {ns : List ConLeche.Name},
      ListRel (fun h n => denoteN st h = some n) hs ns →
      ∀ {a : NIdx} {b : ConLeche.Name}, denoteN st a = some b →
        (a ∈ hs ↔ b ∈ ns) := by
  intro hs ns hr
  induction hr with
  | nil => intro a b _; simp
  | @cons x y xs ys hxy _ ih =>
    intro a b hab
    simp only [List.mem_cons, ih hab]
    constructor
    · rintro (rfl | h)
      · exact Or.inl (Option.some.inj (hab.symm.trans hxy))
      · exact Or.inr h
    · rintro (rfl | h)
      · exact Or.inl (denoteN_inj hw hab hxy)
      · exact Or.inr h

/-- con-leche: none — the duplicate-constructor guard agrees: a handle list is
duplicate-free exactly when its denotation is (`denoteN_inj`). -/
theorem ListRel.nodup_iff_denoteN {st : NStore} (hw : NStoreWF st) :
    ∀ {hs : List NIdx} {ns : List ConLeche.Name},
      ListRel (fun h n => denoteN st h = some n) hs ns → (hs.Nodup ↔ ns.Nodup) := by
  intro hs ns hr
  induction hr with
  | nil => simp
  | @cons x y xs ys hxy hr ih =>
    simp only [List.nodup_cons, ih, ListRel.mem_iff_denoteN hw hr hxy]

/-- con-leche: none — `ListRel` through `flatten`. -/
theorem ListRel.flatten {α β : Type} {P : α → β → Prop} :
    ∀ {xss : List (List α)} {yss : List (List β)},
      ListRel (ListRel P) xss yss → ListRel P xss.flatten yss.flatten := by
  intro xss yss h
  induction h with
  | nil => exact ListRel.nil
  | @cons xs ys _ _ hxy _ ih =>
    simp only [List.flatten_cons]
    induction hxy with
    | nil => simpa using ih
    | cons hab _ ih2 => exact ListRel.cons hab ih2

/-- con-leche: none — `ListRel` through `zip`. -/
theorem ListRel.zip {α β γ δ : Type} {P : α → β → Prop} {Q : γ → δ → Prop} :
    ∀ {xs : List α} {ys : List β} {zs : List γ} {ws : List δ},
      ListRel P xs ys → ListRel Q zs ws →
      ListRel (fun p q => P p.1 q.1 ∧ Q p.2 q.2) (xs.zip zs) (ys.zip ws) := by
  intro xs ys zs ws h1
  induction h1 generalizing zs ws with
  | nil => intro _; exact ListRel.nil
  | cons hab _ ih =>
    intro h2
    cases h2 with
    | nil => exact ListRel.nil
    | cons hcd hr => exact ListRel.cons ⟨hab, hcd⟩ (ih hr)

/-- con-leche: none — the constructor index `validateIndD` builds, keyed by
handle against con-leche's keyed by name: the two agree at every handle that
denotes (`denoteN_inj` at the insert). -/
theorem ctorIx_fold_rel {st : NStore} (hw : NStoreWF st) :
    ∀ {hs : List NIdx} {ns : List ConLeche.Name},
      ListRel (fun h n => denoteN st h = some n) hs ns →
      ∀ {m : Std.HashMap NIdx Nat} {mc : Std.HashMap ConLeche.Name Nat} (i : Nat),
        (∀ h n, denoteN st h = some n → m[h]? = mc[n]?) →
        ∀ h n, denoteN st h = some n →
          (hs.foldl (fun (mi : Std.HashMap NIdx Nat × Nat) n =>
              (mi.1.insert n mi.2, mi.2 + 1)) (m, i)).1[h]?
            = (ns.foldl (fun (mi : Std.HashMap ConLeche.Name Nat × Nat) n =>
              (mi.1.insert n mi.2, mi.2 + 1)) (mc, i)).1[n]? := by
  intro hs ns hr
  induction hr with
  | nil => intro m mc i hm h n hn; exact hm h n hn
  | @cons x y xs ys hxy _ ih =>
    intro m mc i hm
    simp only [List.foldl_cons]
    apply ih
    intro h n hn
    rw [Std.HashMap.getElem?_insert, Std.HashMap.getElem?_insert]
    by_cases hxh : x = h
    · subst hxh
      obtain rfl : y = n := Option.some.inj (hxy.symm.trans hn)
      simp
    · have hyn : y ≠ n := by
        intro hc; subst hc; exact hxh (denoteN_inj hw hxy hn)
      rw [ite_eq_right (by simpa using hxh), ite_eq_right (by simpa using hyn)]
      exact hm h n hn

set_option hygiene false in
/-- con-leche: none — `validateIndD`'s constructor-loop step after the
`induct` guard: the constructor's own `∀`-telescope against its declared field
count. -/
macro "vind_ctor_num" : tactic => `(tactic| (
  obtain ⟨cty, s₃, hcty, hsti⟩ := AM.bind_ok hsti
  obtain ⟨hs3, ctyC, hctyC, hdcty⟩ := getDeclD_run hrel hcty
  rw [hs3] at hsti
  rw [hctyC, except_ok_bind]
  obtain ⟨tele, s₃, htele, hsti⟩ := AM.bind_ok hsti
  obtain ⟨hs3, rfl⟩ := indPiTeleLen_run hok fuel hdcty htele
  rw [hs3] at hsti
  obtain ⟨nf, s₃, hnf, hsti⟩ := AM.bind_ok hsti
  obtain ⟨hs3, rfl⟩ := addWord_run hnf
  rw [hs3] at hsti
  split at hsti
  · rename_i hnf; rw [ite_eq_left hnf]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hsti
    exact ⟨rfl, _, rfl, ⟨rfl, VInv.nil, (by show _ + 1 = _ + 1; rw [hj]), CtsRel.push hord2 c hdT⟩⟩
  · rename_i hnf; rw [ite_eq_right hnf]
    obtain ⟨x, hsti⟩ := readName_bind hsti
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hsti
    exact ⟨rfl, _, rfl, ⟨rfl, VInv.inv, hj, hord2⟩⟩))

set_option hygiene false in
/-- con-leche: none — `validateIndD`'s constructor-loop step after the
`cidx` guard: the `induct` guard, a handle comparison against a name one
(`denoteN_inj`). -/
macro "vind_ctor_ind" : tactic => `(tactic| (
  cases hind : c.induct with
  | none =>
    simp only [hind] at hsti ⊢
    vind_ctor_num
  | some iw =>
    simp only [hind] at hsti ⊢
    obtain ⟨iwn, s₂, hiw, hsti⟩ := AM.bind_ok hsti
    obtain ⟨hs2, iwnC, hiwC, hdiw⟩ := StateD_name_run hrel hiw
    rw [hs2] at hsti
    rw [hiwC, except_ok_bind]
    have hbeq : (iwn == tn.1) = (iwnC == tnC.1) := by
      by_cases he : iwn = tn.1
      · rw [he] at hdiw
        rw [he, Option.some.inj (hdiw.symm.trans hdT), beq_self_eq_true, beq_self_eq_true]
      · have hne : iwnC ≠ tnC.1 := by
          intro hc; rw [hc] at hdiw; exact he (denoteN_inj hnw hdiw hdT)
        rw [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hne]
    split at hsti
    · rename_i hiT; rw [hbeq] at hiT; rw [ite_eq_left hiT]
      vind_ctor_num
    · rename_i hiT; rw [hbeq] at hiT; rw [ite_eq_right hiT]
      obtain ⟨x, hsti⟩ := readName_bind hsti
      obtain ⟨x, hsti⟩ := readName_bind hsti
      obtain ⟨x, hsti⟩ := readName_bind hsti
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hsti
      exact ⟨rfl, _, rfl, ⟨rfl, VInv.inv, hj, hord2⟩⟩))

set_option hygiene false in
/-- con-leche: none — `validateIndD`'s recursor loop, set against con-leche's: the step and the continuation are left as two goals. -/
macro "vind_rec_loop" : tactic => `(tactic| (
  obtain ⟨r2, s₂, hloop2, hrun⟩ := AM.bind_ok hrun
  refine except_bind_ex
    (forIn_sim (P := fun (a b : ConLeche.Frontend.IndRecRec) => a = b)
      (R := fun (b : (Option (RecordVerdict ⊕ List (ConLeche.Frontend.IndCtorRec × NIdx) × Nat))
          × Unit)
        (c : Option (ConLeche.Frontend.RecordVerdict ⊕ List (ConLeche.Frontend.IndCtorRec × ConLeche.Name) × Nat)
          × Unit) =>
          b.1.isNone = c.1.isNone ∧ VInv b.1 c.1)
      ?_ (ListRel.refl_eq _) (c := (none, ())) ⟨rfl, VInv.nil⟩ hloop2) ?_))

set_option hygiene false in
/-- con-leche: none — the recursor-loop step's head: the name and the three count guards. -/
macro "vind_rec_head" : tactic => `(tactic| (
  subst hEq
  obtain ⟨rn, s₁, hn1, hstep⟩ := AM.bind_ok hstep
  obtain ⟨hs1, rnC, hrnC, hdrn⟩ := StateD_name_run hrel hn1
  rw [hs1] at hstep
  rw [hrnC, except_ok_bind]
  split at hstep
  rotate_left
  · rename_i hc; rw [ite_eq_right hc]
    obtain ⟨x, hstep⟩ := readName_bind hstep
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hstep
    exact ⟨rfl, _, rfl, rfl, VInv.inv⟩
  rename_i hc1; rw [ite_eq_left hc1]
  split at hstep
  rotate_left
  · rename_i hc; rw [ite_eq_right hc]
    obtain ⟨x, hstep⟩ := readName_bind hstep
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hstep
    exact ⟨rfl, _, rfl, rfl, VInv.inv⟩
  rename_i hc2; rw [ite_eq_left hc2]
  split at hstep
  rotate_left
  · rename_i hc; rw [ite_eq_right hc]
    obtain ⟨x, hstep⟩ := readName_bind hstep
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hstep
    exact ⟨rfl, _, rfl, rfl, VInv.inv⟩
  rename_i hc3; rw [ite_eq_left hc3]
))

set_option hygiene false in
/-- con-leche: none — after the recursor loop: both sides answer `.inr (cts, nPd)`. -/
macro "vind_rec_fin" : tactic => `(tactic| (
  subst s₂
  cases hr2 : r2.1 with
  | some a =>
    rw [hr2] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    obtain ⟨w, hc2⟩ : ∃ w, c2.1 = some w := by
      cases h : c2.1 with
      | none => rw [hr2, h] at hn2; exact absurd hn2 (by simp)
      | some w => exact ⟨w, rfl⟩
    rw [hc2]
    rw [hr2, hc2] at hl2
    exact ⟨rfl, _, rfl, VInv.res hl2⟩
  | none =>
    rw [hr2] at hrun
    dsimp only at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    have hc2 : c2.1 = none := by
      have h1 : c2.1.isNone = true := by rw [← hn2, hr2]; rfl
      exact Option.isNone_iff_eq_none.mp h1
    rw [hc2]
    exact ⟨rfl, _, rfl, hord, rfl⟩))

set_option hygiene false in
/-- con-leche: none — the tail of `validateIndD`'s recursor-loop step, after
the three count guards: the `T.rec` readback and the index-count loop. -/
macro "vind_rec_tail" : tactic => `(tactic| (
  obtain ⟨v, s₂, hv, hstep⟩ := AM.bind_ok hstep
  obtain ⟨hs2, hview⟩ := viewN_run hv
  rw [hs2] at hstep
  split at hstep
  · rename_i p
    obtain ⟨q, rfl, hdq⟩ := denoteN_str_inv hwr hview hdrn
    obtain ⟨r3, s₃, hloop3, hstep⟩ := AM.bind_ok hstep
    split
    rotate_left
    · rename_i hnr
      exact absurd rfl (hnr q)
    rename_i q' hq'
    obtain rfl : q = q' := by injection hq'
    refine except_bind_ex
      (forIn_sim (P := fun (a : NIdx × EIdx) (b : ConLeche.Name × Expr) =>
          denoteN s.store.ns a.1 = some b.1 ∧ denoteE s.store a.2 = some b.2)
        (R := fun (b : (Option (RecordVerdict ⊕ List (ConLeche.Frontend.IndCtorRec × NIdx) × Nat))
            × Unit)
          (c : Option (ConLeche.Frontend.RecordVerdict ⊕ List (ConLeche.Frontend.IndCtorRec × ConLeche.Name) × Nat)
            × Unit) =>
            b.1.isNone = c.1.isNone ∧ VInv b.1 c.1)
        ?_ (ListRel.zip htyR httR) (c := (none, ())) ⟨rfl, VInv.nil⟩ hloop3) ?_
    · intro tt ttC b3 c3 s3' st3 hP3 hR3 hst3
      obtain ⟨hdn3, hde3⟩ := hP3
      have hbeq : (tt.1 == p) = (ttC.1 == q) := by
        by_cases he : tt.1 = p
        · subst he
          rw [Option.some.inj (hdn3.symm.trans hdq)]
          simp
        · have hne : ttC.1 ≠ q := by
            intro hc; subst hc; exact he (denoteN_inj hnw hdn3 hdq)
          rw [beq_eq_false_iff_ne.mpr he, beq_eq_false_iff_ne.mpr hne]
      by_cases ht : (tt.1 == p) = true
      rotate_left
      · rw [ite_eq_right ht] at hst3; rw [hbeq] at ht; rw [ite_eq_right ht]
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hst3
        exact ⟨rfl, _, rfl, rfl, VInv.nil⟩
      rw [ite_eq_left ht] at hst3; rw [hbeq] at ht; rw [ite_eq_left ht]
      obtain ⟨o, s₄, ho, hst3⟩ := AM.bind_ok hst3
      obtain ⟨hs4, rfl⟩ := piSortTeleLen?_run hok fuel hde3 ho
      rw [hs4] at hst3
      cases hpo : ttC.2.piSortTeleLen? with
      | none =>
        rw [hpo] at hst3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hst3
        exact ⟨rfl, _, rfl, rfl, VInv.nil⟩
      | some n =>
        rw [hpo] at hst3
        dsimp only at hst3 ⊢
        obtain ⟨ni, s₅, hni, hst3⟩ := AM.bind_ok hst3
        obtain ⟨hs5, rfl⟩ := addWord_run hni
        rw [hs5] at hst3
        by_cases hn : ((List.map (fun x => x.numParams) tys).head?.getD 0 + r0.numIndices == n) = true
        · rw [ite_eq_left hn] at hst3; rw [ite_eq_left hn]
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hst3
          exact ⟨rfl, _, rfl, rfl, VInv.nil⟩
        · rw [ite_eq_right hn] at hst3; rw [ite_eq_right hn]
          obtain ⟨x, hst3⟩ := readName_bind hst3
          obtain ⟨y, hst3⟩ := readName_bind hst3
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hst3
          exact ⟨rfl, _, rfl, rfl, VInv.inv⟩
    · rintro c3 ⟨hs3, hn3, hl3⟩
      cases hr3 : r3.1 with
      | none =>
        rw [hr3] at hstep
        have hc3 : c3.1 = none := by
          have h1 : c3.1.isNone = true := by rw [← hn3, hr3]; rfl
          exact Option.isNone_iff_eq_none.mp h1
        rw [hc3]
        dsimp only at hstep ⊢
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hstep
        exact ⟨hs3, _, rfl, rfl, VInv.nil⟩
      | some a =>
        rw [hr3] at hstep
        obtain ⟨c3a, hc3⟩ : ∃ w, c3.1 = some w := by
          cases h : c3.1 with
          | none => rw [hr3, h] at hn3; exact absurd hn3 (by simp)
          | some w => exact ⟨w, rfl⟩
        rw [hc3]
        dsimp only at hstep ⊢
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hstep
        refine ⟨hs3, _, rfl, rfl, ?_⟩
        rw [hr3, hc3] at hl3
        exact hl3
  · rename_i hnotrec
    split
    · rename_i T
      obtain ⟨p, rfl, -⟩ := view_str_of_denoteN hwr hview hdrn
      exact absurd rfl (hnotrec p)
    · obtain ⟨rfl, rfl⟩ := AM.pure_ok hstep
      exact ⟨rfl, _, rfl, rfl, VInv.nil⟩))

/-- con-leche: ConLeche/Frontend/ExportC.lean:245-252 blockFlagsErr — the
twin's copy is con-leche's. -/
theorem blockFlagsErrD_eq (tys : List ConLeche.Frontend.IndTypeRec) :
    blockFlagsErrD tys = ConLeche.Frontend.blockFlagsErr tys := rfl

/-- con-leche: none — two handle lists that denote are equal exactly when their
denotations are: `denoteN` is a function one way, `denoteN_inj` the other. -/
theorem ListRel.beq_denoteN {st : NStore} (hw : NStoreWF st) :
    ∀ {hs : List NIdx} {ns : List ConLeche.Name},
      ListRel (fun h n => denoteN st h = some n) hs ns →
      ∀ {hs' : List NIdx} {ns' : List ConLeche.Name},
        ListRel (fun h n => denoteN st h = some n) hs' ns' →
        (hs == hs') = (ns == ns') := by
  intro hs ns hr
  induction hr with
  | nil => intro hs' ns' hr'; cases hr' <;> rfl
  | @cons x y xs ys hxy _ ih =>
    intro hs' ns' hr'
    cases hr' with
    | nil => rfl
    | @cons x' y' xs' ys' hxy' hr'' =>
      simp only [List.cons_beq_cons, ih hr'']
      congr 1
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · rintro rfl; exact Option.some.inj (hxy.symm.trans hxy')
      · rintro rfl; exact denoteN_inj hw hxy hxy'

/-- con-leche: none — a list readback for a message moves nothing. -/
theorem readNames_bind {α : Type} {hs : List NIdx} {f : List ConLeche.Name → AM α}
    {s : AState} {p : α × AState} (hrun : (readNames hs >>= f) s = .ok p) :
    ∃ x, f x s = .ok p := by
  obtain ⟨x, s₁, h1, h2⟩ := AM.bind_ok hrun
  obtain ⟨rfl, -⟩ := AM.of_run (P := fun t => t = s) rfl h1 (readNames_spec s hs)
  exact ⟨x, h2⟩

/-- con-leche: ConLeche/Frontend/ExportC.lean:236-256 allMismatchF — one loop
of `allMismatchD` against con-leche's: a record's `all`, resolved, against the
block's type names (`ListRel.beq_denoteN`); the message's reads move nothing. -/
theorem allMismatch_loop_run {s : AState} (hok : StateOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    {tyNames : List NIdx} {tyNamesC : List ConLeche.Name}
    (htyR : ListRel (fun h n => denoteN s.store.ns h = some n) tyNames tyNamesC)
    {ρ : Type} (all : ρ → List Nat) (name : ρ → Nat) (pre : String)
    {xs : List ρ} {b : Option (Option String) × Unit} {s' : AState}
    (hloop : (forIn (m := AM) xs ((none, ()) : Option (Option String) × Unit)
      (fun t _ => do
        let an ← List.mapM sd.name (all t)
        if (an == tyNames) = true then pure (ForInStep.yield (none, ()))
          else do
            let n ← sd.name (name t)
            let n ← readName n
            let a ← readNames an
            let ts ← readNames tyNames
            pure (ForInStep.done (some (some (toString pre ++ toString n ++ toString " lists " ++
              toString a ++ toString " in its all field; the block's types are " ++
              toString ts)), ()))) : AM _) s = .ok (b, s')) :
    s' = s ∧ ∃ c : Option (Option String) × Unit,
      forIn (m := Except String) xs ((none, ()) : Option (Option String) × Unit) (fun t _ => do
        let an ← List.mapM (ConLeche.Frontend.StateD.name sc) (all t)
        if (an == tyNamesC) = true then pure (ForInStep.yield (none, ()))
          else do
            let n ← ConLeche.Frontend.StateD.name sc (name t)
            pure (ForInStep.done (some (some (toString pre ++ toString n ++ toString " lists " ++
              toString an ++ toString " in its all field; the block's types are " ++
              toString tyNamesC)), ()))) = .ok c ∧
      ((b.1 = none ∧ c.1 = none) ∨ (∃ m m', b.1 = some (some m) ∧ c.1 = some (some m'))) := by
  have hnw : NStoreWF s.store.ns := nsWF_of_StateOK hok
  obtain ⟨c, hc, hs, hR⟩ := forIn_sim
    (P := fun (a b : ρ) => a = b)
    (g := fun t (_ : Option (Option String) × Unit) => (do
        let an ← List.mapM (ConLeche.Frontend.StateD.name sc) (all t)
        if (an == tyNamesC) = true then pure (ForInStep.yield (none, ()))
          else do
            let n ← ConLeche.Frontend.StateD.name sc (name t)
            pure (ForInStep.done (some (some (toString pre ++ toString n ++ toString " lists " ++
              toString an ++ toString " in its all field; the block's types are " ++
              toString tyNamesC)), ())) : Except String _))
    (R := fun (b : Option (Option String) × Unit) (c : Option (Option String) × Unit) =>
      (b.1 = none ∧ c.1 = none) ∨ (∃ m m', b.1 = some (some m) ∧ c.1 = some (some m')))
    (fun t t' b c s0 r ht _ hstep => by
      subst ht
      obtain ⟨an, s₁, h1, hst⟩ := AM.bind_ok hstep
      clear hstep
      obtain ⟨hs1, anC, hanC, hanR⟩ := mapM_sim
        (P := fun h n => denoteN s.store.ns h = some n)
        (g := ConLeche.Frontend.StateD.name sc)
        (fun i b s0' h => StateD_name_run hrel h) (all t) h1
      subst hs1
      simp only [hanC, except_ok_bind]
      rw [ListRel.beq_denoteN hnw hanR htyR] at hst
      by_cases he : (anC == tyNamesC) = true
      · rw [ite_eq_left he] at hst; rw [ite_eq_left he]
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hst
        exact ⟨rfl, _, rfl, Or.inl ⟨rfl, rfl⟩⟩
      · rw [ite_eq_right he] at hst; rw [ite_eq_right he]
        obtain ⟨n, s₂, h2, hstep⟩ := AM.bind_ok hst
        obtain ⟨hs2, nC, hnC, -⟩ := StateD_name_run hrel h2
        subst hs2
        obtain ⟨x1, hstep⟩ := readName_bind hstep
        obtain ⟨x2, hstep⟩ := readNames_bind hstep
        obtain ⟨x3, hstep⟩ := readNames_bind hstep
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hstep
        refine ⟨rfl, .done (some (some (toString pre ++ toString nC ++ toString " lists " ++
          toString anC ++ toString " in its all field; the block's types are " ++
          toString tyNamesC)), ()), ?_, Or.inr ⟨_, _, rfl, rfl⟩⟩
        simp only [hnC, except_ok_bind]
        rfl)
    (ListRel.refl_eq xs) (b := (none, ())) (c := (none, ())) (Or.inl ⟨rfl, rfl⟩) hloop
  exact ⟨hs, c, hc, hR⟩

/-- con-leche: ConLeche/Frontend/ExportC.lean:236-256 allMismatchF — the
block's `all` check, against con-leche's: both find a mismatch or neither
does (the messages name handles on one side and names on the other).  Every
step is read-only, so the frame is `s' = s`. -/
theorem allMismatchD_run {s s' : AState} (hok : StateOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    {tyNames : List NIdx} {tyNamesC : List ConLeche.Name}
    (htyR : ListRel (fun h n => denoteN s.store.ns h = some n) tyNames tyNamesC)
    {tys : List ConLeche.Frontend.IndTypeRec} {rcs : List ConLeche.Frontend.IndRecRec}
    {x : Option String}
    (hrun : allMismatchD sd tyNames tys rcs s = .ok (x, s')) :
    s' = s ∧ ∃ y, ConLeche.Frontend.allMismatchF sc.name tyNamesC tys rcs = .ok y ∧
      x.isSome = y.isSome := by
  rw [allMismatchD] at hrun
  rw [ConLeche.Frontend.allMismatchF]
  obtain ⟨r, s₁, h1, hrun1⟩ := AM.bind_ok hrun
  clear hrun
  obtain ⟨hs1, c, hc, hR⟩ := allMismatch_loop_run hok hrel htyR
    (fun t : ConLeche.Frontend.IndTypeRec => t.all) (fun t => t.cv.name) "inductive type " h1
  subst hs1
  dsimp only at hrun1
  simp only [hc, except_ok_bind]
  rcases hR with ⟨hr, hc1⟩ | ⟨m, m', hr, hc1⟩
  rotate_left
  · rw [hr] at hrun1; rw [hc1]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun1
    exact ⟨rfl, _, rfl, rfl⟩
  rw [hr] at hrun1; rw [hc1]
  simp only at hrun1 ⊢
  obtain ⟨r2, s₂, h2, hrun2⟩ := AM.bind_ok hrun1
  clear hrun1
  obtain ⟨hs2, c2, hc2, hR2⟩ := allMismatch_loop_run hok hrel htyR
    (fun t : ConLeche.Frontend.IndRecRec => t.all) (fun t => t.cv.name) "recursor " h2
  subst hs2
  simp only [hc2, except_ok_bind]
  rcases hR2 with ⟨hr2, hc3⟩ | ⟨m, m', hr2, hc3⟩
  · rw [hr2] at hrun2; rw [hc3]
    simp only at hrun2 ⊢
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun2
    exact ⟨rfl, _, rfl, rfl⟩
  · rw [hr2] at hrun2; rw [hc3]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun2
    exact ⟨rfl, _, rfl, rfl⟩

/-- con-leche: ConLeche/Frontend/ExportC.lean:412-413 validateIndD — the half
of an `inductive` record's processing that READS: the block's redundant fields
against its own declarations.  A `.inl` answer is a verdict and the record is
rejected; a `.inr` answer is the constructor list and the declared parameter
count.

The guards are handle comparisons where con-leche's are `Name` comparisons,
sound by `denoteN_inj` (`ListRel.nodup_iff_denoteN`, `ctorIx_fold_rel`, the
`induct` and `T.rec` guards); the arithmetic guards read the same records on
both sides; the two telescope walks are `indPiTeleLen_run` and
`piSortTeleLen?_run`.  Every step is read-only, so the frame is `s' = s`. -/
theorem validateIndD_run' {s s' : AState} (hok : StateOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    {tys : List ConLeche.Frontend.IndTypeRec}
    {cts : List ConLeche.Frontend.IndCtorRec}
    {rcs : List ConLeche.Frontend.IndRecRec}
    {x : RecordVerdict ⊕ (List (ConLeche.Frontend.IndCtorRec × NIdx) × Nat)}
    (hrun : validateIndD sd tys cts rcs s = .ok (x, s')) :
    s' = s ∧ ∃ y, validateIndF sc.name sc.level sc.expr tys cts rcs = .ok y ∧
      VRes s.store.ns x y := by
  rw [validateIndD] at hrun
  rw [validateIndF]
  simp only at hrun ⊢
  by_cases hu : (tys.any fun x => x.isUnsafe) = true
  · rw [ite_eq_left hu] at hrun; rw [ite_eq_left hu]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, _, rfl, trivial⟩
  rw [ite_eq_right hu] at hrun
  rw [ite_eq_right hu]
  rw [blockFlagsErrD_eq] at hrun
  cases hfe : ConLeche.Frontend.blockFlagsErr tys with
  | some msg =>
    simp only [hfe] at hrun ⊢
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, _, rfl, trivial⟩
  | none =>
  simp only [hfe] at hrun ⊢
  by_cases hall : ((List.map (fun x => x.numParams) tys).all
      fun x => x == (List.map (fun x => x.numParams) tys).head?.getD 0) = true
  rotate_left
  · rw [ite_eq_right hall] at hrun; rw [ite_eq_right hall]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, _, rfl, trivial⟩
  rw [ite_eq_left hall] at hrun
  rw [ite_eq_left hall]
  have hnw : NStoreWF s.store.ns := nsWF_of_StateOK hok
  obtain ⟨rk, hwr⟩ := nsWF_of_StateOK hok
  obtain ⟨tyNames, s₁, h1, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs1, tyNamesC, htyC, htyR⟩ := mapM_sim
    (P := fun h n => denoteN s.store.ns h = some n)
    (g := fun t => ConLeche.Frontend.StateD.name sc t.cv.name)
    (fun t b s0' h => StateD_name_run hrel h) tys h1
  subst s₁
  simp only [htyC, except_ok_bind]
  obtain ⟨am, s₁, h1, hrunA⟩ := AM.bind_ok hrun
  clear hrun
  obtain ⟨hs1, amC, hamC, hamR⟩ := allMismatchD_run hok hrel htyR h1
  subst s₁
  have hrun := hrunA
  clear hrunA
  simp only [hamC, except_ok_bind]
  cases am with
  | some e =>
    obtain ⟨e', rfl⟩ : ∃ e', amC = some e' := by
      cases amC with
      | none => exact absurd hamR (by simp)
      | some e' => exact ⟨e', rfl⟩
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, _, rfl, trivial⟩
  | none =>
  obtain rfl : amC = none := by
    cases amC with
    | none => rfl
    | some _ => exact absurd hamR (by simp)
  simp only [] at hrun ⊢
  obtain ⟨tyTypes, s₁, h1, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs1, tyTypesC, httC, httR⟩ := mapM_sim
    (P := fun h e => denoteE s.store h = some e)
    (g := fun t => sc.expr t.cv.type)
    (fun t b s0' h => getDeclD_run hrel h) tys h1
  subst s₁
  obtain ⟨listed, s₁, h1, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs1, listedC, hlsC, hlsR⟩ := mapM_sim
    (P := ListRel (fun h n => denoteN s.store.ns h = some n))
    (g := fun t => t.ctors.mapM (ConLeche.Frontend.StateD.name sc))
    (fun t b s0' h => by
      obtain ⟨h1, xs, h2, h3⟩ := mapM_sim
        (P := fun h n => denoteN s.store.ns h = some n)
        (g := ConLeche.Frontend.StateD.name sc)
        (fun i b s0' h => StateD_name_run hrel h) t.ctors h
      exact ⟨h1, xs, h2, h3⟩) tys h1
  subst s₁
  obtain ⟨ctorNames, s₁, h1, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs1, ctorNamesC, hcnC, hcnR⟩ := mapM_sim
    (P := fun h n => denoteN s.store.ns h = some n)
    (g := fun c => ConLeche.Frontend.StateD.name sc c.cv.name)
    (fun t b s0' h => StateD_name_run hrel h) cts h1
  subst s₁
  simp only [httC, hlsC, hcnC, except_ok_bind]
  have hflat := ListRel.flatten hlsR
  have hnd := ListRel.nodup_iff_denoteN hnw hflat
  have hlen := ListRel.length_eq hflat
  by_cases hnodup : listed.flatten.Nodup
  rotate_left
  · rw [ite_eq_right hnodup] at hrun; rw [ite_eq_right (fun h => hnodup (hnd.mpr h))]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, _, rfl, trivial⟩
  rw [ite_eq_left hnodup] at hrun
  rw [ite_eq_left (hnd.mp hnodup)]
  by_cases hlg : (listed.flatten.length == cts.length) = true
  rotate_left
  · rw [ite_eq_right hlg] at hrun; rw [ite_eq_right (by rw [← hlen]; exact hlg)]
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, _, rfl, trivial⟩
  rw [ite_eq_left hlg] at hrun
  rw [ite_eq_left (by rw [← hlen]; exact hlg)]
  obtain ⟨fuel, s₁, h1, hrun⟩ := AM.bind_ok hrun
  have hs1 := storeFuel_run h1
  subst s₁
  have hIx := ctorIx_fold_rel hnw hcnR (m := ∅) (mc := ∅) 0 (by intro h n _; simp)
  obtain ⟨r, s₁, hloop, hrun⟩ := AM.bind_ok hrun
  have hz := ListRel.zip htyR hlsR
  refine except_bind_ex
    (forIn_sim (P := fun (p : NIdx × List NIdx) (q : ConLeche.Name × List ConLeche.Name) =>
        denoteN s.store.ns p.1 = some q.1 ∧
        ListRel (fun h n => denoteN s.store.ns h = some n) p.2 q.2)
      (R := fun (b : (Option (RecordVerdict ⊕ List (ConLeche.Frontend.IndCtorRec × NIdx) × Nat))
          × Array (ConLeche.Frontend.IndCtorRec × NIdx))
        (c : Option (ConLeche.Frontend.RecordVerdict ⊕ List (ConLeche.Frontend.IndCtorRec × ConLeche.Name) × Nat) ×
          Array (ConLeche.Frontend.IndCtorRec × ConLeche.Name)) =>
          b.1.isNone = c.1.isNone ∧ VInv b.1 c.1 ∧ CtsRel s.store.ns b.2.toList c.2.toList)
      ?_ hz (b := ⟨none, #[]⟩) (c := (none, #[])) ⟨rfl, VInv.nil, ListRel.nil⟩ hloop) ?_
  · intro tn tnC b c0 s0' st hP hR hstep
    obtain ⟨hdT, hns⟩ := hP
    obtain ⟨hn0, hl0, h20⟩ := hR
    obtain ⟨ri, s₁, hin, hstep⟩ := AM.bind_ok hstep
    refine except_bind_ex
      (forIn_sim (P := fun (a : NIdx) (b : ConLeche.Name) => denoteN s.store.ns a = some b)
        (R := fun (b : (Option (RecordVerdict ⊕ List (ConLeche.Frontend.IndCtorRec × NIdx) × Nat))
            × (Array (ConLeche.Frontend.IndCtorRec × NIdx) × Nat))
          (c : Option (ConLeche.Frontend.RecordVerdict ⊕ List (ConLeche.Frontend.IndCtorRec × ConLeche.Name) × Nat)
            × (Array (ConLeche.Frontend.IndCtorRec × ConLeche.Name) × Nat)) =>
            b.1.isNone = c.1.isNone ∧ VInv b.1 c.1 ∧
              b.2.2 = c.2.2 ∧ CtsRel s.store.ns b.2.1.toList c.2.1.toList)
        ?_ hns (c := (none, c0.2, 0)) ⟨rfl, VInv.nil, rfl, h20⟩ hin) ?_
    · intro n nm bi ci s0'' sti hdn hRi hsti
      obtain ⟨hni, hli, hj, hord2⟩ := hRi
      rw [← hIx n nm hdn]
      cases hk : (List.foldl (fun (mi : Std.HashMap NIdx Nat × Nat) n =>
          (mi.1.insert n mi.2, mi.2 + 1)) (∅, 0) ctorNames).1[n]? with
      | none =>
        simp only [hk] at hsti ⊢
        obtain ⟨x, hsti⟩ := readName_bind hsti
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hsti
        exact ⟨rfl, _, rfl, ⟨rfl, VInv.inv, hj, hord2⟩⟩
      | some k =>
        simp only [hk] at hsti ⊢
        cases hc : cts.toArray[k]? with
        | none =>
          simp only [hc] at hsti ⊢
          obtain ⟨x, hsti⟩ := readName_bind hsti
          obtain ⟨rfl, rfl⟩ := AM.pure_ok hsti
          exact ⟨rfl, _, rfl, ⟨rfl, VInv.inv, hj, hord2⟩⟩
        | some c =>
          simp only [hc] at hsti ⊢
          cases hcid : c.cidx with
          | none =>
            simp only [hcid] at hsti ⊢
            vind_ctor_ind
          | some ci0 =>
            simp only [hcid] at hsti ⊢
            split at hsti
            · rename_i hcj; rw [hj] at hcj; rw [ite_eq_left hcj]
              vind_ctor_ind
            · rename_i hcj; rw [hj] at hcj; rw [ite_eq_right hcj]
              obtain ⟨x, hsti⟩ := readName_bind hsti
              obtain ⟨x, hsti⟩ := readName_bind hsti
              obtain ⟨rfl, rfl⟩ := AM.pure_ok hsti
              exact ⟨rfl, _, rfl, ⟨rfl, VInv.inv, hj, hord2⟩⟩
    · rintro ci ⟨hs1, hni, hli, hj, hord2⟩
      rw [hs1] at hstep
      cases hr : ri.1 with
      | none =>
        rw [hr] at hstep
        have hc : ci.1 = none := by
          have h1 : ci.1.isNone = true := by rw [← hni, hr]; rfl
          exact Option.isNone_iff_eq_none.mp h1
        rw [hc]
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hstep
        exact ⟨rfl, _, rfl, ⟨rfl, VInv.nil, hord2⟩⟩
      | some a =>
        rw [hr] at hstep
        obtain ⟨w, hc⟩ : ∃ w, ci.1 = some w := by
          cases h : ci.1 with
          | none => rw [hr, h] at hni; exact absurd hni (by simp)
          | some w => exact ⟨w, rfl⟩
        rw [hc]
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hstep
        rw [hr, hc] at hli
        exact ⟨rfl, _, rfl, ⟨rfl, hli, hord2⟩⟩
  · rintro c ⟨hs1, hnone, hleft, hord⟩
    subst s₁
    cases hr1 : r.1 with
    | some a =>
      rw [hr1] at hrun
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      obtain ⟨w, hc1⟩ : ∃ w, c.1 = some w := by
        cases h : c.1 with
        | none => rw [hr1, h] at hnone; exact absurd hnone (by simp)
        | some w => exact ⟨w, rfl⟩
      rw [hc1]
      rw [hr1, hc1] at hleft
      exact ⟨rfl, _, rfl, VInv.res hleft⟩
    | none =>
    rw [hr1] at hrun
    dsimp only at hrun
    have hc1 : c.1 = none := by
      have h1 : c.1.isNone = true := by rw [← hnone, hr1]; rfl
      exact Option.isNone_iff_eq_none.mp h1
    rw [hc1]
    simp only []
    generalize hO : r.snd.toList = O at hrun hord
    rw [← ListRel.length_eq hord]
    vind_rec_loop
    · intro r0 r0' b c0 s0' st hEq hR hstep
      vind_rec_head
      vind_rec_tail
    · rintro c2 ⟨hs2, hn2, hl2⟩
      vind_rec_fin

/-! ## `installIndD`'s machinery

The WRITE half of an inductive record: the block's constants, pushed.  The three
member lists (`types`, `ctors`, `recs`) are each a `mapM` over `parseCVD_run`
(recursors additionally over `parseRules_run`), nothing moves the store, and
the whole block denotes con-leche's by `denoteCIList_of_listRel`. -/

/-- con-leche: none — `ListRel` through `++`. -/
theorem ListRel.append {α β : Type} {P : α → β → Prop} :
    ∀ {xs : List α} {ys : List β} {xs' : List α} {ys' : List β},
      ListRel P xs ys → ListRel P xs' ys' → ListRel P (xs ++ xs') (ys ++ ys') := by
  intro xs ys xs' ys' h h'
  induction h with
  | nil => exact h'
  | cons hab _ ih => exact ListRel.cons hab ih

/-- con-leche: none — a block related member for member denotes. -/
theorem denoteCIList_of_listRel {st : EStore} :
    ∀ {cs : List IConstantInfo} {csP : List ConstantInfo},
      ListRel (fun ci c => denoteCI st ci = some c) cs csP →
      denoteCIList st cs = some csP := by
  intro cs csP h
  induction h with
  | nil => rfl
  | cons hab _ ih => simp only [denoteCIList, hab, ih]

/-- con-leche: ConLeche/Kernel/Env.lean:196-242 IndCaps — the DEFAULT capability
record with the stream's flags denotes con-leche's. -/
theorem denoteCaps_default {st : EStore} (f : Option IndFlags) :
    denoteCaps st { flags := f } = some { flags := f } := by
  simp only [denoteCaps, denoteNList]

/-- con-leche: ConLeche/Frontend/ExportC.lean:368-373 installIndD — **an
inductive record, INSTALLED**: the block's constants, pushed as one
`indDecl`.  The block is installed by the uniform installer
(`Arena/Inductives/**`) at check time, so the parser only pushes it — the
whole function is three `mapM`s (`parseCVD_run`/`parseRules_run`, none of
whose callees intern) and `pushDecl_run`, so **nothing moves the store**.
The pushed `.indInfo` rows carry the DEFAULT capability record, which denotes
con-leche's (`denoteCaps_default`). -/
theorem installIndD_run {s s' : AState} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) (hpins : PinsOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {tys : List ConLeche.Frontend.IndTypeRec}
    {cts : List (ConLeche.Frontend.IndCtorRec × NIdx)}
    {ctsP : List (ConLeche.Frontend.IndCtorRec × ConLeche.Name)}
    (hctsR : CtsRel s.store.ns cts ctsP)
    {rcs : List ConLeche.Frontend.IndRecRec} {nPd : Nat} {sd' : StateD}
    (hrun : installIndD sd tys cts rcs nPd s = .ok (sd', s')) :
    s' = s ∧ PersStateD sd' ∧
      ∃ d, indBlockOfF sc.name sc.level sc.expr tys ctsP rcs nPd = .ok d ∧
        StateDRel s.store sd' (ConLeche.Frontend.pushDecl sc d) := by
  have hcaps : ∀ f, denoteCaps s.store { flags := f } = some { flags := f } :=
    fun f => denoteCaps_default f
  rw [installIndD] at hrun
  -- the type formers
  have htys : ∀ (ts : List ConLeche.Frontend.IndTypeRec)
      {out : List IConstantInfo} {t : AState},
      (ts.mapM fun (x : ConLeche.Frontend.IndTypeRec) => do
        pure (IConstantInfo.indInfo (← parseCVD sd x.cv) { flags := indTypeRecFlags x })) s
          = .ok (out, t) →
      t = s ∧ ∃ outP, (ts.mapM fun (x : ConLeche.Frontend.IndTypeRec) => do
          pure (ConstantInfo.indInfo (← cvOfF sc.name sc.level sc.expr x.cv)
            { flags := x.flags }))
            = .ok outP ∧
        ListRel (fun ci c => denoteCI s.store ci = some c)
          out outP := by
    intro ts
    induction ts with
    | nil =>
      intro out t hrun
      simp only [List.mapM_nil] at hrun
      obtain ⟨hv, hst⟩ := AM.pure_ok hrun
      subst hv; subst hst
      exact ⟨rfl, [], rfl, .nil⟩
    | cons x xs ih =>
      intro out t hrun
      simp only [List.mapM_cons] at hrun
      obtain ⟨y, s₁, hone, hrest⟩ := AM.bind_ok hrun
      obtain ⟨cv, s₂, hcv, hone2⟩ := AM.bind_ok hone
      obtain ⟨hs2, cvP, hclcv, hdcv⟩ := parseCVD_run hok hrel hcv
      rw [hs2] at hone2
      obtain ⟨hv1, hst1⟩ := AM.pure_ok hone2
      rw [hst1] at hrest
      obtain ⟨ys, s₄, hmany, hrest2⟩ := AM.bind_ok hrest
      obtain ⟨hs4, ysP, hclys, hdys⟩ := ih hmany
      rw [hs4] at hrest2
      obtain ⟨hv2, hst2⟩ := AM.pure_ok hrest2
      subst hv2; subst hst2; subst hv1
      refine ⟨rfl, ConstantInfo.indInfo cvP { flags := x.flags } :: ysP, ?_, .cons ?_ hdys⟩
      · simp only [List.mapM_cons, hclcv, hclys]; rfl
      · simp only [denoteCI, hdcv, hcaps, show indTypeRecFlags x = x.flags from rfl]
  -- the constructors
  have hcts : ∀ {ts : List (ConLeche.Frontend.IndCtorRec × NIdx)}
      {tsP : List (ConLeche.Frontend.IndCtorRec × ConLeche.Name)}, CtsRel s.store.ns ts tsP →
      ∀ {out : List IConstantInfo} {t : AState},
      (ts.mapM fun (x : ConLeche.Frontend.IndCtorRec × NIdx) => do
        pure (IConstantInfo.ctorInfo (← parseCVD sd x.1.cv) x.1.numParams x.1.numFields x.2))
          s = .ok (out, t) →
      t = s ∧ ∃ outP, (tsP.mapM fun (x : ConLeche.Frontend.IndCtorRec × ConLeche.Name) => do
          pure (ConstantInfo.ctorInfo (← cvOfF sc.name sc.level sc.expr x.1.cv)
            x.1.numParams x.1.numFields x.2)) = .ok outP ∧
        ListRel (fun ci c => denoteCI s.store ci = some c)
          out outP := by
    intro ts tsP hR
    induction hR with
    | nil =>
      intro out t hrun
      simp only [List.mapM_nil] at hrun
      obtain ⟨hv, hst⟩ := AM.pure_ok hrun
      subst hv; subst hst
      exact ⟨rfl, [], rfl, .nil⟩
    | @cons x xP xs xsP hx _ ih =>
      obtain ⟨xc, xt⟩ := x
      obtain ⟨xPc, xPt⟩ := xP
      obtain ⟨hx1, hx2⟩ := hx
      dsimp only at hx1 hx2
      subst hx1
      intro out t hrun
      simp only [List.mapM_cons] at hrun
      obtain ⟨y, s₁, hone, hrest⟩ := AM.bind_ok hrun
      obtain ⟨cv, s₂, hcv, hone2⟩ := AM.bind_ok hone
      obtain ⟨hs2, cvP, hclcv, hdcv⟩ := parseCVD_run hok hrel hcv
      rw [hs2] at hone2
      obtain ⟨hv1, hst1⟩ := AM.pure_ok hone2
      rw [hst1] at hrest
      obtain ⟨ys, s₄, hmany, hrest2⟩ := AM.bind_ok hrest
      obtain ⟨hs4, ysP, hclys, hdys⟩ := ih hmany
      rw [hs4] at hrest2
      obtain ⟨hv2, hst2⟩ := AM.pure_ok hrest2
      subst hv2; subst hst2; subst hv1
      refine ⟨rfl, ConstantInfo.ctorInfo cvP xc.numParams xc.numFields xPt :: ysP, ?_,
        .cons ?_ hdys⟩
      · simp only [List.mapM_cons, hclcv, hclys]; rfl
      · simp only [denoteCI, hdcv, hx2]
  -- the recursors
  have hrcs : ∀ (ts : List ConLeche.Frontend.IndRecRec)
      {out : List IConstantInfo} {t : AState},
      (ts.mapM fun (x : ConLeche.Frontend.IndRecRec) => do
        let rules ← x.rules.mapM (parseRuleD sd)
        let cv ← parseCVD sd x.cv
        let s3 ← addWord (← addWord x.numParams x.numMotives) x.numMinors
        let s4 ← addWord s3 x.numIndices
        pure (IConstantInfo.recInfo cv s4 s3 x.k rules)) s = .ok (out, t) →
      t = s ∧ ∃ outP, (ts.mapM fun (x : ConLeche.Frontend.IndRecRec) => do
          let rules ← x.rules.mapM (ruleOfF sc.name sc.level sc.expr)
          pure (ConstantInfo.recInfo (← cvOfF sc.name sc.level sc.expr x.cv)
            (x.numParams + x.numMotives + x.numMinors + x.numIndices)
            (x.numParams + x.numMotives + x.numMinors) x.k rules)) = .ok outP ∧
        ListRel (fun ci c => denoteCI s.store ci = some c)
          out outP := by
    intro ts
    induction ts with
    | nil =>
      intro out t hrun
      simp only [List.mapM_nil] at hrun
      obtain ⟨hv, hst⟩ := AM.pure_ok hrun
      subst hv; subst hst
      exact ⟨rfl, [], rfl, .nil⟩
    | cons x xs ih =>
      intro out t hrun
      simp only [List.mapM_cons] at hrun
      obtain ⟨y, s₁, hone, hrest⟩ := AM.bind_ok hrun
      obtain ⟨rls, s₂, hrls, hone2⟩ := AM.bind_ok hone
      obtain ⟨hs2, rsP, hclrs, hdrs⟩ := parseRules_run hok hrel x.rules hrls
      rw [hs2] at hone2
      obtain ⟨cv, s₃, hcv, hone3⟩ := AM.bind_ok hone2
      obtain ⟨hs3, cvP, hclcv, hdcv⟩ := parseCVD_run hok hrel hcv
      rw [hs3] at hone3
      obtain ⟨w1, s₅, hw1, hone3⟩ := AM.bind_ok hone3
      obtain ⟨hs5, rfl⟩ := addWord_run hw1
      rw [hs5] at hone3
      obtain ⟨w2, s₅, hw2, hone3⟩ := AM.bind_ok hone3
      obtain ⟨hs5, rfl⟩ := addWord_run hw2
      rw [hs5] at hone3
      obtain ⟨w3, s₅, hw3, hone3⟩ := AM.bind_ok hone3
      obtain ⟨hs5, rfl⟩ := addWord_run hw3
      rw [hs5] at hone3
      obtain ⟨hv1, hst1⟩ := AM.pure_ok hone3
      rw [hst1] at hrest
      obtain ⟨ys, s₄, hmany, hrest2⟩ := AM.bind_ok hrest
      obtain ⟨hs4, ysP, hclys, hdys⟩ := ih hmany
      rw [hs4] at hrest2
      obtain ⟨hv2, hst2⟩ := AM.pure_ok hrest2
      subst hv2; subst hst2; subst hv1
      refine ⟨rfl,
        ConstantInfo.recInfo cvP
          (x.numParams + x.numMotives + x.numMinors + x.numIndices)
          (x.numParams + x.numMotives + x.numMinors) x.k rsP :: ysP, ?_,
        .cons ?_ hdys⟩
      · simp only [List.mapM_cons, hclrs, hclcv, hclys]; rfl
      · simp only [denoteCI, hdcv, hdrs]
  obtain ⟨types, s₁, h1, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs1, typesP, hcltys, hdtys⟩ := htys tys h1
  rw [hs1] at hrun
  obtain ⟨ctors, s₂, h2, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs2, ctorsP, hclcts, hdcts⟩ := hcts hctsR h2
  rw [hs2] at hrun
  obtain ⟨recs, s₃, h3, hrun⟩ := AM.bind_ok hrun
  obtain ⟨hs3, recsP, hclrcs, hdrcs⟩ := hrcs rcs h3
  rw [hs3] at hrun
  -- the whole block denotes
  have hblockRel : ListRel
      (fun ci c => denoteCI s.store ci = some c)
      (types ++ ctors ++ recs) (typesP ++ ctorsP ++ recsP) :=
    ListRel.append (ListRel.append hdtys hdcts) hdrcs
  have hb : denoteCIList s.store (types ++ ctors ++ recs)
      = some (typesP ++ ctorsP ++ recsP) :=
    denoteCIList_of_listRel hblockRel
  have hd : ConRon.Arena.Frontend.denoteDecl s.store
      (.indDecl (types ++ ctors ++ recs) nPd)
      = some (.indDecl (typesP ++ ctorsP ++ recsP) nPd) := by
    simp only [ConRon.Arena.Frontend.denoteDecl, hb, Option.map_some]
  obtain ⟨hv, hp', hrel'⟩ :=
    pushDecl_run hrel hp (PersDecl_of_denote hok.wf hoff hd) hd hrun
  refine ⟨hv, hp', .indDecl (typesP ++ ctorsP ++ recsP) nPd, ?_, hrel'⟩
  rw [indBlockOfF]
  simp only [hcltys, hclcts, hclrcs]
  rfl

/-! ## The line -/

/-- con-leche: ConLeche/Frontend/ExportC.lean:675-676 processLineCoreD — a
record the parse builds itself, pushed: the two facts `pushDecl_run` asks,
off the record's denotation. -/
theorem pushDecl_built_run {s s' : AState} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) {sd sd' : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {d : IDeclaration} {dP : Declaration}
    (hd : ConRon.Arena.Frontend.denoteDecl s.store d = some dP)
    (hrun : pushDecl sd d s = .ok (sd', s')) :
    ParseStep s s' ∧ PersStateD sd' ∧
      StateDRel s'.store sd' (ConLeche.Frontend.pushDecl sc dP) := by
  obtain ⟨hv, hp', hrel'⟩ :=
    pushDecl_run hrel hp (PersDecl_of_denote hok.wf hoff hd) hd hrun
  subst hv
  exact ⟨ParseStep.refl hok, hp', hrel'⟩

/-- con-leche: ConLeche/Frontend/ExportC.lean:629 processLineCoreD — **the
record's own semantics**: six declaration kinds and the inductive route.
`Arena/Frontend/ExportC.lean`'s own note says "every branch, guard and error
string is con-leche's", and this is that sentence as a theorem.

Every arm pushes the record it parsed unconditionally — `pushDecl_built_run`
alone.

Six arms over `parseCVD_run`, `getDeclD_run` and `pushDecl_built_run`, plus
the `ind` arm over `validateIndD_run'` and `installIndD_run`. -/
theorem processLineCoreD_run {s s' : AState} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) (hpins : PinsOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {d : ConLeche.Frontend.DeclRec}
    {x : StateD ⊕ RecordVerdict}
    (hrun : processLineCoreD sd d s = .ok (x, s')) :
    ParseStep s s' ∧ (∀ sd', x = .inl sd' → PersStateD sd') ∧
      ∃ y, ConLeche.Frontend.processLineCoreD sc d = .ok y ∧
        SumRel s'.store x y := by
  cases d with
  | ax cvr isUnsafe =>
    simp only [processLineCoreD] at hrun
    simp only [ConLeche.Frontend.processLineCoreD, declOf, declOfF,
      ConLeche.Frontend.StateD.lk]
    obtain ⟨cvp, s₁, h1, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs1, c, hc, hdc⟩ := parseCVD_run hok hrel h1
    rw [hs1] at hrun
    rw [hc, except_ok_bind]
    cases isUnsafe with
    | true =>
      simp only [ite_true] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨ParseStep.refl hok, (fun _ h => by cases h), _, rfl, trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, pure_bind] at hrun ⊢
      obtain ⟨sd', s₂, h2, hrun⟩ := AM.bind_ok hrun
      obtain ⟨hstep, hp', hrel'⟩ := pushDecl_built_run hok hoff hrel hp
        (by simp only [denoteDecl, hdc]; rfl) h2
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨hstep, fun _ h => by cases h; exact hp', _, rfl, hrel'⟩
  | defn cvr value hints safety =>
    cases hints
    all_goals
      simp only [processLineCoreD] at hrun
      simp only [ConLeche.Frontend.processLineCoreD, declOf, declOfF,
      ConLeche.Frontend.StateD.lk]
      obtain ⟨cvp, s₁, h1, hrun⟩ := AM.bind_ok hrun
      obtain ⟨hs1, c, hc, hdc⟩ := parseCVD_run hok hrel h1
      rw [hs1] at hrun
      rw [hc, except_ok_bind]
      split at hrun
      · split
        rotate_left
        · exfalso; rename_i hne; first | exact hne rfl | exact hne "safe" rfl | simp at hne
        obtain ⟨vl, s₂, h2, hrun⟩ := AM.bind_ok hrun
        obtain ⟨hs2, e, he, hde⟩ := getDeclD_run hrel h2
        rw [hs2] at hrun
        rw [he, except_ok_bind]
        obtain ⟨sd', s₃, h3, hrun⟩ := AM.bind_ok hrun
        obtain ⟨hstep, hp', hrel'⟩ := pushDecl_built_run hok hoff hrel hp
          (by simp only [denoteDecl, hdc, hde]; try rfl) h3
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
        exact ⟨hstep, fun _ h => by cases h; exact hp', _, rfl, hrel'⟩
      · split
        · exfalso; rename_i hne; first | exact hne rfl | simp_all
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
        exact ⟨ParseStep.refl hok, (fun _ h => by cases h), _, rfl, trivial⟩
  | thm cvr value =>
    simp only [processLineCoreD] at hrun
    simp only [ConLeche.Frontend.processLineCoreD, declOf, declOfF,
      ConLeche.Frontend.StateD.lk]
    obtain ⟨cvp, s₁, h1, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs1, c, hc, hdc⟩ := parseCVD_run hok hrel h1
    rw [hs1] at hrun
    rw [hc, except_ok_bind]
    obtain ⟨vl, s₂, h2, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs2, e, he, hde⟩ := getDeclD_run hrel h2
    rw [hs2] at hrun
    rw [he, except_ok_bind]
    obtain ⟨sd', s₃, h3, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hstep, hp', hrel'⟩ := pushDecl_built_run hok hoff hrel hp
      (by simp only [denoteDecl, hdc, hde]; try rfl) h3
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨hstep, fun _ h => by cases h; exact hp', _, rfl, hrel'⟩
  | opaq cvr value isUnsafe =>
    simp only [processLineCoreD] at hrun
    simp only [ConLeche.Frontend.processLineCoreD, declOf, declOfF,
      ConLeche.Frontend.StateD.lk]
    obtain ⟨cvp, s₁, h1, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs1, c, hc, hdc⟩ := parseCVD_run hok hrel h1
    rw [hs1] at hrun
    rw [hc, except_ok_bind]
    cases isUnsafe with
    | true =>
      simp only [ite_true] at hrun ⊢
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨ParseStep.refl hok, (fun _ h => by cases h), _, rfl, trivial⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hrun ⊢
      obtain ⟨vl, s₂, h2, hrun⟩ := AM.bind_ok hrun
      obtain ⟨hs2, e, he, hde⟩ := getDeclD_run hrel h2
      rw [hs2] at hrun
      rw [he, except_ok_bind]
      obtain ⟨sd', s₃, h3, hrun⟩ := AM.bind_ok hrun
      obtain ⟨hstep, hp', hrel'⟩ := pushDecl_built_run hok hoff hrel hp
        (by simp only [denoteDecl, hdc, hde]; try rfl) h3
      obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
      exact ⟨hstep, fun _ h => by cases h; exact hp', _, rfl, hrel'⟩
  | quot cvr kind =>
    simp only [processLineCoreD] at hrun
    simp only [ConLeche.Frontend.processLineCoreD, declOf, declOfF,
      ConLeche.Frontend.StateD.lk]
    obtain ⟨cv, s₁, h1, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs1, c, hc, hdc⟩ := parseCVD_run hok hrel h1
    rw [hs1] at hrun
    rw [hc, except_ok_bind]
    split at hrun
    all_goals
      first
        | (exfalso
           obtain ⟨qk, s₂, h2, -⟩ := AM.bind_ok hrun
           exact AM.fail_ok h2)
        | (simp only [pure_bind] at hrun
           obtain ⟨sd', s₃, h3, hrun⟩ := AM.bind_ok hrun
           obtain ⟨hstep, hp', hrel'⟩ := pushDecl_built_run hok hoff hrel hp
             (by simp only [denoteDecl, hdc]; try rfl) h3
           obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
           refine ⟨hstep, fun _ h => by cases h; exact hp', ?_⟩
           split
           all_goals first
             | exact ⟨_, rfl, hrel'⟩
             | (exfalso; simp_all; done))
  | ind tys cts rcs =>
    simp only [processLineCoreD] at hrun
    simp only [ConLeche.Frontend.processLineCoreD, declOf, declOfF,
      ConLeche.Frontend.StateD.lk]
    obtain ⟨v, s₁, h1, hrun⟩ := AM.bind_ok hrun
    obtain ⟨hs1, y, hy, hvr⟩ := validateIndD_run' hok hrel h1
    rw [hs1] at hrun
    rw [hy, except_ok_bind]
    cases v with
    | inl v =>
      cases y with
      | inl w =>
        obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
        exact ⟨ParseStep.refl hok, (fun _ h => by cases h), _, rfl, hvr⟩
      | inr q => exact absurd hvr (by simp [VRes])
    | inr p =>
      cases y with
      | inl w => exact absurd hvr (by simp [VRes])
      | inr q =>
        obtain ⟨p1, pn⟩ := p
        obtain ⟨q1, qn⟩ := q
        obtain ⟨hcts, rfl⟩ := hvr
        obtain ⟨sd'', s₂, h2, hrun2⟩ := AM.bind_ok hrun
        obtain ⟨hv2, hp2, d2, hcl2, hrel2⟩ :=
          installIndD_run hok hoff hpins hrel hp hcts h2
        subst hv2
        obtain ⟨hxv, hsv⟩ := AM.pure_ok hrun2
        subst hxv; subst hsv
        refine ⟨ParseStep.refl hok, fun _ h => by cases h; exact hp2,
          .inl (ConLeche.Frontend.pushDecl sc d2), ?_,
          SumRel.of_state hrel2⟩
        simp only [hcl2, except_ok_bind]
        rfl

/-- con-leche: ConLeche/Frontend/ExportC.lean:710 applyDeclD — `processLineCoreD`
on both sides, by definition. -/
theorem applyDeclD_run {s s' : AState} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) (hpins : PinsOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {d : ConLeche.Frontend.DeclRec}
    {x : StateD ⊕ RecordVerdict}
    (hrun : applyDeclD sd d s = .ok (x, s')) :
    ParseStep s s' ∧ (∀ sd', x = .inl sd' → PersStateD sd') ∧
      ∃ y, ConLeche.Frontend.applyDeclD sc d = .ok y ∧ SumRel s'.store x y :=
  processLineCoreD_run hok hoff hpins hrel hp hrun

/-- con-leche: ConLeche/Frontend/ExportC.lean:470 applyRecord — one record
applied.  Five arms over `parseExprEntryD_run` / `parseNameEntryD_run` /
`parseLevelEntryD_run` / `applyDeclD_run`, and one `rfl`: the `header` line
moves nothing on either side, which is the whole point of reusing
`Scan/Scanner.lean` rather than twinning it. -/
theorem applyRecord_run {s s' : AState} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) (hpins : PinsOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {r : ConLeche.Frontend.LineRec}
    {x : StateD ⊕ RecordVerdict}
    (hrun : applyRecord sd r s = .ok (x, s')) :
    ParseStep s s' ∧ (∀ sd', x = .inl sd' → PersStateD sd') ∧
      ∃ y, ConLeche.Frontend.applyRecord sc r = .ok y ∧ SumRel s'.store x y := by
  cases r with
  | expr i e =>
    rw [applyRecord] at hrun
    obtain ⟨sd₁, s₁, hentry, hrest⟩ := AM.bind_ok hrun
    obtain ⟨hv, hs⟩ := AM.pure_ok hrest
    subst hv; subst hs
    obtain ⟨hstep, hpers, sc', hcl, hrel'⟩ :=
      parseExprEntryD_run hok hoff hrel hp hentry
    exact ⟨hstep, fun _ h => by cases h; exact hpers, .inl sc',
      by rw [ConLeche.Frontend.applyRecord]; simp only [hcl]; rfl,
      SumRel.of_state hrel'⟩
  | name i n =>
    rw [applyRecord] at hrun
    obtain ⟨sd₁, s₁, hentry, hrest⟩ := AM.bind_ok hrun
    obtain ⟨hv, hs⟩ := AM.pure_ok hrest
    subst hv; subst hs
    obtain ⟨hstep, hpers, sc', hcl, hrel'⟩ :=
      parseNameEntryD_run hok hoff hrel hp hentry
    exact ⟨hstep, fun _ h => by cases h; exact hpers, .inl sc',
      by rw [ConLeche.Frontend.applyRecord]; simp only [hcl]; rfl,
      SumRel.of_state hrel'⟩
  | level i l =>
    rw [applyRecord] at hrun
    obtain ⟨sd₁, s₁, hentry, hrest⟩ := AM.bind_ok hrun
    obtain ⟨hv, hs⟩ := AM.pure_ok hrest
    subst hv; subst hs
    obtain ⟨hstep, hpers, sc', hcl, hrel'⟩ :=
      parseLevelEntryD_run hok hoff hrel hp hentry
    exact ⟨hstep, fun _ h => by cases h; exact hpers, .inl sc',
      by rw [ConLeche.Frontend.applyRecord]; simp only [hcl]; rfl,
      SumRel.of_state hrel'⟩
  | decl d =>
    rw [applyRecord] at hrun
    obtain ⟨hstep, hpers, y, hcl, hxy⟩ :=
      applyDeclD_run hok hoff hpins hrel hp hrun
    exact ⟨hstep, hpers, y, by rw [ConLeche.Frontend.applyRecord]; exact hcl, hxy⟩
  | header =>
    rw [applyRecord] at hrun
    obtain ⟨hv, hs⟩ := AM.pure_ok hrun
    subst hs
    obtain rfl : x = .inl sd := hv
    exact ⟨ParseStep.refl hok, fun sd₂ h => by
      obtain rfl : sd = sd₂ := by injection h
      exact hp, .inl sc, rfl, SumRel.of_state hrel⟩

/-- con-leche: ConLeche/Frontend/ExportC.lean:484 LineRec.placed — the twin's
placement test is upstream's. -/
theorem lineRecPlaced_eq (first : Bool) (r : ConLeche.Frontend.LineRec) :
    lineRecPlaced first r = r.placed first := by
  cases r <;> rfl

/-- con-leche: ConLeche/Frontend/ExportC.lean:497 applyLine — **THE SEMANTIC
LAYER**: one scanned line, after `lineNo` lines.  The same placement test on
both sides (`lineRecPlaced_eq`); a misplaced line is the twin's failure, which
is no `.ok`, and a placed one is `applyRecord_run`. -/
theorem applyLine_run {s s' : AState} (hok : StateOK s)
    (hoff : s.store.scratchOn = false) (hpins : PinsOK s) {sd : StateD}
    {sc : ConLeche.Frontend.StateD} (hrel : StateDRel s.store sd sc)
    (hp : PersStateD sd) {r : ConLeche.Frontend.LineRec} {lineNo : Nat}
    {x : StateD ⊕ RecordVerdict}
    (hrun : applyLine sd r lineNo s = .ok (x, s')) :
    ParseStep s s' ∧ (∀ sd', x = .inl sd' → PersStateD sd') ∧
      ∃ y, ConLeche.Frontend.applyLine sc r lineNo = .ok y ∧ SumRel s'.store x y := by
  rw [applyLine, lineRecPlaced_eq] at hrun
  rw [ConLeche.Frontend.applyLine]
  by_cases hpl : r.placed (lineNo == 0) = true
  · simp only [hpl, ↓reduceIte] at hrun ⊢
    exact applyRecord_run hok hoff hpins hrel hp hrun
  · simp only [hpl, Bool.false_eq_true, ↓reduceIte] at hrun
    cases hrun

end ConRon.Bridge.Frontend
