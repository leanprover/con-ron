/-
# `ConRon.Bridge.Frontend.Olean.OtherValues` — the values no check reads (con-leche task #651)

`readOtherValues_run`: on the record `modelFs F` of a snapshot, an accepting run of the twin's
`readOtherValues` over the references `codes`, past the theorem records `checked`, gives for every
reference a theorem record of `checked` (read back) holding it, or the value upstream's `ValueAt`
names there — upstream's `readOtherValues_spec`.  Each value read is `readValue_run`'s; the
references the checked records hold (`checkedCodes`) are their values' `bvar`s (`refTest_iff`).

`loadedValueCodes_rel`: the twin's references of a loaded module's theorems' values, read back,
are upstream's `Loaded.valueCodes`.

Run style (simulations over `AM.bind_ok`), as `Value.lean`.
-/
module

public import ConRon.Bridge.Frontend.Olean.Value
public import ConRon.Bridge.Checker.PooledOleans
public import ConLeche.Verify.Driver.Oleans

public section

namespace ConRon.Bridge.Frontend.Olean

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Arena.Frontend
open ConRon.Arena.Frontend.Olean (OleanPins ModRef ValueCache)
open ConLeche.Frontend.Olean (CEntryF CKindF)

/-! ## The read's invariants across a step -/

/-- con-leche: none — `ValuesRel` at a larger store. -/
theorem ValuesRel.ext {sp : ConLeche.Frontend.Olean.Roots} {F : FS} {st st' : EStore}
    {values : Array ModRef} {valuesP : Array ConLeche.Frontend.Olean.ModRef}
    (h : ValuesRel sp F st values valuesP) (hx : Ext st st') : ValuesRel sp F st' values valuesP :=
  ListRel.mono' (fun _ _ ⟨a, f, b, c⟩ => ⟨denoteN_ext a hx, f, b, c.ext hx⟩) h

/-! ## The references the checked records hold -/

/-- con-leche: none — a record list read back holds each record's denotation. -/
theorem denoteDecls_mem {st : EStore} :
    ∀ {l : List IDeclaration} {lC : List Declaration}, denoteDecls st l = some lC →
      ∀ d ∈ l, ∃ dC ∈ lC, Frontend.denoteDecl st d = some dC
  | [], _, _, d, hd => by cases hd
  | x :: l, lC, h, d, hd => by
    simp only [denoteDecls] at h
    cases hx : Frontend.denoteDecl st x <;> cases hl : denoteDecls st l <;> rw [hx, hl] at h <;>
      simp only [reduceCtorEq, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨_, List.mem_cons_self, hx⟩
    · obtain ⟨dC, hm, hdC⟩ := denoteDecls_mem hl d hd
      exact ⟨dC, List.mem_cons_of_mem _ hm, hdC⟩

theorem checkedCodes_go {st : EStore} {code : Nat} :
    ∀ (l : List IDeclaration) (s : Std.HashSet Nat),
      (l.foldl (fun s d =>
        match (match d with
          | .thmDecl _ v => ConRon.Arena.Frontend.Olean.valueCode st v
          | _ => none) with
        | some code => s.insert code
        | none => s) s).contains code = true →
      s.contains code = true ∨ ∃ cv v, IDeclaration.thmDecl cv v ∈ l ∧
        ConRon.Arena.Frontend.Olean.valueCode st v = some code
  | [], s, h => .inl h
  | d :: l, s, h => by
    simp only [List.foldl_cons] at h
    rcases checkedCodes_go l _ h with h | ⟨cv, v, hm, hv⟩
    · cases d with
      | thmDecl cv v =>
        simp only at h
        cases hc : ConRon.Arena.Frontend.Olean.valueCode st v with
        | none => rw [hc] at h; exact .inl h
        | some k =>
          rw [hc] at h
          simp only [Std.HashSet.contains_insert, Bool.or_eq_true, beq_iff_eq] at h
          rcases h with rfl | h
          · exact .inr ⟨cv, v, List.mem_cons_self, hc⟩
          · exact .inl h
      | _ => exact .inl h
    · exact .inr ⟨cv, v, List.mem_cons_of_mem _ hm, hv⟩

/-- con-leche: ConLeche/Verify/Driver/Oleans.lean:226 checkedCodes_mem — **a reference
`checkedCodes` holds is a theorem record's**, read back. -/
theorem checkedCodes_mem {st : EStore} (hwf : StoreWF st) {ds : Array IDeclaration}
    {dsC : List Declaration} (hden : denoteDecls st ds.toList = some dsC) {code : Nat}
    (h : (ConRon.Arena.Frontend.Olean.checkedCodes st ds).contains code = true) :
    ∃ cv, Declaration.thmDecl cv (.bvar code) ∈ dsC := by
  unfold ConRon.Arena.Frontend.Olean.checkedCodes at h
  rw [← Array.foldl_toList] at h
  rcases checkedCodes_go ds.toList {} h with h | ⟨cv, v, hm, hv⟩
  · simp at h
  · obtain ⟨dC, hdC, hd⟩ := denoteDecls_mem hden _ hm
    simp only [Frontend.denoteDecl] at hd
    cases h1 : Frontend.denoteCV st cv <;> cases h2 : denoteE st v <;> rw [h1, h2] at hd <;>
      simp only [reduceCtorEq, Option.some.injEq] at hd
    subst hd
    rename_i cvC x
    have hx := (refTest_iff hwf h2 code).mp hv
    subst hx
    exact ⟨cvC, hdC⟩

/-! ## The walk -/

/-- con-leche: ConLeche/Verify/Driver/Oleans.lean:233 readOtherValuesGo_spec — the walk: every
reference is `seen`, or its value read stands for upstream's value there. -/
theorem readOtherValuesGo_run {F : FS} {pk : OleanPins} {sp : ConLeche.Frontend.Olean.Roots}
    {values : Array ModRef} {valuesP : Array ConLeche.Frontend.Olean.ModRef}
    {seen : Std.HashSet Nat} (hsp : sp.bare = sp) :
    ∀ {codes : List Nat} {c : ValueCache} {s s' : AState}, StateOK s → NullsRel s.store pk →
      ValuesRel sp F s.store values valuesP → CacheOK sp F valuesP c →
      ConRon.Arena.Frontend.Olean.readOtherValuesGo (modelFs F) pk sp values seen c codes s =
        .ok (.ok (), s') →
      ParseStep s s' ∧ ∀ code ∈ codes, seen.contains code = true ∨
        ∃ e, ConLeche.Frontend.Olean.ValueAt sp F valuesP code e
  | [], c, s, s', hok, _, _, _, h => by
    rw [ConRon.Arena.Frontend.Olean.readOtherValuesGo] at h
    obtain ⟨-, rfl⟩ := AM.pure_ok h
    exact ⟨ParseStep.refl hok, fun _ hm => by cases hm⟩
  | k :: ks, c, s, s', hok, hnu, hv, hc, h => by
    rw [ConRon.Arena.Frontend.Olean.readOtherValuesGo] at h
    by_cases hk : seen.contains k = true
    · simp only [hk, ↓reduceIte] at h
      obtain ⟨hst, hall⟩ := readOtherValuesGo_run hsp hok hnu hv hc h
      refine ⟨hst, fun code hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .inl hk
      · exact hall code hm
    · simp only [hk, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨c₁, y⟩, s₁, h1, h2⟩ := AM.bind_ok h
      rcases y with e | e
      · cases (AM.pure_ok h2).1
      obtain ⟨hst1, hc1, x, -, hva⟩ := readValue_run hsp hok hnu hv hc h1
      obtain ⟨hst2, hall⟩ := readOtherValuesGo_run hsp hst1.ok (hnu.ext hst1.ext)
        (hv.ext hst1.ext) hc1 h2
      refine ⟨hst1.trans hst2, fun code hm => ?_⟩
      rcases List.mem_cons.mp hm with rfl | hm
      · exact .inr ⟨x, hva⟩
      · exact hall code hm

/-- con-leche: ConLeche/Verify/Driver/Oleans.lean:259 readOtherValues_spec — **THEOREM 1 FOR THE
VALUES NO CHECK READS**: on the record `modelFs F` of a snapshot, an accepting run of the twin's
pass over the references `codes` past the records `checked` (read back as `checkedC`) gives, for
every reference, a theorem record of `checkedC` holding it, or the value upstream's `ValueAt`
names there (on upstream's values `valuesP`); the state moves as a parse step does. -/
theorem readOtherValues_run {F : FS} {pk : OleanPins} {sp : ConLeche.Frontend.Olean.Roots}
    {values : Array ModRef} {valuesP : Array ConLeche.Frontend.Olean.ModRef} {c : ValueCache}
    {checked : Array IDeclaration} {checkedC : List Declaration} {codes : Array Nat}
    {s s' : AState} (hsp : sp.bare = sp) (hok : StateOK s) (hnu : NullsRel s.store pk)
    (hv : ValuesRel sp F s.store values valuesP) (hc : CacheOK sp F valuesP c)
    (hden : denoteDecls s.store checked.toList = some checkedC)
    (h : ConRon.Arena.Frontend.Olean.readOtherValues (modelFs F) pk sp values c checked codes s =
      .ok (.ok (), s')) :
    ParseStep s s' ∧ ∀ code ∈ codes, (∃ cv, Declaration.thmDecl cv (.bvar code) ∈ checkedC) ∨
      ∃ e, ConLeche.Frontend.Olean.ValueAt sp F valuesP code e := by
  unfold ConRon.Arena.Frontend.Olean.readOtherValues at h
  obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok h
  obtain ⟨rfl, rfl⟩ := AM.get_ok h1
  obtain ⟨hst, hall⟩ := readOtherValuesGo_run hsp hok hnu hv hc h2
  refine ⟨hst, fun code hm => ?_⟩
  rcases hall code (Array.mem_toList_iff.mpr hm) with h | h
  · exact .inl (checkedCodes_mem hok.wf hden h)
  · exact .inr h

/-! ## A loaded module's references -/

/-- con-leche: none — a constant's kind, read by `CEntryF.mapM`. -/
theorem entry_kind_mapM {N E N' E' : Type} {fn : N → Option N'} {fe : E → Option E'}
    {c : CEntryF N E} {e : CEntryF N' E'} (h : c.mapM fn fe = some e) :
    c.kind.mapM fn fe = some e.kind := by
  simp only [CEntryF.mapM] at h
  obtain ⟨_, _, h⟩ := ConLeche.Frontend.Olean.bind_some_left h
  obtain ⟨_, _, h⟩ := ConLeche.Frontend.Olean.bind_some_left h
  obtain ⟨_, _, h⟩ := ConLeche.Frontend.Olean.bind_some_left h
  obtain ⟨k, hk, h⟩ := ConLeche.Frontend.Olean.bind_some_left h
  simp only [pure, Option.some.injEq] at h
  subst h
  exact hk

/-- con-leche: none — a `mapM` in `Option` reaches each element of its answer. -/
theorem mapM_mem_rev {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ xs, f x = some y
  | [], ys, h, y, hy => by
    simp only [List.mapM_nil, pure, Option.some.injEq] at h
    subst h
    cases hy
  | x :: xs, ys, h, y, hy => by
    simp only [List.mapM_cons] at h
    obtain ⟨z, hz, h⟩ := ConLeche.Frontend.Olean.bind_some_left h
    obtain ⟨zs, hzs, h⟩ := ConLeche.Frontend.Olean.bind_some_left h
    simp only [pure, Option.some.injEq] at h
    subst h
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨x, List.mem_cons_self, hz⟩
    · obtain ⟨x', hx', hfx⟩ := mapM_mem_rev hzs y hy
      exact ⟨x', List.mem_cons_of_mem _ hx', hfx⟩

theorem loadedValueCodes_go {st : EStore} {code : Nat} :
    ∀ (cs : List ConRon.Arena.Frontend.Olean.CEntry) (out : Array Nat),
      (code ∈ out ∨ ∃ c ∈ cs, ∃ v all, c.c.kind = .thm v all ∧
        ConRon.Arena.Frontend.Olean.valueCode st v = some code) →
      code ∈ cs.foldl (fun out c =>
        match (match c.c.kind with
          | .thm v _ => ConRon.Arena.Frontend.Olean.valueCode st v
          | _ => none) with
        | some code => out.push code
        | none => out) out
  | [], out, h => by
    rcases h with h | ⟨c, hc, -⟩
    · exact h
    · cases hc
  | c :: cs, out, h => by
    simp only [List.foldl_cons]
    refine loadedValueCodes_go cs _ ?_
    rcases h with h | ⟨c', hc', v, all, hk, hv⟩
    · left
      split <;> simp [h]
    · rcases List.mem_cons.mp hc' with rfl | hc'
      · left
        simp [hk, hv]
      · exact .inr ⟨c', hc', v, all, hk, hv⟩

/-- con-leche: ConLeche/Frontend/Olean/Lazy.lean:194 Loaded.valueCodes — **the twin's references
of a loaded module's theorems' values are upstream's**, at a load read back. -/
theorem loadedValueCodes_rel {st : EStore} (hwf : StoreWF st)
    {l : ConRon.Arena.Frontend.Olean.Loaded} {lC : ConLeche.Frontend.Olean.Loaded}
    (hl : LoadedRel st l lC) {code : Nat} (hm : code ∈ lC.valueCodes) :
    code ∈ ConRon.Arena.Frontend.Olean.loadedValueCodes st l #[] := by
  simp only [ConLeche.Frontend.Olean.Loaded.valueCodes, Array.mem_filterMap] at hm
  obtain ⟨cC, hcC, hk⟩ := hm
  obtain ⟨c, hc, hden⟩ := mapM_mem_rev hl.constants cC (Array.mem_toList_iff.mpr hcC)
  unfold ConRon.Arena.Frontend.Olean.loadedValueCodes
  rw [← Array.foldl_toList]
  refine loadedValueCodes_go _ _ (.inr ⟨c, hc, ?_⟩)
  -- the kind read back
  have hkind : ∃ allC, cC.kind = .thm (.bvar code) allC := by
    revert hk
    rcases cC.kind with _ | _ | ⟨vC, allC⟩ | _ | _ | _ | _ | _ <;> simp
    rcases vC <;> simp
  obtain ⟨allC, hkC⟩ := hkind
  simp only [denoteCEntry] at hden
  obtain ⟨e, he, hden⟩ := ConLeche.Frontend.Olean.bind_some_left hden
  obtain ⟨u, -, hden⟩ := ConLeche.Frontend.Olean.bind_some_left hden
  simp only [pure, Option.some.injEq] at hden
  subst hden
  have hk := entry_kind_mapM he
  rw [hkC] at hk
  revert hk
  rcases c.c.kind with _ | _ | ⟨v, all⟩ | _ | _ | _ | _ | _ <;> intro hk <;>
    simp only [CKindF.mapM] at hk
  all_goals first
    | (simp [pure] at hk; done)
    | (obtain ⟨_, -, hk⟩ := ConLeche.Frontend.Olean.bind_some_left hk
       simp [pure] at hk; done)
    | (obtain ⟨_, -, hk⟩ := ConLeche.Frontend.Olean.bind_some_left hk
       obtain ⟨_, -, hk⟩ := ConLeche.Frontend.Olean.bind_some_left hk
       simp [pure] at hk; done)
    | skip
  obtain ⟨x, hx, hk⟩ := ConLeche.Frontend.Olean.bind_some_left hk
  obtain ⟨_, -, hk⟩ := ConLeche.Frontend.Olean.bind_some_left hk
  simp only [pure, Option.some.injEq, CKindF.thm.injEq] at hk
  obtain ⟨rfl, -⟩ := hk
  exact ⟨v, all, rfl, (refTest_iff hwf hx code).mpr rfl⟩

end ConRon.Bridge.Frontend.Olean
