/-
# `ConRon.Bridge.Compare.Holes` — an `--olean` challenge's theorem holes

`Arena/Frontend/Compare.lean`'s `holeRecord` against con-leche's (`ConLeche/Driver/Compare.lean`):
a theorem whose value's reference is among the holes found and whose name is no built-in axiom's is
the axiom of its statement.  `holeRecordsGo_run`: the twin's records denote con-leche's
`holeRecord` of each denoted record.  Which references are holes, con-leche's theorems do not ask;
`readHoles_run` says that a hole's value was read, and that the state moved as in a parse step.
Run style, as `Compare/Side.lean`.
-/
module

public import ConRon.Bridge.Compare.Side
public import ConRon.Bridge.Frontend.Prepare
public import ConRon.Bridge.Frontend.Olean.OtherValues
public import ConRon.Arena.Frontend.Compare
public import ConLeche.Driver.Compare
import ConRon.Bridge.Specs
import ConRon.Bridge.Frontend.Olean.Records
import ConRon.Bridge.Checker.Names
import ConRon.Bridge.Frontend.Rel

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge.Frontend

/-- con-leche: none — a theorem's reference is upstream's: the value denotes `.bvar code`. -/
theorem holeCode_run {st : EStore} (hwf : StoreWF st) {d : IDeclaration} {dP : Declaration}
    {code : Nat} (hd : ConRon.Arena.Frontend.denoteDecl st d = some dP)
    (h : ConRon.Arena.Frontend.holeCode st d = some code) :
    ∃ cv, dP = .thmDecl cv (.bvar code) := by
  cases d <;> simp only [ConRon.Arena.Frontend.holeCode, reduceCtorEq] at h
  rename_i cv v
  simp only [ConRon.Arena.Frontend.denoteDecl] at hd
  split at hd
  · next c e hc he =>
    obtain rfl := Option.some.inj hd
    obtain rfl := (refTest_iff hwf he code).mp h
    exact ⟨c, rfl⟩
  · exact nomatch hd

/-- con-leche: ConLeche/Driver/Compare.lean:62-80 readHoles — one record of `readHoles`: a step of
the parse, and where the value uses `sorryAx`, it was read. -/
theorem readHole_run {F : ConLeche.FS} {pk : ConRon.Arena.Frontend.Olean.OleanPins}
    {sp : ConLeche.Frontend.Olean.Roots} {values : Array ConRon.Arena.Frontend.Olean.ModRef}
    {valuesP : Array ConLeche.Frontend.Olean.ModRef} (hsp : sp.bare = sp)
    {st0 : EStore} {used : IDeclaration → AM (Array NIdx)}
    {usedC : Declaration → Array ConLeche.Name} (hU : UsedRel st0 used usedC)
    {d : IDeclaration} {dP : Declaration} {code : Nat} {b : Bool}
    {c c' : ConRon.Arena.Frontend.Olean.ValueCache} {s s' : AState}
    (hx0 : Ext st0 s.store) (hok : StateOK s) (hoff : s.store.scratchOn = false) (hp : PinsOK s)
    (hnu : Olean.NullsRel s.store pk) (hv : Olean.ValuesRel sp F s.store values valuesP)
    (hc : Olean.CacheOK sp F valuesP c)
    (hd : ConRon.Arena.Frontend.denoteDecl s.store d = some dP)
    (h : ConRon.Arena.Frontend.readHole (Olean.modelFs F) pk sp values used c d code s =
      .ok ((c', .ok b), s')) :
    ParseStep s s' ∧ Olean.CacheOK sp F valuesP c' ∧
      (b = true → ∃ e, ConLeche.Frontend.Olean.ValueAt sp F valuesP code e ∧
        Expr.mentionsAnyConstC [ConLeche.sorryAxName] e = true) := by
  unfold ConRon.Arena.Frontend.readHole at h
  obtain ⟨us, s₂, h3, h4⟩ := AM.bind_ok h
  obtain ⟨hst2, hus⟩ := hU hx0 hok hoff hd h3
  obtain ⟨sa, s₃, h5, h6⟩ := AM.bind_ok h4
  obtain ⟨rfl, hsa⟩ := pinAt_run (hp.mono hst2.ext hst2.pins) pinNames_eq_sorryAxName h5
  rcases AM.ite_ok h6 with ⟨-, h6⟩ | ⟨-, h6⟩
  · obtain ⟨⟨c₁, y⟩, s₄, h7, h8⟩ := AM.bind_ok h6
    rcases y with e | v
    · cases (AM.pure_ok h8).1
    obtain ⟨hst3, hc1, x, hdx, hva⟩ := Olean.readValue_run hsp hst2.ok (hnu.ext hst2.ext)
      (hv.ext hst2.ext) hc h7
    obtain ⟨b', s₅, h9, h10⟩ := AM.bind_ok h8
    obtain ⟨rfl, hb⟩ := mentionsConst_run hst3.ok (denoteN_ext hsa hst3.ext) hdx h9
    obtain ⟨h11, rfl⟩ := AM.pure_ok h10
    cases h11
    exact ⟨hst2.trans hst3, hc1, fun h => ⟨x, hva, hb ▸ h⟩⟩
  · obtain ⟨h7, rfl⟩ := AM.pure_ok h6
    cases h7
    exact ⟨hst2, hc, by simp⟩

/-- con-leche: ConLeche/Verify/Driver/CompareRun.lean:102 readHoles_spec — **THEOREM 1 for
`readHoles`**: the state moves as a parse step does, and every reference among the holes found
holds a value of the files that uses `sorryAx`. -/
theorem readHoles_run {F : ConLeche.FS} {pk : ConRon.Arena.Frontend.Olean.OleanPins}
    {sp : ConLeche.Frontend.Olean.Roots} {values : Array ConRon.Arena.Frontend.Olean.ModRef}
    {valuesP : Array ConLeche.Frontend.Olean.ModRef} (hsp : sp.bare = sp)
    {st0 : EStore} {used : IDeclaration → AM (Array NIdx)}
    {usedC : Declaration → Array ConLeche.Name} (hU : UsedRel st0 used usedC) :
    ∀ {ds : List IDeclaration} {dsP : List Declaration} {c : ConRon.Arena.Frontend.Olean.ValueCache}
      {holes H : Std.HashSet Nat} {s s' : AState}, Ext st0 s.store → StateOK s →
      s.store.scratchOn = false → PinsOK s → Olean.NullsRel s.store pk →
      Olean.ValuesRel sp F s.store values valuesP → Olean.CacheOK sp F valuesP c →
      denoteDecls s.store ds = some dsP →
      ConRon.Arena.Frontend.readHoles (Olean.modelFs F) pk sp values used c ds holes s =
        .ok (.ok H, s') →
      ParseStep s s' ∧ ∀ code, H.contains code = true → holes.contains code = true ∨
        ∃ e, ConLeche.Frontend.Olean.ValueAt sp F valuesP code e ∧
          Expr.mentionsAnyConstC [ConLeche.sorryAxName] e = true
  | [], dsP, c, holes, H, s, s', _, hok, _, _, _, _, _, _, h => by
    rw [ConRon.Arena.Frontend.readHoles] at h
    obtain ⟨h1, rfl⟩ := AM.pure_ok h
    obtain rfl := Except.ok.inj h1
    exact ⟨ParseStep.refl hok, fun _ h => .inl h⟩
  | d :: ds, dsP, c, holes, H, s, s', hx0, hok, hoff, hp, hnu, hv, hc, hds, h => by
    simp only [denoteDecls] at hds
    split at hds
    case h_2 => exact nomatch hds
    next x xs hx hxs =>
    rw [ConRon.Arena.Frontend.readHoles] at h
    obtain ⟨t, s₁, h1, h2⟩ := AM.bind_ok h
    obtain ⟨rfl, rfl⟩ := AM.get_ok h1
    cases hcode : ConRon.Arena.Frontend.holeCode s₁.store d with
    | none => rw [hcode] at h2; exact readHoles_run hsp hU hx0 hok hoff hp hnu hv hc hxs h2
    | some code =>
    rw [hcode] at h2
    obtain ⟨⟨c₁, y⟩, s₂, h3, h4⟩ := AM.bind_ok h2
    rcases y with e | b
    · cases (AM.pure_ok h4).1
    obtain ⟨hst2, hc1, hva⟩ := readHole_run hsp hU hx0 hok hoff hp hnu hv hc hx h3
    obtain ⟨hst3, hall⟩ := readHoles_run hsp hU (hx0.trans hst2.ext) hst2.ok
      (by rw [hst2.scratch]; exact hoff) (hp.mono hst2.ext hst2.pins) (hnu.ext hst2.ext)
      (hv.ext hst2.ext) hc1 (denoteDecls_ext hst2.ext _ _ hxs) h4
    refine ⟨hst2.trans hst3, fun k hk => (hall k hk).elim (fun hk => ?_) .inr⟩
    cases b with
    | false => exact .inl hk
    | true =>
      rw [ite_eq_left rfl, Std.HashSet.contains_insert] at hk
      rcases Bool.or_eq_true_iff.mp hk with hk | hk
      · obtain rfl : code = k := by simpa using hk
        exact .inr (hva rfl)
      · exact .inl hk

/-- con-leche: ConLeche/Driver/Compare.lean:82-89 holeRecord — **THEOREM 1 for `holeRecord`**:
the state does not move, and the twin's record denotes con-leche's `holeRecord` of the denoted one
at the same references, persistently if the record is. -/
theorem holeRecord_run {holes : Std.HashSet Nat}
    {d : IDeclaration} {dP : Declaration} {s s' : AState} {r : IDeclaration}
    (hok : StateOK s) (hp : PinsOK s) (hd : ConRon.Arena.Frontend.denoteDecl s.store d = some dP)
    (hrun : ConRon.Arena.Frontend.holeRecord holes d s = .ok (r, s')) :
    s' = s ∧
      ConRon.Arena.Frontend.denoteDecl s.store r = some (ConLeche.Driver.holeRecord holes dP) ∧
      (PersDecl d → PersDecl r) := by
  cases d with
  | thmDecl cv v =>
    have hd' := hd
    simp only [ConRon.Arena.Frontend.denoteDecl] at hd
    split at hd
    · next c e hc he =>
      obtain rfl := Option.some.inj hd
      have hn := (denoteCV_inv hc).1
      simp only [ConRon.Arena.Frontend.holeRecord] at hrun
      obtain ⟨b, s₁, h1, k1⟩ := AM.bind_ok hrun
      obtain ⟨rfl, hb⟩ := builtinAxiomName_run hok hp hn h1
      have hkeep : (∀ code, e = .bvar code → (!ConLeche.Cached.builtinAxiomName c.name &&
          holes.contains code) = false) →
          ConLeche.Driver.holeRecord holes (.thmDecl c e) = .thmDecl c e := by
        intro h
        cases e <;> simp only [ConLeche.Driver.holeRecord]
        rw [h _ rfl]; rfl
      rcases AM.ite_ok k1 with ⟨hy, k⟩ | ⟨hn1, k⟩
      · obtain ⟨rfl, rfl⟩ := AM.pure_ok k
        refine ⟨rfl, ?_, id⟩
        rw [hd', hkeep fun _ _ => by rw [← hb]; simp [hy]]
      · obtain ⟨t, s₂, h2, k2⟩ := AM.bind_ok k
        obtain ⟨rfl, rfl⟩ := AM.get_ok h2
        cases hcode : ConRon.Arena.Frontend.Olean.valueCode s₂.store v with
        | some code =>
          rw [hcode] at k2
          obtain rfl := (refTest_iff hok.wf he code).mp hcode
          rcases AM.ite_ok k2 with ⟨hy3, k⟩ | ⟨hn3, k⟩
          · obtain ⟨rfl, rfl⟩ := AM.pure_ok k
            refine ⟨rfl, ?_, fun h => h.1⟩
            have hb' : ConLeche.Cached.builtinAxiomName c.name = false := by
              rw [← hb]; simpa using hn1
            simp only [ConLeche.Driver.holeRecord, hb', hy3, Bool.not_false, Bool.and_self,
              ↓reduceIte, ConRon.Arena.Frontend.denoteDecl, hc, Option.map_some]
          · obtain ⟨rfl, rfl⟩ := AM.pure_ok k
            refine ⟨rfl, ?_, id⟩
            rw [hd', hkeep fun k hk => by obtain rfl := Expr.bvar.inj hk; simp [hn3]]
        | none =>
          rw [hcode] at k2
          obtain ⟨rfl, rfl⟩ := AM.pure_ok k2
          refine ⟨rfl, ?_, id⟩
          rw [hd', hkeep fun k hk => by
            have := (refTest_iff hok.wf he k).mpr hk
            exact absurd (hcode.symm.trans this) (by simp)]
    · exact nomatch hd
  | axiomDecl cv | defnDecl cv v hh | opaqueDecl cv v | indDecl cv v | quotDecl v cv =>
    simp only [ConRon.Arena.Frontend.holeRecord] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    refine ⟨rfl, ?_, id⟩
    rw [hd]
    cases dP <;> first
      | rfl
      | (exfalso; simp only [ConRon.Arena.Frontend.denoteDecl] at hd
         first
           | (obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.mp hd; exact nomatch h)
           | (split at hd <;> simp_all))

/-- con-leche: ConLeche/Driver/Compare.lean:153-159 chalRecords — **THEOREM 1 for the theorem
holes**: the twin's records, onto `out`, denote con-leche's `holeRecord` of each denoted record,
onto `out`'s denotation; persistent records stay persistent, and the state does not move. -/
theorem holeRecordsGo_run {holes : Std.HashSet Nat} :
    ∀ (ds out r : List IDeclaration) (dsP outP : List Declaration) {s s' : AState},
      StateOK s → PinsOK s →
      denoteDecls s.store out = some outP → denoteDecls s.store ds = some dsP →
      ConRon.Arena.Frontend.holeRecordsGo holes out ds s = .ok (r, s') →
      s' = s ∧
        denoteDecls s.store r = some (outP ++ dsP.map (ConLeche.Driver.holeRecord holes)) ∧
        ((∀ x ∈ out, PersDecl x) → (∀ x ∈ ds, PersDecl x) → ∀ x ∈ r, PersDecl x) := by
  intro ds
  induction ds with
  | nil =>
    intro out r dsP outP s s' _ _ hout hds hrun
    simp only [denoteDecls, Option.some.injEq] at hds
    subst hds
    simp only [ConRon.Arena.Frontend.holeRecordsGo] at hrun
    obtain ⟨rfl, rfl⟩ := AM.pure_ok hrun
    exact ⟨rfl, by simpa using hout, fun h _ => h⟩
  | cons d ds ih =>
    intro out r dsP outP s s' hok hp hout hds hrun
    simp only [denoteDecls] at hds
    split at hds
    · next x xs hx hxs =>
      obtain rfl := Option.some.inj hds
      simp only [ConRon.Arena.Frontend.holeRecordsGo] at hrun
      obtain ⟨d', s₁, h1, k1⟩ := AM.bind_ok hrun
      obtain ⟨rfl, hd', hpd'⟩ := holeRecord_run hok hp hx h1
      obtain ⟨rfl, hr, hpr⟩ := ih (out ++ [d']) r xs _ hok hp
        (Frontend.denoteDecls_append hout (ys := [ConLeche.Driver.holeRecord holes x])
          (by simp only [denoteDecls, hd'])) hxs k1
      refine ⟨rfl, by simpa using hr, fun ho hd x hxr => hpr (fun y hy => ?_)
        (fun y hy => hd y (List.mem_cons_of_mem _ hy)) x hxr⟩
      rcases List.mem_append.mp hy with hy | hy
      · exact ho y hy
      · rw [List.mem_singleton] at hy; subst hy
        exact hpd' (hd d List.mem_cons_self)
    · exact nomatch hds

end ConRon.Bridge
