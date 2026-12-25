/-
# `ConRon.Bridge.Compare.Undeclared` — the look for an undeclared `sorryAx` moves the state as a read

A compared challenge is asked for its first record that uses a `sorryAx` no record declares
(`Arena/Undeclared.lean`).  What the look rejects no theorem needs; what an accepted run needs is
that the look leaves the state's invariants as they were.
-/
module

public import ConRon.Bridge.Frontend.Prepare
public import ConRon.Arena.Undeclared
import ConRon.Bridge.Specs

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Arena.Frontend ConRon.Bridge.Frontend

/-- con-leche: ConLeche/Driver/CheckMain.lean:238-241 firstUndeclaredSorry — the walk: a step of the
state as a read makes one. -/
theorem firstUndeclaredSorryGo_run {st0 : EStore} {uses : IDeclaration → AM (Array NIdx)}
    {usesC : Declaration → Array ConLeche.Name} (hU : UsedRel st0 uses usesC) {sa : NIdx} :
    ∀ (l : List IDeclaration) {lC : List Declaration} {i : Nat} {r : Option Nat} {s s' : AState},
      Ext st0 s.store → StateOK s → s.store.scratchOn = false → denoteDecls s.store l = some lC →
      firstUndeclaredSorryGo uses sa l i s = .ok (r, s') → ParseStep s s'
  | [], _, _, _, _, _, _, hok, _, _, h => by
    obtain ⟨-, rfl⟩ := AM.pure_ok h
    exact ParseStep.refl hok
  | d :: l, lC, i, r, s, s', hx, hok, hoff, hl, h => by
    simp only [denoteDecls] at hl
    split at hl
    · rename_i dC lC' hd hls
      cases hl
      simp only [firstUndeclaredSorryGo] at h
      rcases AM.ite_ok h with ⟨-, h⟩ | ⟨-, h⟩
      · obtain ⟨-, rfl⟩ := AM.pure_ok h
        exact ParseStep.refl hok
      obtain ⟨b, s1, h1, h2⟩ := AM.bind_ok h
      simp only [usesSorryAx] at h1
      obtain ⟨us, s2, g1, g2⟩ := AM.bind_ok h1
      obtain ⟨hst1, -⟩ := hU hx hok hoff hd g1
      obtain ⟨-, rfl⟩ := AM.pure_ok g2
      rcases AM.ite_ok h2 with ⟨-, h2⟩ | ⟨-, h2⟩
      · obtain ⟨-, rfl⟩ := AM.pure_ok h2
        exact hst1
      · exact hst1.trans (firstUndeclaredSorryGo_run hU l (hx.trans hst1.ext) hst1.ok
          (by rw [hst1.scratch]; exact hoff) (denoteDecls_ext hst1.ext _ _ hls) h2)
    · cases hl

/-- con-leche: ConLeche/Driver/CheckMain.lean:238-241 firstUndeclaredSorry — **the look moves the
state as a read does**. -/
theorem firstUndeclaredSorry_run {st0 : EStore} {uses : IDeclaration → AM (Array NIdx)}
    {usesC : Declaration → Array ConLeche.Name} (hU : UsedRel st0 uses usesC)
    {ds : Array IDeclaration} {dsC : List Declaration} {r : Option Nat} {s s' : AState}
    (hx : Ext st0 s.store) (hok : StateOK s) (hoff : s.store.scratchOn = false)
    (hd : denoteDecls s.store ds.toList = some dsC)
    (h : firstUndeclaredSorry uses ds s = .ok (r, s')) : ParseStep s s' := by
  unfold firstUndeclaredSorry at h
  obtain ⟨sa, s1, h1, h2⟩ := AM.bind_ok h
  have hs : s1 = s := by
    unfold pinSorryAx pinAt at h1
    obtain ⟨t, s2, g1, g2⟩ := AM.bind_ok h1
    obtain ⟨rfl, rfl⟩ := AM.get_ok g1
    split at g2
    · exact (AM.pure_ok g2).2
    · exact absurd (AM.fail_ok g2) (by simp)
  subst hs
  exact firstUndeclaredSorryGo_run hU _ hx hok hoff hd h2

end ConRon.Bridge
