/-
# `ConRon.Bridge.Frontend.Olean.Covers` — the reader's records cover the closure

con-leche's `readOleansAt_covers` (`Verify/OleanInput.lean`): every constant of the closure's
views (`closureConstants`) is stored by a record the reader emitted.  Upstream proves it from a
`ModelIO` run of its reader (`readOleansAt_entry`, through `readOleansAt_ok`); the twin's reader
is related to upstream's merge and emission piecewise (`Records.lean`'s `readOleans_run`), not to
a run of `readOleansAt`, so the two halves are restated over those pieces:

* `entry_of_loads`: a constant of a view of a module of the closure has its merged copy
  (`EntryStands`), from the closure's order, its loads (`LoadSpec`) and the merge's
  `mergeAll_ok` — `readOleansAt_entry`'s body;
* `covers_of_merge`: from that and upstream's `MergeFacts`, every record of the closure is
  `CoveredBy` the emitted records — `readOleansAt_covers`'s body;
* `source_of_loads`: every merged constant is one of the closure — `merged_source`'s body.
-/
module

public import ConRon.Bridge.Frontend.Olean.Closure
public import ConLeche.Verify.OleanInput
public import ConLeche.Verify.OleanAxioms

public section

namespace ConRon.Bridge.Frontend.Olean

set_option autoImplicit false

open ConLeche
open ConLeche.Frontend.Olean

/-- con-leche: ConLeche/Verify/OleanInput.lean:72 readOleansAt_entry — **a constant of a view
of a module of the closure has its merged copy**, from the closure's order, the loads of its
modules, and the merge of those loads. -/
theorem entry_of_loads {F : FS} {sp : Roots} (hsp : sp.bare = sp) {rootsC : Array Name}
    {orderC : Array Name} {R' : Roots} {lsC : List Loaded} {mgC : Merged}
    (ho : ModelIO.Gives (closureOrder sp rootsC : ModelIO _) F (.ok (orderC, R')))
    (hnames : lsC.map (·.name) = orderC.toList)
    (hloads : ∀ lC ∈ lsC, ∃ i f, (lC.name, i) ∈ orderC.toList.zipIdx ∧
      ModelIO.Gives (readFiles sp lC.name .private : ModelIO _) F (.ok f) ∧ LoadSpec f i lC)
    (hm : mergeAll lsC.toArray = .ok mgC) :
    ∀ {m : Name} {d : ModDecoded} {c : CEntryF Name Expr},
      InClosure sp F rootsC m → ViewOf sp F m d → c ∈ d.constants →
      ∃ e', mgC.map[c.name]? = some e' ∧ EntryStands e' c := by
  obtain ⟨hk1, -, -, -⟩ := mergeAll_ok hm
  intro m d c hcl hv hc
  obtain ⟨_, ho'⟩ := ho.outcome #[]
  obtain ⟨hco, hcr, -, -⟩ := closureOrder_ok hsp ho'
  have hmo := hcl.mem_order hco hcr
  have : m ∈ lsC.map (·.name) := by
    rw [hnames]
    simpa using hmo
  obtain ⟨l, hl, rfl⟩ := List.mem_map.mp this
  obtain ⟨i, f, -, hf, r, a, sk, skels, hreg, hsk, hskels, hlazy⟩ := hloads l hl
  obtain ⟨f', hf', hview⟩ := hv
  obtain rfl := readFiles_unique hf.canGive hf'
  obtain ⟨sk', hsk', hspec⟩ := view_parts hreg hview
  rw [hsk] at hsk'
  cases hsk'
  obtain ⟨loc, hloc, hcs⟩ := mapM_mem_inv hspec (by simpa using hc)
  obtain ⟨s, hs1, hs2⟩ := constSpec_parts hcs
  obtain ⟨s', hs'mem, hs'⟩ := mapM_mem hskels hloc
  rw [hs1] at hs'
  cases hs'
  obtain ⟨e, he, hent⟩ := hlazy.of_skel _ hs'mem
  obtain ⟨hn, hlp, hty, hth⟩ := lazyEntry_of_spec hs2 hent
  obtain ⟨c', hc', hst⟩ := hk1 l (by simpa using hl) e (by simpa using he)
  rw [hn] at hc'
  refine ⟨c', hc', ?_⟩
  have hecv : e.toCEntryF.cv = c.cv := by
    simp only [CEntryF.cv, hn, hlp, hty]
  by_cases h2c : c.kind.tag = 2
  · -- a theorem: the loaded entry is a theorem, and so is what stands for it
    cases hck : c.kind with
    | thm v all =>
      obtain ⟨-, g, -, -, hek, -, -⟩ := hth v all hck
      refine .inr ⟨?_, ?_, .inl (by rw [hck]; rfl)⟩
      · rcases hst with he' | ⟨n1, t1, l1, -⟩
        · rw [he']; exact hecv
        · simp only [CEntryF.cv] at hecv ⊢
          rw [n1, t1, l1]; exact hecv
      · rcases hst with he' | ⟨-, -, -, k1⟩
        · rw [he', hek]; rfl
        · rw [hek] at k1
          cases hk' : c'.kind <;> rw [hk'] at k1 <;> first | rfl | exact k1.elim
    | _ => rw [hck] at h2c; simp [CKindF.tag] at h2c
  · have hec : e.toCEntryF = c := lazyEntry_eq_of_spec hs2 hent h2c
    rcases hst with rfl | ⟨n1, t1, l1, k1⟩
    · exact .inl hec
    · have hkc : e.kind = c.kind := by rw [← hec]
      rw [hkc] at k1
      cases hck : c.kind with
      | ax u =>
        rw [hck] at k1
        cases hk' : c'.kind with
        | thm v a =>
          rw [hk'] at k1
          obtain ⟨-, rfl⟩ := k1
          refine .inr ⟨?_, by rw [hk']; rfl, .inr hck⟩
          simp only [CEntryF.cv] at hecv ⊢
          rw [n1, t1, l1]; exact hecv
        | ax u' =>
          rw [hk'] at k1
          obtain rfl : u' = u := k1
          refine .inl ?_
          rw [← hec]
          rcases c' with ⟨⟨cn, cl, ct, ck⟩, cu⟩
          rcases e with ⟨⟨en, el, et, ek⟩, eu⟩
          simp only at n1 t1 l1 hk' hkc hck ⊢
          rw [n1, t1, l1, hk', hkc, hck]
        | _ => rw [hk'] at k1; exact k1.elim
      | thm v a => rw [hck] at h2c; exact absurd rfl h2c
      | _ => rw [hck] at k1; cases hk' : c'.kind <;> rw [hk'] at k1 <;> exact k1.elim

/-- con-leche: ConLeche/Verify/OleanInput.lean:593 readOleansAt_covers — **every record of the
closure is stored by a record the reader emitted** (where that record passes the reserved names'
check), from the merge's facts and its entries. -/
theorem covers_of_merge {F : FS} {sp : Roots} {rootsC : Array Name} {mg : Merged}
    {ds : Array Declaration} (hF : MergeFacts mg ds)
    (hentry : ∀ {m : Name} {d : ModDecoded} {c : CEntryF Name Expr},
      InClosure sp F rootsC m → ViewOf sp F m d → c ∈ d.constants →
      ∃ e', mg.map[c.name]? = some e' ∧ EntryStands e' c)
    {r : ConstantInfo} (hr : closureConstants sp F rootsC r) : CoveredBy ds r := by
  obtain ⟨m, hcl, f, d, c, hf, hd, hc, hrc⟩ := hr
  obtain ⟨e', he, hst⟩ := hentry hcl ⟨f, hf, hd⟩ hc
  exact (hF.covers he hst hrc).by

/-- con-leche: ConLeche/Verify/OleanAxioms.lean:121 merged_source — **every merged constant is read
off a module of the closure**, where every module of the closure has its view. -/
theorem source_of_loads {F : FS} {sp : Roots} (hsp : sp.bare = sp) {rootsC : Array Name}
    {orderC : Array Name} {R' : Roots} {lsC : List Loaded} {mgC : Merged}
    (ho : ModelIO.Gives (closureOrder sp rootsC : ModelIO _) F (.ok (orderC, R')))
    (hnames : lsC.map (·.name) = orderC.toList)
    (hloads : ∀ lC ∈ lsC, ∃ i f, (lC.name, i) ∈ orderC.toList.zipIdx ∧
      ModelIO.Gives (readFiles sp lC.name .private : ModelIO _) F (.ok f) ∧ LoadSpec f i lC)
    (hm : mergeAll lsC.toArray = .ok mgC)
    (hviews : ∀ m, InClosure sp F rootsC m → ∃ d, ViewOf sp F m d) {n : Name} {e' : CEntry}
    (he : mgC.map[n]? = some e') :
    ∃ c, ClosureEntry sp F rootsC c ∧
      ReadOf sp F (lsC.map fun l => (⟨l.name, l.frontier⟩ : ModRef)).toArray e' c := by
  obtain ⟨_, ho'⟩ := ho.outcome #[]
  obtain ⟨-, l, hl, hel⟩ := (mergeAll_ok hm).2.1 n e' he
  have hl : l ∈ lsC := by simpa using hl
  obtain ⟨i, f, hzip, hf, r, a, sk, skels, hreg, hsk, hskels, hlazy⟩ := hloads l hl
  have hcl : InClosure sp F rootsC l.name := by
    refine Reached.inClosure hviews (closureGo_reached closureFuel _ {} {} #[] orderC sp R'
      (hsp ▸ Roots.ok_bare F sp) hsp (fun x hx => ?_) (fun _ h => by simp at h) ho' _ ?_)
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact .root (Array.mem_toList_iff.mp hr)
    · rw [← Array.mem_toList_iff, ← hnames]
      exact List.mem_map_of_mem hl
  obtain ⟨d, hd⟩ := hviews _ hcl
  obtain ⟨f', hf', hview⟩ := hd
  obtain rfl := readFiles_unique hf.canGive hf'
  obtain ⟨sk', hsk', hspec⟩ := view_parts hreg hview
  rw [hsk] at hsk'
  cases hsk'
  obtain ⟨s, hs1, hent⟩ := hlazy.to_skel e' (Array.mem_toList_iff.mpr hel)
  obtain ⟨loc, hloc, hls⟩ := mapM_mem_inv hskels hs1
  obtain ⟨c, hc, hcs⟩ := mapM_mem hspec hloc
  obtain ⟨s', hs2, hs3⟩ := constSpec_parts hcs
  rw [hls] at hs2
  cases hs2
  refine ⟨c, ⟨_, d, hcl, ⟨f, hf.canGive, hview⟩, by simpa using hc⟩, ?_⟩
  by_cases h2c : c.kind.tag = 2
  · cases hck : c.kind with
    | thm v all =>
      obtain ⟨hn, hlp, hty, hth⟩ := lazyEntry_of_spec hs3 hent
      obtain ⟨p, g, all', hsk', hek, hv', hg⟩ := hth v all hck
      obtain ⟨p', g', all₀, hsk'', hw, hg', hi, -⟩ := lazyEntry_thm hent hek
      refine .inr ⟨by simp only [CEntryF.cv, hn, hlp, hty], v, g * refBase + i, all, hek, hck, ?_⟩
      have hzi : orderC.toList[i]? = some l.name := List.mem_zipIdx_iff_getElem?.mp hzip
      rw [← hnames] at hzi
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hzi
      obtain ⟨y, hy, hyn⟩ := hzi
      refine ⟨⟨y.name, y.frontier⟩, f, r, a, ?_, hyn ▸ hf.canGive, hreg, ?_⟩
      · rw [(refParts hi).1]
        simp only [List.getElem?_toArray, List.getElem?_map, hy, Option.map_some]
      · rw [(refParts hi).2]
        simpa only [exprP, hg] using hv'
    | _ => rw [hck] at h2c; simp [CKindF.tag] at h2c
  · have he := lazyEntry_eq_of_spec hs3 hent h2c
    exact .inl ⟨by rw [← he] at h2c; exact h2c, he⟩

end ConRon.Bridge.Frontend.Olean
