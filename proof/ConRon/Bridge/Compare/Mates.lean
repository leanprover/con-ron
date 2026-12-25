/-
# `ConRon.Bridge.Compare.Mates` — the challenge's record mates

`Arena/Justify.lean`'s `recordMatesGo` against con-leche's `Solution.mates`: the names the input
declares in one block with a name.  The twin's map is keyed by handles; `MatesRel` relates it to a
function of names, with every handle in it persistent, so the relation survives the scratch tiers of
the jobs that read it (`pmono`), and gives `Compare/Needs.lean`'s `MatesDen` at any well-formed store
(`toDen`).
-/
module

public import ConRon.Bridge.Compare.Needs
public import ConRon.Bridge.Checker.Inv
import ConLeche.Verify.Justify
import ConRon.Bridge.Specs
import ConRon.Bridge.Checker.Basis
import ConRon.Bridge.Checker.Readback

public section

namespace ConRon.Bridge

set_option autoImplicit false

open ConLeche ConRon.Arena

/-- con-leche: ConLeche/Kernel/Justify.lean Solution.mates — **the twin's mates cover `M`**: every
key and every listed handle persistent, every key denoting a name whose mates its list covers, and
every name with mates the denotation of a key. -/
structure MatesRel (st : EStore) (mates : Std.HashMap NIdx (List NIdx))
    (M : ConLeche.Name → List ConLeche.Name) : Prop where
  pers : ∀ n ms, mates[n]? = some ms → PersN n ∧ ∀ h ∈ ms, PersN h
  cover : ∀ n ms, mates[n]? = some ms → ∃ nm, denoteN st.ns n = some nm ∧ NamesCover st ms (M nm)
  keys : ∀ nm m, m ∈ M nm → ∃ n, (mates[n]?).isSome = true ∧ denoteN st.ns n = some nm

/-- con-leche: none — fewer mates are covered too. -/
theorem MatesRel.of_mem {st : EStore} {mates : Std.HashMap NIdx (List NIdx)}
    {M M' : ConLeche.Name → List ConLeche.Name} (h : MatesRel st mates M)
    (hsub : ∀ n, ∀ m ∈ M' n, m ∈ M n) : MatesRel st mates M' where
  pers := h.pers
  cover := fun n ms hn =>
    let ⟨nm, hd, hc⟩ := h.cover n ms hn
    ⟨nm, hd, fun m hm => hc m (hsub nm m hm)⟩
  keys := fun nm m hm => h.keys nm m (hsub nm m hm)

/-- con-leche: none — `MatesRel` across a persistent extension. -/
theorem MatesRel.pmono {st st' : EStore} {mates : Std.HashMap NIdx (List NIdx)}
    {M : ConLeche.Name → List ConLeche.Name} (h : MatesRel st mates M)
    (hx : PExt st st') : MatesRel st' mates M where
  pers := h.pers
  cover := fun n ms hn => by
    obtain ⟨nm, hd, hc⟩ := h.cover n ms hn
    refine ⟨nm, denoteN_pext hx (h.pers n ms hn).1 hd, fun m hm => ?_⟩
    obtain ⟨k, hk, hkd⟩ := hc m hm
    exact ⟨k, hk, denoteN_pext hx ((h.pers n ms hn).2 k hk) hkd⟩
  keys := fun nm m hm => by
    obtain ⟨n, hs, hd⟩ := h.keys nm m hm
    obtain ⟨ms, hms⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨n, hs, denoteN_pext hx (h.pers n ms hms).1 hd⟩

/-- con-leche: none — `MatesRel` across a store extension. -/
theorem MatesRel.mono {st st' : EStore} {mates : Std.HashMap NIdx (List NIdx)}
    {M : ConLeche.Name → List ConLeche.Name} (h : MatesRel st mates M)
    (hx : Ext st st') : MatesRel st' mates M where
  pers := h.pers
  cover := fun n ms hn => by
    obtain ⟨nm, hd, hc⟩ := h.cover n ms hn
    exact ⟨nm, denoteN_ext hd hx, hc.mono hx⟩
  keys := fun nm m hm => by
    obtain ⟨n, hs, hd⟩ := h.keys nm m hm
    exact ⟨n, hs, denoteN_ext hd hx⟩

/-- con-leche: none — **`MatesRel` is `MatesDen`** at a well-formed store: a key's list covers
its name's mates, and a handle that is no key denotes a name with none (`denoteN_injS`). -/
theorem MatesRel.toDen {st : EStore} (hwf : StoreWF st) {mates : Std.HashMap NIdx (List NIdx)}
    {M : ConLeche.Name → List ConLeche.Name} (h : MatesRel st mates M) :
    MatesDen st mates M := by
  refine ⟨fun n nm hn => ?_, fun nm m hm => ?_⟩
  · cases hms : mates[n]? with
    | some ms =>
      obtain ⟨nm', hd, hc⟩ := h.cover n ms hms
      rw [hn] at hd
      obtain rfl := Option.some.inj hd
      simpa using hc
    | none =>
      intro m hm
      obtain ⟨n', hs, hd⟩ := h.keys nm m hm
      rw [denoteN_injS hwf hd hn, hms] at hs
      exact nomatch hs
  · obtain ⟨n, -, hd⟩ := h.keys nm m hm
    exact ⟨n, hd⟩

/-- con-leche: none — a denoting name list covers what it denotes. -/
theorem NamesCover.of_denoteNList {st : EStore} :
    ∀ {hs : List NIdx} {L : List ConLeche.Name}, Frontend.denoteNList st.ns hs = some L →
      NamesCover st hs L
  | [], L, h => by
    simp only [Frontend.denoteNList, Option.some.injEq] at h
    subst h; exact NamesCover.nil _ _
  | h :: hs, L, hd => by
    obtain ⟨y, ys, hy, hys, rfl⟩ := denoteNList_cons_inv hd
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨h, List.mem_cons_self, hy⟩
    · obtain ⟨k, hk, hkd⟩ := NamesCover.of_denoteNList hys m hm
      exact ⟨k, List.mem_cons_of_mem _ hk, hkd⟩

/-- con-leche: ConLeche/Cached/Justify.lean:78-85 recordMates — **some members of a block inserted**,
each mapped to what it had and the block's names. -/
theorem matesInsert_rel {st : EStore} (hwf : StoreWF st) {ns : List NIdx}
    {nsU : List ConLeche.Name} (hns : Frontend.denoteNList st.ns ns = some nsU)
    (hpns : ∀ h ∈ ns, PersN h) :
    ∀ (block : List IConstantInfo) (blockU : List ConstantInfo)
      (m : Std.HashMap NIdx (List NIdx)) (M : ConLeche.Name → List ConLeche.Name),
      Frontend.denoteCIList st block = some blockU → (∀ b ∈ block, PersN b.name) →
      MatesRel st m M →
      MatesRel st (matesInsert m ns block)
        (fun n => M n ++ if (blockU.map (·.name)).contains n then nsU else []) := by
  intro block
  induction block with
  | nil =>
    intro blockU m M hb _ hm
    simp only [Frontend.denoteCIList, Option.some.injEq] at hb
    subst hb; exact hm.of_mem fun n k hk => by simpa using hk
  | cons b bs ih =>
    intro blockU m M hb hpb hm
    obtain ⟨x, xs, hx, hxs, rfl⟩ := denoteCIList_cons hb
    have hbn : denoteN st.ns b.name = some x.name := denoteCI_name hx
    have hpbn : PersN b.name := hpb b List.mem_cons_self
    have happ : nidxAppend (m.getD b.name []) ns 0 ns.length = m.getD b.name [] ++ ns := by
      simp [nidxAppend]
    -- the head's step
    have h1 : MatesRel st (m.insert b.name (m.getD b.name [] ++ ns))
        (fun n => M n ++ if x.name = n then nsU else []) := by
      refine ⟨fun n ms hn => ?_, fun n ms hn => ?_, fun nm k hk => ?_⟩
      · rw [Std.HashMap.getElem?_insert] at hn
        split at hn
        · next hbeq =>
          obtain rfl := eq_of_beq hbeq
          obtain rfl := Option.some.inj hn
          refine ⟨hpbn, fun h hh => ?_⟩
          rcases List.mem_append.mp hh with hh | hh
          · cases hg : m[b.name]? with
            | none => rw [Std.HashMap.getD_eq_getD_getElem?, hg] at hh; exact nomatch hh
            | some ms₀ =>
              rw [Std.HashMap.getD_eq_getD_getElem?, hg] at hh
              exact (hm.pers _ ms₀ hg).2 h hh
          · exact hpns h hh
        · exact hm.pers n ms hn
      · rw [Std.HashMap.getElem?_insert] at hn
        split at hn
        · next hh =>
          obtain rfl := eq_of_beq hh
          obtain rfl := Option.some.inj hn
          refine ⟨x.name, hbn, ?_⟩
          rw [show (if x.name = x.name then nsU else []) = nsU from ite_eq_left rfl]
          refine NamesCover.append (fun m' hm' => ?_) ((NamesCover.of_denoteNList hns).sub
            (fun k hk => List.mem_append_right _ hk))
          obtain ⟨n', hs, hd⟩ := hm.keys x.name m' hm'
          rw [denoteN_injS hwf hd hbn] at hs
          obtain ⟨ms₀, hg⟩ := Option.isSome_iff_exists.mp hs
          obtain ⟨nm₀, hd₀, hc₀⟩ := hm.cover _ ms₀ hg
          rw [hbn] at hd₀
          obtain rfl := Option.some.inj hd₀
          obtain ⟨k, hk, hkd⟩ := hc₀ m' hm'
          refine ⟨k, List.mem_append_left _ ?_, hkd⟩
          rw [Std.HashMap.getD_eq_getD_getElem?, hg]; exact hk
        · next hh =>
          obtain ⟨nm, hd, hc⟩ := hm.cover n ms hn
          refine ⟨nm, hd, ?_⟩
          have hne : x.name ≠ nm := fun he => by
            subst he; rw [denoteN_injS hwf hbn hd] at hh; simp at hh
          rw [ite_eq_right hne, List.append_nil]
          exact hc
      · rcases List.mem_append.mp hk with hk | hk
        · obtain ⟨n, hs, hd⟩ := hm.keys nm k hk
          refine ⟨n, ?_, hd⟩
          rw [Std.HashMap.getElem?_insert]
          split <;> simp_all
        · split at hk
          · next he => subst he; exact ⟨b.name, by rw [Std.HashMap.getElem?_insert]; simp, hbn⟩
          · exact nomatch hk
    simp only [matesInsert]
    rw [happ]
    refine (ih xs _ _ hxs (fun c hc => hpb c (List.mem_cons_of_mem _ hc)) h1).of_mem fun n k hk => ?_
    simp only [List.map_cons, List.contains_cons, List.mem_append] at hk ⊢
    rcases hk with hk | hk
    · exact .inl (.inl hk)
    · by_cases he : x.name = n
      · refine .inl (.inr ?_)
        rw [ite_eq_left he]
        split at hk
        · exact hk
        · exact nomatch hk
      · refine .inr ?_
        rwa [show (n == x.name) = false from beq_eq_false_iff_ne.mpr (Ne.symm he), Bool.false_or] at hk

/-- con-leche: none — a constant's name is persistent where the constant is. -/
theorem PersCI.name {c : IConstantInfo} (h : PersCI c) : PersN c.name := by
  cases c <;> simp only [PersCI] at h
  all_goals first | exact h.name | exact h.1.name

/-- con-leche: ConLeche/Kernel/Justify.lean Solution.mates — **THEOREM 1 for the record mates**: the
twin's map over persistent records, from one covering the mates of a prefix `pre`, covers the mates of
`pre` and the denoted records. -/
theorem recordMatesGo_rel {st : EStore} (hwf : StoreWF st) (E : Env) :
    ∀ (ds : List IDeclaration) (dsU pre : List Declaration) (m : Std.HashMap NIdx (List NIdx)),
      denoteDecls st ds = some dsU → (∀ x ∈ ds, PersDecl x) →
      MatesRel st m (ConLeche.Solution.mates ⟨E, pre⟩) →
      MatesRel st (recordMatesGo m ds) (ConLeche.Solution.mates ⟨E, pre ++ dsU⟩) := by
  intro ds
  induction ds with
  | nil =>
    intro dsU pre m hd _ hm
    simp only [denoteDecls, Option.some.injEq] at hd
    subst hd; simp only [recordMatesGo]; simpa using hm
  | cons d ds ih =>
    intro dsU pre m hd hp hm
    simp only [denoteDecls] at hd
    split at hd
    · next x xs hx hxs =>
      obtain rfl := Option.some.inj hd
      have hpd := hp d List.mem_cons_self
      have hps : ∀ y ∈ ds, PersDecl y := fun y hy => hp y (List.mem_cons_of_mem _ hy)
      have hsplit : pre ++ x :: xs = (pre ++ [x]) ++ xs := by simp
      rw [hsplit]
      cases d with
      | indDecl block nP =>
        simp only [Frontend.denoteDecl, Option.map_eq_some_iff] at hx
        obtain ⟨bU, hbU, rfl⟩ := hx
        simp only [recordMatesGo]
        refine ih xs _ _ hxs hps ?_
        have hpb : ∀ b ∈ block, PersN b.name := fun b hb => PersCI.name (hpd b hb)
        have hns := denoteCIList_names block bU hbU
        have hstep := matesInsert_rel hwf hns
          (fun h hh => by
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hh
            exact hpb b hb) block bU m _ hbU hpb hm
        refine hstep.of_mem fun n k hk => ?_
        obtain ⟨b, nP', hb, hn, hk'⟩ := Solution.mem_mates.mp hk
        rcases List.mem_append.mp hb with hb | hb
        · exact List.mem_append_left _ (Solution.mem_mates.mpr ⟨b, nP', hb, hn, hk'⟩)
        · obtain ⟨rfl, rfl⟩ := Declaration.indDecl.inj (List.mem_singleton.mp hb)
          refine List.mem_append_right _ ?_
          rw [show (List.map (·.name) b).contains n = true from List.elem_iff.mpr hn]
          exact hk'
      | axiomDecl v | defnDecl v e hh | thmDecl v e | opaqueDecl v e | quotDecl k v =>
        simp only [recordMatesGo]
        refine ih xs _ _ hxs hps ?_
        cases x with
        | indDecl b nP =>
          simp only [Frontend.denoteDecl] at hx
          first
            | (split at hx <;> simp_all)
            | simp_all
        | _ =>
          refine hm.of_mem fun n k hk => ?_
          obtain ⟨b, nP, hb, hn, hk⟩ := Solution.mem_mates.mp hk
          simp only [List.mem_append, List.mem_singleton, reduceCtorEq, or_false] at hb
          exact Solution.mem_mates.mpr ⟨b, nP, hb, hn, hk⟩
    · exact nomatch hd

/-- con-leche: ConLeche/Kernel/Justify.lean solutionOf — **the challenge's mates in the solution the
twin builds** cover those of the denoted records. -/
theorem solutionOf_mates {st : EStore} (hwf : StoreWF st) {I : IStreamIndex} (E : Env)
    {ds : List IDeclaration} {dsU : List Declaration} (hd : denoteDecls st ds = some dsU)
    (hp : ∀ x ∈ ds, PersDecl x) :
    MatesRel st (Arena.solutionOf I ds).mates (ConLeche.Solution.mates ⟨E, dsU⟩) := by
  have h0 : MatesRel st (∅ : Std.HashMap NIdx (List NIdx)) (ConLeche.Solution.mates ⟨E, []⟩) :=
    ⟨fun n ms h => by simp at h, fun n ms h => by simp at h, fun nm m h => by
      simp [ConLeche.Solution.mates] at h⟩
  simpa [Arena.solutionOf] using recordMatesGo_rel hwf E ds dsU [] ∅ hd hp h0

end ConRon.Bridge
