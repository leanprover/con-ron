/-
# `ConRon.Bridge.Core.LoopHot` — the hot definitions

con-leche's `hotClosure` folds a hash map into its worklist, so the order in which it visits
definitions is the hash table's; the twin has an order of its own.  The RESULT does not depend on it:
the set is `hot` and what the worklist reaches past `hot` (`contains_hotClosure`), wherever finitely
many names are stored (elsewhere the `partial_fixpoint` may diverge, and its value then says
nothing).  The core only asks `hot.contains`.
-/
module

public import ConRon.Bridge.Core.LoopMake
import ConRon.Bridge.Pers
import ConRon.Bridge.Specs
import Std.Data.HashMap.Lemmas

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConLeche.Cached ConRon.Arena ConRon.Bridge

/-! ## The order of the worklist -/

section Order

variable {find? : ConLeche.Name → Option ConstantInfo}

/-- con-leche: none — the definitions that become hot with `c`. -/
@[expose] def hotNext (find? : ConLeche.Name → Option ConstantInfo) (c : ConLeche.Name) : List ConLeche.Name :=
  match find? c with
  | some (.defnInfo _ v _) =>
    if Cached.lamCount v == 0 then (((Cached.calleesGo find? v).run ({}, {})).2.2 : Std.HashMap ConLeche.Name Unit).keys
    else []
  | _ => []

/-- con-leche: none — `x` is reached from `c` past the names in `hot`. -/
inductive HotReach (find? : ConLeche.Name → Option ConstantInfo) (hot : ConLeche.Name → Prop) : ConLeche.Name → ConLeche.Name → Prop
  | refl {c : ConLeche.Name} : ¬ hot c → HotReach find? hot c c
  | step {c d x : ConLeche.Name} : ¬ hot c → d ∈ hotNext find? c → HotReach find? hot d x →
      HotReach find? hot c x

theorem HotReach.start {hot : ConLeche.Name → Prop} {c x : ConLeche.Name} (h : HotReach find? hot c x) : ¬ hot c := by
  cases h <;> assumption

theorem HotReach.mono {hot hot' : ConLeche.Name → Prop} (hh : ∀ x, hot x → hot' x) {c x : ConLeche.Name}
    (h : HotReach find? hot' c x) : HotReach find? hot c x := by
  induction h with
  | refl h => exact .refl fun h' => h (hh _ h')
  | step h h1 _ ih => exact .step (fun h' => h (hh _ h')) h1 ih

/-- con-leche: none — past one more name: a path either avoids it, or its last visit
goes on from there. -/
theorem HotReach.avoid {hot : ConLeche.Name → Prop} (a : ConLeche.Name) {c x : ConLeche.Name} (h : HotReach find? hot c x) :
    HotReach find? (fun y => y = a ∨ hot y) c x ∨ x = a ∨
      ∃ d ∈ hotNext find? a, HotReach find? (fun y => y = a ∨ hot y) d x := by
  induction h with
  | @refl c h =>
    by_cases hc : c = a
    · exact .inr (.inl hc)
    · exact .inl (.refl (by simp [hc, h]))
  | @step c d x h h1 _ ih =>
    rcases ih with ih | ih
    · by_cases hc : c = a
      · subst hc; exact .inr (.inr ⟨d, h1, ih⟩)
      · exact .inl (.step (by simp [hc, h]) h1 ih)
    · exact .inr ih

theorem mem_fold_cons (r : Std.HashMap ConLeche.Name Unit) (cs : List ConLeche.Name) (x : ConLeche.Name) :
    x ∈ r.fold (fun cs c _ => c :: cs) cs ↔ x ∈ r.keys ∨ x ∈ cs := by
  rw [Std.HashMap.fold_eq_foldl_toList, ← Std.HashMap.map_fst_toList_eq_keys]
  generalize r.toList = l
  induction l generalizing cs with
  | nil => simp
  | cons p l ih => simp only [List.foldl_cons, List.map_cons, List.mem_cons, ih]; grind

/-- con-leche: ConLeche/Cached/LoopSpec.lean:532-545 hotClosure — one step at a name that
is not hot yet: it becomes hot, and the worklist gains the definitions of its value. -/
theorem hotClosure_cons {hot : Std.HashMap ConLeche.Name Unit} {c : ConLeche.Name} (hc : hot.contains c = false)
    (cs : List ConLeche.Name) : ∃ cs', (∀ x, x ∈ cs' ↔ x ∈ hotNext find? c ∨ x ∈ cs) ∧
      ((∀ cv v h, find? c ≠ some (.defnInfo cv v h)) → cs' = cs) ∧
      Cached.hotClosure find? hot (c :: cs) = Cached.hotClosure find? (hot.insert c ()) cs' := by
  rw [Cached.hotClosure]
  simp only [hc, Bool.false_eq_true, ite_false]
  unfold hotNext
  cases hf : find? c with
  | none => exact ⟨cs, by simp, fun _ => rfl, rfl⟩
  | some ci =>
    cases ci with
    | defnInfo cv v h =>
      dsimp only
      split
      · exact ⟨_, fun x => mem_fold_cons _ _ _, fun h => absurd rfl (h _ _ _), rfl⟩
      · exact ⟨cs, by simp, fun _ => rfl, rfl⟩
    | _ => exact ⟨cs, by simp, fun _ => rfl, rfl⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:532-545 hotClosure — **the set is the names
reached, in any order**: where finitely many definitions are stored (`L`), a name is hot
after the closure exactly if it was, or the worklist reaches it past the hot ones. -/
theorem contains_hotClosure {L : List ConLeche.Name}
    (hL : ∀ c cv v h, find? c = some (.defnInfo cv v h) → c ∈ L) (x : ConLeche.Name) :
    ∀ (m : Nat) (hot : Std.HashMap ConLeche.Name Unit) (cs : List ConLeche.Name),
      (L.filter fun c => !hot.contains c).length ≤ m →
      ((Cached.hotClosure find? hot cs).contains x = true ↔
        hot.contains x = true ∨ ∃ c ∈ cs, HotReach find? (fun y => hot.contains y = true) c x) := by
  intro m
  induction m using Nat.strongRecOn with | ind m ihm =>
  intro hot cs
  induction cs generalizing hot with
  | nil => intro _; rw [Cached.hotClosure]; simp
  | cons c cs ihc =>
    intro hm
    by_cases hc : hot.contains c = true
    · -- hot already: nothing is reached from it
      rw [Cached.hotClosure, ite_eq_left hc, ihc hot hm]
      constructor
      · rintro (h | ⟨d, hd, h⟩)
        · exact .inl h
        · exact .inr ⟨d, .tail _ hd, h⟩
      · rintro (h | ⟨d, hd, h⟩)
        · exact .inl h
        · rcases List.mem_cons.mp hd with rfl | hd
          · exact absurd hc h.start
          · exact .inr ⟨d, hd, h⟩
    · have hc := Bool.eq_false_iff.mpr hc
      obtain ⟨cs', hmem, hsame, heq⟩ := hotClosure_cons (find? := find?) hc cs
      have hins : ∀ y, (hot.insert c ()).contains y = true ↔ y = c ∨ hot.contains y = true := by
        intro y; rw [Std.HashMap.contains_insert, Bool.or_eq_true, beq_iff_eq, eq_comm]
      have hsub : (L.filter fun d => !(hot.insert c ()).contains d) =
          (L.filter fun d => !hot.contains d).filter (· != c) := by
        rw [List.filter_filter]
        refine List.filter_congr fun d _ => ?_
        rw [Std.HashMap.contains_insert, Bool.not_or, bne, Bool.beq_comm (a := c)]
      -- the closure at one more hot name
      have hih : ((Cached.hotClosure find? (hot.insert c ()) cs').contains x = true ↔
          (hot.insert c ()).contains x = true ∨
            ∃ d ∈ cs', HotReach find? (fun y => (hot.insert c ()).contains y = true) d x) := by
        by_cases hd : ∀ cv v h, find? c ≠ some (.defnInfo cv v h)
        · rw [hsame hd]
          exact ihc _ (Nat.le_trans (by rw [hsub]; exact List.length_filter_le _ _) hm)
        · simp only [ne_eq, Classical.not_forall, Classical.not_not] at hd
          obtain ⟨cv, v, h, hf⟩ := hd
          refine ihm _ (Nat.lt_of_lt_of_le ?_ hm) _ _ (Nat.le_refl _)
          rw [hsub]
          refine List.length_filter_lt_length_iff_exists.mpr ⟨c, ?_, by simp⟩
          exact List.mem_filter.mpr ⟨hL c cv v h hf, by simp [hc]⟩
      have hR : (fun y => (hot.insert c ()).contains y = true) =
          fun y => y = c ∨ hot.contains y = true := funext fun y => propext (hins y)
      rw [heq, hih, hins, hR]
      have hnc : ¬ hot.contains c = true := by simp [hc]
      constructor
      · rintro ((rfl | h) | ⟨d, hd, h⟩)
        · exact .inr ⟨x, .head _, .refl hnc⟩
        · exact .inl h
        · have h := h.mono (hot := fun y => hot.contains y = true) fun _ => .inr
          rcases (hmem d).mp hd with hd | hd
          · exact .inr ⟨c, .head _, .step hnc hd h⟩
          · exact .inr ⟨d, .tail _ hd, h⟩
      · rintro (h | ⟨d, hd, h⟩)
        · exact .inl (.inr h)
        · rcases h.avoid c with h | rfl | ⟨d', hd', h⟩
          · rcases List.mem_cons.mp hd with rfl | hd
            · exact absurd (.inl rfl) h.start
            · exact .inr ⟨d, (hmem d).mpr (.inr hd), h⟩
          · exact .inl (.inl rfl)
          · exact .inr ⟨d', (hmem d').mpr (.inl hd'), h⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:547-551 markHotM — the worklist's order, which
is a hash table's, does not show in the set. -/
theorem hotClosure_perm {L : List ConLeche.Name}
    (hL : ∀ c cv v h, find? c = some (.defnInfo cv v h) → c ∈ L) (hot : Std.HashMap ConLeche.Name Unit)
    {cs cs' : List ConLeche.Name} (h : ∀ x, x ∈ cs ↔ x ∈ cs') (x : ConLeche.Name) :
    (Cached.hotClosure find? hot cs).contains x = (Cached.hotClosure find? hot cs').contains x := by
  rw [Bool.eq_iff_iff, contains_hotClosure hL x _ hot cs (Nat.le_refl _),
    contains_hotClosure hL x _ hot cs' (Nat.le_refl _)]
  simp only [h]

end Order

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState}

/-! ## The definitions a term mentions -/

/-- con-leche: ConLeche/Cached/LoopSpec.lean:503-526 calleesGo — the two walks' accumulators: the same
nodes seen, and the names past `base` are the set. -/
@[expose] def DenAcc (base : List NIdx) (st : EStore)
    (a : Std.HashMap EIdx Bool × Array NIdx)
    (b : Std.HashMap Expr Unit × Std.HashMap ConLeche.Name Unit) : Prop :=
  TblRel (DenE st) AnyV a.1 b.1 ∧ ∃ ext ext', a.2.toList = base ++ ext ∧ ListRel DenN st ext ext' ∧
    ∀ x, b.2.contains x = true ↔ x ∈ ext'

instance (base : List NIdx) : RelMono (DenAcc base) := ⟨fun hx h =>
  ⟨h.1.mono (fun a b => hx.expr a b) fun _ _ => id, h.2.imp fun _ h => h.imp fun _ h =>
    ⟨h.1, RelMono.mono hx h.2.1, h.2.2⟩⟩⟩

theorem DenAcc.seen {base : List NIdx} (hs : CRel env fe s cs) {a b} (h : DenAcc base s.store a b)
    {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    DenAcc base s.store (a.1.insert i true, a.2) (b.1.insert e (), b.2) :=
  ⟨h.1.insert DenE.fun (DenE.inj hs.state.wf) hi trivial, h.2⟩

theorem DenAcc.push {base : List NIdx} {st : EStore} {a b} (h : DenAcc base st a b)
    {n : NIdx} {c : ConLeche.Name} (hn : DenN st n c) :
    DenAcc base st (a.1, a.2.push n) (b.1, b.2.insert c ()) := by
  obtain ⟨h1, ext, ext', h2, h3, h4⟩ := h
  refine ⟨h1, ext ++ [n], ext' ++ [c], by simp [h2], h3.append (.cons hn .nil), fun x => ?_⟩
  rw [Std.HashMap.contains_insert, Bool.or_eq_true, h4]
  rw [List.mem_append, List.mem_singleton, beq_iff_eq, or_comm, eq_comm (a := c)]

abbrev CAcc := Std.HashMap Expr Unit × Std.HashMap ConLeche.Name Unit

/-- con-leche: none — con-leche's walk, as a function of its accumulator. -/
@[expose] def calleesC (find? : ConLeche.Name → Option ConstantInfo) (e : Expr) (a : CAcc) : CAcc :=
  ((Cached.calleesGo find? e).run a).2

theorem calleesC_leaf {find? : ConLeche.Name → Option ConstantInfo} {e : Expr} (a : CAcc)
    (h : e matches .bvar _ | .fvar .. | .sort _ | .lit _) : calleesC find? e a = a := by
  unfold calleesC; cases e <;> first | (rw [Cached.calleesGo]; rfl) | exact nomatch h

theorem calleesGo_sim (base : List NIdx) : ∀ (n : Nat),
    (∀ {i : EIdx} {e : Expr} {a b s cs}, CRel env fe s cs → DenE s.store i e → DenAcc base s.store a b →
      Sim env fe (DenAcc base) s cs (Arena.calleesGo fe n i a) (pure (calleesC env.find? e b))) ∧
    (∀ {i : EIdx} {e : Expr} {a b s cs}, CRel env fe s cs → DenE s.store i e → DenAcc base s.store a b →
      b.1.contains e = false → (∀ c us, e ≠ .const c us) →
      Sim env fe (DenAcc base) s cs (Arena.calleesNode fe n i a) (pure (calleesC env.find? e b))) := by
  intro n
  induction n with
  | zero => exact ⟨fun _ _ _ => Sim.fail, fun _ _ _ _ _ => Sim.fail⟩
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨?_, ?_⟩
    · intro i e a b s cs hs hi ha
      unfold Arena.calleesGo
      rw [hi.tag hs]
      by_cases hc : ∃ c us, e = .const c us
      · obtain ⟨c, us, rfl⟩ := hc
        rw [ite_eq_left (by rfl)]
        refine Sim.read (viewConstName_rd hs hi) fun o ho => ?_
        obtain ⟨c', rfl, hc'⟩ := ho
        dsimp only
        have hf := find?_rel hs hc'
        have e1 : calleesC env.find? (.const c us) b = match env.find? c with
            | some (.defnInfo ..) => (b.1, b.2.insert c ())
            | _ => b := by
          unfold calleesC; rw [Cached.calleesGo]
          cases env.find? c with
          | none => rfl
          | some ci => cases ci <;> rfl
        rw [e1]
        revert hf
        generalize fe.find? c' = x; generalize env.find? c = y
        intro hf
        cases hf with
        | none => exact Sim.pure hs ha
        | some hf =>
          cases hf with
          | defnInfo => exact Sim.pure hs (ha.push hc')
          | _ => exact Sim.pure hs ha
      · have hc := fun c us h => hc ⟨c, us, h⟩
        rw [ite_eq_right (by cases e <;> first | exact absurd rfl (hc _ _) | exact fun h => nomatch h)]
        have hsn := ha.1.lookS DenE.fun (DenE.inj hs.state.wf) hi
        cases h1 : a.1[i]? with
        | none =>
          rw [h1] at hsn
          exact ih2 hs hi ha hsn.symm hc
        | some _ =>
          rw [h1] at hsn
          have : calleesC env.find? e b = b := by
            unfold calleesC
            cases e with
            | const c us => exact absurd rfl (hc c us)
            | _ => first
              | exact calleesC_leaf b rfl
              | (rw [Cached.calleesGo]
                 simp only [StateT.run_bind, StateT.run_get, pure_bind, ← hsn, Option.isSome_some, ite_true]
                 rfl)
          rw [this]; exact Sim.pure hs ha
    · intro i e a b s cs hs hi ha hseen hc
      unfold Arena.calleesNode
      refine Sim.read (view_rd hs hi) fun v hv => ?_
      have ha' := ha.seen hs hi
      cases e with
      | const c us => exact absurd rfl (hc c us)
      | app f x =>
        cases hv with | app h1 h2 =>
        have : calleesC env.find? (.app f x) b =
            calleesC env.find? x (calleesC env.find? f (b.1.insert (.app f x) (), b.2)) := by
          unfold calleesC; rw [Cached.calleesGo]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hseen]; rfl
        rw [this]
        refine Sim.twin (ih1 hs h1 ha') fun r s₁ hr hs₁ hx _ => ?_
        exact ih1 hs₁ (hx.expr _ _ h2) hr
      | lam f x =>
        cases hv with | lam h1 h2 =>
        have : calleesC env.find? (.lam f x) b =
            calleesC env.find? x (calleesC env.find? f (b.1.insert (.lam f x) (), b.2)) := by
          unfold calleesC; rw [Cached.calleesGo]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hseen]; rfl
        rw [this]
        refine Sim.twin (ih1 hs h1 ha') fun r s₁ hr hs₁ hx _ => ?_
        exact ih1 hs₁ (hx.expr _ _ h2) hr
      | forallE f x =>
        cases hv with | forallE h1 h2 =>
        have : calleesC env.find? (.forallE f x) b =
            calleesC env.find? x (calleesC env.find? f (b.1.insert (.forallE f x) (), b.2)) := by
          unfold calleesC; rw [Cached.calleesGo]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hseen]; rfl
        rw [this]
        refine Sim.twin (ih1 hs h1 ha') fun r s₁ hr hs₁ hx _ => ?_
        exact ih1 hs₁ (hx.expr _ _ h2) hr
      | letE t v x =>
        cases hv with | letE h1 h2 h3 =>
        have : calleesC env.find? (.letE t v x) b =
            calleesC env.find? x (calleesC env.find? v
              (calleesC env.find? t (b.1.insert (.letE t v x) (), b.2))) := by
          unfold calleesC; rw [Cached.calleesGo]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hseen]; rfl
        rw [this]
        refine Sim.twin (ih1 hs h1 ha') fun r s₁ hr hs₁ hx _ => ?_
        refine Sim.twin (ih1 hs₁ (hx.expr _ _ h2) hr) fun r s₂ hr hs₂ hx₂ _ => ?_
        exact ih1 hs₂ (hx₂.expr _ _ (hx.expr _ _ h3)) hr
      | proj sn j x =>
        cases hv with | proj h1 h2 =>
        have : calleesC env.find? (.proj sn j x) b =
            calleesC env.find? x (b.1.insert (.proj sn j x) (), b.2) := by
          unfold calleesC; rw [Cached.calleesGo]
          simp only [StateT.run_bind, StateT.run_get, pure_bind, hseen]; rfl
        rw [this]
        exact ih1 hs h2 ha'
      | _ => cases hv; rw [calleesC_leaf b rfl]; exact Sim.pure hs ha

/-- con-leche: ConLeche/Cached/LoopSpec.lean:503-526 calleesGo — the walk from a term: the names go
behind the ones there, and are con-leche's set. -/
theorem callees_run (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e)
    {out r : Array NIdx} {s' : AState} (hr : callees fe i out s = .ok (r, s')) :
    CRel env fe s' cs ∧ Grow s s' ∧ ∃ ext ext', r.toList = out.toList ++ ext ∧
      ListRel DenN s'.store ext ext' ∧
      ∀ x, (calleesC env.find? e ({}, {})).2.contains x = true ↔ x ∈ ext' := by
  unfold callees at hr
  obtain ⟨a, s₁, h1, hr⟩ := AM.bind_ok hr
  cases hr
  have ha : DenAcc out.toList s.store (∅, out) ({}, {}) :=
    ⟨.empty, [], [], by simp, .nil, by simp⟩
  obtain ⟨_, _, h2, h3, h4, h5⟩ := (calleesGo_sim out.toList coreWalkFuel).1 hs hi ha _ _ h1
  cases h2
  exact ⟨h4, h5, h3.2⟩

/-! ## The closure -/

theorem CRel.setHot {h : Std.HashMap ConLeche.Name Unit} {t : Std.HashMap NIdx Bool}
    (hs : CRel env fe s cs) (ht : TblRel (DenN s.store) AnyV t h) :
    CRel env fe { s with caches := { s.caches with loops := { s.caches.loops with hot := t } } }
      { cs with loops := { cs.loops with hot := h } } :=
  hs.setLoops { hs.loops with hot := ht } rfl hs.stored

theorem _root_.ConRon.Bridge.TblRel.sameKeys {K K' V V' : Type} [BEq K] [LawfulBEq K] [Hashable K] [LawfulHashable K]
    [BEq K'] [LawfulBEq K'] [Hashable K'] [LawfulHashable K'] {dk : K → K' → Prop}
    {t : Std.HashMap K V} {c c' : Std.HashMap K' V'} (h : TblRel dk AnyV t c)
    (hc : ∀ x, c.contains x = c'.contains x) : TblRel dk AnyV t c' := by
  constructor
  · intro a r hr
    obtain ⟨e, v, h1, _, h3⟩ := h.fwd a r hr
    have := hc e
    rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, h3] at this
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.mp this.symm
    exact ⟨e, v', h1, trivial, hv⟩
  · intro e v he
    have := hc e
    rw [Std.HashMap.contains_eq_isSome_getElem?, Std.HashMap.contains_eq_isSome_getElem?, he] at this
    obtain ⟨v', hv⟩ := Option.isSome_iff_exists.mp this
    exact h.bwd e v' hv

theorem env_finite (env : Env) : ∀ c cv v h, env.find? c = some (.defnInfo cv v h) →
    c ∈ env.consts.map (·.name) := by
  intro c cv v h hf
  have h1 := List.find?_some hf
  exact List.mem_map.mpr ⟨_, List.mem_of_find?_eq_some hf, eq_of_beq h1⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:532-545 hotClosure — the twin's worklist, whatever its
order, gives con-leche's set. -/
theorem hotClosure_run (n : Nat) : ∀ {work : Array NIdx} {i : Nat} {L L' : List ConLeche.Name}
    {h : Std.HashMap ConLeche.Name Unit} {s s' : AState} {cs : Cached.CState} {r},
    CRel env fe s { cs with loops := { cs.loops with hot := h } } →
    ListRel DenN s.store (work.toList.drop i) L' → (∀ x, x ∈ L ↔ x ∈ L') →
    Arena.hotClosure fe n work i s = .ok (r, s') →
    CRel env fe s' { cs with loops := { cs.loops with hot := Cached.hotClosure env.find? h L } } ∧
      Grow s s' := by
  induction n with
  | zero => intro _ _ _ _ _ _ _ _ _ _ _ _ hr; exact nomatch hr
  | succ n ih =>
    intro work i L L' h s s' cs r hs hw hL hr
    unfold Arena.hotClosure at hr
    by_cases hi : i < work.size
    · rw [dite_eq_left hi] at hr
      obtain ⟨c, L', rfl, h1, h2⟩ := ListRel.drop_getElem hi hw
      -- the closure of the list in the twin's order, for con-leche's
      suffices H : CRel env fe s' { cs with loops := { cs.loops with
          hot := Cached.hotClosure env.find? h (c :: L') } } ∧ Grow s s' by
        refine ⟨?_, H.2⟩
        have := H.1.setHot (H.1.loops.hot.sameKeys (hotClosure_perm (env_finite env) h
          (fun x => (hL x).symm)))
        exact this
      obtain ⟨b, s₁, hb, hr⟩ := AM.bind_ok hr
      obtain ⟨rfl, rfl⟩ := isHotName_rd _ _ _ hb
      have hh : s₁.caches.loops.hot[work[i]]?.isSome = h.contains c := hot_rel hs h1
      rw [hh] at hr
      by_cases hc : h.contains c = true
      · rw [ite_eq_left hc] at hr
        have := ih (L := L') hs h2 (fun _ => Iff.rfl) hr
        rw [Cached.hotClosure, ite_eq_left hc]
        exact this
      · rw [ite_eq_right hc] at hr
        have hc' := Bool.eq_false_iff.mpr hc
        obtain ⟨_, s₂, hb, hr⟩ := AM.bind_ok hr
        cases hb
        have hs₂ := hs.setHot (hs.loops.hot.insert DenN.fun (DenN.inj hs.state.wf) h1
          (r := true) (v := ()) trivial)
        obtain ⟨L₂, hmem, hsame, heq⟩ := hotClosure_cons (find? := env.find?) hc' L'
        rw [heq]
        have hf := find?_rel hs h1
        have key : ∀ {s₂ s₃ r}, CRel env fe s₂ { cs with loops := { cs.loops with
              hot := h.insert c () } } → ListRel DenN s₂.store (work.toList.drop (i + 1)) L' →
            hotNext env.find? c = [] → Arena.hotClosure fe n work (i + 1) s₂ = .ok (r, s₃) →
            CRel env fe s₃ { cs with loops := { cs.loops with
              hot := Cached.hotClosure env.find? (h.insert c ()) L₂ } } ∧ Grow s₂ s₃ := by
          intro s₂ s₃ r hs₂ h2 hn hr
          exact ih hs₂ h2 (fun x => by rw [hmem, hn]; simp) hr
        have g : Grow s₁ { s₁ with caches := { s₁.caches with loops :=
            { s₁.caches.loops with hot := s₁.caches.loops.hot.insert work[i] true } } } := ⟨.refl _, rfl⟩
        unfold hotNext at key hmem
        revert hf hr key hmem
        generalize fe.find? work[i] = x; generalize env.find? c = y
        intro hr hmem hf key
        cases hf with
        | none => have := key hs₂ h2 rfl hr; exact ⟨this.1, g.trans this.2⟩
        | some hf =>
          cases hf with
          | @defnInfo _ _ v v' _ _ hv =>
            dsimp only at hr key hmem
            rw [show v.tag = _ from hv.tag hs] at hr
            by_cases hl : ∃ t b, v' = .lam t b
            · obtain ⟨t, b, rfl⟩ := hl
              have := key hs₂ h2 (by simp [Cached.lamCount]) hr
              exact ⟨this.1, g.trans this.2⟩
            · have hlc : (Cached.lamCount v' == 0) = true := by
                cases v' with
                | lam t b => exact absurd ⟨t, b, rfl⟩ hl
                | _ => simp [Cached.lamCount]
              rw [ite_eq_right (by cases v' <;> first | exact absurd ⟨_, _, rfl⟩ hl | exact fun h => nomatch h)] at hr
              rw [ite_eq_left hlc] at hmem
              obtain ⟨work1, s₃, hb, hr⟩ := AM.bind_ok hr
              obtain ⟨hs₃, g₃, ext, ext', e1, e2, e3⟩ := callees_run hs₂ hv hb
              have := ih (L := L₂) (L' := L' ++ ext') hs₃ (by
                rw [e1, List.drop_append_of_le_length (by rw [Array.length_toList]; exact hi)]
                exact (RelMono.mono g₃.ext h2 : ListRel DenN _ _ _).append e2) (fun x => by
                  rw [hmem, List.mem_append, ← e3, or_comm, Std.HashMap.mem_keys,
                    ← Std.HashMap.contains_iff_mem]; rfl) hr
              exact ⟨this.1, (g.trans g₃).trans this.2⟩
          | _ => have := key hs₂ h2 rfl hr; exact ⟨this.1, g.trans this.2⟩
    · rw [dite_eq_right hi] at hr
      cases hr
      have h0 := ListRel.drop_nil hi hw
      subst h0
      have : L = [] := by
        cases L with
        | nil => rfl
        | cons x _ => exact absurd ((hL x).mp (.head _)) (by simp)
      subst this
      rw [Cached.hotClosure]
      exact ⟨hs, .refl _⟩

/-- con-leche: ConLeche/Cached/LoopSpec.lean:547-551 markHotM -/
@[sim] theorem markHot_sim (hs : CRel env fe s cs) {i : EIdx} {e : Expr} (hi : DenE s.store i e) :
    Sim env fe EqV s cs (Arena.markHot fe i) (Cached.markHotM env.find? e) := by
  intro r s' hr
  unfold Arena.markHot at hr
  obtain ⟨work, s₁, hw, hr⟩ := AM.bind_ok hr
  obtain ⟨hs₁, g₁, ext, ext', e1, e2, e3⟩ := callees_run hs hi hw
  have := hotClosure_run (h := cs.loops.hot) (L' := ext')
    (L := (calleesC env.find? e ({}, {})).2.fold (fun cs c _ => c :: cs) []) coreWalkFuel (cs := cs) hs₁
    (by rw [e1]; simpa using e2) (fun x => by
      rw [mem_fold_cons, ← e3, Std.HashMap.mem_keys, ← Std.HashMap.contains_iff_mem]; simp) hr
  exact ⟨(), _, rfl, rfl, this.1, g₁.trans this.2⟩

end ConRon.Bridge.Core
