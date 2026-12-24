/-
# `ConRon.Bridge.Compare.Model` — a challenge checked with a solution has a model

The model side of `--compare`, at con-leche's own level: no twin, no store.  con-ron's
Theorem 1 gives the solution's accept as con-leche's PURE fold (`checkDeclsPure`) and the
challenge's as a **mixed run** (`MixedRun`): each record either the pure `checkDecl` step
(a record that offers no statement, `justifiable = none`) or the justification route, as
con-leche's `checkRecordC_justified_run` reads it — the statement justified (`justifyWhy`), its
type's front door (`ConstantValRun`), the reserved names' check, its axiom pushed.

con-leche's soundness of the comparison (`Model/Solution.lean`, `Model/Solution/Fold.lean`) is
stated over its CACHED fold (`DeclsRun`), but every step of it is a pure fact once
`checkDeclStepC_run`/`checkRecordC_justified_run` have run.  So the per-step lemmas are reused as
they are (`justStep`, `sharedStep`, `declStepS`, the
renaming and its copy), and the three folds over them are restated here, over the pure fold and
the mixed run: `MixedRun.solved` and `mixed_model` (`solution_envModel_run`); the pure
fold's is upstream's `pureRun_proofs` at `PureRun.of_foldlM`.

`justifyWhy_of_cone` is `justifyWhy_cone`'s converse: a shared cone covering what the type reads
makes the walk accept at con-leche's fuel.  The twin's walk is related to the cone, not to
con-leche's walk, so no fuel relation between the two walks is needed.
-/
module

public import ConLeche.Cached.Justify
public import ConLeche.Verify.Cached.Cone
public import ConLeche.Semantics.DeclRun
public import ConLeche.Kernel.CheckDecl
public import ConLeche.Kernel.Install
public import ConLeche.Model.Solution.Fold
public import ConLeche.Model.Capstone
public import ConLeche.Model.Fold
public import ConLeche.Verify.Cached.PureRun
import ConLeche.Model.Solution
import ConLeche.Model.Solution.Justified
import ConLeche.Model.Modular.Valid
import ConLeche.Model.Modular.Proofs
import ConLeche.Model.CopyStmt
import ConLeche.Model.IndTier
import ConLeche.Verify.Cached.PushChain
import ConLeche.Verify.Cached.DeclPushes
import ConLeche.Verify.Cached.Mates
import ConLeche.Verify.Cached.Scoped
import ConLeche.Verify.Cached.JustifyBridge
import ConLeche.Verify.EnvBound
import ConLeche.Semantics.DeclWF
import ConLeche.Semantics.Bridge.DeclRun
import ConLeche.Semantics.Bridge.Sound

public section

namespace ConRon.Bridge.Compare

set_option autoImplicit false

open ConLeche ConLeche.Cached ConLeche.Model ConLeche.Model.Modular ConLeche.Model.Solution
open ConLeche.Verify ConLeche.Semantics SetTheory

universe w

/-! ## The mixed run -/

/-- con-leche: ConLeche/Cached/Justify.lean:200-216 checkRecordC
con-leche: ConLeche/Verify/Cached/JustifyBridge.lean:29 checkRecordC_justified_run — **one record's
step of a fold with a solution**, as pure facts: a record that offers no statement accepted by the
pure `checkDecl`, or a record that offers `cv` justified by `JS`, its type's front door run, the
reserved names' check passed, and its axiom pushed. -/
@[expose] def MixedStep (pinsP : List NatOpPinSet) (JS : Solution) (env : Env) (pd : Declaration)
    (env' : Env) : Prop :=
  (justifiable pd = none ∧
    ConLeche.checkDecl .verified (pureOps .verified) false pinsP env pd = .ok env') ∨
  (∃ cv, justifiable pd = some cv ∧ env' = ⟨.axiomInfo cv :: env.consts, env.tables⟩ ∧
    justifyWhy JS (mkFEnv env) cv = none ∧ basisNamesOk pd = true ∧
    ConstantValRun env cv cv.type)

/-- con-leche: ConLeche/Cached/Decls.lean:61-67 DeclsRun — **an accepting run of a fold with a
solution**, as pure steps (`MixedStep`). -/
inductive MixedRun (pinsP : List NatOpPinSet) (JS : Solution) :
    List Declaration → Env → Env → Prop where
  | nil (env : Env) : MixedRun pinsP JS [] env env
  | cons {pd : Declaration} {ds : List Declaration} {env env₁ env' : Env}
      (h : MixedStep pinsP JS env pd env₁) (rest : MixedRun pinsP JS ds env₁ env') :
      MixedRun pinsP JS (pd :: ds) env env'

variable {pinsP : List NatOpPinSet} {JS : Solution}

/-- con-leche: none — two runs, one after the other. -/
theorem MixedRun.append {ds ds' : List Declaration} {e e₁ e₂ : Env}
    (h : MixedRun pinsP JS ds e e₁) (h' : MixedRun pinsP JS ds' e₁ e₂) :
    MixedRun pinsP JS (ds ++ ds') e e₂ := by
  induction h with
  | nil => exact h'
  | cons hs _ ih => exact .cons hs (ih h')

/-- con-leche: none — a run one step longer. -/
theorem MixedRun.snoc {ds : List Declaration} {pd : Declaration} {e e₁ e₂ : Env}
    (h : MixedRun pinsP JS ds e e₁) (hs : MixedStep pinsP JS e₁ pd e₂) :
    MixedRun pinsP JS (ds ++ [pd]) e e₂ :=
  h.append (.cons hs (.nil _))

/-- con-leche: ConLeche/Verify/Cached/DeclPushes.lean:756 checkRecordC_pushes — **a step pushes
what its record says, at fresh names**: the pure arm by `checkDecl_pushes`/`checkDecl_fresh`,
the justified arm its one axiom (`justifiable_constants`), fresh by its front door. -/
theorem MixedStep.pushes {env env' : Env} {pd : Declaration}
    (h : MixedStep pinsP JS env pd env') :
    env' = env.pushDelta (declConstants pd) (declTables pd) ∧
      ((declConstants pd).map (·.name)).Nodup ∧
      ∀ c ∈ declConstants pd, env.find? c.name = none := by
  rcases h with ⟨-, hF⟩ | ⟨cv, hj, rfl, -, -, hrun⟩
  · exact ⟨checkDecl_pushes hF, checkDecl_fresh hF⟩
  · obtain ⟨hc, ht⟩ := justifiable_constants hj
    rw [hc, ht]
    refine ⟨rfl, by simp, fun c hc => ?_⟩
    rw [List.mem_singleton] at hc
    subst hc
    exact Option.isNone_iff_eq_none.mp hrun.1

/-- con-leche: ConLeche/Semantics/DeclWF.lean:327 declsRun_envWF — a step keeps the environment
well formed. -/
theorem MixedStep.envWF {env env' : Env} {pd : Declaration} (hw : EnvWF env)
    (h : MixedStep pinsP JS env pd env') : EnvWF env' := by
  rcases h with ⟨-, hF⟩ | ⟨cv, -, rfl, -, -, hrun⟩
  · exact checkDecl_envWF hw hF
  · exact hrun.envWF_axiom hw

/-- con-leche: ConLeche/Semantics/DeclWF.lean:327 declsRun_envWF — **a run keeps the
environment well formed**. -/
theorem MixedRun.envWF {ds : List Declaration} {env env' : Env}
    (h : MixedRun pinsP JS ds env env') (hw : EnvWF env) : EnvWF env' := by
  induction h with
  | nil => exact hw
  | cons hs _ ih => exact ih (hs.envWF hw)

/-- con-leche: ConLeche/Verify/Cached/Scoped.lean:771 declsRun_scoped — a step keeps the
environment read-scoped. -/
theorem MixedStep.scoped {env env' : Env} {pd : Declaration} (hw : EnvWF env) (hS : Scoped env)
    (h : MixedStep pinsP JS env pd env') : Scoped env' := by
  have hw₁ := h.envWF hw
  rcases h with ⟨-, hF⟩ | ⟨cv, hj, rfl, -, -, hrun⟩
  · exact checkDecl_scoped hw hS hF (checkDecl_pushes hF) (checkDecl_fresh hF).2
  · obtain ⟨hop, hred, hstr⟩ := justifiable_names hj
    exact hS.cons_of hw₁ (fun _ _ _ _ _ he => nomatch he) (fun _ _ he => nomatch he)
      (footprint_of_nil hop hred hstr)

/-! ## The push chain -/

/-- con-leche: ConLeche/Verify/Cached/PushChain.lean:614 checkRecordC_push — **a step pushing
fresh names extends a fresh chain**: its constants fresh, its tables at its formers' names. -/
theorem not_mem_names_of_find_none {E : Env} {n : Name} (h : E.find? n = none) :
    n ∉ E.consts.map (·.name) := by
  intro hm
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
  unfold Env.find? at h
  have := List.find?_eq_none.mp h c hc
  simp at this

theorem pushChain_step {E₀ E : Env} {pd : Declaration}
    (h : PushChain E₀ (mkFEnv E)) (hnd : ((declConstants pd).map (·.name)).Nodup)
    (hfr : ∀ c ∈ declConstants pd, E.find? c.name = none) :
    PushChain E₀ (mkFEnv (E.pushDelta (declConstants pd) (declTables pd))) := by
  obtain ⟨-, ⟨new, hc, hndn, hfrn⟩, hNd, ⟨newQ, hq, hfrq⟩⟩ := h
  have hE : (mkFEnv E).env = E := rfl
  rw [hE] at hc hq hNd
  have hfr₀ : ∀ c ∈ declConstants pd, E₀.find? c.name = none := fun c hcm =>
    PushChain.find?_none ⟨rfl, ⟨new, hc, hndn, hfrn⟩, hNd, ⟨newQ, hq, hfrq⟩⟩
      (by rw [mkFEnv_find?]; exact hfr c hcm)
  have hdisj : ∀ a ∈ (declConstants pd).reverse.map (·.name), a ∉ E.consts.map (·.name) := by
    intro a ha
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp ha
    exact not_mem_names_of_find_none (hfr c (List.mem_reverse.mp hcm))
  have hndr : ((declConstants pd).reverse.map (·.name)).Nodup := by
    rw [List.map_reverse]; exact (List.reverse_perm _).nodup_iff.mpr hnd
  refine ⟨rfl, ⟨(declConstants pd).reverse ++ new, ?_, ?_, ?_⟩, ?_, ⟨(declTables pd).reverse ++ newQ, ?_, ?_⟩⟩
  · show (declConstants pd).reverse ++ E.consts = _
    rw [hc, List.append_assoc]
  · rw [List.map_append, List.nodup_append]
    refine ⟨hndr, hndn, fun a ha b hb hab => ?_⟩
    subst hab
    apply hdisj a ha
    rw [hc, List.map_append]
    exact List.mem_append_left _ hb
  · intro c hcm
    rcases List.mem_append.mp hcm with hcm | hcm
    · exact hfr₀ c (List.mem_reverse.mp hcm)
    · exact hfrn c hcm
  · intro hnd₀
    have hNE := hNd hnd₀
    show ((declConstants pd).reverse ++ E.consts).map (·.name) |>.Nodup
    rw [List.map_append, List.nodup_append]
    exact ⟨hndr, hNE, fun a ha b hb hab => hdisj a ha (hab ▸ hb)⟩
  · show (declTables pd).reverse ++ E.tables = _
    rw [hq, List.append_assoc]
  · intro t ht
    rcases List.mem_append.mp ht with ht | ht
    · obtain ⟨cv, caps, hcm, hn⟩ := declTables_former (List.mem_reverse.mp ht)
      rw [← hn]
      exact hfr₀ _ hcm
    · exact hfrq t ht

/-- con-leche: ConLeche/Verify/Cached/PushChain.lean:631 declsRun_chain — **an accepting run is a
fresh chain**. -/
theorem MixedRun.chain {ds : List Declaration} {E₀ env env' : Env}
    (h : MixedRun pinsP JS ds env env') (hp : PushChain E₀ (mkFEnv env)) :
    PushChain E₀ (mkFEnv env') := by
  induction h with
  | nil => exact hp
  | cons hs _ ih =>
    obtain ⟨he, hnd, hfr⟩ := hs.pushes
    rw [he] at ih
    exact ih (pushChain_step hp hnd hfr)

/-! ## The walk's fuel -/

/-- con-leche: none — counting a property over a list: a weaker property true nowhere else and
false at one member where the stronger holds counts strictly fewer. -/
theorem countP_lt {α : Type} {p q : α → Bool} (hle : ∀ a, q a = true → p a = true) {x : α}
    (hx1 : p x = true) (hx2 : q x = false) :
    ∀ {l : List α}, x ∈ l → l.countP q < l.countP p
  | a :: l, hm => by
    rcases List.mem_cons.mp hm with rfl | hm
    · have hle' : l.countP q ≤ l.countP p := List.countP_mono_left fun a _ h => hle a h
      simp only [List.countP_cons, hx1, hx2, Bool.false_eq_true, ↓reduceIte]
      omega
    · have ih := countP_lt hle hx1 hx2 hm
      simp only [List.countP_cons]
      by_cases hq : q a = true
      · simp [hq, hle a hq]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte]
        split <;> omega

/-- con-leche: ConLeche/Cached/Justify.lean:163-183 coneGo — **the walk over a shared cone
accepts**: when every name of `work` is seen or of a shared cone `T` whose names are keys of the
solution's index `K`, the walk answers `none` at every fuel at least the number of keys not yet
seen.  Each compared name is a key not seen before and leaves the count one smaller. -/
theorem coneGo_none_of_cone (J : Solution) (find : Name → Option ConstantInfo)
    (findT : Name → Option ProjTable) (T : Name → Prop) (hT : ConeClosed J find findT T)
    (K : List Name) (hK : ∀ n ci, J.idx.find? n = some ci → n ∈ K) :
    ∀ (fuel : Nat) (seen : Std.HashSet Name) (work : List Name),
      (∀ n ∈ work, seen.contains n = true ∨ T n) →
      K.countP (fun k => !seen.contains k) ≤ fuel →
      coneGo J find findT fuel seen work = none := by
  intro fuel seen work
  induction fuel, seen, work using coneGo.induct (J := J) (find := find) (findT := findT) with
  | case1 fuel seen =>
    intro _ _
    rw [coneGo.eq_def]
  | case2 fuel seen n work hs ih =>
    intro hw hc
    rw [coneGo.eq_def]
    simp only [hs, ↓reduceIte]
    exact ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) hc
  | case3 seen n work hs =>
    intro hw hc
    exfalso
    have hTn : T n := (hw n List.mem_cons_self).resolve_left hs
    obtain ⟨⟨ci, ci', -, hf', -, -⟩, -⟩ := hT n hTn
    have hmem := hK n ci' hf'
    have : 0 < K.countP (fun k => !seen.contains k) :=
      List.countP_pos_iff.mpr ⟨n, hmem, by simpa using hs⟩
    omega
  | case4 seen n work hs fuel ci ci' hf' hf hok ih =>
    intro hw hc
    rw [coneGo.eq_def]
    simp only [hs, hf, hf', hok, Bool.false_eq_true, ↓reduceIte]
    have hTn : T n := (hw n List.mem_cons_self).resolve_left hs
    refine ih (fun x hx => ?_) ?_
    · rcases List.mem_append.mp hx with hx | hx
      · exact .inr ((hT n hTn).2 ci hf x (Array.mem_toList_iff.mp hx))
      · rcases hw x (List.mem_cons_of_mem _ hx) with h | h
        · left; rw [Std.HashSet.contains_insert]; simp [h]
        · exact .inr h
    · have hlt : K.countP (fun k => !(seen.insert n).contains k) <
          K.countP (fun k => !seen.contains k) := by
        refine countP_lt (x := n) (fun a ha => ?_) (by simpa using hs) (by simp) (hK n ci' hf')
        simp only [Bool.not_eq_true', Std.HashSet.contains_insert, Bool.or_eq_false_iff] at ha ⊢
        exact ha.2
      omega
  | case5 seen n work hs fuel ci ci' hf' hf hok =>
    intro hw _
    exfalso
    have hTn : T n := (hw n List.mem_cons_self).resolve_left hs
    obtain ⟨⟨c, c', h1, h2, h3, h4⟩, -⟩ := hT n hTn
    rw [hf] at h1; rw [hf'] at h2
    obtain rfl := Option.some.inj h1
    obtain rfl := Option.some.inj h2
    simp [h3, h4] at hok
  | case6 seen n work hs fuel hne =>
    intro hw _
    exfalso
    have hTn : T n := (hw n List.mem_cons_self).resolve_left hs
    obtain ⟨⟨c, c', h1, h2, -, -⟩, -⟩ := hT n hTn
    exact hne c c' h1 h2

/-- con-leche: ConLeche/Verify/Cached/Cone.lean:113 justifyWhy_cone — **the converse: a
justified statement**.  The solution's constant of `cv`'s name with `cv`'s statement up to level
names, and a shared cone holding everything `cv`'s type reads, make `justifyWhy` accept, where
every name the solution's index finds is a key of its map (as at `mkFEnv`). -/
theorem justifyWhy_of_cone {J : Solution} {fe : FEnv} {cv : ConstantVal}
    (hK : ∀ n ci, J.idx.find? n = some ci → n ∈ J.idx.idx)
    (h : ∃ cS, J.idx.find? cv.name = some cS ∧ sameCvUpToLevels cv cS.toConstantVal = true ∧
      ∃ T : Name → Prop, ConeClosed J fe.find? fe.findTable? T ∧
        ∀ n ∈ (needsGo {} #[] cv.type).2, T n) :
    justifyWhy J fe cv = none := by
  obtain ⟨cS, hf, hs, T, hT, hn⟩ := h
  unfold justifyWhy
  rw [hf]
  simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [coneGo_none_of_cone J fe.find? fe.findTable? T hT J.idx.idx.keys
    (fun n ci h => Std.HashMap.mem_keys.mpr (hK n ci h)) _ _ _
    (fun n hm => .inr (hn n (Array.mem_toList_iff.mp hm))) ?_]
  calc J.idx.idx.keys.countP _ ≤ J.idx.idx.keys.length := List.countP_le_length
    _ = J.idx.idx.size := Std.HashMap.length_keys
    _ ≤ J.idx.idx.size + 1 := Nat.le_succ _

/-- con-leche: ConLeche/Verify/EnvBound.lean:41 mkFEnv_find? — every name a canonical index finds
is a key of its map. -/
theorem mkFEnv_find_mem {E : Env} {n : Name} {ci : ConstantInfo}
    (h : (mkFEnv E).find? n = some ci) : n ∈ (mkFEnv E).idx := by
  rw [mkFEnv_find?] at h
  have : (mkFEnv E).idx[n]? = some ci := by
    show (mkIdxGo E.consts)[n]? = _
    rw [mkIdxGo_getElem?]
    exact h
  exact Std.HashMap.mem_iff_isSome_getElem?.mpr (by rw [this]; rfl)

/-! ## The models -/

section Models

variable {V : Type w} [SetTheory V]

/-- con-leche: ConLeche/Model/Solution/Run.lean:48-80 DeclsRun.solvedRun — **a mixed run is an
accepting run with a solution** as con-leche's model tier reads one. -/
theorem MixedRun.solved {ds : List Declaration} {E E' : Env} (h : MixedRun pinsP JS ds E E') :
    SolvedRun false pinsP JS ds E E' := by
  induction h with
  | nil => exact .nil _
  | @cons pd ds E E₁ E' hstep _ ih =>
    rcases hstep with ⟨hj, hF⟩ | ⟨cv, hj, rfl, hwhy, hb, hrun⟩
    · exact .own hj hF ih
    · obtain ⟨cS, h1, h2, T, h3, h4⟩ := justifyWhy_cone hwhy
      rw [show (mkFEnv E).find? = E.find? from funext (mkFEnv_find? _),
        show (mkFEnv E).findTable? = E.findTable? from funext (mkFEnv_findTable? _)] at h3
      exact .solved hj hb ⟨cS, h1, h2, T, h3, h4⟩ hrun ih

/-- con-leche: ConLeche/Model/Solution.lean:68-92 solution_envModel_run — **a challenge's mixed run,
with an accepted solution, carries a model**: the solution's accept is the PURE fold, the challenge's
the mixed run. -/
theorem mixed_model (V : Type w) [SetTheory V] {dsS rs : List Declaration}
    (hS : ConLeche.checkDeclsPure .verified (pureOps .verified) false pinsP dsS =
      .ok (streamEnv dsS))
    (hrun : MixedRun pinsP ⟨mkFEnv (streamEnv dsS), recordMates rs.toArray⟩ rs Env.empty
      (streamEnv rs)) :
    Nonempty (EnvModel V (streamEnv rs)) := by
  have hpure := PureRun.of_foldlM dsS hS
  have hndS : NodupNames (streamEnv dsS) :=
    (hpure.chain (PushChain.refl Env.empty)).2.2.1 List.nodup_nil
  obtain ⟨MS, -, hMS⟩ := pureRun_model (V := V) indTier hpure FoldInv.empty
  exact solvedRun_model hMS hndS (fun t ht => stream_tables_mem hndS ht) hrun.solved
    fun pd hpd block nP he b hb b' hb' => by
      subst he; exact recordMates_spec (by simpa using hpd) hb hb'

/-- con-leche: none — **a challenge's mixed run stores distinct names**: its pushes are fresh
(`MixedRun.chain`).  `no_constant_of_False` reads a stored constant by its name. -/
theorem mixed_nodup {rs : List Declaration}
    (hrun : MixedRun pinsP JS rs Env.empty (streamEnv rs)) : NodupNames (streamEnv rs) :=
  (hrun.chain (PushChain.refl Env.empty)).2.2.1 List.nodup_nil

end Models

end ConRon.Bridge.Compare
