/-
# `ConRon.Refine2.Frontend.Undeclared` — Theorem 2 for what the driver asks about `sorryAx` and axioms

The driver's questions about a stream's records (`driver::check_main`'s `uses_sorry_ax`,
`first_undeclared_sorry`, `axioms_found`) against `Arena/Undeclared.lean`, in lockstep.  Whether a
decline is a reject (`check_failure`) only words a run that does not accept, so nothing is stated
about it.  Last, the driver's source of an `.olean` run's theorem values for the axioms' check
(`OleanValues`), against `oleanValue`.
-/
import ConRon.Refine2.Frontend.Compare
import ConRon.Refine2.Checker.AxiomRule
import ConRon.Arena.Undeclared
import ConRon.Arena.OleanJobs

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Frontend

open ConRon.Arena

open Lockstep in
/-- `declares_sorry` is `declaresSorry`. -/
@[lockstep] theorem declares_sorry_spec (sa : arena.handle.NIdx) (d : arena.env.IDeclaration) :
    LSP (arena.axiom_rule.declares_sorry sa d)
      (fun b => b = declaresSorry (absNIdx sa) (absIDeclaration d)) := by
  intro b h
  rw [arena.axiom_rule.declares_sorry.eq_def] at h
  cases d with
  | AxiomDecl cv => exact nidx_eq2_abs h
  | _ => cases Result.ok_injective h; rfl

section uses

variable {U : Type} {inst : frontend.nat_op_ground.UsedConsts U} {u : U}
  {used : IDeclaration → AM (Array NIdx)} {pers : arena.store.PersTier}

open Lockstep in
/-- `uses_sorry_ax` ⊑ `usesSorryAx`. -/
theorem uses_sorry_ax_ls (hu : UsedRel inst u used pers) {st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (sa : arena.handle.NIdx) (d : arena.env.IDeclaration) :
    LS pers (fun a b => b = a) (driver.check_main.uses_sorry_ax inst u pers st sa d) lst
      (usesSorryAx used (absNIdx sa) (absIDeclaration d)) := by
  rw [driver.check_main.uses_sorry_ax, usesSorryAx]
  have hus := used_consts_ls hu hrel hinv d
  lockstep

open Lockstep in
/-- `first_undeclared_sorry_go` ⊑ `firstUndeclaredSorryGo`, from the cursor on. -/
theorem first_undeclared_sorry_go_loop_ls (hu : UsedRel inst u used pers)
    (sa : arena.handle.NIdx) (ds : alloc.vec.Vec arena.env.IDeclaration) (i : Std.Usize) :
    ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st),
      LS pers (fun a b => b = a.map (·.val))
        (driver.check_main.first_undeclared_sorry_go_loop inst u pers st sa ds i) lst
        (firstUndeclaredSorryGo used (absNIdx sa) ((ds.val.drop i.val).map absIDeclaration)
          i.val) := by
  refine cursor_induction (fun i : Std.Usize => i.val) ds.val.length
    (fun i (_ : Unit) => ∀ {st lst} (_hrel : AStateRel₀ pers st lst) (_hinv : AStateInv pers st),
      LS pers (fun a b => b = a.map (·.val))
        (driver.check_main.first_undeclared_sorry_go_loop inst u pers st sa ds i) lst
        (firstUndeclaredSorryGo used (absNIdx sa) ((ds.val.drop i.val).map absIDeclaration)
          i.val)) ?_ ?_ i ()
  · intro i _ hn st lst hrel hinv
    rw [driver.check_main.first_undeclared_sorry_go_loop.eq_def,
      ite_eq_right (show ¬ i < alloc.vec.Vec.len ds by scalar_tac),
      List.drop_eq_nil_of_le hn, List.map_nil, firstUndeclaredSorryGo]
    exact LS.pure rfl hrel hinv
  · intro i _ hlt ih st lst hrel hinv
    rw [driver.check_main.first_undeclared_sorry_go_loop.eq_def,
      ite_eq_left (show i < alloc.vec.Vec.len ds by scalar_tac),
      vec_index_ok_eq ds i hlt, bind_ok,
      List.drop_eq_getElem_cons hlt, List.map_cons, firstUndeclaredSorryGo]
    have hus := fun {st lst} h1 h2 => uses_sorry_ax_ls hu (st := st) (lst := lst) h1 h2 sa ds.val[i.val]
    have ih' : ∀ j : Std.Usize, j.val = i.val + 1 → ∀ {st lst} (_hrel : AStateRel₀ pers st lst)
        (_hinv : AStateInv pers st),
        LS pers (fun a b => b = a.map (·.val))
          (driver.check_main.first_undeclared_sorry_go_loop inst u pers st sa ds j) lst
          (firstUndeclaredSorryGo used (absNIdx sa) ((ds.val.drop j.val).map absIDeclaration)
            j.val) :=
      fun j hj => ih j () hj
    clear ih
    lockstep

open Lockstep in
/-- `first_undeclared_sorry` ⊑ `firstUndeclaredSorry`. -/
theorem first_undeclared_sorry_ls (hu : UsedRel inst u used pers) {st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (ds : alloc.vec.Vec arena.env.IDeclaration) :
    LS pers (fun a b => b = a.map (·.val))
      (driver.check_main.first_undeclared_sorry inst u pers st ds) lst
      (firstUndeclaredSorry used (absIDeclArr ds)) := by
  rw [driver.check_main.first_undeclared_sorry, firstUndeclaredSorry]
  have hgo := fun (sa : arena.handle.NIdx) {st lst} h1 h2 =>
    first_undeclared_sorry_go_loop_ls hu sa ds 0#usize (st := st) (lst := lst) h1 h2
  simp only [driver.check_main.first_undeclared_sorry_go, absIDeclArr]
  simp only [List.drop_zero, show (0#usize : Std.Usize).val = 0 from rfl] at hgo
  lockstep

end uses

/-! ## Whether the stream has non-standard axioms -/

/-- `builtin_axiom_name` reads the pins and nothing else. -/
theorem builtin_axiom_name_state {st st' : arena.monad.AState} {n : arena.handle.NIdx} {r}
    (h : arena.justify.builtin_axiom_name st n = ok (r, st')) : st' = st := by
  rw [arena.justify.builtin_axiom_name] at h
  simp only [arena.std_axioms.propext_name, arena.std_axioms.choice_name,
    arena.trust_axioms.trust_compiler_name, arena.trust_axioms.of_reduce_nat_name,
    arena.trust_axioms.of_reduce_bool_name, Std.bind_assoc, bind_ok] at h
  obtain ⟨r1, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases r1
  on_goal 2 => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨r2, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases r2
  on_goal 2 => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨r3, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases r3
  on_goal 2 => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨r4, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases r4
  on_goal 2 => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨r5, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases r5
  on_goal 2 => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨r6, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases r6
  on_goal 2 => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  obtain ⟨r7, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases r7
  on_goal 2 => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  repeat
    obtain ⟨b, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    first
      | exact (Prod.mk.inj (Result.ok_injective h)).2.symm
      | (cases b
         on_goal 2 => exact (Prod.mk.inj (Result.ok_injective h)).2.symm)

/-- `non_std_axiom` reads the pins and nothing else. -/
theorem non_std_axiom_state {st st' : arena.monad.AState} {d : arena.env.IDeclaration} {r}
    (h : arena.axiom_rule.non_std_axiom st d = ok (r, st')) : st' = st := by
  rw [arena.axiom_rule.non_std_axiom.eq_def] at h
  cases d with
  | AxiomDecl cv =>
    simp only [arena.axiom_rule.non_std_axiom_name] at h
    obtain ⟨⟨r1, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain rfl := builtin_axiom_name_state h1
    cases r1 with
    | Err e => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | Ok b =>
      cases b with
      | false => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
      | true =>
        obtain ⟨r2, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
        cases r2 with
        | Err e => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
        | Ok sa =>
          obtain ⟨b1, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  | _ => exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-- **Asking whether the stream has non-standard axioms leaves the state as it was.** -/
theorem axioms_found_state {cfg : arena.config.Config} {st st' : arena.monad.AState}
    {ds : alloc.vec.Vec arena.env.IDeclaration} {b : Bool}
    (h : driver.check_main.axioms_found cfg st ds = ok (b, st')) : st' = st := by
  rw [driver.check_main.axioms_found] at h
  have key : ∀ (i : Std.Usize) (_ : Unit) (b : Bool) (st st' : arena.monad.AState),
      driver.check_main.axioms_found_loop st ds i = ok (b, st') → st' = st := by
    refine cursor_induction (fun i : Std.Usize => i.val) ds.val.length
      (fun i _ => ∀ b st st', driver.check_main.axioms_found_loop st ds i = ok (b, st') →
        st' = st) ?_ ?_
    · intro i _ hn b st st' h
      rw [driver.check_main.axioms_found_loop.eq_def,
        ite_eq_right (show ¬ i < alloc.vec.Vec.len ds by scalar_tac)] at h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    · intro i _ hi ih b st st' h
      rw [driver.check_main.axioms_found_loop.eq_def,
        ite_eq_left (show i < alloc.vec.Vec.len ds by scalar_tac)] at h
      obtain ⟨d, -, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨⟨r, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain rfl := non_std_axiom_state h1
      cases r with
      | Err e => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
      | Ok b1 =>
        cases b1 with
        | true => exact (Prod.mk.inj (Result.ok_injective h)).2.symm
        | false =>
          obtain ⟨j, hj, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
          exact ih j () (ConRon.Refine.Nat.uadd_val hj) b _ _ h
  split at h
  · exact key 0#usize () b st st' h
  · exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-! ## An `.olean` run's theorem values -/

/-- **The driver's source of theorem values, related**: at the instance `fsv`, the read's pins, its
module references and the lookup `sp`, the kept regions the twin's. -/
def OleanSrcRel {F : Type} (fsv : F) (pk : frontend.olean.spec.OleanPins)
    (values : alloc.vec.Vec frontend.olean.records.ModRef) (sp : frontend.olean.files.Roots)
    (src : driver.check_main.OleanValues F) (c : ConRon.Arena.Frontend.Olean.ValueCache) : Prop :=
  src.fs = fsv ∧ src.pk = pk ∧ src.values = values ∧ src.sp = sp ∧ Olean.VCRel src.cache c

/-- The driver's source starts with no region kept. -/
theorem olean_src_rel {F : Type} {inst : frontend.checker_io.CheckerFs F} {fsv : F}
    {pk : frontend.olean.spec.OleanPins} {values : alloc.vec.Vec frontend.olean.records.ModRef}
    {sp : frontend.olean.files.Roots} {src : driver.check_main.OleanValues F}
    (h : driver.check_main.olean_values inst fsv pk values sp = ok src) :
    OleanSrcRel fsv pk values sp src {} := by
  rw [driver.check_main.olean_values] at h
  obtain ⟨vc, hvc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases Result.ok_injective h
  exact ⟨rfl, rfl, rfl, rfl, Olean.value_cache_empty_rel hvc⟩

/-- **`OleanValues` is `oleanValue`**, at an accepted read. -/
theorem olean_value_rel {F : Type} {inst : frontend.checker_io.CheckerFs F} {fsv : F}
    {fs : ConRon.Arena.Frontend.Olean.OleanFs} {pers : arena.store.PersTier}
    {pk : frontend.olean.spec.OleanPins} {sp : frontend.olean.files.Roots}
    {values : alloc.vec.Vec frontend.olean.records.ModRef}
    {values' : Array ConRon.Arena.Frontend.Olean.ModRef} (hfs : Olean.FsRel inst fsv fs)
    (hv : List.Forall₂ Olean.ModRefRel values.val values'.toList) :
    ValueRel (driver.check_main.OleanValues.Insts.Con_ron_coreArenaAxiom_ruleValueSource inst)
      (oleanValue fs (Olean.absPins pk) (Olean.absRoots sp) values')
      (OleanSrcRel fsv pk values sp) pers := by
  rintro ⟨_, _, _, _, cache⟩ src' c st st' lst v v' ⟨rfl, rfl, rfl, rfl, hc⟩ hrel hinv h
  simp only [
    driver.check_main.OleanValues.Insts.Con_ron_coreArenaAxiom_ruleValueSource.value] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hcode := Olean.value_code_eq hrel.store ho
  cases o with
  | none =>
    obtain ⟨e, he, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    cases h1
    refine ⟨c, lst, ?_, ⟨rfl, rfl, rfl, rfl, hc⟩, hrel, hinv⟩
    rw [oleanValue, run_bind_ok (x := (get : AM AState)) rfl, ← hcode, Lockstep.dup2_eidx _ _ he]
    rfl
  | some code =>
    obtain ⟨⟨r, e, vc⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨h2, h3⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h3
    subst h2
    obtain ⟨c1', lst1, hx, hc1, hrel1, hinv1⟩ := Olean.read_value_refines hfs hv hc hrel hinv h1
    refine ⟨c1', lst1, ?_, ⟨rfl, rfl, rfl, rfl, hc1⟩, hrel1, hinv1⟩
    rw [oleanValue, run_bind_ok (x := (get : AM AState)) rfl, ← hcode]
    simp only [Option.map_some]
    rw [run_bind_ok hx]
    rfl

end ConRon.Refine2.Frontend
