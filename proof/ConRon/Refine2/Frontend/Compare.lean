/-
# `ConRon.Refine2.Frontend.Compare` — `frontend/compare.rs` against `Arena/Frontend/Compare.lean`

**Task #165, Theorem 2.**  A theorem read as the hole it is (`hole_record_ls`,
`hole_records_ls`) and the prelude's copy a compared run prepares its second input with
(`prelude_ix_dup_abs`).  `rec_key`, `rec_kind` and `foreign_constant` carry no theorem: they
serve the driver's `--constant` selection and its messages, which no capstone states.
-/
import ConRon.Refine2.Frontend.Olean.Contract
import ConRon.Refine2.Frontend.Olean.OtherValues
import ConRon.Refine2.Frontend.Olean.Emit
import ConRon.Refine2.Checker.Shape
import ConRon.Arena.Frontend.Compare
import ConRon.Refine2.Frontend.NatOpDeps
import ConRon.Refine2.Frontend.Prepare
import ConRon.Refine2.Frontend.NatOpGround
import ConRon.Refine2.Checker.Justify

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

namespace ConRon.Refine2.Frontend

open ConRon.Arena
open ConRon.Arena.Frontend (readHole)
open ConRon.Arena.Frontend.Olean (readValue)

/-! ## A theorem read as the hole it is -/

open Lockstep in
/-- **What a record mentions** in the lockstep shape: the Rust's `UsedConsts` call against the
twin's `used`, from the instance relation `UsedRel`. -/
theorem used_consts_ls {U : Type} {inst : frontend.nat_op_ground.UsedConsts U} {u : U}
    {used : IDeclaration → AM (Array NIdx)} {pers : arena.store.PersTier}
    (hu : UsedRel inst u used pers) {st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) (d : arena.env.IDeclaration) :
    LS pers (fun a b => b = absNIdxArr a) (inst.used_consts u pers st d) lst
      (used (absIDeclaration d)) :=
  LS.ofSimRel₀ fun o hm => by
    have h := hu hrel hinv hm
    obtain ⟨r, st'⟩ := o
    cases r with
    | Ok a =>
      obtain ⟨lst', hx, h1, h2⟩ := h
      exact ⟨_, lst', hx, rfl, h1, h2⟩
    | Err e => exact h

/-- `hole_code` is `holeCode`: a theorem's reference. -/
theorem hole_code_eq {pers : arena.store.PersTier} {rs : arena.store.EStore} {ls : EStore}
    (hs : StoreRel pers rs ls) {d : arena.env.IDeclaration} {o : Option Std.U64}
    (h : frontend.compare.hole_code pers rs d = ok o) :
    o.map (·.val) = ConRon.Arena.Frontend.holeCode ls (absIDeclaration d) := by
  rw [frontend.compare.hole_code.eq_def] at h
  cases d <;> simp only [absIDeclaration, ConRon.Arena.Frontend.holeCode] at h ⊢ <;>
    first
    | (cases Result.ok_injective h; rfl)
    | exact Olean.value_code_eq hs h

/-- Membership in a set of references is the twin's. -/
theorem code_contains_eq {rm : ron.hashmap2.HashMap2 Std.U64 Bool} {S : Std.HashSet Nat}
    (hs : Olean.CodeSetRel rm S) {c : Std.U64} {b : Bool}
    (h : ron.hashmap2.HashMap2.contains_key U64.Insts.Con_ron_coreRonHashmapHashable
      U64.Insts.Con_ron_coreRonHashmapEq2 rm c = ok b) : b = S.contains c.val := by
  have eb := ConRon.Refine.HashMap2.contains_key_refines_gen (P := fun _ => True) u64Eq2Fwd
    hs.2 ConRon.Refine.HashMap2.KeysOk_true trivial h
  rw [eb, hs.1 c]

/-! ### Which theorems are holes: the accept only, as every read's -/

section reads

variable {F U : Type} {inst : frontend.checker_io.CheckerFs F} {fsv : F}
  {fs : ConRon.Arena.Frontend.Olean.OleanFs} {uinst : frontend.nat_op_ground.UsedConsts U} {u : U}
  {used : IDeclaration → AM (Array NIdx)} {pers : arena.store.PersTier}
  {pk : frontend.olean.spec.OleanPins} {sp : frontend.olean.files.Roots}
  {values : alloc.vec.Vec frontend.olean.records.ModRef}
  {values' : Array ConRon.Arena.Frontend.Olean.ModRef}

omit pers in
/-- One accepted step of the twin's monad. -/
theorem am_bind_ok {α β : Type} {x : AM α} {f : α → AM β} {s s1 : AState} {a : α}
    (h : x s = .ok (a, s1)) : (x >>= f).run s = (f a).run s1 := by
  show (StateT.bind x f) s = f a s1
  simp only [StateT.bind, Bind.bind, h, Except.bind]

/-- **`read_hole`'s accept is `readHole`'s.** -/
theorem read_hole_refines (hfs : Olean.FsRel inst fsv fs)
    (hv : List.Forall₂ Olean.ModRefRel values.val values'.toList) (hu : UsedRel uinst u used pers)
    {c c1 : frontend.olean.records.ValueCache} {c' : ConRon.Arena.Frontend.Olean.ValueCache}
    {st st' : arena.monad.AState} {lst : AState} {d : arena.env.IDeclaration} {code : Std.U64}
    {b : Bool} (hc : Olean.VCRel c c') (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (h : frontend.compare.read_hole inst uinst fsv pk pers st sp values u c d code =
      ok (.Ok b, st', c1)) :
    ∃ c1' lst', (ConRon.Arena.Frontend.readHole fs (Olean.absPins pk) (Olean.absRoots sp) values'
        used c' (absIDeclaration d) code.val).run lst = .ok ((c1', .ok b), lst') ∧
      Olean.VCRel c1 c1' ∧ AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
  rw [frontend.compare.read_hole] at h
  obtain ⟨⟨r, st1⟩, h1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases r with
  | Err e => obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h); cases h1
  | Ok us =>
  obtain ⟨us', lst1, hx1, rfl, hrel1, hinv1⟩ := used_consts_ls hu hrel hinv d _ _ h1
  obtain ⟨r1, h2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hp := pin_sorry_ax_refines hrel1 hinv1 h2
  cases r1 with
  | Err e => obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h); cases h1
  | Ok sa =>
  have hx2 : (pinSorryAx lst1) = .ok (absNIdx sa, lst1) := hp
  obtain ⟨b1, h3, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hb1 : (absNIdxArr us).contains (absNIdx sa) = b1 := by
    rw [Lockstep.nidx_vec_contains_spec us sa b1 h3, ← Array.contains_toList]
    simp [absNIdxArr, absNIdxList]
  rw [ConRon.Arena.Frontend.readHole, am_bind_ok (x := used (absIDeclaration d)) hx1,
    am_bind_ok (x := pinSorryAx) hx2]
  simp only [hb1]
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    cases h1
    exact ⟨c', lst1, rfl, hc, hrel1, hinv1⟩
  | true =>
    simp only [↓reduceIte] at h ⊢
    obtain ⟨⟨r2, e, c2⟩, h4, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    cases r2 with
    | Err e => obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h); cases h1
    | Ok v =>
    obtain ⟨c1', lst2, hx3, hc2, hrel2, hinv2⟩ :=
      Olean.read_value_refines hfs hv hc hrel1 hinv1 h4
    obtain ⟨⟨r3, st2⟩, h5, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    subst h1
    obtain ⟨b', lst3, hx4, rfl, hrel3, hinv3⟩ := mentions_const_ls hrel2 hinv2 _ _ h5
    refine ⟨c1', lst3, ?_, hc2, hrel3, hinv3⟩
    rw [am_bind_ok (x := readValue fs _ _ _ _ _) hx3]
    dsimp only
    rw [am_bind_ok (x := mentionsConst _ _) hx4]
    rfl

/-- `read_holes`' loop is `readHoles` over the records from `i` on. -/
theorem read_holes_loop_refines (hfs : Olean.FsRel inst fsv fs)
    (hv : List.Forall₂ Olean.ModRefRel values.val values'.toList) (hu : UsedRel uinst u used pers)
    {ds : alloc.vec.Vec arena.env.IDeclaration} :
    ∀ (n : Nat) (i : Std.Usize) (c : frontend.olean.records.ValueCache)
      (c' : ConRon.Arena.Frontend.Olean.ValueCache) (holes : ron.hashmap2.HashMap2 Std.U64 Bool)
      (S : Std.HashSet Nat) (st : arena.monad.AState) (lst : AState) {o st' c1},
      ds.val.length - i.val = n → Olean.VCRel c c' → Olean.CodeSetRel holes S →
      AStateRel₀ pers st lst → AStateInv pers st →
      frontend.compare.read_holes_loop inst uinst fsv pk pers st sp values u c ds holes i =
        ok (.Ok o, st', c1) →
      ∃ H lst', (ConRon.Arena.Frontend.readHoles fs (Olean.absPins pk) (Olean.absRoots sp) values'
          used c' ((ds.val.drop i.val).map absIDeclaration) S).run lst = .ok (.ok H, lst') ∧
        Olean.CodeSetRel o H ∧ AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
  intro n
  induction n with
  | zero =>
    intro i c c' holes S st lst o st' c1 hn hc hS hrel hinv h
    rw [frontend.compare.read_holes_loop.eq_def, ite_eq_right (by scalar_tac)] at h
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Result.ok_injective h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    cases h1
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨S, lst, rfl, hS, hrel, hinv⟩
  | succ n ih =>
    intro i c c' holes S st lst o st' c1 hn hc hS hrel hinv h
    have hlt : i.val < ds.val.length := by omega
    rw [frontend.compare.read_holes_loop.eq_def, ite_eq_left (by scalar_tac)] at h
    obtain ⟨d, hd, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hd0 := ConRon.Refine.ExprOps.vec_index_getElem? hd
    rw [List.getElem?_eq_some_iff] at hd0
    obtain ⟨_, hd0⟩ := hd0
    obtain ⟨code, hcode, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have ecode := hole_code_eq hrel.store hcode
    rw [List.drop_eq_getElem_cons hlt, hd0, List.map_cons, ConRon.Arena.Frontend.readHoles]
    show ∃ H lst', (match ConRon.Arena.Frontend.holeCode lst.store (absIDeclaration d) with
      | none => _
      | some code => _ : AM _) lst = _ ∧ _
    cases code with
    | none =>
      rw [← ecode]
      obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hi2v := ConRon.Refine.HashMap.uscalar_add_eq hi2
      have e := ih i2 c c' holes S st lst (by rw [hi2v]; simp; omega) hc hS hrel hinv h
      rw [hi2v] at e
      exact e
    | some code =>
      rw [← ecode]
      obtain ⟨⟨r, st1, c2⟩, hq, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      cases r with
      | Err e => obtain ⟨h1, -⟩ := Prod.mk.inj (Result.ok_injective h); cases h1
      | Ok b =>
      obtain ⟨c1', lst1, hx, hc2, hrel1, hinv1⟩ := read_hole_refines hfs hv hu hc hrel hinv hq
      obtain ⟨H1, hH1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hS1 : Olean.CodeSetRel H1 (if b then S.insert code.val else S) := by
        cases b with
        | false => cases Result.ok_injective hH1; exact hS
        | true =>
          simp only [↓reduceIte] at hH1 ⊢
          obtain ⟨⟨old, m'⟩, hm, h3⟩ := ConRon.Refine.bind_eq_ok_iff.mp hH1
          cases Result.ok_injective h3
          exact Olean.code_insert_rel hS hm
      obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hi2v := ConRon.Refine.HashMap.uscalar_add_eq hi2
      obtain ⟨H, lst', hx', hH, hrel', hinv'⟩ :=
        ih i2 c2 c1' H1 _ st1 lst1 (by rw [hi2v]; simp; omega) hc2 hS1 hrel1 hinv1 h
      rw [hi2v] at hx'
      refine ⟨H, lst', ?_, hH, hrel', hinv'⟩
      simp only [Option.map_some]
      refine (am_bind_ok (x := readHole fs _ _ _ _ _ _ _) hx).trans ?_
      exact hx'

/-- **`read_holes`' accept is `readHoles`'s**: the references of the theorems whose value uses
`sorryAx`, each value read where the file says that it does. -/
theorem read_holes_refines (hfs : Olean.FsRel inst fsv fs)
    (hv : List.Forall₂ Olean.ModRefRel values.val values'.toList) (hu : UsedRel uinst u used pers)
    {ds : alloc.vec.Vec arena.env.IDeclaration} {c c1 : frontend.olean.records.ValueCache}
    {c' : ConRon.Arena.Frontend.Olean.ValueCache} {st st' : arena.monad.AState} {lst : AState}
    {o : ron.hashmap2.HashMap2 Std.U64 Bool} (hc : Olean.VCRel c c')
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (h : frontend.compare.read_holes inst uinst fsv pk pers st sp values u c ds =
      ok (.Ok o, st', c1)) :
    ∃ H lst', (ConRon.Arena.Frontend.readHoles fs (Olean.absPins pk) (Olean.absRoots sp) values'
        used c' (ds.val.map absIDeclaration) {}).run lst = .ok (.ok H, lst') ∧
      Olean.CodeSetRel o H ∧ AStateRel₀ pers st' lst' ∧ AStateInv pers st' := by
  rw [frontend.compare.read_holes] at h
  obtain ⟨s, hs0, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  obtain ⟨hinv0, -, hnone⟩ := ConRon.Refine.HashMap2.new_refines
    (HashableInst := U64.Insts.Con_ron_coreRonHashmapHashable) hs0
  have hS0 : Olean.CodeSetRel s {} := ⟨fun k => by simp [hnone k], hinv0⟩
  simpa using read_holes_loop_refines hfs hv hu _ 0#usize c c' s {} st lst rfl hc hS0 hrel hinv h

end reads

open Lockstep in
/-- **`hole_record` ⊑ `holeRecord`**, at related sets of references. -/
theorem hole_record_ls {holes : ron.hashmap2.HashMap2 Std.U64 Bool} {holes' : Std.HashSet Nat}
    (hh : Olean.CodeSetRel holes holes') {pers : arena.store.PersTier} {st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (d : arena.env.IDeclaration) :
    LS pers (fun a b => b = absIDeclaration a) (frontend.compare.hole_record holes pers st d) lst
      (ConRon.Arena.Frontend.holeRecord holes' (absIDeclaration d)) := by
  cases d <;> rw [frontend.compare.hole_record.eq_def] <;>
    simp only [absIDeclaration, ConRon.Arena.Frontend.holeRecord] <;> lockstep
  all_goals
    have e := Olean.value_code_eq hrel.store
      ‹frontend.olean.lazy.value_code pers _ _ = ok _›
    rw [← e]
  · exact LS.pure hP.symm hrel hinv
  · have hb := code_contains_eq hh ‹ron.hashmap2.HashMap2.contains_key _ _ _ _ = ok _›
    simp only [Option.map_some, ← hb, ↓reduceIte]
    exact LS.pure (by simp only [hP]) hrel hinv
  · have hb := code_contains_eq hh ‹ron.hashmap2.HashMap2.contains_key _ _ _ _ = ok _›
    have hf : holes'.contains _ = false := hb.symm.trans (by simpa using ‹¬ _ = true›)
    simp only [Option.map_some, hf, Bool.false_eq_true, ↓reduceIte]
    exact LS.pure hP.symm hrel hinv

open Lockstep in
/-- **`hole_records` ⊑ `holeRecordsGo`**, from the cursor on, onto `out`. -/
theorem hole_records_ls {holes : ron.hashmap2.HashMap2 Std.U64 Bool} {holes' : Std.HashSet Nat}
    (hh : Olean.CodeSetRel holes holes') {pers : arena.store.PersTier}
    (ds : alloc.vec.Vec arena.env.IDeclaration) :
    ∀ (i : Std.Usize) st lst (out : alloc.vec.Vec arena.env.IDeclaration),
      AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = a.val.map absIDeclaration)
        (frontend.compare.hole_records holes pers st ds i out) lst
        (ConRon.Arena.Frontend.holeRecordsGo holes' (out.val.map absIDeclaration)
          ((ds.val.drop i.val).map absIDeclaration)) := by
  have hH := @hole_record_ls holes holes' hh pers
  refine ls_cursor_acc ds absIDeclaration
    (fun (w : alloc.vec.Vec arena.env.IDeclaration) L =>
      ConRon.Arena.Frontend.holeRecordsGo holes' (w.val.map absIDeclaration) L)
    (fun st i w => frontend.compare.hole_records_loop holes pers st ds w i) ?_ ?_
  · intro st lst i w hn hrel hinv
    rw [frontend.compare.hole_records_loop.eq_def,
      ite_eq_left (show i ≥ alloc.vec.Vec.len ds by scalar_tac),
      ConRon.Arena.Frontend.holeRecordsGo]
    lockstep
  · intro st lst i w hi hrel hinv ih
    rw [frontend.compare.hole_records_loop.eq_def,
      ite_eq_right (show ¬ i ≥ alloc.vec.Vec.len ds by scalar_tac),
      ConRon.Arena.Frontend.holeRecordsGo]
    lockstep

/-- `other_codes`' loop, onto `out`. -/
theorem other_codes_loop_rel {holes : ron.hashmap2.HashMap2 Std.U64 Bool} {H : Std.HashSet Nat}
    (hh : Olean.CodeSetRel holes H) {codes : alloc.vec.Vec Std.U64} :
    ∀ (n : Nat) (i : Std.Usize) (out o : alloc.vec.Vec Std.U64), codes.val.length - i.val = n →
      frontend.compare.other_codes_loop holes codes out i = ok o →
      o.val.map (·.val) = out.val.map (·.val) ++
        ((codes.val.drop i.val).map (·.val)).filter (!H.contains ·) := by
  intro n
  induction n with
  | zero =>
    intro i out o hn h
    rw [frontend.compare.other_codes_loop.eq_def, ite_eq_right (by scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_eq_nil_of_le (by omega)]
    simp
  | succ n ih =>
    intro i out o hn h
    have hlt : i.val < codes.val.length := by omega
    rw [frontend.compare.other_codes_loop.eq_def, ite_eq_left (by scalar_tac)] at h
    obtain ⟨x, hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hx0 := ConRon.Refine.ExprOps.vec_index_getElem? hx
    rw [List.getElem?_eq_some_iff] at hx0
    obtain ⟨_, hx0⟩ := hx0
    obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have eb := code_contains_eq hh hb
    obtain ⟨out1, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hi2v := ConRon.Refine.HashMap.uscalar_add_eq hi2
    have e := ih i2 out1 o (by rw [hi2v]; simp; omega) h
    rw [e, hi2v, List.drop_eq_getElem_cons hlt, hx0, List.map_cons, List.filter_cons, ← eb]
    cases b with
    | true => cases Result.ok_injective ho; simp
    | false => rw [ConRon.Refine.vec_push_val ho]; simp

/-- **`other_codes` is `otherCodes`**: the references the holes' reading has not read. -/
theorem other_codes_rel {holes : ron.hashmap2.HashMap2 Std.U64 Bool} {H : Std.HashSet Nat}
    (hh : Olean.CodeSetRel holes H) {codes o : alloc.vec.Vec Std.U64} {codes' : Array Nat}
    (hc : codes.val.map (·.val) = codes'.toList)
    (h : frontend.compare.other_codes holes codes = ok o) :
    o.val.map (·.val) = (ConRon.Arena.Frontend.otherCodes H codes').toList := by
  rw [frontend.compare.other_codes] at h
  rw [other_codes_loop_rel hh _ 0#usize _ o rfl h, ConRon.Arena.Frontend.otherCodes,
    Array.toList_filter, ← hc]
  simp [alloc.vec.Vec.new]

/-! ## The prelude's copy -/

/-- `prelude_decls_dup` copies the records from the cursor on, onto `out`. -/
theorem prelude_decls_dup_abs (ds : alloc.vec.Vec arena.env.IDeclaration) :
    ∀ (K : Nat) (i : Std.Usize) (out r : alloc.vec.Vec arena.env.IDeclaration),
      ds.val.length - i.val = K → frontend.prepare.prelude_decls_dup ds i out = ok r →
      r.val.map absIDeclaration = (out.val ++ ds.val.drop i.val).map absIDeclaration := by
  intro K
  induction K with
  | zero =>
    intro i out r hk h
    rw [frontend.prepare.prelude_decls_dup.eq_def, ite_eq_left (show i ≥ alloc.vec.Vec.len ds by
      scalar_tac)] at h
    cases Result.ok_injective h
    rw [List.drop_of_length_le (by omega)]
    simp
  | succ K ih =>
    intro i out r hk h
    rw [frontend.prepare.prelude_decls_dup.eq_def, ite_eq_right (show ¬ i ≥ alloc.vec.Vec.len ds by
      scalar_tac)] at h
    have hlt : i.val < ds.val.length := by omega
    obtain ⟨d, hd, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hdv : ds.val[i.val]? = some d := vec_index_some hd
    obtain ⟨d', hd', h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hd'v := i_declaration_dup_abs hd'
    obtain ⟨out1, hout1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hout1v : out1.val = out.val ++ [d'] := ConRon.Refine.vec_push_val hout1
    obtain ⟨i1, hi1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hi1v := ConRon.Refine.Nat.uadd_val hi1
    rw [ih i1 out1 r (by simp at hi1v; omega) h, hi1v, hout1v]
    have hdrop : ds.val.drop i.val = d :: ds.val.drop (i.val + 1) := by
      rw [List.drop_eq_getElem_cons hlt]
      simp [List.getElem?_eq_some_iff.mp hdv |>.2]
    simp [hdrop, hd'v]

/-- **`prelude_ix_dup` is the identity under the abstraction**: a compared run prepares its
second input with the same prelude. -/
theorem prelude_ix_dup_abs {pre o : frontend.prepare.PreludeIx}
    (h : frontend.prepare.prelude_ix_dup pre = ok o) : absPreludeIx o = absPreludeIx pre := by
  rw [frontend.prepare.prelude_ix_dup] at h
  obtain ⟨v, hv, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  cases Result.ok_injective h
  have := prelude_decls_dup_abs pre.decls _ 0#usize _ v rfl hv
  simp only [show (alloc.vec.Vec.new arena.env.IDeclaration).val = [] from rfl, List.nil_append,
    show (0#usize : Std.Usize).val = 0 from rfl, List.drop_zero] at this
  simp [absPreludeIx, absIDeclArr, this]

end ConRon.Refine2.Frontend
