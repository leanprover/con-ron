/-
# `ConRon.Refine2.Core.LS.Lits` — Theorem 2 (lockstep) for the literal guards and `reduceNat`

Task #97-P5-Core round 5, region B.  `crates/con-ron-core/src/arena/core.rs`'s
`Nat`/`String` literal section and structural-`Nat` acceleration against
`Arena/Core.lean`'s twins: the fifteen `nat*Name` pins, the name lists, the
stored-declaration shape guards (`natLitSupported` and its
helpers), the constructor forms of a literal, `rawNatLit?`,
the binary operation's dispatch (`natBinOpOfName?`, `natBinOpResult`) and the
headline `reduceNat` (`reduce_nat_ls`).
-/
import ConRon.Refine2.Core.LS.PrimsB
import ConRon.Refine2.Core.LS.Leaves
import ConRon.Refine2.Core.LS.LoopAnswer

-- the Core regions' `lockstep_simp` rules (scoped, task #97-P5-Core round 5)
open scoped ConRon.Refine2.Lockstep.CoreLSReg ConRon.Refine2.Lockstep.PA1.CoreLSReg ConRon.Refine2.Lockstep.PB.CoreLSReg

open Aeneas Aeneas.Std Result
open ConRon.Generated

attribute [-grind] U32.bv_eq_imp_eq UScalar.val_eq_imp

-- `PrimsB`/`PrimsE` unfold the record abstraction only locally now (the
-- Checker lane reads it folded); the Core region files read it unfolded
attribute [local lockstep_simp] ConRon.Refine2.absIConstantVal

namespace ConRon.Refine2.Lockstep

open ConRon.Arena ConRon.Refine2


/-! ## The fifteen `Nat`-operation names -/

local macro "name_pin" rust:ident twin:ident pin:ident : command =>
  `(@[lockstep] theorem $(Lean.mkIdent (rust.getId.componentsRev.head!.appendAfter "_ls"))
        {pers st lst} (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
        LS pers (fun a b => b = absNIdx a) ($rust st) lst $twin := by
      rw [$rust:ident, $twin:ident]
      exact PB.LS.of_read ($pin hrel hinv))

name_pin arena.core.nat_pred_name natPredName PB.pin_nat_pred_ls
name_pin arena.core.nat_add_name natAddName PB.pin_nat_add_ls
name_pin arena.core.nat_sub_name natSubName PB.pin_nat_sub_ls
name_pin arena.core.nat_mul_name natMulName PB.pin_nat_mul_ls
name_pin arena.core.nat_pow_name natPowName PB.pin_nat_pow_ls
name_pin arena.core.nat_beq_name natBeqName PB.pin_nat_beq_ls
name_pin arena.core.nat_ble_name natBleName PB.pin_nat_ble_ls
name_pin arena.core.nat_div_name natDivName PB.pin_nat_div_ls
name_pin arena.core.nat_mod_name natModName PB.pin_nat_mod_ls
name_pin arena.core.nat_gcd_name natGcdName PB.pin_nat_gcd_ls
name_pin arena.core.nat_land_name natLandName PB.pin_nat_land_ls
name_pin arena.core.nat_lor_name natLorName PB.pin_nat_lor_ls
name_pin arena.core.nat_xor_name natXorName PB.pin_nat_xor_ls
name_pin arena.core.nat_shift_left_name natShiftLeftName PB.pin_nat_shift_left_ls
name_pin arena.core.nat_shift_right_name natShiftRightName PB.pin_nat_shift_right_ls

/-! ## The name lists -/

@[lockstep] theorem push_nidx_spec (out : alloc.vec.Vec arena.handle.NIdx) (n : arena.handle.NIdx) :
    LSP (arena.core.push_nidx out n) (fun w => w.val = out.val ++ [n]) :=
  fun w h => by
    rw [arena.core.push_nidx] at h
    obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [dupId_nidx _ _ hn1] at h
    exact ConRon.Refine.vec_push_val h

attribute [local lockstep_simp] absNIdxList

attribute [local lockstep_simp] List.map_append List.map_cons List.map_nil
  List.nil_append List.cons_append List.isEmpty_nil List.isEmpty_cons Bool.true_and
  Bool.false_and Bool.and_true Bool.and_false

/- In the region's namespace: the Checker lane states the same two reads
against `absNIdxL` in `Lockstep` (`Checker/Base.lean`). -/
namespace PB

@[lockstep] theorem nat_op_names_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.core.nat_op_names st) lst natOpNames := by
  rw [arena.core.nat_op_names, natOpNames]
  lockstep_core

@[lockstep] theorem nat_div_mod_names_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.core.nat_div_mod_names st) lst
      natDivModNames := by
  rw [arena.core.nat_div_mod_names, natDivModNames]
  lockstep_core

end PB

attribute [lockstep_inline] arena.core.nat_op_pins arena.core.nat_op_pins_rest

@[lockstep] theorem nat_op_deps_ls {pers st c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absNIdxList a) (arena.core.nat_op_deps st c) lst
      (natOpDeps (absNIdx c)) := by
  rw [arena.core.nat_op_deps, natOpDeps]
  lockstep

/-! ## `natBinOpOfName?`

The port reads its fifteen names once (`nat_op_pins`), `pred` included; the
twin's `natBinOpOfName?` reads the fourteen it compares and not `pred`.  The
extra read is harmless — a pin read writes nothing, and `pred`'s slot (16)
precedes `add`'s (17), so when it declines the twin's first read declines
too, at the same message — and `natBinOpOfName?_pred` says so as a twin
equation. -/

/-- `arena::core::NatBinOp` as the twin's `NatBinOp`, constructor for
constructor. -/
def absNatBinOp : arena.core.NatBinOp → NatBinOp
  | .Add => .add | .Sub => .sub | .Mul => .mul | .Pow => .pow | .Beq => .beq
  | .Ble => .ble | .Div => .div | .Mod => .mod | .Gcd => .gcd | .Land => .land
  | .Lor => .lor | .Xor => .xor | .ShiftLeft => .shiftLeft | .ShiftRight => .shiftRight

attribute [local lockstep_simp] absNatBinOp

theorem pinAt_run (i : Nat) (lst : AState) :
    (pinAt i).run lst = (if h : i < lst.pins.names.size
      then Except.ok (lst.pins.names[i], lst)
      else Except.error (Arena.CheckError.internal "arena: reserved-name pins not interned")) := by
  by_cases h : i < lst.pins.names.size
  · rw [dite_eq_left h]
    show (Arena.pinAt i) lst = _
    rw [Arena.pinAt]
    simp only [Bind.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      Pure.pure, StateT.pure, Except.pure, Except.bind, dite_eq_left h]
  · rw [dite_eq_right h]
    show (Arena.pinAt i) lst = _
    rw [Arena.pinAt]
    simp only [Bind.bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get,
      Pure.pure, Except.pure, Except.bind, dite_eq_right h,
      Arena.fail, throwThe, MonadExceptOf.throw,
      Function.comp_apply, StateT.lift]

theorem natBinOpOfName?_pred (c : NIdx) :
    natBinOpOfName? c = (natPredName >>= fun _ => natBinOpOfName? c) := by
  apply StateT.ext
  intro lst
  by_cases h : PIN_NAT_PRED < lst.pins.names.size
  · have hp : natPredName.run lst = .ok (lst.pins.names[PIN_NAT_PRED], lst) := by
      rw [natPredName, pinNatPred, pinAt_run, dite_eq_left h]
    rw [run_bind_ok hp]
  · have herr : ∀ {γ δ : Type} (f : γ → Except Arena.CheckError δ),
        (Except.error (Arena.CheckError.internal "arena: reserved-name pins not interned")
          >>= f) = Except.error
            (Arena.CheckError.internal "arena: reserved-name pins not interned") :=
      fun _ => rfl
    have hp : natPredName.run lst = .error
        (Arena.CheckError.internal "arena: reserved-name pins not interned") := by
      rw [natPredName, pinNatPred, pinAt_run, dite_eq_right h]
    have ha : natAddName.run lst = .error
        (Arena.CheckError.internal "arena: reserved-name pins not interned") := by
      rw [natAddName, pinNatAdd, pinAt_run, dite_eq_right (by
        simp only [PIN_NAT_PRED, PIN_NAT_ADD] at h ⊢; omega)]
    have hl : (natBinOpOfName? c).run lst = .error
        (Arena.CheckError.internal "arena: reserved-name pins not interned") := by
      unfold natBinOpOfName?
      rw [StateT.run_bind, ha, herr]
    rw [hl, StateT.run_bind, hp, herr]

@[lockstep] theorem nat_bin_op_of_name_ls {pers st c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = Option.map absNatBinOp a) (arena.core.nat_bin_op_of_name st c) lst
      (natBinOpOfName? (absNIdx c)) := by
  rw [arena.core.nat_bin_op_of_name, natBinOpOfName?_pred, natBinOpOfName?]
  lockstep

/-! ## The `Nat` literal guards -/

@[lockstep] theorem nat_ind_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.nat_ind_ok st ci) lst
      (natIndOk (ci.map absIConstantInfo)) := by
  rcases ci with _ | ci
  · rw [arena.core.nat_ind_ok.eq_def]
    simp only [Option.map_none, natIndOk]
    lockstep
  rcases ci <;> rw [arena.core.nat_ind_ok.eq_def] <;>
    simp only [Option.map_some, absIConstantInfo, natIndOk] <;> lockstep

@[lockstep] theorem nat_zero_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.nat_zero_ok pers st ci) lst
      (natZeroOk (ci.map absIConstantInfo)) := by
  rcases ci with _ | ci
  · rw [arena.core.nat_zero_ok.eq_def]
    simp only [Option.map_none, natZeroOk]
    lockstep
  rcases ci <;> rw [arena.core.nat_zero_ok.eq_def] <;>
    simp only [Option.map_some, absIConstantInfo, natZeroOk] <;> lockstep

@[lockstep] theorem nat_succ_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.nat_succ_ok pers st ci) lst
      (natSuccOk (ci.map absIConstantInfo)) := by
  rcases ci with _ | ci
  · rw [arena.core.nat_succ_ok.eq_def]
    simp only [Option.map_none, natSuccOk]
    lockstep
  rcases ci <;> rw [arena.core.nat_succ_ok.eq_def] <;>
    simp only [Option.map_some, absIConstantInfo, natSuccOk] <;> lockstep

/-- `arena::core::stored` is an index probe: the twin's `find?` test. -/
@[lockstep] theorem stored_ls {pers : arena.store.PersTier} {rf : arena.env.IFEnv} {lf : IFEnv}
    (n : arena.handle.NIdx) (hctx : CoreCtx pers rf lf) :
    LSP (arena.core.stored pers rf n)
      (fun b => TwinEq ((lf.find? (absNIdx n)).isSome) b) := by
  intro b h
  rw [arena.core.stored] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hf := ifenv_find_abs hctx ho
  show (lf.find? (absNIdx n)).isSome = b
  rw [← hf]
  cases o with
  | none => simp only [Result.ok.injEq] at h; subst h; rfl
  | some _ => simp only [Result.ok.injEq] at h; subst h; rfl


/-! ## Constructor forms and the literal reading -/

attribute [local lockstep_simp] Nat.add_sub_cancel
attribute [local simp] ConRon.Refine.LiteralWF

@[lockstep] theorem nat_lit_to_constructor_ls {pers st n lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hn : ConRon.Refine.Nat.NatWF n) :
    LS pers (fun a b => b = absEIdx a) (arena.core.nat_lit_to_constructor pers st n) lst
      (natLitToConstructor (ConRon.Refine.Nat.toNat n)) := by
  rw [arena.core.nat_lit_to_constructor]
  rcases hk : ConRon.Refine.Nat.toNat n with _ | k
  · rw [natLitToConstructor]
    lockstep
  · rw [natLitToConstructor]
    lockstep

@[lockstep] theorem raw_nat_lit_ls {pers st h lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => (∀ n, a = some n → ConRon.Refine.Nat.NatWF n) ∧
        b = a.map ConRon.Refine.Nat.toNat)
      (arena.core.raw_nat_lit pers st h) lst (rawNatLit? (absEIdx h)) := by
  rw [arena.core.raw_nat_lit, rawNatLit?]
  refine LSR.bind (PB.view_wf_ls hrel hinv h) rfl (fun e => errArm_ok) ?_
  intro a b lst1 hR hrel1 hinv1
  obtain ⟨hwf, rfl⟩ := hR
  lockstep

/-! ## The maximum `Nat` size -/

/-- `max_nat_size` against `maxNatSizeM`: the pin record's field, and the
`NatWF` the relation keeps with it. -/
@[lockstep] theorem max_nat_size_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) :
    LSV pers (fun a b => ConRon.Refine.Nat.NatWF a ∧ b = ConRon.Refine.Nat.toNat a)
      (arena.pins.max_nat_size st) st lst maxNatSizeM := by
  intro o hrun
  rw [arena.pins.max_nat_size] at hrun
  have ho := (Result.ok_injective hrun).symm
  subst ho
  exact ⟨_, lst, rfl, ⟨hrel.pins.maxNatSizeWF, hrel.pins.maxNatSize⟩, hrel, hinv⟩

/-- `allow_axioms` against `allowAxiomsM`: the pin record's other constant. -/
@[lockstep] theorem allow_axioms_ls {pers st lst} (hrel : AStateRel₀ pers st lst)
    (hinv : AStateInv pers st) :
    LSV pers (fun a b => b = a) (arena.pins.allow_axioms st) st lst allowAxiomsM := by
  intro o hrun
  rw [arena.pins.allow_axioms] at hrun
  cases Result.ok_injective hrun
  exact ⟨_, lst, rfl, hrel.pins.allowAxioms, hrel, hinv⟩

/-- The flag read on the twin's side alone, where the Rust's `&&` does not reach its read. -/
theorem LS.allow_skip {α β : Type} {pers lst} {R : α → β → Prop} {m} {k : Bool → AM β}
    (h : LS pers R m lst (k lst.pins.allowAxioms)) : LS pers R m lst (allowAxiomsM >>= k) := h

@[lockstep] theorem nat_size_refused_ls {pers st n lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hn : ConRon.Refine.Nat.NatWF n) :
    LSV pers (fun a b => b = a) (arena.core.nat_size_refused st n) st lst
      (natSizeRefused (ConRon.Refine.Nat.toNat n)) := by
  apply LSV.ofLS
  rw [arena.core.nat_size_refused, natSizeRefused]
  lockstep

@[lockstep] theorem refuse_big_nat_ls {pers st n lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hn : ConRon.Refine.Nat.NatWF n) :
    LSR pers (fun _ _ => True) (arena.core.refuse_big_nat st n) st lst
      (refuseBigNat (ConRon.Refine.Nat.toNat n)) := by
  apply LSR.of_LS
  rw [arena.core.refuse_big_nat, refuseBigNat]
  lockstep

@[lockstep] theorem refuse_big_major_ls {pers st fe lfe h lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LSR pers (fun _ _ => True) (arena.core.refuse_big_major pers st fe h) st lst
      (refuseBigMajor lfe (absEIdx h)) := by
  apply LSR.of_LS
  rw [arena.core.refuse_big_major, refuseBigMajor, hctx.natLit]
  lockstep

@[lockstep] theorem lit_to_ctor_if_nat_ls {pers st fe lfe h lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = absEIdx a) (arena.core.lit_to_ctor_if_nat pers st fe h) lst
      (litToCtorIfNat lfe (absEIdx h)) := by
  rw [arena.core.lit_to_ctor_if_nat, litToCtorIfNat, hctx.natLit]
  lockstep

@[lockstep] theorem pow_refused_ls {pers st a b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (ha : ConRon.Refine.Nat.NatWF a) (hb : ConRon.Refine.Nat.NatWF b) :
    LSV pers (fun x y => y = x) (arena.core.pow_refused st a b) st lst
      (powRefused (ConRon.Refine.Nat.toNat a) (ConRon.Refine.Nat.toNat b)) := by
  apply LSV.ofLS
  rw [arena.core.pow_refused, powRefused]
  lockstep

@[lockstep] theorem shift_left_refused_ls {pers st a b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (ha : ConRon.Refine.Nat.NatWF a) (_hb : ConRon.Refine.Nat.NatWF b) :
    LSV pers (fun x y => y = x) (arena.core.shift_left_refused st a b) st lst
      (shiftLeftRefused (ConRon.Refine.Nat.toNat a) (ConRon.Refine.Nat.toNat b)) := by
  apply LSV.ofLS
  rw [arena.core.shift_left_refused, shiftLeftRefused]
  lockstep

@[lockstep] theorem pow_guard_ls {pers st a b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (ha : ConRon.Refine.Nat.NatWF a) (hb : ConRon.Refine.Nat.NatWF b) :
    LSR pers (fun _ _ => True) (arena.core.pow_guard st a b) st lst
      (powGuard (ConRon.Refine.Nat.toNat a) (ConRon.Refine.Nat.toNat b)) := by
  apply LSR.of_LS
  rw [arena.core.pow_guard, powGuard]
  lockstep

@[lockstep] theorem shift_left_guard_ls {pers st a b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (ha : ConRon.Refine.Nat.NatWF a) (hb : ConRon.Refine.Nat.NatWF b) :
    LSR pers (fun _ _ => True) (arena.core.shift_left_guard st a b) st lst
      (shiftLeftGuard (ConRon.Refine.Nat.toNat a) (ConRon.Refine.Nat.toNat b)) := by
  apply LSR.of_LS
  rw [arena.core.shift_left_guard, shiftLeftGuard]
  lockstep

/-! ## `natBinOpResult` -/

attribute [lockstep_inline] arena.core.lit_nat arena.core.bool_const

@[lockstep] theorem lit_nat_sized_ls {pers st n lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hn : ConRon.Refine.Nat.NatWF n) :
    LS pers (fun x y => y = absOptE x) (arena.core.lit_nat_sized pers st n) lst
      (litNatSized (ConRon.Refine.Nat.toNat n)) := by
  rw [arena.core.lit_nat_sized, litNatSized]
  lockstep

@[lockstep] theorem nat_bin_op_result_ls {pers st op a b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (ha : ConRon.Refine.Nat.NatWF a) (hb : ConRon.Refine.Nat.NatWF b) :
    LS pers (fun x y => y = absOptE x) (arena.core.nat_bin_op_result pers st op a b) lst
      (natBinOpResult (absNatBinOp op) (ConRon.Refine.Nat.toNat a)
        (ConRon.Refine.Nat.toNat b)) := by
  rw [arena.core.nat_bin_op_result.eq_def, natBinOpResult.eq_def]
  cases op <;> lockstep

/-! ## String literals -/

/-- Local: `lockstep`'s `apply` unifies its `UScalar.cast .U64 x` with a
`usize` cast by unfolding `cast` (an ill-typed assignment the kernel rejects,
`Inductives/NativeParts`' `native_shape_at`), so it is filed for this file
only. -/
@[local lockstep] theorem cast_u32_u64_spec (x : Std.U32) :
    LSP (lift (UScalar.cast .U64 x)) (fun y => y.val = x.val) := by
  intro y h
  simp only [ConRon.Refine.lift_eq, Result.ok.injEq] at h
  subst h
  simp

attribute [local lockstep_simp] bne_eq_not_beq' Bool.not_true Bool.not_false

/-- The twin's character list of a stored string. -/
theorem absString_toList (s : alloc.vec.Vec Std.U32) :
    (ConRon.Refine.absString s).toList = s.val.map fun c => Char.ofNat c.val := by
  rw [ConRon.Refine.absString, String.toList_ofList]

theorem char_toNat_ofNat_of_valid {n : Nat} (hv : n.isValidChar) :
    (Char.ofNat n).toNat = n := by
  simp [Char.ofNat, hv, Char.ofNatAux, Char.toNat]

/-- The spine's one-character step reads the stored code point. -/
theorem spine_char {s : alloc.vec.Vec Std.U32} (hs : ConRon.Refine.StrWF s) {i : Nat}
    (hi : i < s.val.length) :
    ((s.val.map fun c => Char.ofNat c.val)[i]'(by simpa using hi)).toNat = s.val[i].val := by
  rw [List.getElem_map]
  exact char_toNat_ofNat_of_valid (hs _ (List.getElem_mem hi))

/-- The twin's spine onto `acc`: `strLitConsSpine` with `acc` for the `nil` it ends in.  The
loop of `str_lit_cons_spine` builds it from the back, one cell onto the spine so far
(`spineOnto_snoc`). -/
def spineOnto (cons ofNat : EIdx) : List Char → EIdx → AM EIdx
  | [], acc => pure acc
  | c :: cs, acc => do
    let rest ← spineOnto cons ofNat cs acc
    let lit ← internE (.lit (.natVal c.toNat))
    let ch ← internE (.app ofNat lit)
    let f ← internE (.app cons ch)
    internE (.app f rest)

theorem strLitConsSpine_eq_spineOnto (cons ofNat nilE : EIdx) :
    ∀ cs, strLitConsSpine cons ofNat nilE cs = spineOnto cons ofNat cs nilE
  | [] => rfl
  | c :: cs => by
    rw [strLitConsSpine, spineOnto, strLitConsSpine_eq_spineOnto cons ofNat nilE cs]

/-- The spine of `cs ++ [c]` onto `acc` is the spine of `cs` onto `c`'s cell. -/
theorem spineOnto_snoc (cons ofNat : EIdx) (c : Char) :
    ∀ (cs : List Char) (acc : EIdx), spineOnto cons ofNat (cs ++ [c]) acc =
      (do
        let lit ← internE (.lit (.natVal c.toNat))
        let ch ← internE (.app ofNat lit)
        let f ← internE (.app cons ch)
        let cell ← internE (.app f acc)
        spineOnto cons ofNat cs cell)
  | [], acc => by simp only [List.nil_append, spineOnto, pure_bind, bind_pure]
  | x :: cs, acc => by
    rw [List.cons_append, spineOnto, spineOnto_snoc cons ofNat c cs acc]
    simp only [spineOnto, bind_assoc]

/-- `str_lit_cons_spine`'s loop ⊑ the twin's spine: the characters from `i` below `k`, onto the
cell `acc` built so far.  Induction on `k - i`. -/
theorem str_lit_cons_spine_loop_aux (n : Nat) :
    ∀ {pers : arena.store.PersTier} {st : arena.monad.AState} {lst : AState}
      (cons of_nat : arena.handle.EIdx) (s : alloc.vec.Vec Std.U32) (i k : Std.Usize)
      (acc : arena.handle.EIdx),
      k.val - i.val = n → k.val ≤ s.val.length → ConRon.Refine.StrWF s →
      AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = absEIdx a)
        (arena.core.str_lit_cons_spine_loop pers st cons of_nat s i k acc) lst
        (spineOnto (absEIdx cons) (absEIdx of_nat)
          (((s.val.map fun c => Char.ofNat c.val).take k.val).drop i.val) (absEIdx acc)) := by
  induction n with
  | zero =>
    intro pers st lst cons of_nat s i k acc hn hk hs hrel hinv
    rw [arena.core.str_lit_cons_spine_loop.eq_def, List.drop_eq_nil_of_le (by simp; omega),
      spineOnto]
    lockstep
  | succ n ih =>
    intro pers st lst cons of_nat s i k acc hn hk hs hrel hinv
    obtain ⟨k1, hk1e, hk1v⟩ := ConRon.Refine.usize_sub_ok (i := k) (by omega)
    have hlt : k1.val < s.val.length := by omega
    have hc := spine_char hs hlt
    have hsplit : ((s.val.map fun c => Char.ofNat c.val).take k.val).drop i.val =
        ((s.val.map fun c => Char.ofNat c.val).take k1.val).drop i.val ++
          [(s.val.map fun c => Char.ofNat c.val)[k1.val]'(by simpa using hlt)] := by
      rw [show k.val = k1.val + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem (by simpa using hlt), Option.toList_some,
        List.drop_append_of_le_length (by simp; omega)]
    rw [arena.core.str_lit_cons_spine_loop.eq_def, ite_eq_right (show ¬ k <= i by scalar_tac),
      hk1e, hsplit, spineOnto_snoc]
    lockstep

@[lockstep] theorem str_lit_cons_spine_ls {pers st cons of_nat nil_e s i lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hs : ConRon.Refine.StrWF s) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.str_lit_cons_spine pers st cons of_nat nil_e s i) lst
      (strLitConsSpine (absEIdx cons) (absEIdx of_nat) (absEIdx nil_e)
        ((s.val.map fun c => Char.ofNat c.val).drop i.val)) := by
  have hloop : ∀ acc : arena.handle.EIdx,
      LS pers (fun a b => b = absEIdx a)
        (arena.core.str_lit_cons_spine_loop pers st cons of_nat s i (alloc.vec.Vec.len s) acc) lst
        (spineOnto (absEIdx cons) (absEIdx of_nat)
          ((s.val.map fun c => Char.ofNat c.val).drop i.val) (absEIdx acc)) := by
    intro acc
    have := str_lit_cons_spine_loop_aux _ cons of_nat s i (alloc.vec.Vec.len s) acc rfl
      (by simp [alloc.vec.Vec.len]) hs hrel hinv
    rwa [List.take_of_length_le (by simp [alloc.vec.Vec.len])] at this
  rw [arena.core.str_lit_cons_spine, strLitConsSpine_eq_spineOnto]
  lockstep

attribute [lockstep_inline] arena.core.str_lit_of_list_rest

attribute [local lockstep_simp] absString_toList List.drop_zero

/-- `str_lit_of_list` ⊑ `strLitOfList`: the old string-literal rule's constructor form
(task #662; until task #210 `str_lit_to_constructor`). -/
@[lockstep] theorem str_lit_of_list_ls {pers st s lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hs : ConRon.Refine.StrWF s) :
    LS pers (fun a b => b = absEIdx a) (arena.core.str_lit_of_list pers st s) lst
      (strLitOfList (ConRon.Refine.absString s)) := by
  rw [arena.core.str_lit_of_list, strLitOfList]
  lockstep

/-! ## The literal guards' shape tests -/

private theorem usize_zero_val_lits : (0#usize : Std.Usize).val = 0 := rfl

set_option hygiene false in
/-- Glue for `listTyOk`/`listNilTyOk`/`listConsTyOk`/`arrayMkTyOk`: the twin matches
`cv.levelParams` against `[p]`, the port tests the length and reads slot 0.
Case on the twin's list; the length decides the port's test, and slot 0 is
`p`. -/
local macro "level_params_single" : tactic => `(tactic| (
  rcases hm : List.map absNIdx a.level_params.val with _ | ⟨p, _ | ⟨q, m⟩⟩ <;>
    have hlen := congrArg List.length hm <;>
    simp (config := {failIfUnchanged := false}) only [List.length_map, List.length_cons,
      List.length_nil, Nat.zero_add, Nat.reduceAdd] at hlen <;>
    simp (config := {failIfUnchanged := false}) only [PB.vec_len_bne_one, hlen, decide_true, decide_false, Bool.not_true, Bool.not_false,
      Nat.reduceEqDiff, Bool.false_eq_true, not_true_eq_false, not_false_eq_true] at hc <;>
    first
    | (obtain ⟨x, l1, hlx, hx, -⟩ := List.map_eq_cons_iff.mp hm
       subst hx
       try simp only [bind_pure]
       lockstep
       -- the port's slot-0 read, once the zip reaches it
       all_goals
         simp (config := {failIfUnchanged := false}) only
           [List.getElem_of_eq hlx, usize_zero_val_lits, List.getElem_cons_zero]
         try simp only [bind_pure]
         lockstep)
    | lockstep))

open Lean Meta Elab Tactic in
/-- Is the twin's head the `match` on a constant's level-parameter list, with
the port's length test `hc` in hand?  Then `level_params_single` runs before
`lockstep`'s own move on a stuck twin `match` (which cases the list's handles
field by field, task #97-T2-TACTIC round 2). -/
elab "lp_ready" : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  unless ty.isAppOfArity ``Lockstep.LS 7 do throwError "lp_ready: not LS"
  let some mapp ← matchMatcherApp? (ty.getArg! 6) | throwError "lp_ready: no match"
  let some d := mapp.discrs[0]? | throwError "lp_ready: no discriminant"
  unless (d.find? (·.isAppOf ``arena.env.IConstantVal.level_params)).isSome do
    throwError "lp_ready: not the level parameters"
  unless (← getLCtx).any (fun h => h.userName == `hc) do throwError "lp_ready: no test"

/-- `lockstep`, with the level-parameter glue taken at the twin's `match`. -/
macro "lockstep_lp" : tactic =>
  `(tactic| repeat' (first | (lp_ready; level_params_single) | lockstep_step))

@[lockstep] theorem string_ty_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.string_ty_ok st ci) lst
      (stringTyOk (ci.map absIConstantInfo)) := by
  rcases ci with _ | c <;> rw [arena.core.string_ty_ok.eq_def] <;>
    simp only [Option.map_none, Option.map_some, stringTyOk] <;> lockstep

/-- `char_ty_ok` is `string_ty_ok` on both sides. -/
@[lockstep] theorem char_ty_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.char_ty_ok st ci) lst
      (charTyOk (ci.map absIConstantInfo)) := by
  rw [arena.core.char_ty_ok, charTyOk]; exact string_ty_ok_ls hrel hinv

/-- `byte_array_ty_ok` is `string_ty_ok` on both sides. -/
@[lockstep] theorem byte_array_ty_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.byte_array_ty_ok st ci) lst
      (byteArrayTyOk (ci.map absIConstantInfo)) := by
  rw [arena.core.byte_array_ty_ok, byteArrayTyOk]; exact string_ty_ok_ls hrel hinv

/-- `uint8_ty_ok` is `string_ty_ok` on both sides. -/
@[lockstep] theorem uint8_ty_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.uint8_ty_ok st ci) lst
      (uint8TyOk (ci.map absIConstantInfo)) := by
  rw [arena.core.uint8_ty_ok, uint8TyOk]; exact string_ty_ok_ls hrel hinv

attribute [lockstep_inline] arena.core.list_nil_ty_body arena.core.list_cons_ty_body
  arena.core.list_cons_ty_at arena.core.array_mk_ty_at arena.core.array_mk_ty_body

@[lockstep] theorem list_ty_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.list_ty_ok pers st ci) lst
      (listTyOk (ci.map absIConstantInfo)) := by
  rcases ci with _ | c <;> rw [arena.core.list_ty_ok.eq_def] <;>
    simp only [Option.map_none, Option.map_some, listTyOk] <;> lockstep_lp

/-- `array_ty_ok` is `list_ty_ok` on both sides. -/
@[lockstep] theorem array_ty_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.array_ty_ok pers st ci) lst
      (arrayTyOk (ci.map absIConstantInfo)) := by
  rw [arena.core.array_ty_ok, arrayTyOk]; exact list_ty_ok_ls hrel hinv

@[lockstep] theorem list_nil_ty_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.list_nil_ty_ok pers st ci) lst
      (listNilTyOk (ci.map absIConstantInfo)) := by
  rcases ci with _ | c <;> rw [arena.core.list_nil_ty_ok.eq_def] <;>
    simp only [Option.map_none, Option.map_some, listNilTyOk] <;> lockstep_lp
  -- glue: the port's `Some(0)` pattern on the `u64` de Bruijn index against the
  -- twin's `.bvar 0` pattern (a `match` on a `Nat`: the tactic now cases it,
  -- and the `n + 1` branch against the port's `0` closes by the index's value)
  all_goals first
    | (exfalso; simp_all; done)
    | (split <;> first
    | (lockstep; done)
    | (exfalso; simp_all; done)
    | (exfalso; rename_i hne _ heq; apply hne; apply Std.UScalar.eq_of_val_eq
       simp only [ENodeView.bvar.injEq] at heq; rw [heq]; rfl))

@[lockstep] theorem list_cons_ty_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.list_cons_ty_ok pers st ci) lst
      (listConsTyOk (ci.map absIConstantInfo)) := by
  rcases ci with _ | c <;> rw [arena.core.list_cons_ty_ok.eq_def] <;>
    simp only [Option.map_none, Option.map_some, listConsTyOk] <;> lockstep_lp

@[lockstep] theorem array_mk_ty_ok_ls {pers st ci lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.array_mk_ty_ok pers st ci) lst
      (arrayMkTyOk (ci.map absIConstantInfo)) := by
  rcases ci with _ | c <;> rw [arena.core.array_mk_ty_ok.eq_def] <;>
    simp only [Option.map_none, Option.map_some, arrayMkTyOk] <;> lockstep_lp

/-- A `Vec`'s length is `0` exactly at the empty list. -/
theorem vec_len_zero_iff {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.len v = 0#usize ↔ v.val = [] := by
  constructor
  · intro h0
    have := congrArg Std.UScalar.val h0
    exact List.eq_nil_of_length_eq_zero (by simpa [alloc.vec.Vec.len] using this)
  · intro h0
    apply Std.UScalar.eq_of_val_eq
    simp [alloc.vec.Vec.len, h0]

/-- The shared tail of `lpFreeTyIs` and `defnLpFreeTyIs`: the port's length test and
handle comparison against the twin's `isEmpty && ==`. -/
theorem lp_free_tail {cv : arena.env.IConstantVal} {t : arena.handle.EIdx} {b : Bool}
    (h : (if alloc.vec.Vec.len cv.level_params = 0#usize
      then arena.handle.EIdx.Insts.Con_ron_coreRonHashmapEq2.eq2 cv.ty t else ok false) = ok b) :
    ((cv.level_params.val.map absNIdx).isEmpty && absEIdx cv.ty == absEIdx t) = b := by
  by_cases hz : cv.level_params.val = []
  · rw [ite_eq_left ((vec_len_zero_iff _).mpr hz)] at h
    rw [hz, eidx_eq2_spec _ _ _ h]; rfl
  · rw [ite_eq_right (fun hc => hz ((vec_len_zero_iff _).mp hc))] at h
    rw [← Result.ok_injective h]
    cases hl : cv.level_params.val with
    | nil => exact absurd hl hz
    | cons _ _ => rfl

/-- `lp_free_ty_is` ⊑ `lpFreeTyIs`: a pure test on both sides. -/
@[lockstep] theorem lp_free_ty_is_spec (ci : Option arena.env.IConstantInfo)
    (t : arena.handle.EIdx) :
    LSP (arena.core.lp_free_ty_is ci t)
      (fun b => TwinEq (lpFreeTyIs (ci.map absIConstantInfo) (absEIdx t)) b) := by
  intro b h
  unfold arena.core.lp_free_ty_is at h
  rcases ci with _ | c
  · exact (Result.ok_injective h)
  · obtain ⟨cv, hcv, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hcv' := i_constant_info_to_constant_val_abs hcv
    show TwinEq (lpFreeTyIs (some (absIConstantInfo c)) (absEIdx t)) b
    unfold TwinEq lpFreeTyIs
    dsimp only
    rw [← hcv']
    exact lp_free_tail h

/-- `defn_lp_free_ty_is` ⊑ `defnLpFreeTyIs`: a pure test on both sides. -/
@[lockstep] theorem defn_lp_free_ty_is_spec (ci : Option arena.env.IConstantInfo)
    (t : arena.handle.EIdx) :
    LSP (arena.core.defn_lp_free_ty_is ci t)
      (fun b => TwinEq (defnLpFreeTyIs (ci.map absIConstantInfo) (absEIdx t)) b) := by
  intro b h
  unfold arena.core.defn_lp_free_ty_is at h
  rcases ci with _ | c
  · exact (Result.ok_injective h)
  · rcases c <;> simp only [Option.map_some, absIConstantInfo, defnLpFreeTyIs, TwinEq] at h ⊢ <;>
      try exact (Result.ok_injective h)
    exact lp_free_tail h

@[lockstep] theorem const_e_zero_ls {pers st n lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.const_e_zero pers st n) lst
      (constEZero (absNIdx n)) := by
  rw [arena.core.const_e_zero, constEZero]
  lockstep

@[lockstep] theorem arrow_consts_ls {pers st a b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.arrow_consts pers st a b) lst
      (arrowConsts (absNIdx a) (absNIdx b)) := by
  rw [arena.core.arrow_consts, arrowConsts]
  lockstep

@[lockstep] theorem list_char_ty_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.list_char_ty pers st) lst listCharTy := by
  rw [arena.core.list_char_ty, listCharTy]
  lockstep

macro "ty_ok_ls" rust:ident twin:ident : command =>
  `(@[lockstep] theorem $(Lean.mkIdent (rust.getId.componentsRev.head!.appendAfter "_ls"))
        {pers st ci lst} (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
        LS pers (fun a b => b = a) ($rust pers st ci) lst ($twin (ci.map absIConstantInfo)) := by
      rw [$rust:ident, $twin:ident]
      lockstep)

ty_ok_ls arena.core.is_valid_utf8_ty_ok isValidUTF8TyOk
ty_ok_ls arena.core.string_of_byte_array_ty_ok stringOfByteArrayTyOk
ty_ok_ls arena.core.byte_array_mk_ty_ok byteArrayMkTyOk
ty_ok_ls arena.core.uint8_of_nat_ty_ok uint8OfNatTyOk
ty_ok_ls arena.core.char_of_nat_ok charOfNatOk
ty_ok_ls arena.core.string_of_list_ok stringOfListOk

/-- `arena::env::i_constant_info_name` is the twin's `IConstantInfo.name`. -/
@[lockstep] theorem i_constant_info_name_ls (c : arena.env.IConstantInfo) :
    LSP (arena.env.i_constant_info_name c)
      (fun o => TwinEq (absIConstantInfo c).name (absNIdx o)) := by
  intro o h
  rw [arena.env.i_constant_info_name.eq_def] at h
  cases c <;> simp only [absIConstantInfo, IConstantInfo.name, absIConstantVal,
    dupId_nidx _ _ h] <;> rfl

attribute [lockstep_inline] arena.core.lit_shape_ok_str arena.core.lit_shape_ok_rest
  arena.core.lit_shape_ok_bytes

/-- `lit_shape_ok` ⊑ `litShapeOk`: the declaration's name against the fourteen literal
pins in order, each match the shape test at the declaration. -/
@[lockstep] theorem lit_shape_ok_ls {pers st c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.lit_shape_ok pers st c) lst
      (litShapeOk (absIConstantInfo c)) := by
  rw [arena.core.lit_shape_ok, litShapeOk]
  lockstep

/-! ## The literals' projection tables (lean4#16917) -/

/-- `proj_table_ok` ⊑ `projTableOk`: a pure read of the projection table on both sides. -/
theorem proj_table_ok_abs {pers : arena.store.PersTier} {fe : arena.env.IFEnv} {lfe : IFEnv}
    (hctx : CoreCtx pers fe lfe) {t ctor : arena.handle.NIdx} {i np nf : Std.U64} {b : Bool}
    (h : arena.core.proj_table_ok pers fe t i ctor np nf = ok b) :
    b = projTableOk lfe (absNIdx t) (absU i) (absNIdx ctor) (absU np) (absU nf) := by
  rw [arena.core.proj_table_ok] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  rw [projTableOk, ← ifenv_find_proj_abs hctx ho]
  rcases o with _ | e
  · exact (Result.ok_injective h).symm
  · simp only [Option.map_some, absIProjEntry]
    obtain ⟨c, hc, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    rw [← PB.nidx_eq2_spec _ _ _ hc]
    cases c
    · exact (Result.ok_injective h).symm
    simp only [Bool.true_and]
    by_cases h1 : e.num_params = np
    · rw [ite_eq_left h1] at h
      by_cases h2 : e.num_fields = nf
      · rw [ite_eq_left h2] at h
        rw [← Result.ok_injective h, h1, h2]
        simp only [beq_self_eq_true, Bool.true_and]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq, List.isEmpty_iff, alloc.vec.Vec.len]
        constructor
        · intro h0
          exact List.map_eq_nil_iff.mpr ((vec_len_zero_iff _).mp h0)
        · intro h0; exact (vec_len_zero_iff _).mpr (List.map_eq_nil_iff.mp h0)
      · rw [ite_eq_right h2] at h
        rw [← Result.ok_injective h]
        have : (absU e.num_fields == absU nf) = false := by
          simp only [absU, beq_eq_false_iff_ne, ne_eq]
          exact fun hv => h2 (Std.UScalar.eq_of_val_eq hv)
        simp [this]
    · rw [ite_eq_right h1] at h
      rw [← Result.ok_injective h]
      have : (absU e.num_params == absU np) = false := by
        simp only [absU, beq_eq_false_iff_ne, ne_eq]
        exact fun hv => h1 (Std.UScalar.eq_of_val_eq hv)
      simp [this]

@[lockstep] theorem proj_table_ok_spec {fe : arena.env.IFEnv} {lfe : IFEnv}
    (hctx : CoreCtx pers fe lfe) (t : arena.handle.NIdx) (i : Std.U64) (ctor : arena.handle.NIdx)
    (np nf : Std.U64) :
    LSP (arena.core.proj_table_ok pers fe t i ctor np nf)
      (fun b => TwinEq (projTableOk lfe (absNIdx t) (absU i) (absNIdx ctor) (absU np) (absU nf)) b) :=
  fun _ h => (proj_table_ok_abs hctx h).symm

/-- `byte_lit_stored_by` ⊑ `IFEnv.byteLitStoredBy`: a pure read on both sides. -/
@[lockstep] theorem byte_lit_stored_by_spec {fe : arena.env.IFEnv} {lfe : IFEnv}
    (hctx : CoreCtx pers fe lfe) :
    LSP (arena.env.byte_lit_stored_by pers fe) (fun b => TwinEq lfe.byteLitStoredBy b) :=
  fun _ h => (byte_lit_stored_by_abs hctx h).symm

/-- `str_lit_stored_by` ⊑ `IFEnv.strLitStoredBy`: a pure read on both sides. -/
@[lockstep] theorem str_lit_stored_by_spec {fe : arena.env.IFEnv} {lfe : IFEnv}
    (hctx : CoreCtx pers fe lfe) :
    LSP (arena.env.str_lit_stored_by pers fe) (fun b => TwinEq lfe.strLitStoredBy b) :=
  fun _ h => (str_lit_stored_by_abs hctx h).symm

@[lockstep] theorem str_table_ok_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.str_table_ok pers st fe) lst (strTableOk lfe) := by
  rw [arena.core.str_table_ok, strTableOk]
  lockstep

@[lockstep] theorem byte_table_ok_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.byte_table_ok pers st fe) lst (byteTableOk lfe) := by
  rw [arena.core.byte_table_ok, byteTableOk]
  lockstep

@[lockstep] theorem str_gate_ok_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.str_gate_ok pers st fe) lst (strGateOk lfe) := by
  rw [arena.core.str_gate_ok, strGateOk, hctx.strLit]
  lockstep

/-! ## The old string-literal rule (task #662) -/

/-- Local: `str_copy` is the identity (`PrimsC2`'s `str_copy_ls`, which this file does
not import). -/
@[local lockstep] theorem str_copy_lits_ls (s : alloc.vec.Vec Std.U32) :
    LSP (kernel.expr.str_copy s) (fun r => r = s) :=
  fun _ h => ConRon.Refine.Expr.str_copy_eq h

@[lockstep] theorem of_list_on_ls {pers st fe lfe lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = a) (arena.core.of_list_on pers st fe) lst (ofListOn lfe) := by
  rw [arena.core.of_list_on, ofListOn]
  lockstep

@[lockstep] theorem str_of_list_expand_ls {pers st fe lfe a b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = Option.map absEIdx a) (arena.core.str_of_list_expand pers st fe a b)
      lst (strOfListExpand lfe (absEIdx a) (absEIdx b)) := by
  rw [arena.core.str_of_list_expand, strOfListExpand]
  lockstep

@[lockstep] theorem of_list_gate_names_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = absNIdxList a) (arena.core.of_list_gate_names st) st lst
      ofListGateNames := by
  apply LSR.of_LS
  rw [arena.core.of_list_gate_names, ofListGateNames]
  lockstep_core


/-! ## Byte array literals (lean4#16917) -/

/-- The port's byte vector as the twin's `ByteArray`: `absLiteral`'s `byteArrayVal` arm. -/
def absByteArray (b : alloc.vec.Vec Std.U8) : ByteArray := ⟨⟨b.val.map fun x => UInt8.ofNat x.val⟩⟩

attribute [local lockstep_simp] absByteArray

/-- A `u8`'s value survives `UInt8.ofNat`. -/
theorem u8_toNat_ofNat (x : Std.U8) : (UInt8.ofNat x.val).toNat = x.val := by
  have hx := x.hBounds
  simp only [Std.UScalarTy.U8_numBits_eq] at hx
  simp only [UInt8.toNat_ofNat', Nat.reducePow]
  exact Nat.mod_eq_of_lt (by simpa using hx)

/-- A literal's byte, in the port's spelling. -/
theorem absByteArray_getElem (b : alloc.vec.Vec Std.U8) (j : Nat) (hj : j < b.val.length)
    (h' : j < (absByteArray b).size) : ((absByteArray b)[j]'h').toNat = (b.val[j]'hj).val := by
  simp only [absByteArray, ByteArray.getElem_eq_getElem_data]
  show ((b.val.map fun x => UInt8.ofNat x.val)[j]'(by simpa using hj)).toNat = _
  rw [List.getElem_map, u8_toNat_ofNat]

@[lockstep] theorem raw_byte_lit_ls {pers st h lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a.map absByteArray) (arena.core.raw_byte_lit pers st h) lst
      (rawByteLit? (absEIdx h)) := by
  rw [arena.core.raw_byte_lit, rawByteLit?]
  lockstep

/-- `byte_get_as_nat` ⊑ `byteGetAsNat`: the byte at the index, `0` past the end. -/
@[lockstep] theorem byte_get_as_nat_spec (b : alloc.vec.Vec Std.U8) (i : ron.nat.Nat)
    (hi : ConRon.Refine.Nat.NatWF i) :
    LSP (arena.core.byte_get_as_nat b i) (fun n => ConRon.Refine.Nat.NatWF n ∧
      ConRon.Refine.Nat.toNat n = byteGetAsNat (absByteArray b) (ConRon.Refine.Nat.toNat i)) := by
  intro n h
  rw [arena.core.byte_get_as_nat] at h
  obtain ⟨o, ho, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
  have hblen : b.val.length < 2 ^ 64 := by
    have := b.property
    have h1 : Std.Usize.max < 2 ^ 64 := by
      have hmax : Std.Usize.max = 2 ^ System.Platform.numBits - 1 := by
        simp only [Std.Usize.max, Std.Usize.numBits, Std.UScalarTy.Usize_numBits_eq]
      rcases System.Platform.numBits_eq with h | h <;> rw [hmax, h] <;> decide
    omega
  have hsize : (absByteArray b).size = b.val.length := by
    simp [absByteArray, ByteArray.size]
  rcases ConRon.Refine.Nat.to_u64_refines hi ho with ⟨k, rfl, hk⟩ | ⟨rfl, hge⟩
  · simp only at h
    obtain ⟨len, hlen, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    have hlenv := lift_cast_u64_of_usize _ len hlen
    simp only [alloc.vec.Vec.len] at hlenv
    split at h <;> rename_i hlt
    · obtain ⟨k1, hk1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      rcases lift_cast_usize_of_u64 _ k1 hk1 with hk1v | hk1v
      swap
      · exfalso; have := b.property; scalar_tac
      obtain ⟨y, hy, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      obtain ⟨hlt2, rfl⟩ := ConRon.Refine.ExprOps.vec_index_val hy
      obtain ⟨z, hz, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hzv : z.val = (b.val[k1.val]'hlt2).val := by
        simp only [lift, Result.ok.injEq] at hz
        subst hz
        rw [Std.UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (by
          have := (b.val[k1.val]'hlt2).hBounds
          simp only [Std.UScalarTy.U8_numBits_eq] at this
          have h64 : Std.UScalarTy.U64.numBits = 64 := rfl
          rw [h64]; omega)
      obtain ⟨hn1, hn2⟩ := (ConRon.Refine.Nat.from_u64_refines h)
      refine ⟨hn2, ?_⟩
      have hik : ConRon.Refine.Nat.toNat i = k1.val := by rw [hk1v, hk]
      rw [hn1, byteGetAsNat, dite_eq_left (by rw [hsize, hik]; exact hlt2)]
      simp only [hik, absByteArray_getElem _ _ hlt2, hzv]
    · obtain ⟨hn1, hn2⟩ := ConRon.Refine.Nat.zero_refines h
      refine ⟨hn2, ?_⟩
      rw [hn1, byteGetAsNat, dite_eq_right (by rw [hsize, ← hk]; scalar_tac)]
  · obtain ⟨hn1, hn2⟩ := ConRon.Refine.Nat.zero_refines h
    refine ⟨hn2, ?_⟩
    rw [hn1, byteGetAsNat, dite_eq_right (by rw [hsize]; omega)]

/-! ## A string literal's UTF-8 bytes (`str_to_utf8`, task #210)

`kernel::expr::str_to_utf8` against `String.toUTF8` of the twin's string: the
loop appends each code point's encoding (`String.utf8EncodeChar`, Lean's
reference encoder); the four arms are the port's arithmetic for the same
bytes. -/

/-- A `u8` byte list as con-leche's bytes. -/
def u8Bytes (o : List Std.U8) : List UInt8 := o.map fun x => UInt8.ofNat x.val

theorem cast_u8_val_lits {x : Std.U32} {y : Std.U8} (h : lift (UScalar.cast .U8 x) = ok y) :
    y.val = x.val % 256 := by
  simp only [ConRon.Refine.lift_eq, Result.ok.injEq] at h
  subst h
  rw [Std.UScalar.cast_val_eq]; rfl

theorem push_u8 {o w : alloc.vec.Vec Std.U8} {x : Std.U8} (h : alloc.vec.Vec.push o x = ok w) :
    u8Bytes w.val = u8Bytes o.val ++ [UInt8.ofNat x.val] := by
  rw [ConRon.Refine.vec_push_val h, u8Bytes, List.map_append]; rfl

theorem utf8_char_toNat {n : Nat} (hv : n.isValidChar) : (Char.ofNat n).val.toNat = n := by
  simp [Char.ofNat, hv, Char.ofNatAux]

theorem valid_char_lt {n : Nat} (hv : n.isValidChar) : n < 1114112 := by
  rcases hv with h | ⟨_, h⟩ <;> omega

set_option hygiene false in
/-- Destructure one bind of `h`, naming the bound value `x` and its equation `hx`. -/
local macro "peel" x:ident hx:ident : tactic =>
  `(tactic| obtain ⟨$x, $hx, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h)

/-- `UInt8.ofNat` of a byte value is determined by the value below 256. -/
theorem uint8_ofNat_eq {a b : Nat} (h : a % 256 = b % 256) : UInt8.ofNat a = UInt8.ofNat b := by
  apply UInt8.toNat_inj.mp; simp only [UInt8.toNat_ofNat', Nat.reducePow]; exact h

set_option maxHeartbeats 1000000 in
/-- `str_to_utf8`'s loop: from `i` on, the UTF-8 encoding of the remaining code points is
appended to `o` (task #210, the string literal's projection). -/
theorem str_to_utf8_loop_bytes (s : alloc.vec.Vec Std.U32) (hs : ConRon.Refine.StrWF s) (k : Nat) :
    ∀ (o : alloc.vec.Vec Std.U8) (i : Std.Usize) (r : alloc.vec.Vec Std.U8),
      s.val.length - i.val = k → kernel.expr.str_to_utf8_loop s o i = ok r →
      u8Bytes r.val = u8Bytes o.val ++
        ((s.val.drop i.val).map fun c => Char.ofNat c.val).flatMap String.utf8EncodeChar := by
  induction k with
  | zero =>
    intro o i r hk h
    rw [kernel.expr.str_to_utf8_loop.eq_def] at h
    rw [ite_eq_left (show i >= alloc.vec.Vec.len s by scalar_tac), Result.ok.injEq] at h
    subst h
    rw [List.drop_eq_nil_of_le (by omega)]; simp
  | succ k ih =>
    intro o i r hk h
    rw [kernel.expr.str_to_utf8_loop.eq_def] at h
    rw [ite_eq_right (show ¬ i >= alloc.vec.Vec.len s by scalar_tac)] at h
    have hlt : i.val < s.val.length := by omega
    peel c hc
    obtain ⟨_, rfl⟩ := ConRon.Refine.ExprOps.vec_index_val hc
    peel o1 ho1
    peel i2 hi2
    have hi2v := ConRon.Refine.Nat.uadd_val hi2
    have hrec := ih o1 i2 r (by simp at hi2v; omega) h
    rw [hrec, List.drop_eq_getElem_cons hlt, List.map_cons, List.flatMap_cons,
      ← List.append_assoc, show i2.val = i.val + 1 by simpa using hi2v]
    congr 1
    have hv := hs _ (List.getElem_mem hlt)
    have hlt' := valid_char_lt hv
    generalize s.val[i.val] = c at ho1 hv hlt'
    rw [String.utf8EncodeChar, utf8_char_toNat hv]
    clear h
    rename_i h
    clear h
    have h := ho1
    clear ho1
    split at h
    · peel b hb
      have hbv := cast_u8_val_lits hb
      rw [push_u8 h, ite_eq_left (show c.val ≤ 127 by scalar_tac)]
      simp only [List.append_cancel_left_eq, List.cons.injEq, and_true]
      apply uint8_ofNat_eq; rw [hbv]; omega
    split at h
    · peel q1 hq1; peel a1 ha1; peel b1 hb1; peel o2 ho2
      peel q2 hq2; peel a2 ha2; peel b2 hb2
      have := ConRon.Refine.Nat.udiv_val hq1; have := ConRon.Refine.Nat.uadd_val ha1; have := cast_u8_val_lits hb1
      have := ConRon.Refine.Nat.urem_val hq2; have := ConRon.Refine.Nat.uadd_val ha2; have := cast_u8_val_lits hb2
      rw [push_u8 h, push_u8 ho2, ite_eq_right (show ¬ c.val ≤ 127 by scalar_tac),
        ite_eq_left (show c.val ≤ 2047 by scalar_tac)]
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.append_cancel_left_eq, List.cons.injEq, and_true]
      constructor <;> apply uint8_ofNat_eq <;> simp_all <;> omega
    split at h
    · peel q1 hq1; peel a1 ha1; peel b1 hb1; peel o2 ho2
      peel q2 hq2; peel q3 hq3; peel a2 ha2; peel b2 hb2; peel o3 ho3
      peel q4 hq4; peel a3 ha3; peel b3 hb3
      have := ConRon.Refine.Nat.udiv_val hq1; have := ConRon.Refine.Nat.uadd_val ha1; have := cast_u8_val_lits hb1
      have := ConRon.Refine.Nat.udiv_val hq2; have := ConRon.Refine.Nat.urem_val hq3; have := ConRon.Refine.Nat.uadd_val ha2
      have := cast_u8_val_lits hb2
      have := ConRon.Refine.Nat.urem_val hq4; have := ConRon.Refine.Nat.uadd_val ha3; have := cast_u8_val_lits hb3
      rw [push_u8 h, push_u8 ho3, push_u8 ho2, ite_eq_right (show ¬ c.val ≤ 127 by scalar_tac),
        ite_eq_right (show ¬ c.val ≤ 2047 by scalar_tac),
        ite_eq_left (show c.val ≤ 65535 by scalar_tac)]
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.append_cancel_left_eq, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩ <;> apply uint8_ofNat_eq <;> simp_all <;> omega
    · peel q1 hq1; peel q1' hq1'; peel a1 ha1; peel b1 hb1; peel o2 ho2
      peel q2 hq2; peel q3 hq3; peel a2 ha2; peel b2 hb2; peel o3 ho3
      peel q5 hq5; peel q6 hq6; peel a5 ha5; peel b5 hb5; peel o4 ho4
      peel q4 hq4; peel a3 ha3; peel b3 hb3
      have := ConRon.Refine.Nat.udiv_val hq1; have := ConRon.Refine.Nat.urem_val hq1'; have := ConRon.Refine.Nat.uadd_val ha1
      have := cast_u8_val_lits hb1
      have := ConRon.Refine.Nat.udiv_val hq2; have := ConRon.Refine.Nat.urem_val hq3; have := ConRon.Refine.Nat.uadd_val ha2
      have := cast_u8_val_lits hb2
      have := ConRon.Refine.Nat.udiv_val hq5; have := ConRon.Refine.Nat.urem_val hq6; have := ConRon.Refine.Nat.uadd_val ha5
      have := cast_u8_val_lits hb5
      have := ConRon.Refine.Nat.urem_val hq4; have := ConRon.Refine.Nat.uadd_val ha3; have := cast_u8_val_lits hb3
      rw [push_u8 h, push_u8 ho4, push_u8 ho3, push_u8 ho2,
        ite_eq_right (show ¬ c.val ≤ 127 by scalar_tac),
        ite_eq_right (show ¬ c.val ≤ 2047 by scalar_tac),
        ite_eq_right (show ¬ c.val ≤ 65535 by scalar_tac)]
      simp only [List.append_assoc, List.cons_append, List.nil_append,
        List.append_cancel_left_eq, List.cons.injEq, and_true]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> apply uint8_ofNat_eq <;> simp_all <;> omega

/-- **`str_to_utf8` is `String.toUTF8`** on the twin's string. -/
theorem str_to_utf8_bytes {s : alloc.vec.Vec Std.U32} {r : alloc.vec.Vec Std.U8} (hs : ConRon.Refine.StrWF s)
    (h : kernel.expr.str_to_utf8 s = ok r) :
    (⟨⟨u8Bytes r.val⟩⟩ : ByteArray) = (ConRon.Refine.absString s).toUTF8 := by
  have := str_to_utf8_loop_bytes s hs _ _ 0#usize r rfl h
  simp only [u8Bytes, alloc.vec.Vec.new] at this
  rw [ConRon.Refine.absString, String.toUTF8_eq_toByteArray, String.toByteArray_ofList, List.utf8Encode]
  apply ByteArray.ext
  rw [u8Bytes, this]
  rfl

/-- `str_to_utf8` against `String.toUTF8`, a Rust-only step whose twin partner is the
pure `s.toUTF8`. -/
@[lockstep] theorem str_to_utf8_spec (s : alloc.vec.Vec Std.U32) (hs : ConRon.Refine.StrWF s) :
    LSP (kernel.expr.str_to_utf8 s)
      (fun r => TwinEq (ConRon.Refine.absString s).toUTF8 (absByteArray r)) :=
  fun _ h => (str_to_utf8_bytes hs h).symm

@[lockstep] theorem literal_bytes_spec (b : alloc.vec.Vec Std.U8) :
    LSP (kernel.expr.literal_bytes b) (fun l => l = .ByteArrayVal b) := by
  intro l h
  rw [kernel.expr.literal_bytes] at h
  simp only [ConRon.Refine.ptr_new_eq, bind_ok] at h
  exact (Result.ok_injective h).symm

/-! ## A byte array literal's field (`byte_lit_data`) -/

/-- Local: a byte widened to `u64` keeps its value (`cast_u32_u64_spec`'s byte twin). -/
@[local lockstep] theorem cast_u8_u64_spec (x : Std.U8) :
    LSP (lift (UScalar.cast .U64 x)) (fun y => y.val = x.val) := by
  intro y h
  simp only [ConRon.Refine.lift_eq, Result.ok.injEq] at h
  subst h
  simp

/-- The twin's byte spine onto `acc` (`spineOnto`'s byte twin). -/
def byteSpineOnto (cons ofNat : EIdx) : List UInt8 → EIdx → AM EIdx
  | [], acc => pure acc
  | x :: xs, acc => do
    let rest ← byteSpineOnto cons ofNat xs acc
    let lit ← internE (.lit (.natVal x.toNat))
    let byte ← internE (.app ofNat lit)
    let f ← internE (.app cons byte)
    internE (.app f rest)

theorem byteLitConsSpine_eq_onto (cons ofNat nilE : EIdx) :
    ∀ xs, byteLitConsSpine cons ofNat nilE xs = byteSpineOnto cons ofNat xs nilE
  | [] => rfl
  | x :: xs => by
    rw [byteLitConsSpine, byteSpineOnto, byteLitConsSpine_eq_onto cons ofNat nilE xs]

theorem byteSpineOnto_snoc (cons ofNat : EIdx) (x : UInt8) :
    ∀ (xs : List UInt8) (acc : EIdx), byteSpineOnto cons ofNat (xs ++ [x]) acc =
      (do
        let lit ← internE (.lit (.natVal x.toNat))
        let byte ← internE (.app ofNat lit)
        let f ← internE (.app cons byte)
        let cell ← internE (.app f acc)
        byteSpineOnto cons ofNat xs cell)
  | [], acc => by simp only [List.nil_append, byteSpineOnto, pure_bind, bind_pure]
  | y :: xs, acc => by
    rw [List.cons_append, byteSpineOnto, byteSpineOnto_snoc cons ofNat x xs acc]
    simp only [byteSpineOnto, bind_assoc]

/-- `byte_lit_cons_spine`'s loop ⊑ the twin's spine: the bytes below `k`, onto `acc`. -/
theorem byte_lit_cons_spine_loop_aux (n : Nat) :
    ∀ {pers : arena.store.PersTier} {st : arena.monad.AState} {lst : AState}
      (cons of_nat : arena.handle.EIdx) (b : alloc.vec.Vec Std.U8) (k : Std.Usize)
      (acc : arena.handle.EIdx),
      k.val = n → k.val ≤ b.val.length →
      AStateRel₀ pers st lst → AStateInv pers st →
      LS pers (fun a b => b = absEIdx a)
        (arena.core.byte_lit_cons_spine_loop pers st cons of_nat b k acc) lst
        (byteSpineOnto (absEIdx cons) (absEIdx of_nat)
          ((b.val.map fun x => UInt8.ofNat x.val).take k.val) (absEIdx acc)) := by
  induction n with
  | zero =>
    intro pers st lst cons of_nat b k acc hn hk hrel hinv
    rw [arena.core.byte_lit_cons_spine_loop.eq_def, hn, List.take_zero, byteSpineOnto,
      ite_eq_left (by apply Std.UScalar.eq_of_val_eq; simpa using hn)]
    lockstep
  | succ n ih =>
    intro pers st lst cons of_nat b k acc hn hk hrel hinv
    obtain ⟨k1, hk1e, hk1v⟩ := ConRon.Refine.usize_sub_ok (i := k) (by omega)
    have hlt : k1.val < b.val.length := by omega
    have hsplit : (b.val.map fun x => UInt8.ofNat x.val).take k.val =
        (b.val.map fun x => UInt8.ofNat x.val).take k1.val ++
          [(b.val.map fun x => UInt8.ofNat x.val)[k1.val]'(by simpa using hlt)] := by
      rw [show k.val = k1.val + 1 by omega, List.take_add_one,
        List.getElem?_eq_getElem (by simpa using hlt), Option.toList_some]
    rw [arena.core.byte_lit_cons_spine_loop.eq_def,
      ite_eq_right (show ¬ k = 0#usize from fun h0 => by
        have := congrArg Std.UScalar.val h0; simp at this; omega),
      hk1e, hsplit, byteSpineOnto_snoc, List.getElem_map, u8_toNat_ofNat]
    lockstep

@[lockstep] theorem byte_lit_cons_spine_ls {pers st cons of_nat nil_e b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a)
      (arena.core.byte_lit_cons_spine pers st cons of_nat nil_e b) lst
      (byteLitConsSpine (absEIdx cons) (absEIdx of_nat) (absEIdx nil_e)
        (b.val.map fun x => UInt8.ofNat x.val)) := by
  have hloop : ∀ acc : arena.handle.EIdx,
      LS pers (fun a b => b = absEIdx a)
        (arena.core.byte_lit_cons_spine_loop pers st cons of_nat b (alloc.vec.Vec.len b) acc) lst
        (byteSpineOnto (absEIdx cons) (absEIdx of_nat)
          (b.val.map fun x => UInt8.ofNat x.val) (absEIdx acc)) := by
    intro acc
    have := byte_lit_cons_spine_loop_aux _ cons of_nat b (alloc.vec.Vec.len b) acc rfl
      (by simp [alloc.vec.Vec.len]) hrel hinv
    rwa [List.take_of_length_le (by simp [alloc.vec.Vec.len])] at this
  rw [arena.core.byte_lit_cons_spine, byteLitConsSpine_eq_onto]
  lockstep

attribute [lockstep_inline] arena.core.byte_lit_data_rest

/-- A literal's bytes as the list the twin's spine walks. -/
theorem absByteArray_data_toList (b : alloc.vec.Vec Std.U8) :
    (absByteArray b).data.toList = b.val.map fun x => UInt8.ofNat x.val := rfl

attribute [local lockstep_simp] absByteArray_data_toList

@[lockstep] theorem byte_lit_data_ls {pers st b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = absEIdx a) (arena.core.byte_lit_data pers st b) lst
      (byteLitData (absByteArray b)) := by
  rw [arena.core.byte_lit_data, byteLitData, absByteArray_data_toList]
  lockstep

/-! ## The projection of a literal (`lit_proj`) -/

@[lockstep] theorem lit_proj_ls {pers st fe lfe sn i c lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) (hctx : CoreCtx pers fe lfe) :
    LS pers (fun a b => b = Option.map absEIdx a) (arena.core.lit_proj pers st fe sn i c) lst
      (litProj? lfe (absNIdx sn) (absU i) (absEIdx c)) := by
  rw [arena.core.lit_proj, litProj?, hctx.strLit]
  lockstep

attribute [lockstep_inline] arena.core.byte_array_size_name arena.core.byte_array_get_as_nat_name

attribute [local lockstep_simp] byteArraySizeName byteArrayGetAsNatName

/-- A literal's size, in the unfolded spelling `absByteArray` leaves. -/
theorem bytearray_mk_size (l : List UInt8) : (ByteArray.mk ⟨l⟩).size = l.length := rfl

attribute [local lockstep_simp] bytearray_mk_size List.length_map

set_option maxHeartbeats 4000000 in
/-- `ByteArray.size` on a literal (official `reduce_byte_array_size`). -/
@[lockstep] theorem reduce_nat_byte_size_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe spd depth b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.reduce_nat_byte_size pers st mode eager lane fu fe spd depth b) lst
      (reduceNatByteSize (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe spd
        (absU depth) (absEIdx b)) := by
  rw [arena.core.reduce_nat_byte_size, reduceNatByteSize]
  lockstep

set_option maxHeartbeats 4000000 in
/-- `ByteArray.getAsNat!` on a literal (official `reduce_byte_array_get_as_nat`). -/
@[lockstep] theorem reduce_nat_byte_get_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe spd depth a b lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.reduce_nat_byte_get pers st mode eager lane fu fe spd depth a b) lst
      (reduceNatByteGet (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe spd
        (absU depth) (absEIdx a) (absEIdx b)) := by
  rw [arena.core.reduce_nat_byte_get, reduceNatByteGet]
  lockstep

/-! ## `reduceNat` -/

/-- `arena::env::nidx_vec_contains` is `List.contains` of the abstracted names
(a Rust-only step: the twin's `wf.contains c` is a pure expression). -/
theorem nidx_vec_contains_from_any (ns : alloc.vec.Vec arena.handle.NIdx)
    (n : arena.handle.NIdx) (k : Nat) :
    ∀ (i : Std.Usize) (o : Bool), ns.val.length - i.val = k →
      arena.env.nidx_vec_contains_from ns i n = ok o →
      o = (ns.val.drop i.val).any fun m => absNIdx m == absNIdx n := by
  induction k with
  | zero =>
    intro i o hk h
    rw [arena.env.nidx_vec_contains_from.eq_def] at h
    rw [ite_eq_left (show i ≥ alloc.vec.Vec.len ns by scalar_tac), Result.ok.injEq] at h
    rw [← h, List.drop_eq_nil_of_le (by omega)]
    rfl
  | succ k ih =>
    intro i o hk h
    have hlt : i.val < ns.val.length := by omega
    rw [arena.env.nidx_vec_contains_from.eq_def] at h
    rw [ite_eq_right (show ¬ i ≥ alloc.vec.Vec.len ns by scalar_tac)] at h
    obtain ⟨n1, hn1, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨b, hb, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
    obtain ⟨_, rfl⟩ := ExprOps.vecIndexAt hn1
    have hbv : b = (absNIdx ns.val[i.val] == absNIdx n) := PB.nidx_eq2_spec _ _ b hb
    rw [List.drop_eq_getElem_cons hlt, List.any_cons, ← hbv]
    cases b with
    | false =>
      rw [ite_eq_right (by simp)] at h
      obtain ⟨i2, hi2, h⟩ := ConRon.Refine.bind_eq_ok_iff.mp h
      have hi2v : i2.val = i.val + 1 := (ConRon.Refine.Nat.uadd_val hi2)
      rw [Bool.false_or, ih i2 o (by omega) h, hi2v]
    | true =>
      rw [ite_eq_left (by simp), Result.ok.injEq] at h
      rw [← h, Bool.true_or]

@[lockstep] theorem nidx_vec_contains_spec (ns : alloc.vec.Vec arena.handle.NIdx)
    (n : arena.handle.NIdx) :
    LSP (arena.env.nidx_vec_contains ns n)
      (fun o => o = (absNIdxList ns).contains (absNIdx n)) := by
  intro o h
  rw [arena.env.nidx_vec_contains] at h
  rw [nidx_vec_contains_from_any ns n _ 0#usize o rfl h]
  simp [absNIdxList, List.any_eq]

attribute [lockstep_inline] arena.core.reduce_nat_succ arena.core.reduce_nat_bin

section

set_option maxHeartbeats 4000000 in
/-- **`arena::core::reduce_nat` ⊑ `Arena.reduceNat`** — the headline of region B. -/
@[lockstep] theorem reduce_nat_ls {f : Nat} (hk : KnotRel f)
    {pers st mode eager lane fu fe lfe spd depth e lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st)
    (hctx : CoreCtx pers fe lfe) (hf : absU fu = f) :
    LS pers (fun a b => b = Option.map absEIdx a)
      (arena.core.reduce_nat pers st mode eager lane fu fe spd depth e) lst
      (reduceNat (laneKnot (ConRon.Refine.absMode mode) eager lfe lane f) lfe spd
        (absU depth) (absEIdx e)) := by
  rw [arena.core.reduce_nat, reduceNat, hctx.natLit]
  lockstep

end

/-! ## The recursor-name reservation (task #105, con-leche's GENREC) -/

attribute [lockstep_inline] arena.core.lit_guard_names_bytes arena.core.reserved_rec_rest

/-- `byte_op_names` ⊑ `byteOpNames`: the three certified byte array operations' names,
off the pin table. -/
@[lockstep] theorem byte_op_names_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = absNIdxList a) (arena.core.byte_op_names st) st lst
      byteOpNames := by
  apply LSR.of_LS
  rw [arena.core.byte_op_names, byteOpNames]
  lockstep_core

/-- `lit_guard_names` ⊑ `litGuardNames`: the ten literal-guard names, off the
pin table. -/
@[lockstep] theorem lit_guard_names_ls {pers st lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = absNIdxList a) (arena.core.lit_guard_names st) st lst
      litGuardNames := by
  apply LSR.of_LS
  rw [arena.core.lit_guard_names, litGuardNames]
  lockstep_core

/-- `reserved_rec_bool` ⊑ `reservedRecBool`: `Bool` and its two constructors,
off the pin table. -/
@[lockstep] theorem reserved_rec_bool_ls {pers st n lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LSR pers (fun a b => b = a) (arena.core.reserved_rec_bool st n) st lst
      (reservedRecBool (absNIdx n)) := by
  apply LSR.of_LS
  rw [arena.core.reserved_rec_bool, reservedRecBool]
  lockstep_core

/-- `reserved_rec_name` ⊑ `reservedRecName`: the cited `||` chain over the
four reserved lists and the `Bool` tail. -/
@[lockstep] theorem reserved_rec_name_ls {pers st n lst}
    (hrel : AStateRel₀ pers st lst) (hinv : AStateInv pers st) :
    LS pers (fun a b => b = a) (arena.core.reserved_rec_name st n) lst
      (reservedRecName (absNIdx n)) := by
  rw [arena.core.reserved_rec_name, reservedRecName]
  lockstep_core

/-! ## Axiom census -/

/-- info: 'ConRon.Refine2.Lockstep.reduce_nat_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reduce_nat_ls


/-- info: 'ConRon.Refine2.Lockstep.str_lit_of_list_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms str_lit_of_list_ls

/-- info: 'ConRon.Refine2.Lockstep.lit_to_ctor_if_nat_ls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms lit_to_ctor_if_nat_ls

end ConRon.Refine2.Lockstep

/-! The region's `lockstep_simp` rules, registered `scoped` (task #97-P5-Core
round 5): active under `open scoped ConRon.Refine2.Lockstep.CoreLSReg` only, so that they
stay out of the other tiers' `lockstep` runs (the Checker lane imports the
knot since task #97-T2-LOCKSTEP lane Checker DeclCheck). -/
namespace ConRon.Refine2.Lockstep.CoreLSReg
open Aeneas Aeneas.Std Result
open ConRon.Generated
open ConRon.Arena ConRon.Refine2
attribute [scoped lockstep_simp] absNIdxList
end ConRon.Refine2.Lockstep.CoreLSReg
