/-
# `ConRon.Bridge.Core.Nat` — literal acceleration, `reduceNat`
-/
module

public import ConRon.Bridge.Core.Proj
public import ConRon.Bridge.Core.Walks.Nat
import ConRon.Bridge.Specs
public import ConLeche.Verify.Cached.DiscC1

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

@[sim] theorem amaxNatSizeM_rd {s : AState} : Rd s Arena.maxNatSizeM (fun n => n = s.pins.maxNatSize) := by
  intro r s' h; cases h; exact ⟨rfl, rfl⟩

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC}

@[sim_simp] theorem whnfArgI_full (d : Nat) (e : Expr) :
    Cached.whnfArgI (mkFEnv env) rc .full d e = rc.whnf d e := rfl
attribute [sim_simp] Cached.nameIsC_eq

@[sim] theorem rawNatLit?_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') : Sim env fe (OptRel EqV) s cs (Arena.rawNatLit? a)
      (pure (Cached.rawNatLitC? a')) := by
  unfold Arena.rawNatLit? Cached.rawNatLitC?; sim

@[sim] theorem rawByteLit?_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') : Sim env fe (OptRel EqV) s cs (Arena.rawByteLit? a)
      (pure (ConLeche.rawByteLit? a')) := by
  intro o s' hr
  obtain ⟨rfl, rfl⟩ := run_of_triple (rawByteLit?_spec s a a' hs.checkOK ha) hr
  refine ⟨_, cs, rfl, ?_, hs, .refl _⟩
  cases ConLeche.rawByteLit? a' with
  | none => exact .none
  | some b => exact .some rfl

@[sim] theorem boolTrueName_rd (hs : CRel env fe s cs) :
    Rd s Arena.boolTrueName (fun r => DenN s.store r ConLeche.boolTrueName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl
@[sim] theorem boolFalseName_rd (hs : CRel env fe s cs) :
    Rd s Arena.boolFalseName (fun r => DenN s.store r ConLeche.boolFalseName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl
@[sim] theorem byteArraySizeName_rd (hs : CRel env fe s cs) :
    Rd s Arena.byteArraySizeName (fun r => DenN s.store r ConLeche.byteArraySizeName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl
@[sim] theorem byteArrayGetAsNatName_rd (hs : CRel env fe s cs) :
    Rd s Arena.byteArrayGetAsNatName (fun r => DenN s.store r ConLeche.byteArrayGetAsNatName) :=
  .of_triple (pinAt_spec s _ hs.pins) fun _ h => h _ rfl

@[sim_simp] theorem natCountMax_eq : Cached.natCountMax = 4294967295 := rfl
@[sim_simp] theorem shiftRight_three (b : Nat) : b.shiftRight 3 = b / 8 := Nat.shiftRight_eq_div_pow b 3
@[sim_simp] theorem natSizeBytes_eq (n : Nat) : Arena.natSizeBytes n = Cached.natSizeBytes n := rfl

@[sim_simp] theorem litNatSized_eq (n : Nat) : Arena.litNatSized n = (do
    if ← Arena.natSizeRefused n then
      Arena.fail (.invalid "the kernel refused a `Nat` numeral because its size exceeds the maximum; raise it with --max-nat-size")
    else do
      let x ← internE (.lit (.natVal n))
      pure (some x)) := rfl

/-- con-leche: none — the operations of the two sides. -/
@[sim] theorem natBinOpOfName?_sim (hs : CRel env fe s cs) {c : NIdx} {c' : ConLeche.Name}
    (hc : DenN s.store c c') :
    Sim env fe (OptRel fun _ op op' => op' = natBinOpSpec op) s cs (Arena.natBinOpOfName? c)
      (pure (Cached.NatBinOp.ofName? c')) := by
  intro o s' hr
  obtain ⟨rfl, h⟩ := run_of_triple (natBinOpOfName?_spec s c c' hs.checkOK hc) hr
  refine ⟨_, cs, rfl, ?_, hs, .refl _⟩
  rw [← h]
  cases o with
  | none => exact .none
  | some op => exact .some rfl

/-- con-leche: ConLeche/Cached/CoreC.lean:592-602 reduceNatI — the refusals and the result. -/
theorem natBinOpResult_sim (hs : CRel env fe s cs) (op : Arena.NatBinOp) (a b : Nat) :
    Sim env fe (OptRel DenE) s cs (Arena.natBinOpResult op a b)
      (match Cached.natOpRefusal s.pins.maxNatSize (natBinOpSpec op) a b with
        | some err => throw err
        | none => if Cached.natResultRefused s.pins.maxNatSize (natBinOpSpec op)
              ((natBinOpSpec op).result a b) then do
                let _ ← (throw Cached.natNumeralTooBig : Cached.CheckCM PUnit)
                pure (some ((natBinOpSpec op).result a b))
            else pure (some ((natBinOpSpec op).result a b))) := by
  cases op <;> unfold Arena.natBinOpResult natBinOpSpec Cached.natOpRefusal Cached.natResultRefused
    Cached.NatBinOp.result <;> dsimp only
  case pow => unfold Arena.powGuard Arena.powRefused; sim
  case shiftLeft => unfold Arena.shiftLeftGuard Arena.shiftLeftRefused; sim
  all_goals sim

@[sim_simp] theorem byteGetAsNat_eq' (b : ByteArray) (i : Nat) :
    Arena.byteGetAsNat b i = ConLeche.byteGetAsNat b i := rfl

theorem reduceNat_sim (K : KnotRel env fe r rc) : NatRel env fe r rc := by
  intro s cs i e d hs hi
  unfold Arena.reduceNat Cached.reduceNatI Arena.reduceNatByteSize Arena.reduceNatByteGet
  rw [← show fe.natLit = _ from natLit_rel hs, ← show fe.byteLitStoredBy = _ from byteLit_rel hs]
  sim
  exact natBinOpResult_sim ‹_› _ _ _

end ConRon.Bridge.Core
