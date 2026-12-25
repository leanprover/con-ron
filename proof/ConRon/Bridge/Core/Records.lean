/-
# `ConRon.Bridge.Core.Records` — the entry points of the two cores, belonging together

`KnotRel` is what the proof of a body assumes about the record it calls: each entry point of the
twin runs in step with con-leche's.  `KnotAt` is the part an inference body uses, at one of its two
grades.
-/
module

public import ConRon.Bridge.Core.Sim.Steps

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

/-- con-leche: ConLeche/Cached/CoreOrderC.lean CoreFnsC — the entry points in step. -/
structure KnotRel (env : Env) (fe : IFEnv) (r : CoreFnsA) (rc : Cached.CoreFnsC) : Prop where
  whnfCore : ∀ {s cs i e} {cheap : Bool} {at' : Cached.CoreAt} (d : Nat), at'.isCheap = cheap →
    at'.inLoops = false → CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.whnfCore cheap d i) (rc.whnfCore at' d e)
  whnf : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.whnf d i) (rc.whnf d e)
  whnfCoreIn : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.whnfCoreIn d i) (rc.whnfCore .loops d e)
  whnfIn : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.whnfIn d i) (rc.whnfIn d e)
  whnfRule : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.whnfRule d i) (rc.whnfRule d e)
  infer : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.infer d i) (rc.infer false d e)
  inferIO : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.inferIO d i) (rc.infer true d e)
  defeq : ∀ {s cs i e j f} (d : Nat), CRel env fe s cs → DenE s.store i e → DenE s.store j f →
    Sim env fe EqV s cs (r.defeq d i j) (rc.defeq d e f)
  defeqE : ∀ {s cs i e j f} (d : Nat), CRel env fe s cs → DenE s.store i e → DenE s.store j f →
    Sim env fe EqV s cs (r.defeqE d i j) (rc.defeqE d e f)

attribute [sim] KnotRel.whnfCore KnotRel.whnf KnotRel.whnfCoreIn KnotRel.whnfIn KnotRel.whnfRule
  KnotRel.infer KnotRel.inferIO KnotRel.defeq
  KnotRel.defeqE

/-- con-leche: none — the entry points an inference body uses, at the grade `io`. -/
structure KnotAt (env : Env) (fe : IFEnv) (io : Bool) (r : CoreFnsA) (rc : Cached.CoreFnsC) :
    Prop where
  whnf : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.whnf d i) (rc.whnf d e)
  infer : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.infer d i) (rc.infer io d e)
  inferIO : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
    Sim env fe DenE s cs (r.inferIO d i) (rc.infer true d e)
  defeq : ∀ {s cs i e j f} (d : Nat), CRel env fe s cs → DenE s.store i e → DenE s.store j f →
    Sim env fe EqV s cs (r.defeq d i j) (rc.defeq d e f)
  defeqE : ∀ {s cs i e j f} (d : Nat), CRel env fe s cs → DenE s.store i e → DenE s.store j f →
    Sim env fe EqV s cs (r.defeqE d i j) (rc.defeqE d e f)

attribute [sim] KnotAt.whnf KnotAt.infer KnotAt.inferIO KnotAt.defeq KnotAt.defeqE

variable {env : Env} {fe : IFEnv} {r : CoreFnsA} {rc : Cached.CoreFnsC}

theorem KnotRel.atFull (K : KnotRel env fe r rc) : KnotAt env fe false r rc :=
  ⟨K.whnf, K.infer, K.inferIO, K.defeq, K.defeqE⟩

theorem KnotRel.atIO (K : KnotRel env fe r rc) : KnotAt env fe true (CoreFnsA.ioView r) rc :=
  ⟨K.whnf, K.inferIO, K.inferIO, K.defeq, K.defeqE⟩

end ConRon.Bridge.Core
