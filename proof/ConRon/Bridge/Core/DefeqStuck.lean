/-
# `ConRon.Bridge.Core.DefeqStuck` — the stuck fallbacks: recursor η, structure η, unit-like types
-/
module

public import ConRon.Bridge.Core.Defeq

public section

namespace ConRon.Bridge.Core

set_option autoImplicit false

open ConLeche ConRon.Arena ConRon.Bridge

variable {env : Env} {fe : IFEnv} {s : AState} {cs : Cached.CState} {r : CoreFnsA}
  {rc : Cached.CoreFnsC} {mode : CheckMode}

/-! ## The gates, off the stored records -/

@[sim] theorem etaCtorShape_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') : Sim env fe EqV s cs (Arena.etaCtorShape fe a)
      (pure (Cached.etaCtorShapeC (mkFEnv env) a')) := by
  unfold Arena.etaCtorShape Cached.etaCtorShapeC; sim

@[sim] theorem etaCtorPartial_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') : Sim env fe (OptRel EqV) s cs (Arena.etaCtorPartial fe a)
      (pure (Cached.etaCtorPartialC (mkFEnv env) a')) := by
  unfold Arena.etaCtorPartial Cached.etaCtorPartialC Arena.etaCtorPartialFam; sim

@[simrel] theorem recMajorEta_rel (hs : CRel env fe s cs) {rs : List IRecRule} {rs' : List RecRule}
    (h : ListRel DenRule s.store rs rs') :
    EqV s.store (Arena.recMajorEta fe rs) (ConLeche.recMajorEta env.find? rs') := by
  unfold Arena.recMajorEta ConLeche.recMajorEta; sorry

@[sim] theorem recEtaPartial_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') : Sim env fe (OptRel EqV) s cs (Arena.recEtaPartial fe a)
      (pure (Cached.recEtaPartialC (mkFEnv env) a')) := by
  unfold Arena.recEtaPartial Cached.recEtaPartialC; sim

/-! ## Structure η -/

@[sim] theorem etaProjs_sim (hs : CRel env fe s cs) {T : NIdx} {T' : ConLeche.Name}
    (hT : DenN s.store T T') {b : EIdx} {b' : Expr} (hb : DenE s.store b b') (n : Nat) :
    Sim env fe (ListRel DenE) s cs (Arena.etaProjs T b n)
      (pure ((List.range n).map fun i => .proj T' i b')) := by
  rw [List.range_eq_range']; exact projNodesGo_sim n hs hT hb

@[sim] theorem structEtaCertWith_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b w : EIdx} {a' b' w' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b')
    (hw : DenE s.store w w') : Sim env fe EqV s cs (Arena.structEtaCertWith r fe d a b w)
      (Cached.structEtaCertWithI (mkFEnv env) rc d a' b' w') := by
  unfold Arena.structEtaCertWith Cached.structEtaCertWithI; sim

@[sim] theorem structEtaFullAt_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b')
    (h : Cached.etaCtorShapeC (mkFEnv env) a' = true) :
    Sim env fe EqV s cs (Arena.structEtaFullAt r fe d a b)
      (Cached.structEtaFullI (mkFEnv env) rc d a' b') := by
  unfold Arena.structEtaFullAt Cached.structEtaFullI; sim

@[sim] theorem structEtaExpand_sim (K : KnotRel env fe r rc) (n : Nat) :
    ∀ {d : Nat} {a b t : EIdx} {a' b' t' : Expr} {s cs}, CRel env fe s cs → DenE s.store a a' →
      DenE s.store b b' → DenE s.store t t' →
      Sim env fe EqV s cs (Arena.structEtaExpand r fe n d a b t)
        (Cached.structEtaExpandI (mkFEnv env) rc n d a' b' t') := by
  induction n with
  | zero =>
    intro d a b t a' b' t' s cs hs ha hb ht
    unfold Arena.structEtaExpand Cached.structEtaExpandI Arena.structEtaFull; sorry
  | succ n ih =>
    intro d a b t a' b' t' s cs hs ha hb ht
    unfold Arena.structEtaExpand Cached.structEtaExpandI; sim

@[sim] theorem structEtaCert_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.structEtaCert r fe d a b)
      (Cached.structEtaCertI (mkFEnv env) rc d a' b') := by
  unfold Arena.structEtaCert Cached.structEtaCertI Arena.structEtaCertPartial; sim

/-! ## Unit-like types -/

@[sim] theorem unitLikeShape_sim (hs : CRel env fe s cs) {a : EIdx} {a' : Expr}
    (ha : DenE s.store a a') :
    Sim env fe (OptRel fun st p p' => DenE st p.1 p'.1 ∧ p.2 = p'.2) s cs (Arena.unitLikeShape fe a)
      (pure (Cached.unitLikeShapeF (mkFEnv env) a')) := by
  unfold Arena.unitLikeShape Cached.unitLikeShapeF Arena.unitLikeShapeAt; sim

@[sim] theorem unitLikeFields_sim (K : KnotRel env fe r rc) {ul : Nat → EIdx → AM Bool}
    {ul' : Nat → Expr → Cached.CheckCM Bool}
    (hul : ∀ {s cs i e} (d : Nat), CRel env fe s cs → DenE s.store i e →
      Sim env fe EqV s cs (ul d i) (ul' d e)) (n : Nat) :
    ∀ {d : Nat} {t : EIdx} {t' : Expr} {s cs}, CRel env fe s cs → DenE s.store t t' →
      Sim env fe EqV s cs (Arena.unitLikeFields r ul n d t)
        (Cached.unitLikeFieldsI rc ul' n d t') := by
  induction n with
  | zero => intros; unfold Arena.unitLikeFields Cached.unitLikeFieldsI; sim
  | succ n ih => intro d t t' s cs hs ht; unfold Arena.unitLikeFields Cached.unitLikeFieldsI; sim

@[sim] theorem unitLikeLoop_sim (K : KnotRel env fe r rc) (n : Nat) :
    ∀ {d : Nat} {t : EIdx} {t' : Expr} {s cs}, CRel env fe s cs → DenE s.store t t' →
      Sim env fe EqV s cs (Arena.unitLikeLoop r fe n d t)
        (Cached.unitLikeLoopI (mkFEnv env) rc n d t') := by
  induction n with
  | zero => intros; unfold Arena.unitLikeLoop Cached.unitLikeLoopI; sim
  | succ n ih =>
    intro d t t' s cs hs ht
    have hf := fun {n d t t' s cs} => @unitLikeFields_sim env fe r rc K _ _ (fun d => @ih d _ _ _ _) n d t t' s cs
    unfold Arena.unitLikeLoop Cached.unitLikeLoopI Arena.unitLikeStruct Cached.unitLikeStructI; sim

@[sim] theorem structUnitCert_sim (K : KnotRel env fe r rc) (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.structUnitCert r fe d a b)
      (Cached.structUnitCertI (mkFEnv env) rc d a' b') := by
  unfold Arena.structUnitCert Cached.structUnitCertI; sim

/-! ## Recursor η -/

@[sim] theorem iotaRecSpine_sim (hR : RulesOK env) (K : KnotRel env fe r rc)
    (hs : CRel env fe s cs) (d : Nat) {a : EIdx} {a' : Expr} (ha : DenE s.store a a') :
    Sim env fe (OptRel DenE) s cs (Arena.iotaRecSpine mode r fe d a)
      (Cached.iotaRecAtI mode (mkFEnv env) rc d a') := by
  unfold Arena.iotaRecSpine Cached.iotaRecAtI Arena.whnfAppIota; sim

@[sim] theorem recEtaTele_sim (hR : RulesOK env) (K : KnotRel env fe r rc) (n : Nat) :
    ∀ {d : Nat} {f t : EIdx} {f' t' : Expr} {s cs}, CRel env fe s cs → DenE s.store f f' →
      DenE s.store t t' →
      Sim env fe (OptRel DenE) s cs (Arena.recEtaTele mode r fe n d f t)
        (Cached.recEtaTeleI mode (mkFEnv env) rc n d f' t') := by
  induction n with
  | zero => intros; unfold Arena.recEtaTele Cached.recEtaTeleI; sim
  | succ n ih => intros; unfold Arena.recEtaTele Cached.recEtaTeleI; sim

@[sim] theorem recEtaCert_sim (hR : RulesOK env) (K : KnotRel env fe r rc)
    (hs : CRel env fe s cs) (d : Nat)
    {a b : EIdx} {a' b' : Expr} (ha : DenE s.store a a') (hb : DenE s.store b b') :
    Sim env fe EqV s cs (Arena.recEtaCert mode r fe d a b)
      (Cached.recEtaCertI mode (mkFEnv env) rc d a' b') := by
  unfold Arena.recEtaCert Cached.recEtaCertI; sim

theorem stuckIrrel_sim (hR : RulesOK env) (K : KnotRel env fe r rc) : StuckRel mode env fe r rc := by
  intro s cs a b a' b' d hs ha hb
  unfold Arena.stuckIrrel Cached.stuckIrrelI; sim

end ConRon.Bridge.Core
