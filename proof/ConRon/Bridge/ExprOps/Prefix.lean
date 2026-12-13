/-
# `ConRon.Bridge.ExprOps.Prefix` — Theorem 1 for the ι hypotheses' prefix walks

con-leche task #670 (`Cached/ExprOpsC.lean`'s `dropArgs`, `prefixNodeB`,
`foldPrefixP`/`foldPrefixXP`/`foldPrefixC`): the three twins of
`Arena/ExprOps.lean` an ι step uses to reuse the redex's prefix node.

* `dropArgs` — a spine with its last `k` arguments dropped; read-only,
  structural on `k`, `lamBody`'s shape (`ExprOps/Spine.lean`).
* `prefixNodeB` — is a node the prefix node `r.{us} #(k + m - 1) … #k`?
  Read-only, structural on `m`; the head's name and levels compared by handle,
  which is the denotations' comparison at a well-formed store
  (`denoteN_beqS`, `beq_of_denoteLs`).
* `foldPrefixGo`/`foldPrefixFast` — the memoized fold, `liftLooseBVars`'
  shape (`ExprOps/Subst.lean` §J) over the same table (`liftC`): its pure
  function is con-leche's `Expr.foldPrefixP`, whose own cutoff is licensed by
  `foldPrefixP_cut` and `bvarB_eq`, and whose clauses past the cutoff hold
  without it (`foldPrefixP_app_pos`, …).
-/
module

import ConRon.Bridge.Specs
import ConRon.Bridge.ExprOps.Spine
import ConRon.Bridge.ExprOps.Subst
public import ConRon.Bridge.Grind
import ConRon.Bridge.GrindAttr
public import ConRon.Arena.ExprOps
public import ConLeche.Cached.ExprOpsC
import ConLeche.Verify.Cached.OpsC

public section

namespace ConRon.Bridge.ExprOps

set_option autoImplicit false
set_option experimental.vcgen true
set_option maxHeartbeats 4000000

open ConLeche ConRon.Arena ConRon.Bridge Std.WP
open scoped Lean.Order

/-! ## 1. `dropArgs` -/

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:39-41 dropArgs — the zero
clause. -/
theorem dropArgs_zero_eq (e : Expr) : Expr.dropArgs 0 e = e := by
  cases e <;> rfl

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:39-41 dropArgs — the successor
clause as ONE equation over the tag and the function projection. -/
theorem dropArgs_succ_eq (k : Nat) (e : Expr) :
    Expr.dropArgs (k + 1) e = if exprTag e = ETag.app then
      Expr.dropArgs k (exprFn e) else e := by
  cases e <;> simp [Expr.dropArgs, exprTag, exprFn, ETag.forallE,
    ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.letE, ETag.lit,
    ETag.proj]

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:39-41 dropArgs — **THEOREM 1**
for `dropArgs`: the spine with its last `k` arguments dropped.  Structural on
`k`, read-only. -/
theorem dropArgs_spec : ∀ (k : Nat) (s₀ : AState) (h : EIdx),
    StateOK s₀ → (denoteE s₀.store h).isSome = true →
    ⦃fun s => s = s₀⦄ dropArgs k h
    ⦃fun r s' => s' = s₀ ∧ RelE (Expr.dropArgs k) s₀.store h s₀.store r; ⊤⦄ := by
  intro k
  induction k with
  | zero =>
    intro s₀ h hok hden
    sym only [bridge_grind, dropArgs_zero_eq] => vcgen [dropArgs] <;> finish
  | succ k ih =>
    intro s₀ h hok hden
    sym only [bridge_grind, dropArgs_succ_eq] => vcgen [dropArgs, ih] <;> finish

/-! ## 2. `prefixNodeB` -/

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1127-1130 prefixNodeB — the
zero clause over the tag and the constant's projections. -/
theorem prefixNodeB_zero_eq (r : ConLeche.Name) (us : List Level) (k : Nat) (e : Expr) :
    Expr.prefixNodeB r us 0 k e =
      (exprTag e == ETag.const && (exprConstName e == r && exprConstLevels e == us)) := by
  cases e <;> simp [Expr.prefixNodeB, exprTag, exprConstName, exprConstLevels, ETag.forallE,
    ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.letE, ETag.lit,
    ETag.proj]

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1127-1130 prefixNodeB — the
successor clause over the tags and the application's projections. -/
theorem prefixNodeB_succ_eq (r : ConLeche.Name) (us : List Level) (m k : Nat) (e : Expr) :
    Expr.prefixNodeB r us (m + 1) k e =
      (exprTag e == ETag.app && (exprTag (exprArg e) == ETag.bvar &&
        (exprBVar (exprArg e) == k && Expr.prefixNodeB r us m (k + 1) (exprFn e)))) := by
  cases e with
  | app f a =>
    cases a <;> simp [Expr.prefixNodeB, exprTag, exprArg, exprFn, exprBVar, ETag.forallE,
      ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.letE, ETag.lit,
      ETag.proj]
  | _ => simp [Expr.prefixNodeB, exprTag, ETag.forallE,
      ETag.bvar, ETag.fvar, ETag.sort, ETag.const, ETag.app, ETag.lam, ETag.letE, ETag.lit,
      ETag.proj]

/-- con-leche: none — two denoting name handles compare as their names
(`denoteN_beqS`), keyed by the handle comparison. -/
theorem nidx_beq_denote {st : EStore} (hwf : StoreWF st) {a b : NIdx}
    {x y : ConLeche.Name} (ha : denoteN st.ns a = some x) (hb : denoteN st.ns b = some y) :
    (a == b) = (x == y) :=
  denoteN_beqS hwf ha hb

/-- con-leche: none — two denoting level-list handles compare as their lists
(`beq_of_denoteLs`). -/
theorem lsidx_beq_denote {st : EStore} (hwf : StoreWF st) {a b : LsIdx}
    {x y : List Level} (ha : denoteLs st.lss a = some x) (hb : denoteLs st.lss b = some y) :
    (a == b) = (x == y) := by
  obtain ⟨rk, hrk⟩ := hwf
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  constructor
  · rintro rfl; rw [ha] at hb; exact Option.some.inj hb
  · rintro rfl; exact denoteLs_inj hrk.lss ha hb

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1127-1130 prefixNodeB —
**THEOREM 1** for `prefixNodeB`, at the head's denoted name `rn` and levels
`ls`.  Structural on `m`, read-only. -/
theorem prefixNodeB_spec (r : NIdx) (us : LsIdx) (rn : ConLeche.Name) (ls : List Level) :
    ∀ (m k : Nat) (s₀ : AState) (h : EIdx),
    StateOK s₀ → denoteN s₀.store.ns r = some rn → denoteLs s₀.store.lss us = some ls →
    (denoteE s₀.store h).isSome = true →
    ⦃fun s => s = s₀⦄ prefixNodeB r us m k h
    ⦃fun b s' => s' = s₀ ∧ RelV (Expr.prefixNodeB rn ls m k) s₀.store h b; ⊤⦄ := by
  intro m
  induction m with
  | zero =>
    intro k s₀ h hok hr hus hden
    sym only [bridge_grind, prefixNodeB_zero_eq, nidx_beq_denote hok.wf,
        lsidx_beq_denote hok.wf] =>
      vcgen [prefixNodeB] <;> finish
  | succ m ih =>
    intro k s₀ h hok hr hus hden
    sym only [bridge_grind, prefixNodeB_succ_eq, nidx_beq_denote hok.wf,
        lsidx_beq_denote hok.wf] =>
      vcgen [prefixNodeB, ih] <;> finish


/-! ## 3. `foldPrefixGo` and `foldPrefixFast`

con-leche's `foldPrefixP` carries its own cutoff (`e.bvarB ≤ k`, the node is
its own fold); past it, each clause holds unconditionally, because a node
inside the cutoff has children inside it and is no prefix node (whose last
argument is `#k`).  So the walk's arms meet one equation per constructor, as
`liftLooseBVars`' do, and the cutoff the twin reads off the derived word is
`foldPrefixP_self`. -/

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1148-1150 foldPrefixP_cut — the
cutoff at the denotation's `bvarBound` (`bvarB_eq`). -/
theorem foldPrefixP_self {r : ConLeche.Name} {us : List Level} {rP : Nat} {e : Expr} {k : Nat}
    (h : e.bvarBound ≤ k) : Expr.foldPrefixP r us rP e k = e :=
  Expr.foldPrefixP_cut (by rw [Expr.bvarB_eq]; exact h)
grind_pattern [bridge_grind] foldPrefixP_self => Expr.bvarBound e, Expr.foldPrefixP r us rP e k

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1127-1130 prefixNodeB — a prefix
node of at least one argument has the variable `k` loose. -/
theorem prefixNodeB_bound {r : ConLeche.Name} {us : List Level} {m k : Nat} {e : Expr}
    (h : Expr.prefixNodeB r us (m + 1) k e = true) : k < e.bvarBound := by
  rw [Expr.prefixNodeB_eq h, Expr.prefixNode, Expr.bvarBound, Expr.bvarBound]
  omega

theorem foldPrefixP_unfold (r : ConLeche.Name) (us : List Level) (rP : Nat) (e : Expr) (k : Nat) :
    Expr.foldPrefixP r us rP e k = if e.bvarBound ≤ k then e else
      match e with
      | .bvar .. | .fvar .. | .sort .. | .const .. | .lit .. => e
      | .app f a =>
        if Expr.prefixNodeB r us rP k (.app f a) then .bvar (k + rP)
        else .app (Expr.foldPrefixP r us rP f k) (Expr.foldPrefixP r us rP a k)
      | .lam ty body => .lam (Expr.foldPrefixP r us rP ty k) (Expr.foldPrefixP r us rP body (k + 1))
      | .forallE ty body =>
        .forallE (Expr.foldPrefixP r us rP ty k) (Expr.foldPrefixP r us rP body (k + 1))
      | .letE ty val body =>
        .letE (Expr.foldPrefixP r us rP ty k) (Expr.foldPrefixP r us rP val k)
          (Expr.foldPrefixP r us rP body (k + 1))
      | .proj sn i sub => .proj sn i (Expr.foldPrefixP r us rP sub k) := by
  rw [Expr.foldPrefixP.eq_def, Expr.bvarB_eq]
  rcases e <;> simp

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1133-1146 foldPrefixP — a leaf is
its own fold. -/
theorem foldPrefixP_bvar (r : ConLeche.Name) (us : List Level) (rP i k : Nat) :
    Expr.foldPrefixP r us rP (.bvar i) k = .bvar i := by
  rw [foldPrefixP_unfold]; split <;> rfl

theorem foldPrefixP_fvar (r : ConLeche.Name) (us : List Level) (rP i : Nat) (t : Expr) (k : Nat) :
    Expr.foldPrefixP r us rP (.fvar i t) k = .fvar i t := by
  rw [foldPrefixP_unfold]; split <;> rfl

theorem foldPrefixP_sort (r : ConLeche.Name) (us : List Level) (rP : Nat) (u : Level) (k : Nat) :
    Expr.foldPrefixP r us rP (.sort u) k = .sort u := by
  rw [foldPrefixP_unfold]; split <;> rfl

theorem foldPrefixP_const (r : ConLeche.Name) (us : List Level) (rP : Nat) (n : ConLeche.Name)
    (vs : List Level) (k : Nat) :
    Expr.foldPrefixP r us rP (.const n vs) k = .const n vs := by
  rw [foldPrefixP_unfold]; split <;> rfl

theorem foldPrefixP_lit (r : ConLeche.Name) (us : List Level) (rP : Nat) (l : Literal) (k : Nat) :
    Expr.foldPrefixP r us rP (.lit l) k = .lit l := by
  rw [foldPrefixP_unfold]; split <;> rfl

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1133-1146 foldPrefixP — a prefix
node folds to the variable bound outside the prefix. -/
theorem foldPrefixP_app_pos {r : ConLeche.Name} {us : List Level} {rP : Nat} {f a : Expr} {k : Nat}
    (h : Expr.prefixNodeB r us rP k (.app f a) = true) :
    Expr.foldPrefixP r us rP (.app f a) k = .bvar (k + rP) := by
  rw [foldPrefixP_unfold]
  cases rP with
  | zero => simp [Expr.prefixNodeB] at h
  | succ m =>
    have hb := prefixNodeB_bound h
    simp only [show ¬ (Expr.app f a).bvarBound ≤ k by omega, ↓reduceIte, h]

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1133-1146 foldPrefixP — any
other application folds its two children. -/
theorem foldPrefixP_app_neg {r : ConLeche.Name} {us : List Level} {rP : Nat} {f a : Expr} {k : Nat}
    (h : Expr.prefixNodeB r us rP k (.app f a) = false) :
    Expr.foldPrefixP r us rP (.app f a) k =
      .app (Expr.foldPrefixP r us rP f k) (Expr.foldPrefixP r us rP a k) := by
  rw [foldPrefixP_unfold]
  split
  · rename_i hb
    simp only [Expr.bvarBound, Nat.max_le] at hb
    rw [foldPrefixP_self hb.1, foldPrefixP_self hb.2]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]

theorem foldPrefixP_lam (r : ConLeche.Name) (us : List Level) (rP : Nat) (t b : Expr) (k : Nat) :
    Expr.foldPrefixP r us rP (.lam t b) k =
      .lam (Expr.foldPrefixP r us rP t k) (Expr.foldPrefixP r us rP b (k + 1)) := by
  rw [foldPrefixP_unfold]
  split
  · rename_i hb
    simp only [Expr.bvarBound, Nat.max_le] at hb
    rw [foldPrefixP_self hb.1, foldPrefixP_self (by omega : b.bvarBound ≤ k + 1)]
  · rfl

theorem foldPrefixP_forallE (r : ConLeche.Name) (us : List Level) (rP : Nat) (t b : Expr) (k : Nat) :
    Expr.foldPrefixP r us rP (.forallE t b) k =
      .forallE (Expr.foldPrefixP r us rP t k) (Expr.foldPrefixP r us rP b (k + 1)) := by
  rw [foldPrefixP_unfold]
  split
  · rename_i hb
    simp only [Expr.bvarBound, Nat.max_le] at hb
    rw [foldPrefixP_self hb.1, foldPrefixP_self (by omega : b.bvarBound ≤ k + 1)]
  · rfl

theorem foldPrefixP_letE (r : ConLeche.Name) (us : List Level) (rP : Nat) (t v b : Expr) (k : Nat) :
    Expr.foldPrefixP r us rP (.letE t v b) k =
      .letE (Expr.foldPrefixP r us rP t k) (Expr.foldPrefixP r us rP v k)
        (Expr.foldPrefixP r us rP b (k + 1)) := by
  rw [foldPrefixP_unfold]
  split
  · rename_i hb
    simp only [Expr.bvarBound, Nat.max_le] at hb
    rw [foldPrefixP_self hb.1.1, foldPrefixP_self hb.1.2,
      foldPrefixP_self (by omega : b.bvarBound ≤ k + 1)]
  · rfl

theorem foldPrefixP_proj (r : ConLeche.Name) (us : List Level) (rP : Nat) (sn : ConLeche.Name)
    (i : Nat) (sub : Expr) (k : Nat) :
    Expr.foldPrefixP r us rP (.proj sn i sub) k = .proj sn i (Expr.foldPrefixP r us rP sub k) := by
  rw [foldPrefixP_unfold]
  split
  · rename_i hb
    simp only [Expr.bvarBound] at hb
    rw [foldPrefixP_self hb]
  · rfl

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1164-1195 foldPrefixXP (its memo,
`MemoXP (foldPrefixP r us rP)`), over `liftC`'s table. -/
abbrev FoldMemoA (rn : ConLeche.Name) (ls : List Level) (rP : Nat) (s : AState) : Prop :=
  MemoOK (fun k e => Expr.foldPrefixP rn ls rP e k) s.memos.liftC s.store

/-- con-leche: ConLeche/Verify/SimI.lean:250 RelE — `foldPrefixP`'s answer
relation. -/
abbrev FoldAt (rn : ConLeche.Name) (ls : List Level) (rP k : Nat) :
    EStore → EIdx → EStore → EIdx → Prop :=
  RelE (fun e => Expr.foldPrefixP rn ls rP e k)

/-- con-leche: ConLeche/Verify/SimI.lean:244 SimAt — Theorem 1's statement for
one level of `foldPrefixGo`'s recursion, `LiftSpec`'s shape at the head's
denoted name and levels. -/
structure FoldSpec (r : NIdx) (us : LsIdx) (rn : ConLeche.Name) (ls : List Level) (rP : Nat)
    (rec : EIdx → Nat → AM EIdx) : Prop where
  run : ∀ (s₁ : AState) (c : EIdx) (kk : Nat), StateOK s₁ → FoldMemoA rn ls rP s₁ →
    denoteN s₁.store.ns r = some rn → denoteLs s₁.store.lss us = some ls →
    (denoteE s₁.store c).isSome = true →
    ⦃fun s => s = s₁⦄ rec c kk
    ⦃fun x s' => StateOK s' ∧ FoldMemoA rn ls rP s' ∧ Ext s₁.store s'.store ∧
        s'.store.scratchOn = s₁.store.scratchOn ∧ s'.caches = s₁.caches ∧ s'.pins = s₁.pins ∧
        FoldAt rn ls rP kk s₁.store c s'.store x; ⊤⦄

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1133-1195 foldPrefixP/foldPrefixXP
— **THEOREM 1 for `foldPrefixGo`**, at one level of the recursion, by
induction on the fuel: `liftLooseBVarsGo_spec`'s proof, at `foldPrefixP`'s
clauses and `prefixNodeB_spec`. -/
theorem foldPrefixGo_spec (r : NIdx) (us : LsIdx) (rn : ConLeche.Name) (ls : List Level)
    (rP : Nat) : ∀ fuel, FoldSpec r us rn ls rP (foldPrefixGo r us rP fuel) := by
  intro fuel
  induction fuel with
  | zero =>
    constructor
    intro s₀ h c _ _ _ _ _
    sym only [bridge_grind] => vcgen [foldPrefixGo_zero] <;> finish
  | succ fuel ih =>
    constructor
    intro s₀ h c hok hm hr hus hden
    sym only [bridge_grind, ENodeView.tagOf, foldPrefixP_bvar, foldPrefixP_fvar, foldPrefixP_sort,
        foldPrefixP_const, foldPrefixP_lit, foldPrefixP_app_pos, foldPrefixP_app_neg,
        foldPrefixP_lam, foldPrefixP_forallE, foldPrefixP_letE, foldPrefixP_proj] =>
      vcgen [foldPrefixGo_succ, foldArmApp, foldArmLam, foldArmForallE,
        foldArmLet, foldArmProj, ih.run, prefixNodeB_spec r us rn ls,
        liftSet_specG (f := fun k e => Expr.foldPrefixP rn ls rP e k)] <;> finish

/-- con-leche: ConLeche/Cached/ExprOpsC.lean:1200-1209 foldPrefixC —
**THEOREM 1 for `foldPrefixFast`**: clear, walk, clear. -/
theorem foldPrefixFast_spec (fuel : Nat) (r : NIdx) (us : LsIdx) (rP : Nat) (e : EIdx) (k : Nat)
    (s₀ : AState) (rn : ConLeche.Name) (ls : List Level) (hok : StateOK s₀)
    (hr : denoteN s₀.store.ns r = some rn) (hus : denoteLs s₀.store.lss us = some ls)
    (hden : (denoteE s₀.store e).isSome = true) :
    ⦃fun s => s = s₀⦄ foldPrefixFast fuel r us rP e k
    ⦃fun x s' => StateOK s' ∧ Ext s₀.store s'.store ∧
        s'.store.scratchOn = s₀.store.scratchOn ∧ s'.caches = s₀.caches ∧ s'.pins = s₀.pins ∧
        s'.memos.liftC = ∅ ∧ FoldAt rn ls rP k s₀.store e s'.store x; ⊤⦄ := by
  sym only [bridge_grind] =>
    vcgen [foldPrefixFast, (foldPrefixGo_spec r us rn ls rP fuel).run] <;> finish

end ConRon.Bridge.ExprOps
