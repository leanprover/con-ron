/-
**The expression-record slot loops, exact against con-leche** (task #87,
phase 3).

`crates/con-ron-core/src/frontend/scan_scanner.rs:1608-2075` against
`ConLeche/Frontend/Scan/Scanner.lean:1060-1522`: the five slot loops that build an
`ExprRec` — `app`, the two binders, `letE`, `const` and `proj`.

## What this file gives the line scanner

Agent L (`ScanLine.lean`) consumes exactly these six, one per `scan*Expr` of
`Scan/Scanner.lean`:

    theorem scan_app_expr_refines {b : Slice Std.U8} {i : Std.Usize} {o}
        (h : frontend.scan_scanner.scan_app_expr b i = ok o) :
        ScanSim absExprRec o (scanAppExpr (absBytes b) (absPos i))

    theorem scan_lam_expr_refines {b : Slice Std.U8} {i : Std.Usize} {o}
        (h : frontend.scan_scanner.scan_lam_expr b i = ok o) :
        ScanSim absExprRec o (scanLamExpr (absBytes b) (absPos i))

    theorem scan_forall_expr_refines {b : Slice Std.U8} {i : Std.Usize} {o}
        (h : frontend.scan_scanner.scan_forall_expr b i = ok o) :
        ScanSim absExprRec o (scanForallExpr (absBytes b) (absPos i))

    theorem scan_let_expr_refines {b : Slice Std.U8} {i : Std.Usize} {o}
        (h : frontend.scan_scanner.scan_let_expr b i = ok o) :
        ScanSim absExprRec o (scanLetExpr (absBytes b) (absPos i))

    theorem scan_const_expr_refines {b : Slice Std.U8} {i : Std.Usize} {o}
        (h : frontend.scan_scanner.scan_const_expr b i = ok o) :
        ScanSim absExprRec o (scanConstExpr (absBytes b) (absPos i))

    theorem scan_proj_expr_refines {b : Slice Std.U8} {i : Std.Usize} {o}
        (h : frontend.scan_scanner.scan_proj_expr b i = ok o) :
        ScanSim absExprRec o (scanProjExpr (absBytes b) (absPos i))

Every one is proved and takes no hypothesis but the port's own `= ok`.  Each
is `<name>_of` — the same statement carrying `ScanObj`'s `KitFacts b`, and for
the two binders a `BinderInfoRefines b` — applied to `ScanObj.kitFacts` and to
this file's `binderInfoRefines`.

`scan_binder_info_refines`, which discharges the latter, is proved here rather
than in `ScanStr`: the binder loop is its only caller.  Since con-leche task
#641 the binder records keep their `name` and `binderInfo` and `letE` keeps its
`name` and `nondep`, so every slot is read into the record, and a `binderInfo`
spelled with escapes is decoded (`binder_info_of_string_refines`).

**The port's one binder loop against con-leche's two.**
`scan_binder_expr_loop(b, i, lam)` is `scanLamExprLoop` when `lam` and
`scanForallExprLoop` when not: the two Lean bodies are the same up to the
`ExprRec` constructor the closing brace builds, so the two statements above
come from *two* instances of one loop lemma and no new definition is needed
(the brief's escape hatch is not used in this file).

## The shape, once

con-leche writes the member step out inline in each of its twenty
`scan*Loop`s; the port factors it once as `scan_scanner::next_member`
(`scan_records.rs`'s module note, deviation 3).  `ScanObj`'s `memberBody` is
con-leche's inlined skeleton with the two record-specific continuations
abstracted — the closing arm `CL` and the key dispatch `DI` — and
`nextMember_step` runs the port's factored copy against it, so a loop owes
only its own `Close` and `Key` arms.  `natSlot`/`natSlot_step` do the same for
`scan_scanner::slot_nat`, the `numEnd`/`readNatAt`/`noProgress` chain every
`Nat`-valued slot writes out.  (Both were written here and moved to `ScanObj`
by the coordinator's ruling; see `ScanObj`'s "The shared object-member
step".)

What stays here is the `seen`-bitset bridges (one lemma per literal, so that
`simp only` can pick the one the key in hand uses) and `scan_binder_info`.

## `sorry` count in this file: 0

**Moved back from `RefineOld/Frontend/ScanExpr.lean` by task #97-P5-Front** (namespace
`ConRon.Refine2.Frontend`, the `#guard_msgs` strings re-spelled, nothing else).
-/
import ConRon.Refine2.Frontend.Scan.Obj

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine2.Frontend
open ConRon.Refine

open ConRon.Refine
open ConLeche.Frontend

/-! ## Plumbing -/

/-- An Aeneas `err` arm, read forwards. -/
private theorem err_val {T : Type} {offset : Std.Usize}
    {what : frontend.scan_records.ErrTag} {x : core.result.Result (T × Std.Usize)
      frontend.scan_records.ScanErr}
    (h : frontend.scan_scanner.err T offset what = ok x) : x = .Err ⟨offset, what⟩ := by
  rw [frontend.scan_scanner.err] at h
  exact (Result.ok_injective h).symm

/-- A pure value the extraction lifted into `Result`. -/
private theorem lift_val {s r : Std.U32} (h : lift s = ok r) : r = s := by
  simpa using h.symm

section Step
variable {b : Slice Std.U8}

/-! ## Plumbing, continued

`ScanObj` now carries phase 1's two measure facts (`next_member_ge`,
`next_member_lt`) and `slot_nat_prog`; only the port-side reading of
`scan_scanner::dup` is still local, because `ScanObj`'s `dup_val` reads it on
con-leche's side. -/

/-! ## The `seen` bitset, as the two sides spell it

`scan_scanner::dup(seen, bit)` is con-leche's `seen &&& bit != 0`, the closing
arm's `seen &&& m != m` is the same mask read the other way, and `seen ||| bit`
is the install.  One lemma per literal, so that `simp only` can pick the one
the key in hand uses. -/

private theorem absU32_bne (a b : Std.U32) : (absU32 a != absU32 b) = (a != b) := by
  simp only [bne, absU32_beq]

private theorem bits_abs (s n m : Std.U32) (d e : UInt32)
    (hd : d = absU32 n) (he : e = absU32 m) :
    (absU32 s &&& d != e) = ((s &&& n) != m) := by
  rw [hd, he, ← absU32_and, absU32_bne]

private theorem or_lit (s n : Std.U32) (d : UInt32) (hd : d = absU32 n) :
    absU32 s ||| d = absU32 (s ||| n) := by rw [hd, absU32_or]

private theorem dup_abs1 (s : Std.U32) :
    (absU32 s &&& 1 != 0) = ((s &&& 1#u32) != 0#u32) := bits_abs s 1#u32 0#u32 1 0 rfl rfl
private theorem dup_abs2 (s : Std.U32) :
    (absU32 s &&& 2 != 0) = ((s &&& 2#u32) != 0#u32) := bits_abs s 2#u32 0#u32 2 0 rfl rfl
private theorem dup_abs4 (s : Std.U32) :
    (absU32 s &&& 4 != 0) = ((s &&& 4#u32) != 0#u32) := bits_abs s 4#u32 0#u32 4 0 rfl rfl
private theorem dup_abs8 (s : Std.U32) :
    (absU32 s &&& 8 != 0) = ((s &&& 8#u32) != 0#u32) := bits_abs s 8#u32 0#u32 8 0 rfl rfl
private theorem dup_abs16 (s : Std.U32) :
    (absU32 s &&& 16 != 0) = ((s &&& 16#u32) != 0#u32) := bits_abs s 16#u32 0#u32 16 0 rfl rfl

private theorem mask_abs3 (s : Std.U32) :
    (absU32 s &&& 3 != 3) = ((s &&& 3#u32) != 3#u32) := bits_abs s 3#u32 3#u32 3 3 rfl rfl
private theorem mask_abs7 (s : Std.U32) :
    (absU32 s &&& 7 != 7) = ((s &&& 7#u32) != 7#u32) := bits_abs s 7#u32 7#u32 7 7 rfl rfl
private theorem mask_abs15 (s : Std.U32) :
    (absU32 s &&& 15 != 15) = ((s &&& 15#u32) != 15#u32) :=
  bits_abs s 15#u32 15#u32 15 15 rfl rfl
private theorem mask_abs27 (s : Std.U32) :
    (absU32 s &&& 27 != 27) = ((s &&& 27#u32) != 27#u32) :=
  bits_abs s 27#u32 27#u32 27 27 rfl rfl

private theorem or_abs1 (s : Std.U32) : absU32 s ||| 1 = absU32 (s ||| 1#u32) :=
  or_lit s 1#u32 1 rfl
private theorem or_abs2 (s : Std.U32) : absU32 s ||| 2 = absU32 (s ||| 2#u32) :=
  or_lit s 2#u32 2 rfl
private theorem or_abs4 (s : Std.U32) : absU32 s ||| 4 = absU32 (s ||| 4#u32) :=
  or_lit s 4#u32 4 rfl
private theorem or_abs8 (s : Std.U32) : absU32 s ||| 8 = absU32 (s ||| 8#u32) :=
  or_lit s 8#u32 8 rfl
private theorem or_abs16 (s : Std.U32) : absU32 s ||| 16 = absU32 (s ||| 16#u32) :=
  or_lit s 16#u32 16 rfl

private theorem zero_abs (s : Std.U32) : (absU32 s != 0) = (s != 0#u32) := by
  rw [show ((0 : UInt32)) = absU32 0#u32 from rfl, absU32_bne]

/-- `scan_scanner::dup`, read forwards on the **port's** side — `ScanObj`'s
`dup_val` reads it on con-leche's. -/
private theorem dup_port {seen bit : Std.U32} {r : Bool}
    (h : frontend.scan_scanner.dup seen bit = ok r) : r = ((seen &&& bit) != 0#u32) := by
  rw [frontend.scan_scanner.dup] at h
  exact (by simpa using h : ((seen &&& bit) != 0#u32) = r).symm

/-- The opening brace of every `scan*Expr`. -/
private theorem brace_abs {b : Slice Std.U8} {i : Std.Usize} {c : Std.U8}
    (h : frontend.scan_scanner.byte_at b i = ok c) :
    (byteAt (absBytes b) (absPos i) == 123) = (c == 123#u8) := by
  rw [← byte_at_refines h, show ((123 : UInt8)) = absByte 123#u8 from rfl, absByte_beq_u8]

/-! ## A slot a sub-scanner fills

`nondep` and `us` are not `Nat`s: the port calls the sub-scanner, then
closes with the module's `prog` guard, exactly as con-leche's
`match scanX b v with | .err e => .err e | .ok x e => if _hj : i < e then …`.
That `match` is written out inline in the dispatch below.  A helper `def` is
allowed to hold it — `ScanObj`'s `strSlot` does — but **only a monomorphic
one**: a helper polymorphic in the scrutinee's or the result's type gets a
matcher of its own, and two matchers on a *stuck* scrutinee are not
definitionally equal, so the `hbody` `rfl` against `scan*Loop.eq_def` fails.
With the types fixed Lean reuses con-leche's own matcher and the `rfl` goes
through, and so does writing the `match` out inline, which is what this file
does.  The sub-scanner's `ScanSim` is then rewritten into the scrutinee, which
reduces the `match` by `iota`. -/

/-- `scan_scanner::prog`, read forwards. -/
private theorem prog_val {ks e : Std.Usize} {r : Bool}
    (h : frontend.scan_scanner.prog ks e = ok r) : r = decide (ks.val < e.val) := by
  rw [frontend.scan_scanner.prog] at h
  rw [← Result.ok_injective h]
  exact decide_eq_decide.mpr (by constructor <;> (intro hx; scalar_tac))

/-! ## `scan_app_expr`

`scan_scanner.rs:1608-1673` against `Scan/Scanner.lean:1060-1113`.  The smallest slot
loop and the template for the four below: two `Nat` slots, a two-bit `seen`,
and `ExprRec::App` at the closing brace. -/

private theorem scan_app_expr_loop_aux (kf : KitFacts b) (f : Nat) :
    ∀ (w : Bool) (i : Std.Usize) (seen : Std.U32) (arg fnx : Std.U64) o,
      b.length - i.val ≤ f →
      frontend.scan_scanner.scan_app_expr_loop_loop w b i seen arg fnx = ok o →
      ScanSim absExprRec o
        (scanAppExprLoop (absBytes b) (absPos i) w (absU32 seen)
          (absU64 arg) (absU64 fnx)) := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro w i seen arg fnx o hf h
    rw [frontend.scan_scanner.scan_app_expr_loop_loop.eq_def] at h
    obtain ⟨res, hres, h⟩ := bind_eq_ok_iff.mp h
    have hstep := nextMember_step kf
      (L := fun p w' =>
        scanAppExprLoop (absBytes b) p w' (absU32 seen) (absU64 arg) (absU64 fnx))
      (CL := fun p w' =>
        if w' && absU32 seen != 0 then .err ⟨p.toNat, .expectedKey⟩
        else if absU32 seen &&& 3 != 3 then .err ⟨p.toNat, .missingKey⟩
        else .ok (.app (absU64 fnx) (absU64 arg)) (p + 1))
      (DI := fun k p v =>
        match k with
        | .kArg =>
          if absU32 seen &&& 1 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanAppExprLoop (absBytes b) e false (absU32 seen ||| 1) x (absU64 fnx))
        | .kFn =>
          if absU32 seen &&& 2 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanAppExprLoop (absBytes b) e false (absU32 seen ||| 2) (absU64 arg) x)
        | _ => .err ⟨p.toNat, .unknownKey⟩)
      (by intro p w'; rw [scanAppExprLoop.eq_def]; rfl)
      (b.length - i.val) i w res (le_refl _) hres
    cases res with
    | Err er =>
      rw [← Result.ok_injective h]
      exact hstep.err
    | Ok p =>
      obtain ⟨mem, ni, nw⟩ := p
      simp only [uncurry_apply_pair] at h
      cases mem with
      | Close =>
        rw [hstep.close, zero_abs, mask_abs3]
        have hclose : ∀ (o' : core.result.Result
              (frontend.scan_records.ExprRec × Std.Usize) frontend.scan_records.ScanErr),
            (do let i1 ← lift (seen &&& 3#u32)
                if i1 != 3#u32 then
                  frontend.scan_scanner.err frontend.scan_records.ExprRec ni
                    frontend.scan_records.ErrTag.MissingKey
                else do let i2 ← ni + 1#usize
                        ok (core.result.Result.Ok
                          (frontend.scan_records.ExprRec.App fnx arg, i2))) = ok o' →
            ScanSim absExprRec o'
              (if seen &&& 3#u32 != 3#u32 then
                 ScanRes.err ⟨(absPos ni).toNat, .missingKey⟩
               else ScanRes.ok (.app (absU64 fnx) (absU64 arg)) (absPos ni + 1)) := by
          intro o' h'
          obtain ⟨i1, hi1, h'⟩ := bind_eq_ok_iff.mp h'
          rw [lift_val hi1] at h'
          by_cases hm : (seen &&& 3#u32 != 3#u32) = true
          · rw [ite_eq_left hm] at h'
            rw [ite_eq_left hm, err_val h']
            exact ScanErrSim.mk (t := .missingKey) rfl (by simp)
          · rw [ite_eq_right hm] at h'
            rw [ite_eq_right hm]
            obtain ⟨i2, hi2, h'⟩ := bind_eq_ok_iff.mp h'
            rw [← Result.ok_injective h', ← absPos_add_one hi2]
            rfl
        by_cases hnw : nw = true
        · rw [ite_eq_left hnw] at h
          by_cases hz : (seen != 0#u32) = true
          · rw [ite_eq_left hz] at h
            rw [ite_eq_left (by simp [hnw, hz]), err_val h]
            exact ScanErrSim.mk (t := .expectedKey) rfl (by simp)
          · rw [ite_eq_right hz] at h
            rw [ite_eq_right (by simp [hz])]
            exact hclose o h
        · rw [ite_eq_right hnw] at h
          rw [ite_eq_right (by simp [hnw])]
          exact hclose o h
      | Key k ks v =>
        have hks := next_member_ge (b.length - i.val) i w k ks v ni nw (le_refl _) hres
        have hilt := next_member_lt hres
        cases k <;>
          (rw [hstep.key]
           simp only [absKey]
           first
             | (rw [err_val h]; exact ScanErrSim.mk (t := .unknownKey) rfl (by simp))
             | (rust_bind_guard h; obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
                have hb1' := dup_port hb1
                simp only [dup_abs1, dup_abs2]
                by_cases hd : b1 = true
                · rw [ite_eq_left hd] at h
                  rw [ite_eq_left (by rw [← hb1']; exact hd), err_val h]
                  exact ScanErrSim.mk (t := .duplicateKey) rfl (by simp)
                · rw [ite_eq_right hd] at h
                  rw [ite_eq_right (by rw [← hb1']; simpa using hd)]
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
                  cases r1 with
                  | Err er =>
                    rw [← Result.ok_injective h]
                    exact NatSlotStep.err (natSlot_step hr1)
                  | Ok pr =>
                    obtain ⟨x, e⟩ := pr
                    simp only [uncurry_apply_pair] at h
                    have hprog := slot_nat_prog hr1
                    rw [NatSlotStep.ok (natSlot_step hr1)]
                    obtain ⟨seen1, hseen1, h⟩ := bind_eq_ok_iff.mp h
                    simp only [or_abs1, or_abs2]
                    rw [← lift_val hseen1]
                    exact ih (b.length - e.val) (by omega) false e seen1 _ _ o (le_refl _) h))

/-- **`scan_scanner::scan_app_expr`** (con-leche:
`ConLeche/Frontend/Scan/Scanner.lean:1109-1113 scanAppExpr`). -/
theorem scan_app_expr_refines_of (kf : KitFacts b) {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_app_expr b i = ok o) :
    ScanSim absExprRec o (scanAppExpr (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_app_expr] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [scanAppExpr, brace_abs hc]
  by_cases hc1 : c = 123#u8
  · rw [ite_eq_left hc1] at h
    rw [ite_eq_left (beq_iff_eq.mpr hc1)]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    rw [← absPos_add_one hi2, frontend.scan_scanner.scan_app_expr_loop] at *
    exact scan_app_expr_loop_aux kf (b.length - i2.val) true i2 0#u32 0#u64 0#u64 o
      (le_refl _) h
  · rw [ite_eq_right hc1] at h
    rw [ite_eq_right (by simp [hc1]), err_val h]
    exact ScanErrSim.mk (t := .expectedObject) rfl (by simp)

/-! ## `scan_proj_expr`

`scan_scanner.rs:1993-2072` against `Scan/Scanner.lean:1460-1522`.  Three `Nat`
slots and `ExprRec::Proj`; the field order differs between the record and the
JSON object, which is exactly what the slot loop makes irrelevant. -/

private theorem scan_proj_expr_loop_aux (kf : KitFacts b) (f : Nat) :
    ∀ (w : Bool) (i : Std.Usize) (seen : Std.U32) (ix st tn : Std.U64) o,
      b.length - i.val ≤ f →
      frontend.scan_scanner.scan_proj_expr_loop_loop w b i seen ix st tn = ok o →
      ScanSim absExprRec o
        (scanProjExprLoop (absBytes b) (absPos i) w (absU32 seen)
          (absU64 ix) (absU64 st) (absU64 tn)) := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro w i seen ix st tn o hf h
    rw [frontend.scan_scanner.scan_proj_expr_loop_loop.eq_def] at h
    obtain ⟨res, hres, h⟩ := bind_eq_ok_iff.mp h
    have hstep := nextMember_step kf
      (L := fun p w' =>
        scanProjExprLoop (absBytes b) p w' (absU32 seen)
          (absU64 ix) (absU64 st) (absU64 tn))
      (CL := fun p w' =>
        if w' && absU32 seen != 0 then .err ⟨p.toNat, .expectedKey⟩
        else if absU32 seen &&& 7 != 7 then .err ⟨p.toNat, .missingKey⟩
        else .ok (.proj (absU64 tn) (absU64 ix) (absU64 st)) (p + 1))
      (DI := fun k p v =>
        match k with
        | .kIdx =>
          if absU32 seen &&& 1 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanProjExprLoop (absBytes b) e false (absU32 seen ||| 1) x
              (absU64 st) (absU64 tn))
        | .kStruct =>
          if absU32 seen &&& 2 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanProjExprLoop (absBytes b) e false (absU32 seen ||| 2) (absU64 ix) x
              (absU64 tn))
        | .kTypeName =>
          if absU32 seen &&& 4 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanProjExprLoop (absBytes b) e false (absU32 seen ||| 4) (absU64 ix)
              (absU64 st) x)
        | _ => .err ⟨p.toNat, .unknownKey⟩)
      (by intro p w'; rw [scanProjExprLoop.eq_def]; rfl)
      (b.length - i.val) i w res (le_refl _) hres
    cases res with
    | Err er =>
      rw [← Result.ok_injective h]
      exact hstep.err
    | Ok p =>
      obtain ⟨mem, ni, nw⟩ := p
      simp only [uncurry_apply_pair] at h
      cases mem with
      | Close =>
        rw [hstep.close, zero_abs, mask_abs7]
        have hclose : ∀ (o' : core.result.Result
              (frontend.scan_records.ExprRec × Std.Usize) frontend.scan_records.ScanErr),
            (do let i1 ← lift (seen &&& 7#u32)
                if i1 != 7#u32 then
                  frontend.scan_scanner.err frontend.scan_records.ExprRec ni
                    frontend.scan_records.ErrTag.MissingKey
                else do let i2 ← ni + 1#usize
                        ok (core.result.Result.Ok
                          (frontend.scan_records.ExprRec.Proj tn ix st, i2))) = ok o' →
            ScanSim absExprRec o'
              (if seen &&& 7#u32 != 7#u32 then
                 ScanRes.err ⟨(absPos ni).toNat, .missingKey⟩
               else ScanRes.ok (.proj (absU64 tn) (absU64 ix) (absU64 st))
                 (absPos ni + 1)) := by
          intro o' h'
          obtain ⟨i1, hi1, h'⟩ := bind_eq_ok_iff.mp h'
          rw [lift_val hi1] at h'
          by_cases hm : (seen &&& 7#u32 != 7#u32) = true
          · rw [ite_eq_left hm] at h'
            rw [ite_eq_left hm, err_val h']
            exact ScanErrSim.mk (t := .missingKey) rfl (by simp)
          · rw [ite_eq_right hm] at h'
            rw [ite_eq_right hm]
            obtain ⟨i2, hi2, h'⟩ := bind_eq_ok_iff.mp h'
            rw [← Result.ok_injective h', ← absPos_add_one hi2]
            rfl
        by_cases hnw : nw = true
        · rw [ite_eq_left hnw] at h
          by_cases hz : (seen != 0#u32) = true
          · rw [ite_eq_left hz] at h
            rw [ite_eq_left (by simp [hnw, hz]), err_val h]
            exact ScanErrSim.mk (t := .expectedKey) rfl (by simp)
          · rw [ite_eq_right hz] at h
            rw [ite_eq_right (by simp [hz])]
            exact hclose o h
        · rw [ite_eq_right hnw] at h
          rw [ite_eq_right (by simp [hnw])]
          exact hclose o h
      | Key k ks v =>
        have hks := next_member_ge (b.length - i.val) i w k ks v ni nw (le_refl _) hres
        have hilt := next_member_lt hres
        cases k <;>
          (rw [hstep.key]
           simp only [absKey]
           first
             | (rw [err_val h]; exact ScanErrSim.mk (t := .unknownKey) rfl (by simp))
             | (rust_bind_guard h; obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
                have hb1' := dup_port hb1
                simp only [dup_abs1, dup_abs2, dup_abs4]
                by_cases hd : b1 = true
                · rw [ite_eq_left hd] at h
                  rw [ite_eq_left (by rw [← hb1']; exact hd), err_val h]
                  exact ScanErrSim.mk (t := .duplicateKey) rfl (by simp)
                · rw [ite_eq_right hd] at h
                  rw [ite_eq_right (by rw [← hb1']; simpa using hd)]
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
                  cases r1 with
                  | Err er =>
                    rw [← Result.ok_injective h]
                    exact NatSlotStep.err (natSlot_step hr1)
                  | Ok pr =>
                    obtain ⟨x, e⟩ := pr
                    simp only [uncurry_apply_pair] at h
                    have hprog := slot_nat_prog hr1
                    rw [NatSlotStep.ok (natSlot_step hr1)]
                    obtain ⟨seen1, hseen1, h⟩ := bind_eq_ok_iff.mp h
                    simp only [or_abs1, or_abs2, or_abs4]
                    rw [← lift_val hseen1]
                    exact ih (b.length - e.val) (by omega) false e seen1 _ _ _ o (le_refl _) h))

/-- **`scan_scanner::scan_proj_expr`** (con-leche:
`ConLeche/Frontend/Scan/Scanner.lean:1460-1464 scanProjExpr`). -/
theorem scan_proj_expr_refines_of (kf : KitFacts b) {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_proj_expr b i = ok o) :
    ScanSim absExprRec o (scanProjExpr (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_proj_expr] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [scanProjExpr, brace_abs hc]
  by_cases hc1 : c = 123#u8
  · rw [ite_eq_left hc1] at h
    rw [ite_eq_left (beq_iff_eq.mpr hc1)]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    rw [← absPos_add_one hi2]
    rw [frontend.scan_scanner.scan_proj_expr_loop] at h
    exact scan_proj_expr_loop_aux kf (b.length - i2.val) true i2 0#u32 0#u64 0#u64
      0#u64 o (le_refl _) h
  · rw [ite_eq_right hc1] at h
    rw [ite_eq_right (by simp [hc1]), err_val h]
    exact ScanErrSim.mk (t := .expectedObject) rfl (by simp)

/-! ## `scan_const_expr`

`scan_scanner.rs:1922-1990` against `Scan/Scanner.lean:1396-1458`.  A `Nat` slot and
a list slot: `us` is a `Vec<u64>` in the port and a `List Nat` in con-leche,
and `absU64s` is what `ScanObj`'s `scan_nat_list_refines` delivers. -/

private theorem scan_const_expr_loop_aux (kf : KitFacts b) (f : Nat) :
    ∀ (w : Bool) (i : Std.Usize) (seen : Std.U32) (nm : Std.U64)
      (us : alloc.vec.Vec Std.U64) o,
      b.length - i.val ≤ f →
      frontend.scan_scanner.scan_const_expr_loop_loop w b i seen nm us = ok o →
      ScanSim absExprRec o
        (scanConstExprLoop (absBytes b) (absPos i) w (absU32 seen)
          (absU64 nm) (absU64s us)) := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro w i seen nm us o hf h
    rw [frontend.scan_scanner.scan_const_expr_loop_loop.eq_def] at h
    obtain ⟨res, hres, h⟩ := bind_eq_ok_iff.mp h
    have hstep := nextMember_step kf
      (L := fun p w' =>
        scanConstExprLoop (absBytes b) p w' (absU32 seen) (absU64 nm) (absU64s us))
      (CL := fun p w' =>
        if w' && absU32 seen != 0 then .err ⟨p.toNat, .expectedKey⟩
        else if absU32 seen &&& 3 != 3 then .err ⟨p.toNat, .missingKey⟩
        else .ok (.const (absU64 nm) (absU64s us)) (p + 1))
      (DI := fun k p v =>
        match k with
        | .kName =>
          if absU32 seen &&& 1 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanConstExprLoop (absBytes b) e false (absU32 seen ||| 1) x (absU64s us))
        | .kUs =>
          if absU32 seen &&& 2 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else
            match scanNatList (absBytes b) v with
            | .err err => .err err
            | .ok x e =>
              if _hj : p < e then
                scanConstExprLoop (absBytes b) e false (absU32 seen ||| 2) (absU64 nm) x
              else .err ⟨p.toNat, .noProgress⟩
        | _ => .err ⟨p.toNat, .unknownKey⟩)
      (by intro p w'; rw [scanConstExprLoop.eq_def]; rfl)
      (b.length - i.val) i w res (le_refl _) hres
    cases res with
    | Err er =>
      rw [← Result.ok_injective h]
      exact hstep.err
    | Ok p =>
      obtain ⟨mem, ni, nw⟩ := p
      simp only [uncurry_apply_pair] at h
      cases mem with
      | Close =>
        rw [hstep.close, zero_abs, mask_abs3]
        have hclose : ∀ (o' : core.result.Result
              (frontend.scan_records.ExprRec × Std.Usize) frontend.scan_records.ScanErr),
            (do let i1 ← lift (seen &&& 3#u32)
                if i1 != 3#u32 then
                  frontend.scan_scanner.err frontend.scan_records.ExprRec ni
                    frontend.scan_records.ErrTag.MissingKey
                else do let i2 ← ni + 1#usize
                        ok (core.result.Result.Ok
                          (frontend.scan_records.ExprRec.Const nm us, i2))) = ok o' →
            ScanSim absExprRec o'
              (if seen &&& 3#u32 != 3#u32 then
                 ScanRes.err ⟨(absPos ni).toNat, .missingKey⟩
               else ScanRes.ok (.const (absU64 nm) (absU64s us)) (absPos ni + 1)) := by
          intro o' h'
          obtain ⟨i1, hi1, h'⟩ := bind_eq_ok_iff.mp h'
          rw [lift_val hi1] at h'
          by_cases hm : (seen &&& 3#u32 != 3#u32) = true
          · rw [ite_eq_left hm] at h'
            rw [ite_eq_left hm, err_val h']
            exact ScanErrSim.mk (t := .missingKey) rfl (by simp)
          · rw [ite_eq_right hm] at h'
            rw [ite_eq_right hm]
            obtain ⟨i2, hi2, h'⟩ := bind_eq_ok_iff.mp h'
            rw [← Result.ok_injective h', ← absPos_add_one hi2]
            rfl
        by_cases hnw : nw = true
        · rw [ite_eq_left hnw] at h
          by_cases hz : (seen != 0#u32) = true
          · rw [ite_eq_left hz] at h
            rw [ite_eq_left (by simp [hnw, hz]), err_val h]
            exact ScanErrSim.mk (t := .expectedKey) rfl (by simp)
          · rw [ite_eq_right hz] at h
            rw [ite_eq_right (by simp [hz])]
            exact hclose o h
        · rw [ite_eq_right hnw] at h
          rw [ite_eq_right (by simp [hnw])]
          exact hclose o h
      | Key k ks v =>
        have hks := next_member_ge (b.length - i.val) i w k ks v ni nw (le_refl _) hres
        have hilt := next_member_lt hres
        cases k <;>
          (rw [hstep.key]
           simp only [absKey]
           first
             | (rw [err_val h]; exact ScanErrSim.mk (t := .unknownKey) rfl (by simp))
             | (rust_bind_guard h; obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
                have hb1' := dup_port hb1
                simp only [dup_abs1]
                by_cases hd : b1 = true
                · rw [ite_eq_left hd] at h
                  rw [ite_eq_left (by rw [← hb1']; exact hd), err_val h]
                  exact ScanErrSim.mk (t := .duplicateKey) rfl (by simp)
                · rw [ite_eq_right hd] at h
                  rw [ite_eq_right (by rw [← hb1']; simpa using hd)]
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
                  cases r1 with
                  | Err er =>
                    rw [← Result.ok_injective h]
                    exact NatSlotStep.err (natSlot_step hr1)
                  | Ok pr =>
                    obtain ⟨x, e⟩ := pr
                    simp only [uncurry_apply_pair] at h
                    have hprog := slot_nat_prog hr1
                    rw [NatSlotStep.ok (natSlot_step hr1)]
                    obtain ⟨seen1, hseen1, h⟩ := bind_eq_ok_iff.mp h
                    simp only [or_abs1]
                    rw [← lift_val hseen1]
                    exact ih (b.length - e.val) (by omega) false e seen1 _ _ o
                      (le_refl _) h)
             | (rust_bind_guard h; obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
                have hb1' := dup_port hb1
                simp only [dup_abs2]
                by_cases hd : b1 = true
                · rw [ite_eq_left hd] at h
                  rw [ite_eq_left (by rw [← hb1']; exact hd), err_val h]
                  exact ScanErrSim.mk (t := .duplicateKey) rfl (by simp)
                · rw [ite_eq_right hd] at h
                  rw [ite_eq_right (by rw [← hb1']; simpa using hd)]
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
                  cases r1 with
                  | Err er =>
                    rw [← Result.ok_injective h]
                    intro le hle
                    simp only [scan_nat_list_refines hr1 le hle]
                  | Ok pr =>
                    obtain ⟨x, e⟩ := pr
                    simp only [uncurry_apply_pair] at h
                    have hsub : scanNatList (absBytes b) (absPos v)
                        = ScanRes.ok (absU64s x) (absPos e) := scan_nat_list_refines hr1
                    simp only [hsub]
                    obtain ⟨b2, hb2, h⟩ := bind_eq_ok_iff.mp h
                    have hb2' := prog_val hb2
                    by_cases hp : b2 = true
                    · rw [ite_eq_left hp] at h
                      have hprog : ks.val < e.val := by rw [hb2'] at hp; simpa using hp
                      rw [dite_eq_left (absPos_lt.mpr hprog)]
                      obtain ⟨seen1, hseen1, h⟩ := bind_eq_ok_iff.mp h
                      simp only [or_abs2]
                      rw [← lift_val hseen1]
                      exact ih (b.length - e.val) (by omega) false e seen1 _ _ o
                        (le_refl _) h
                    · rw [ite_eq_right hp] at h
                      have hprog : ¬ ks.val < e.val := by
                        rw [hb2'] at hp; simpa using hp
                      rw [dite_eq_right (by rw [absPos_lt]; exact hprog), err_val h]
                      exact ScanErrSim.mk (t := .noProgress) rfl (by simp)))

/-- **`scan_scanner::scan_const_expr`** (con-leche:
`ConLeche/Frontend/Scan/Scanner.lean:1396-1400 scanConstExpr`). -/
theorem scan_const_expr_refines_of (kf : KitFacts b) {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_const_expr b i = ok o) :
    ScanSim absExprRec o (scanConstExpr (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_const_expr] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [scanConstExpr, brace_abs hc]
  by_cases hc1 : c = 123#u8
  · rw [ite_eq_left hc1] at h
    rw [ite_eq_left (beq_iff_eq.mpr hc1)]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    rw [← absPos_add_one hi2]
    rw [frontend.scan_scanner.scan_const_expr_loop] at h
    have hnil : absU64s (alloc.vec.Vec.new Std.U64) = [] := rfl
    rw [← hnil]
    exact scan_const_expr_loop_aux kf (b.length - i2.val) true i2 0#u32 0#u64 _ o
      (le_refl _) h
  · rw [ite_eq_right hc1] at h
    rw [ite_eq_right (by simp [hc1]), err_val h]
    exact ScanErrSim.mk (t := .expectedObject) rfl (by simp)

/-! ## `scan_let_expr`

`scan_scanner.rs:1993-2101` against `Scan/Scanner.lean:1263-1338`.  Five slots;
`nondep` is the format's own flag, read through `scanBool`, and optional, so
the mask is `27`, not `31`. -/

private theorem scan_let_expr_loop_aux (kf : KitFacts b) (f : Nat) :
    ∀ (w : Bool) (i : Std.Usize) (seen : Std.U32) (bd nm : Std.U64) (nd : Bool)
      (ty vl : Std.U64) o,
      b.length - i.val ≤ f →
      frontend.scan_scanner.scan_let_expr_loop_loop w b i seen bd nm nd ty vl = ok o →
      ScanSim absExprRec o
        (scanLetExprLoop (absBytes b) (absPos i) w (absU32 seen)
          (absU64 bd) (absU64 nm) nd (absU64 ty) (absU64 vl)) := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro w i seen bd nm nd ty vl o hf h
    rw [frontend.scan_scanner.scan_let_expr_loop_loop.eq_def] at h
    obtain ⟨res, hres, h⟩ := bind_eq_ok_iff.mp h
    have hstep := nextMember_step kf
      (L := fun p w' =>
        scanLetExprLoop (absBytes b) p w' (absU32 seen)
          (absU64 bd) (absU64 nm) nd (absU64 ty) (absU64 vl))
      (CL := fun p w' =>
        if w' && absU32 seen != 0 then .err ⟨p.toNat, .expectedKey⟩
        else if absU32 seen &&& 27 != 27 then .err ⟨p.toNat, .missingKey⟩
        else .ok (.letE (absU64 nm) (absU64 ty) (absU64 vl) (absU64 bd) nd) (p + 1))
      (DI := fun k p v =>
        match k with
        | .kBody =>
          if absU32 seen &&& 1 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanLetExprLoop (absBytes b) e false (absU32 seen ||| 1) x (absU64 nm) nd
              (absU64 ty) (absU64 vl))
        | .kName =>
          if absU32 seen &&& 2 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanLetExprLoop (absBytes b) e false (absU32 seen ||| 2) (absU64 bd) x nd
              (absU64 ty) (absU64 vl))
        | .kNondep =>
          if absU32 seen &&& 4 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else
            match scanBool (absBytes b) v with
            | .err err => .err err
            | .ok x e =>
              if _hj : p < e then
                scanLetExprLoop (absBytes b) e false (absU32 seen ||| 4) (absU64 bd)
                  (absU64 nm) x (absU64 ty) (absU64 vl)
              else .err ⟨p.toNat, .noProgress⟩
        | .kType =>
          if absU32 seen &&& 8 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanLetExprLoop (absBytes b) e false (absU32 seen ||| 8) (absU64 bd)
              (absU64 nm) nd x (absU64 vl))
        | .kValue =>
          if absU32 seen &&& 16 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            scanLetExprLoop (absBytes b) e false (absU32 seen ||| 16) (absU64 bd)
              (absU64 nm) nd (absU64 ty) x)
        | _ => .err ⟨p.toNat, .unknownKey⟩)
      (by intro p w'; rw [scanLetExprLoop.eq_def]; rfl)
      (b.length - i.val) i w res (le_refl _) hres
    cases res with
    | Err er =>
      rw [← Result.ok_injective h]
      exact hstep.err
    | Ok p =>
      obtain ⟨mem, ni, nw⟩ := p
      simp only [uncurry_apply_pair] at h
      cases mem with
      | Close =>
        rw [hstep.close, zero_abs, mask_abs27]
        have hclose : ∀ (o' : core.result.Result
              (frontend.scan_records.ExprRec × Std.Usize) frontend.scan_records.ScanErr),
            (do let i1 ← lift (seen &&& 27#u32)
                if i1 != 27#u32 then
                  frontend.scan_scanner.err frontend.scan_records.ExprRec ni
                    frontend.scan_records.ErrTag.MissingKey
                else do let i2 ← ni + 1#usize
                        ok (core.result.Result.Ok
                          (frontend.scan_records.ExprRec.LetE nm ty vl bd nd, i2))) = ok o' →
            ScanSim absExprRec o'
              (if seen &&& 27#u32 != 27#u32 then
                 ScanRes.err ⟨(absPos ni).toNat, .missingKey⟩
               else ScanRes.ok (.letE (absU64 nm) (absU64 ty) (absU64 vl) (absU64 bd) nd)
                 (absPos ni + 1)) := by
          intro o' h'
          obtain ⟨i1, hi1, h'⟩ := bind_eq_ok_iff.mp h'
          rw [lift_val hi1] at h'
          by_cases hm : (seen &&& 27#u32 != 27#u32) = true
          · rw [ite_eq_left hm] at h'
            rw [ite_eq_left hm, err_val h']
            exact ScanErrSim.mk (t := .missingKey) rfl (by simp)
          · rw [ite_eq_right hm] at h'
            rw [ite_eq_right hm]
            obtain ⟨i2, hi2, h'⟩ := bind_eq_ok_iff.mp h'
            rw [← Result.ok_injective h', ← absPos_add_one hi2]
            rfl
        by_cases hnw : nw = true
        · rw [ite_eq_left hnw] at h
          by_cases hz : (seen != 0#u32) = true
          · rw [ite_eq_left hz] at h
            rw [ite_eq_left (by simp [hnw, hz]), err_val h]
            exact ScanErrSim.mk (t := .expectedKey) rfl (by simp)
          · rw [ite_eq_right hz] at h
            rw [ite_eq_right (by simp [hz])]
            exact hclose o h
        · rw [ite_eq_right hnw] at h
          rw [ite_eq_right (by simp [hnw])]
          exact hclose o h
      | Key k ks v =>
        have hks := next_member_ge (b.length - i.val) i w k ks v ni nw (le_refl _) hres
        have hilt := next_member_lt hres
        cases k <;>
          (rw [hstep.key]
           simp only [absKey]
           first
             | (rw [err_val h]; exact ScanErrSim.mk (t := .unknownKey) rfl (by simp))
             | (rust_bind_guard h; obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
                have hb1' := dup_port hb1
                simp only [dup_abs1, dup_abs2, dup_abs8, dup_abs16]
                by_cases hd : b1 = true
                · rw [ite_eq_left hd] at h
                  rw [ite_eq_left (by rw [← hb1']; exact hd), err_val h]
                  exact ScanErrSim.mk (t := .duplicateKey) rfl (by simp)
                · rw [ite_eq_right hd] at h
                  rw [ite_eq_right (by rw [← hb1']; simpa using hd)]
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
                  cases r1 with
                  | Err er =>
                    rw [← Result.ok_injective h]
                    exact NatSlotStep.err (natSlot_step hr1)
                  | Ok pr =>
                    obtain ⟨x, e⟩ := pr
                    simp only [uncurry_apply_pair] at h
                    have hprog := slot_nat_prog hr1
                    rw [NatSlotStep.ok (natSlot_step hr1)]
                    obtain ⟨seen1, hseen1, h⟩ := bind_eq_ok_iff.mp h
                    simp only [or_abs1, or_abs2, or_abs8, or_abs16]
                    rw [← lift_val hseen1]
                    exact ih (b.length - e.val) (by omega) false e seen1 _ _ _ _ _ o
                      (le_refl _) h)
             | (rust_bind_guard h; obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
                have hb1' := dup_port hb1
                simp only [dup_abs4]
                by_cases hd : b1 = true
                · rw [ite_eq_left hd] at h
                  rw [ite_eq_left (by rw [← hb1']; exact hd), err_val h]
                  exact ScanErrSim.mk (t := .duplicateKey) rfl (by simp)
                · rw [ite_eq_right hd] at h
                  rw [ite_eq_right (by rw [← hb1']; simpa using hd)]
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
                  cases r1 with
                  | Err er =>
                    rw [← Result.ok_injective h]
                    intro le hle
                    simp only [scan_bool_refines hr1 le hle]
                  | Ok pr =>
                    obtain ⟨x, e⟩ := pr
                    simp only [uncurry_apply_pair] at h
                    have hsub : scanBool (absBytes b) (absPos v)
                        = ScanRes.ok x (absPos e) := scan_bool_refines hr1
                    simp only [hsub]
                    obtain ⟨b2, hb2, h⟩ := bind_eq_ok_iff.mp h
                    have hb2' := prog_val hb2
                    by_cases hp : b2 = true
                    · rw [ite_eq_left hp] at h
                      have hprog : ks.val < e.val := by rw [hb2'] at hp; simpa using hp
                      rw [dite_eq_left (absPos_lt.mpr hprog)]
                      obtain ⟨seen1, hseen1, h⟩ := bind_eq_ok_iff.mp h
                      simp only [or_abs4]
                      rw [← lift_val hseen1]
                      exact ih (b.length - e.val) (by omega) false e seen1 _ _ _ _ _ o
                        (le_refl _) h
                    · rw [ite_eq_right hp] at h
                      have hprog : ¬ ks.val < e.val := by
                        rw [hb2'] at hp; simpa using hp
                      rw [dite_eq_right (by rw [absPos_lt]; exact hprog), err_val h]
                      exact ScanErrSim.mk (t := .noProgress) rfl (by simp)))

/-- **`scan_scanner::scan_let_expr`** (con-leche:
`ConLeche/Frontend/Scan/Scanner.lean:1340-1344 scanLetExpr`). -/
theorem scan_let_expr_refines_of (kf : KitFacts b) {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_let_expr b i = ok o) :
    ScanSim absExprRec o (scanLetExpr (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_let_expr] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [scanLetExpr, brace_abs hc]
  by_cases hc1 : c = 123#u8
  · rw [ite_eq_left hc1] at h
    rw [ite_eq_left (beq_iff_eq.mpr hc1)]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    rw [← absPos_add_one hi2]
    rw [frontend.scan_scanner.scan_let_expr_loop] at h
    exact scan_let_expr_loop_aux kf (b.length - i2.val) true i2 0#u32 0#u64 0#u64 false
      0#u64 0#u64 o (le_refl _) h
  · rw [ite_eq_right hc1] at h
    rw [ite_eq_right (by simp [hc1]), err_val h]
    exact ScanErrSim.mk (t := .expectedObject) rfl (by simp)

/-! ## `scan_lam_expr` and `scan_forall_expr`

`scan_scanner.rs:1681-1809` against **two** con-leche loops,
`Scan/Scanner.lean:1115-1181 scanLamExprLoop` and `1044-1117 scanForallExprLoop`.
The port has one loop with a `lam : bool` parameter because the two Lean
bodies are the same up to the `ExprRec` constructor the closing brace builds
(and con-leche's own proofs read them alike).  No intermediate
definition is needed: the loop lemma's con-leche side is
`if lam then scanLamExprLoop … else scanForallExprLoop …`, and
`scan_binder_expr_loop_lam` / `scan_binder_expr_loop_forall` below are the two
statements, one per value of `lam`. -/

/-- **The one `ScanStr` leaf the binder loop takes** (a theorem, `binderInfoRefines`):
`scan_scanner::scan_binder_info` against `Scan/Scanner.lean:709-723 scanBinderInfo`. -/
def BinderInfoRefines (b : Slice Std.U8) : Prop :=
  ∀ (i : Std.Usize) o, frontend.scan_scanner.scan_binder_info b i = ok o →
    ScanSim absBinderInfoRec o (scanBinderInfo (absBytes b) (absPos i))


/-! ## `scan_binder_info`

`scan_scanner.rs:1204-1234` against `Scan/Scanner.lean:709-723 scanBinderInfo`:
the four `binderInfo` spellings, compared in place, or decoded first when
written with escapes (`binder_info_of_string_refines`, `Scan/Str.lean`).  This
is `ScanStr`'s by rights; it is here because the binder loop is the only
caller.

The port compares against `[u8; N]` constants (deviation 2 of the module note,
and task #86's reason: an Aeneas `&str` constant cannot hold a `"`), con-leche
against `String.toUTF8`; `absBytes` of the constant *is* the `toUTF8`, by
`decide` on eight to fifteen bytes.  `match_lit_refines`'s side condition —
the literal holds no `0` byte — is the same `decide`. -/

/-- `match_lit` against a literal whose bytes are known, in con-leche's
spelling of it. -/
private theorem lit_match {b s : Slice Std.U8} {i2 : Std.Usize} {r : Bool}
    {S : ByteArray}
    (hnz : ∀ (m : Nat) (hm : m < s.val.length), s.val[m] ≠ 0#u8)
    (habs : absBytes s = S)
    (h : frontend.scan_scanner.match_lit b i2 s = ok r) :
    r = matchLit (absBytes b) (absPos i2) S 0 := by
  rw [← habs]; exact match_lit_refines hnz h

private theorem absByte_bne (a b : Std.U8) : (absByte a != absByte b) = (a != b) := by
  simp only [bne, absByte_beq_u8]

/-- **`scan_scanner::scan_binder_info` refines `scanBinderInfo`**
(`Scan/Scanner.lean:709-723`).  This discharges `BinderInfoRefines`. -/
theorem scan_binder_info_refines {b : Slice Std.U8} {i : Std.Usize}
    {o : core.result.Result (frontend.scan_records.BinderInfoRec × Std.Usize)
      frontend.scan_records.ScanErr}
    (h : frontend.scan_scanner.scan_binder_info b i = ok o) :
    ScanSim absBinderInfoRec o (scanBinderInfo (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_binder_info] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [scanBinderInfo, ← byte_at_refines hc,
    show ((34 : UInt8)) = absByte 34#u8 from rfl, absByte_bne]
  by_cases h34 : (c != 34#u8) = true
  · rw [ite_eq_left h34] at h
    rw [ite_eq_left h34, err_val h]
    exact ScanErrSim.mk (t := .badBinderInfo) rfl (by simp)
  · rw [ite_eq_right h34] at h
    rw [ite_eq_right h34]
    obtain ⟨i2, hi2', h⟩ := bind_eq_ok_iff.mp h
    have hi2 : absPos i2 = absPos i + 1 := absPos_add_one hi2'
    obtain ⟨s0, hs0, h⟩ := bind_eq_ok_iff.mp h
    obtain ⟨r0, hr0, h⟩ := bind_eq_ok_iff.mp h
    have hv0 : s0.val = [100#u8, 101#u8, 102#u8, 97#u8, 117#u8, 108#u8, 116#u8, 34#u8] := by
      have hx : s0 = Array.to_slice frontend.scan_scanner.scan_binder_info.S_DEFAULT := by
        simpa using hs0.symm
      subst hx
      simp [frontend.scan_scanner.scan_binder_info.S_DEFAULT, Array.to_slice, Array.make]
    have ha0 : r0 = matchLit (absBytes b) (absPos i + 1) "default\"".toUTF8 0 := by
      rw [← hi2]
      exact lit_match (by rw [hv0]; decide) (by rw [absBytes, hv0]; decide) hr0
    rw [← ha0]
    by_cases hb0 : r0 = true
    · rw [ite_eq_left hb0] at h
      rw [ite_eq_left hb0]
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
      rw [← Result.ok_injective h]
      refine ScanSim.ok ?_
      rw [absPos_add hi3, show absPos 9#usize = (9 : USize) from by
        apply USize.toNat_inj.mp; simp]
      rfl
    · rw [ite_eq_right hb0] at h
      rw [ite_eq_right hb0]
      obtain ⟨s1, hs1, h⟩ := bind_eq_ok_iff.mp h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
      have hv1 : s1.val = [105#u8, 109#u8, 112#u8, 108#u8, 105#u8, 99#u8, 105#u8, 116#u8, 34#u8] := by
        have hx : s1 = Array.to_slice frontend.scan_scanner.scan_binder_info.S_IMPLICIT := by
          simpa using hs1.symm
        subst hx
        simp [frontend.scan_scanner.scan_binder_info.S_IMPLICIT, Array.to_slice, Array.make]
      have ha1 : r1 = matchLit (absBytes b) (absPos i + 1) "implicit\"".toUTF8 0 := by
        rw [← hi2]
        exact lit_match (by rw [hv1]; decide) (by rw [absBytes, hv1]; decide) hr1
      rw [← ha1]
      by_cases hb1 : r1 = true
      · rw [ite_eq_left hb1] at h
        rw [ite_eq_left hb1]
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
        rw [← Result.ok_injective h]
        refine ScanSim.ok ?_
        rw [absPos_add hi3, show absPos 10#usize = (10 : USize) from by
          apply USize.toNat_inj.mp; simp]
        rfl
      · rw [ite_eq_right hb1] at h
        rw [ite_eq_right hb1]
        obtain ⟨s2, hs2, h⟩ := bind_eq_ok_iff.mp h
        obtain ⟨r2, hr2, h⟩ := bind_eq_ok_iff.mp h
        have hv2 : s2.val = [115#u8, 116#u8, 114#u8, 105#u8, 99#u8, 116#u8, 73#u8, 109#u8, 112#u8,
                108#u8, 105#u8, 99#u8, 105#u8, 116#u8, 34#u8] := by
          have hx : s2 = Array.to_slice frontend.scan_scanner.scan_binder_info.S_STRICT := by
            simpa using hs2.symm
          subst hx
          simp [frontend.scan_scanner.scan_binder_info.S_STRICT, Array.to_slice, Array.make]
        have ha2 : r2 = matchLit (absBytes b) (absPos i + 1) "strictImplicit\"".toUTF8 0 := by
          rw [← hi2]
          exact lit_match (by rw [hv2]; decide) (by rw [absBytes, hv2]; decide) hr2
        rw [← ha2]
        by_cases hb2 : r2 = true
        · rw [ite_eq_left hb2] at h
          rw [ite_eq_left hb2]
          obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
          rw [← Result.ok_injective h]
          refine ScanSim.ok ?_
          rw [absPos_add hi3, show absPos 16#usize = (16 : USize) from by
            apply USize.toNat_inj.mp; simp]
          rfl
        · rw [ite_eq_right hb2] at h
          rw [ite_eq_right hb2]
          obtain ⟨s3, hs3, h⟩ := bind_eq_ok_iff.mp h
          obtain ⟨r3, hr3, h⟩ := bind_eq_ok_iff.mp h
          have hv3 : s3.val = [105#u8, 110#u8, 115#u8, 116#u8, 73#u8, 109#u8, 112#u8, 108#u8, 105#u8,
                  99#u8, 105#u8, 116#u8, 34#u8] := by
            have hx : s3 = Array.to_slice frontend.scan_scanner.scan_binder_info.S_INST := by
              simpa using hs3.symm
            subst hx
            simp [frontend.scan_scanner.scan_binder_info.S_INST, Array.to_slice, Array.make]
          have ha3 : r3 = matchLit (absBytes b) (absPos i + 1) "instImplicit\"".toUTF8 0 := by
            rw [← hi2]
            exact lit_match (by rw [hv3]; decide) (by rw [absBytes, hv3]; decide) hr3
          rw [← ha3]
          by_cases hb3 : r3 = true
          · rw [ite_eq_left hb3] at h
            rw [ite_eq_left hb3]
            obtain ⟨i3, hi3, h⟩ := bind_eq_ok_iff.mp h
            rw [← Result.ok_injective h]
            refine ScanSim.ok ?_
            rw [absPos_add hi3, show absPos 14#usize = (14 : USize) from by
              apply USize.toNat_inj.mp; simp]
            rfl
          · rw [ite_eq_right hb3] at h
            rw [ite_eq_right hb3]
            -- written with escapes: decoded, then spelled
            obtain ⟨r, hr, h⟩ := bind_eq_ok_iff.mp h
            have hs := scan_string_sim hr
            rcases r with ⟨s2, e⟩ | er
            · rw [show scanString (absBytes b) (absPos i) = .ok (absString s2) (absPos e) from hs]
              simp only [] at h ⊢
              obtain ⟨o', ho, h⟩ := bind_eq_ok_iff.mp h
              have hdv := binder_info_of_string_refines ho
              rcases o' with _ | bi
              · rw [← hdv]
                simp only [Option.map_none]
                rw [err_val h]
                exact ScanErrSim.mk (t := .badBinderInfo) rfl (by simp)
              · rw [← hdv]
                simp only [Option.map_some, Result.ok.injEq] at h ⊢
                rw [← h]
                exact ScanSim.ok rfl
            · simp only [Result.ok.injEq] at h
              rw [← h]
              obtain ⟨t, ht⟩ := Option.ne_none_iff_exists'.mp (scan_string_err hr).2
              exact ScanSim.err (ScanErrSim.mk ht (by rw [(scan_string_err hr).1, ht]; rfl))

/-- `BinderInfoRefines` is a theorem: `scan_binder_info_refines` above. -/
theorem binderInfoRefines (b : Slice Std.U8) : BinderInfoRefines b :=
  fun _ _ h => scan_binder_info_refines h

private theorem scan_binder_expr_loop_aux (kf : KitFacts b) (hbi : BinderInfoRefines b)
    (f : Nat) :
    ∀ (w lam : Bool) (i : Std.Usize) (seen : Std.U32)
      (bi : frontend.scan_records.BinderInfoRec) (bd nm ty : Std.U64) o,
      b.length - i.val ≤ f →
      frontend.scan_scanner.scan_binder_expr_loop_loop w b lam i seen bi bd nm ty = ok o →
      ScanSim absExprRec o
        (if lam then
          scanLamExprLoop (absBytes b) (absPos i) w (absU32 seen) (absBinderInfoRec bi)
            (absU64 bd) (absU64 nm) (absU64 ty)
         else
          scanForallExprLoop (absBytes b) (absPos i) w (absU32 seen) (absBinderInfoRec bi)
            (absU64 bd) (absU64 nm) (absU64 ty)) := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro w lam i seen bi bd nm ty o hf h
    rw [frontend.scan_scanner.scan_binder_expr_loop_loop.eq_def] at h
    obtain ⟨res, hres, h⟩ := bind_eq_ok_iff.mp h
    have hstep := nextMember_step kf
      (L := fun p w' =>
        if lam then
          scanLamExprLoop (absBytes b) p w' (absU32 seen) (absBinderInfoRec bi)
            (absU64 bd) (absU64 nm) (absU64 ty)
        else
          scanForallExprLoop (absBytes b) p w' (absU32 seen) (absBinderInfoRec bi)
            (absU64 bd) (absU64 nm) (absU64 ty))
      (CL := fun p w' =>
        if w' && absU32 seen != 0 then .err ⟨p.toNat, .expectedKey⟩
        else if absU32 seen &&& 15 != 15 then .err ⟨p.toNat, .missingKey⟩
        else .ok (if lam then
                    .lam (absU64 nm) (absBinderInfoRec bi) (absU64 ty) (absU64 bd)
                  else
                    .forallE (absU64 nm) (absBinderInfoRec bi) (absU64 ty) (absU64 bd))
                 (p + 1))
      (DI := fun k p v =>
        match k with
        | .kBinderInfo =>
          if absU32 seen &&& 1 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else
            match scanBinderInfo (absBytes b) v with
            | .err err => .err err
            | .ok x e =>
              if _hj : p < e then
                (if lam then
                  scanLamExprLoop (absBytes b) e false (absU32 seen ||| 1) x
                    (absU64 bd) (absU64 nm) (absU64 ty)
                 else
                  scanForallExprLoop (absBytes b) e false (absU32 seen ||| 1) x
                    (absU64 bd) (absU64 nm) (absU64 ty))
              else .err ⟨p.toNat, .noProgress⟩
        | .kBody =>
          if absU32 seen &&& 2 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            if lam then
              scanLamExprLoop (absBytes b) e false (absU32 seen ||| 2) (absBinderInfoRec bi) x
                (absU64 nm) (absU64 ty)
            else
              scanForallExprLoop (absBytes b) e false (absU32 seen ||| 2) (absBinderInfoRec bi)
                x (absU64 nm) (absU64 ty))
        | .kName =>
          if absU32 seen &&& 4 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            if lam then
              scanLamExprLoop (absBytes b) e false (absU32 seen ||| 4) (absBinderInfoRec bi)
                (absU64 bd) x (absU64 ty)
            else
              scanForallExprLoop (absBytes b) e false (absU32 seen ||| 4) (absBinderInfoRec bi)
                (absU64 bd) x (absU64 ty))
        | .kType =>
          if absU32 seen &&& 8 != 0 then .err ⟨p.toNat, .duplicateKey⟩
          else natSlot (absBytes b) p v (fun x e =>
            if lam then
              scanLamExprLoop (absBytes b) e false (absU32 seen ||| 8) (absBinderInfoRec bi)
                (absU64 bd) (absU64 nm) x
            else
              scanForallExprLoop (absBytes b) e false (absU32 seen ||| 8) (absBinderInfoRec bi)
                (absU64 bd) (absU64 nm) x)
        | _ => .err ⟨p.toNat, .unknownKey⟩)
      (by
        intro p w'
        cases lam <;>
          simp only [Bool.false_eq_true, ite_false, ite_true] <;>
          [rw [scanForallExprLoop.eq_def]; rw [scanLamExprLoop.eq_def]] <;> rfl)
      (b.length - i.val) i w res (le_refl _) hres
    cases res with
    | Err er =>
      rw [← Result.ok_injective h]
      exact hstep.err
    | Ok p =>
      obtain ⟨mem, ni, nw⟩ := p
      simp only [uncurry_apply_pair] at h
      cases mem with
      | Close =>
        rw [hstep.close, zero_abs, mask_abs15]
        have hclose : ∀ (o' : core.result.Result
              (frontend.scan_records.ExprRec × Std.Usize) frontend.scan_records.ScanErr),
            (do let i1 ← lift (seen &&& 15#u32)
                if i1 != 15#u32 then
                  frontend.scan_scanner.err frontend.scan_records.ExprRec ni
                    frontend.scan_records.ErrTag.MissingKey
                else do
                  let er ← if lam then ok (frontend.scan_records.ExprRec.Lam nm bi ty bd)
                           else ok (frontend.scan_records.ExprRec.ForallE nm bi ty bd)
                  let i2 ← ni + 1#usize
                  ok (core.result.Result.Ok (er, i2))) = ok o' →
            ScanSim absExprRec o'
              (if seen &&& 15#u32 != 15#u32 then
                 ScanRes.err ⟨(absPos ni).toNat, .missingKey⟩
               else ScanRes.ok
                 (if lam then
                    ExprRec.lam (absU64 nm) (absBinderInfoRec bi) (absU64 ty) (absU64 bd)
                  else
                    ExprRec.forallE (absU64 nm) (absBinderInfoRec bi) (absU64 ty) (absU64 bd))
                 (absPos ni + 1)) := by
          intro o' h'
          obtain ⟨i1, hi1, h'⟩ := bind_eq_ok_iff.mp h'
          rw [lift_val hi1] at h'
          by_cases hm : (seen &&& 15#u32 != 15#u32) = true
          · rw [ite_eq_left hm] at h'
            rw [ite_eq_left hm, err_val h']
            exact ScanErrSim.mk (t := .missingKey) rfl (by simp)
          · rw [ite_eq_right hm] at h'
            rw [ite_eq_right hm]
            obtain ⟨er, her, h'⟩ := bind_eq_ok_iff.mp h'
            obtain ⟨i2, hi2, h'⟩ := bind_eq_ok_iff.mp h'
            rw [← Result.ok_injective h', ← absPos_add_one hi2]
            cases lam <;> simp only [Bool.false_eq_true, ite_false, ite_true] at her ⊢ <;>
              rw [← Result.ok_injective her] <;> rfl
        by_cases hnw : nw = true
        · rw [ite_eq_left hnw] at h
          by_cases hz : (seen != 0#u32) = true
          · rw [ite_eq_left hz] at h
            rw [ite_eq_left (by simp [hnw, hz]), err_val h]
            exact ScanErrSim.mk (t := .expectedKey) rfl (by simp)
          · rw [ite_eq_right hz] at h
            rw [ite_eq_right (by simp [hz])]
            exact hclose o h
        · rw [ite_eq_right hnw] at h
          rw [ite_eq_right (by simp [hnw])]
          exact hclose o h
      | Key k ks v =>
        have hks := next_member_ge (b.length - i.val) i w k ks v ni nw (le_refl _) hres
        have hilt := next_member_lt hres
        cases k <;>
          (rw [hstep.key]
           simp only [absKey]
           first
             | (rw [err_val h]; exact ScanErrSim.mk (t := .unknownKey) rfl (by simp))
             | -- the three `Nat` slots
               (obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
                have hb1' := dup_port hb1
                simp only [dup_abs1, dup_abs2, dup_abs4, dup_abs8]
                by_cases hd : b1 = true
                · rw [ite_eq_left hd] at h
                  rw [ite_eq_left (by rw [← hb1']; exact hd), err_val h]
                  exact ScanErrSim.mk (t := .duplicateKey) rfl (by simp)
                · rw [ite_eq_right hd] at h
                  rw [ite_eq_right (by rw [← hb1']; simpa using hd)]
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
                  cases r1 with
                  | Err er =>
                    rw [← Result.ok_injective h]
                    exact NatSlotStep.err (natSlot_step hr1)
                  | Ok pr =>
                    obtain ⟨x, e⟩ := pr
                    simp only [uncurry_apply_pair] at h
                    have hprog := slot_nat_prog hr1
                    rw [NatSlotStep.ok (natSlot_step hr1)]
                    obtain ⟨seen1, hseen1, h⟩ := bind_eq_ok_iff.mp h
                    simp only [or_abs2, or_abs4, or_abs8]
                    rw [← lift_val hseen1]
                    exact ih (b.length - e.val) (by omega) false lam e seen1 _ _ _ _ o
                      (le_refl _) h)
             | -- `binderInfo`: a sub-scanner, closed by the progress guard
               (obtain ⟨b1, hb1, h⟩ := bind_eq_ok_iff.mp h
                have hb1' := dup_port hb1
                simp only [dup_abs1]
                by_cases hd : b1 = true
                · rw [ite_eq_left hd] at h
                  rw [ite_eq_left (by rw [← hb1']; exact hd), err_val h]
                  exact ScanErrSim.mk (t := .duplicateKey) rfl (by simp)
                · rw [ite_eq_right hd] at h
                  rw [ite_eq_right (by rw [← hb1']; simpa using hd)]
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok_iff.mp h
                  cases r1 with
                  | Err er =>
                    rw [← Result.ok_injective h]
                    intro le hle
                    simp only [hbi v _ hr1 le hle]
                  | Ok pr =>
                    obtain ⟨x, e⟩ := pr
                    simp only [uncurry_apply_pair] at h
                    have hsub : scanBinderInfo (absBytes b) (absPos v)
                        = ScanRes.ok (absBinderInfoRec x) (absPos e) := hbi v _ hr1
                    simp only [hsub]
                    obtain ⟨b2, hb2, h⟩ := bind_eq_ok_iff.mp h
                    have hb2' := prog_val hb2
                    by_cases hp : b2 = true
                    · rw [ite_eq_left hp] at h
                      have hprog : ks.val < e.val := by rw [hb2'] at hp; simpa using hp
                      rw [dite_eq_left (absPos_lt.mpr hprog)]
                      obtain ⟨seen1, hseen1, h⟩ := bind_eq_ok_iff.mp h
                      simp only [or_abs1]
                      rw [← lift_val hseen1]
                      exact ih (b.length - e.val) (by omega) false lam e seen1 _ _ _ _ o
                        (le_refl _) h
                    · rw [ite_eq_right hp] at h
                      have hprog : ¬ ks.val < e.val := by
                        rw [hb2'] at hp; simpa using hp
                      rw [dite_eq_right (by rw [absPos_lt]; exact hprog), err_val h]
                      exact ScanErrSim.mk (t := .noProgress) rfl (by simp)))


/-- The binder loop at `lam = true`: `Scan/Scanner.lean:1115-1181 scanLamExprLoop`. -/
private theorem scan_binder_expr_loop_lam (kf : KitFacts b) (hbi : BinderInfoRefines b)
    {w : Bool} {i : Std.Usize} {seen : Std.U32} {bi : frontend.scan_records.BinderInfoRec}
    {bd nm ty : Std.U64} {o}
    (h : frontend.scan_scanner.scan_binder_expr_loop_loop w b true i seen bi bd nm ty
      = ok o) :
    ScanSim absExprRec o
      (scanLamExprLoop (absBytes b) (absPos i) w (absU32 seen) (absBinderInfoRec bi)
        (absU64 bd) (absU64 nm) (absU64 ty)) :=
  scan_binder_expr_loop_aux kf hbi (b.length - i.val) w true i seen bi bd nm ty o
    (le_refl _) h

/-- The binder loop at `lam = false`:
`Scan/Scanner.lean:1189-1255 scanForallExprLoop`. -/
private theorem scan_binder_expr_loop_forall (kf : KitFacts b)
    (hbi : BinderInfoRefines b)
    {w : Bool} {i : Std.Usize} {seen : Std.U32} {bi : frontend.scan_records.BinderInfoRec}
    {bd nm ty : Std.U64} {o}
    (h : frontend.scan_scanner.scan_binder_expr_loop_loop w b false i seen bi bd nm ty
      = ok o) :
    ScanSim absExprRec o
      (scanForallExprLoop (absBytes b) (absPos i) w (absU32 seen) (absBinderInfoRec bi)
        (absU64 bd) (absU64 nm) (absU64 ty)) :=
  scan_binder_expr_loop_aux kf hbi (b.length - i.val) w false i seen bi bd nm ty o
    (le_refl _) h

/-- **`scan_scanner::scan_lam_expr`** (con-leche:
`ConLeche/Frontend/Scan/Scanner.lean:1183-1187 scanLamExpr`). -/
theorem scan_lam_expr_refines_of (kf : KitFacts b) (hbi : BinderInfoRefines b)
    {i : Std.Usize} {o} (h : frontend.scan_scanner.scan_lam_expr b i = ok o) :
    ScanSim absExprRec o (scanLamExpr (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_lam_expr] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [scanLamExpr, brace_abs hc]
  by_cases hc1 : c = 123#u8
  · rw [ite_eq_left hc1] at h
    rw [ite_eq_left (beq_iff_eq.mpr hc1)]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    rw [← absPos_add_one hi2]
    rw [frontend.scan_scanner.scan_binder_expr_loop] at h
    exact scan_binder_expr_loop_lam kf hbi h
  · rw [ite_eq_right hc1] at h
    rw [ite_eq_right (by simp [hc1]), err_val h]
    exact ScanErrSim.mk (t := .expectedObject) rfl (by simp)

/-- **`scan_scanner::scan_forall_expr`** (con-leche:
`ConLeche/Frontend/Scan/Scanner.lean:1257-1261 scanForallExpr`). -/
theorem scan_forall_expr_refines_of (kf : KitFacts b) (hbi : BinderInfoRefines b)
    {i : Std.Usize} {o} (h : frontend.scan_scanner.scan_forall_expr b i = ok o) :
    ScanSim absExprRec o (scanForallExpr (absBytes b) (absPos i)) := by
  rw [frontend.scan_scanner.scan_forall_expr] at h
  obtain ⟨c, hc, h⟩ := bind_eq_ok_iff.mp h
  rw [scanForallExpr, brace_abs hc]
  by_cases hc1 : c = 123#u8
  · rw [ite_eq_left hc1] at h
    rw [ite_eq_left (beq_iff_eq.mpr hc1)]
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok_iff.mp h
    rw [← absPos_add_one hi2]
    rw [frontend.scan_scanner.scan_binder_expr_loop] at h
    exact scan_binder_expr_loop_forall kf hbi h
  · rw [ite_eq_right hc1] at h
    rw [ite_eq_right (by simp [hc1]), err_val h]
    exact ScanErrSim.mk (t := .expectedObject) rfl (by simp)

/-! ## The six, for the line scanner

`ScanObj.kitFacts` discharges `KitFacts b` and `binderInfoRefines` above
discharges `BinderInfoRefines b`, so these are the statements at the top of
the file, with no hypothesis but the port's own `= ok`. -/

/-- **`scan_scanner::scan_app_expr`** (`Scan/Scanner.lean:1109-1113 scanAppExpr`). -/
theorem scan_app_expr_refines {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_app_expr b i = ok o) :
    ScanSim absExprRec o (scanAppExpr (absBytes b) (absPos i)) :=
  scan_app_expr_refines_of (kitFacts b) h

/-- **`scan_scanner::scan_lam_expr`** (`Scan/Scanner.lean:1183-1187 scanLamExpr`). -/
theorem scan_lam_expr_refines {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_lam_expr b i = ok o) :
    ScanSim absExprRec o (scanLamExpr (absBytes b) (absPos i)) :=
  scan_lam_expr_refines_of (kitFacts b) (binderInfoRefines b) h

/-- **`scan_scanner::scan_forall_expr`**
(`Scan/Scanner.lean:1257-1261 scanForallExpr`). -/
theorem scan_forall_expr_refines {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_forall_expr b i = ok o) :
    ScanSim absExprRec o (scanForallExpr (absBytes b) (absPos i)) :=
  scan_forall_expr_refines_of (kitFacts b) (binderInfoRefines b) h

/-- **`scan_scanner::scan_let_expr`** (`Scan/Scanner.lean:1340-1344 scanLetExpr`). -/
theorem scan_let_expr_refines {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_let_expr b i = ok o) :
    ScanSim absExprRec o (scanLetExpr (absBytes b) (absPos i)) :=
  scan_let_expr_refines_of (kitFacts b) h

/-- **`scan_scanner::scan_const_expr`** (`Scan/Scanner.lean:1396-1400 scanConstExpr`). -/
theorem scan_const_expr_refines {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_const_expr b i = ok o) :
    ScanSim absExprRec o (scanConstExpr (absBytes b) (absPos i)) :=
  scan_const_expr_refines_of (kitFacts b) h

/-- **`scan_scanner::scan_proj_expr`** (`Scan/Scanner.lean:1460-1464 scanProjExpr`). -/
theorem scan_proj_expr_refines {i : Std.Usize} {o}
    (h : frontend.scan_scanner.scan_proj_expr b i = ok o) :
    ScanSim absExprRec o (scanProjExpr (absBytes b) (absPos i)) :=
  scan_proj_expr_refines_of (kitFacts b) h

end Step

end ConRon.Refine2.Frontend
