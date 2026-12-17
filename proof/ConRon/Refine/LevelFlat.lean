/-
`ConRon.Refine.LevelFlat` -- the cheap stage of the level comparison (task
#220, con-leche #678): `level::flat` is exact, `flat_le_from` and
`flat_beq_from` are con-leche's `flatLe` and list equality of the abstracted
readings, and the two simple-level fast paths are con-leche's.

The port's `flat_ins_from` orders bases by the port's hash, not Lean's
(DESIGN.md §3.2), so `flat` is not con-leche's `flat` literally; only its value
`evalFlat` is, which is all the soundness of the cheap stage reads.
-/
import ConRon.Refine.LevelCmpBase

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine.Level

/-- An offset base, abstracted. -/
def absFlatPiece (e : level.FlatPiece) : ConLeche.Level × Nat := (absLevel e.base, e.k.val)

/-- A cheap reading, as con-leche's `Flat`. -/
def absFlat (v : alloc.vec.Vec level.FlatPiece) : ConLeche.Level.Flat := v.val.map absFlatPiece

/-- Every base is a well-formed level. -/
def FlatWF (v : alloc.vec.Vec level.FlatPiece) : Prop := ∀ e ∈ v.val, LevelWF e.base

theorem is_zero_level_refines {l : level.Level} (hl : LevelWF l) {b : Bool}
    (h : level.is_zero_level l = ok b) : b = (absLevel l == .zero) := by
  sorry

theorem is_simple_refines {l : level.Level} (hl : LevelWF l) {b : Bool}
    (h : level.is_simple l = ok b) : b = ConLeche.Level.isSimple (absLevel l) := by
  sorry

theorem simple_le_refines {l r : level.Level} (hl : LevelWF l) (hr : LevelWF r) {c : Bool}
    (h : level.simple_le l r = ok c) : c = ConLeche.Level.simpleLe (absLevel l) (absLevel r) := by
  sorry

/-- **The cheap reading is exact.** -/
theorem flat_exact {l : level.Level} (hl : LevelWF l) {fs : alloc.vec.Vec level.FlatPiece}
    (h : level.flat l = ok fs) :
    FlatWF fs ∧ ∀ φ, ConLeche.Level.evalFlat φ (absFlat fs) = ConLeche.Level.eval φ (absLevel l) := by
  sorry

theorem flat_le_from_refines {a b : alloc.vec.Vec level.FlatPiece} (ha : FlatWF a)
    (hb : FlatWF b) {c : Bool} (h : level.flat_le_from a b 0#usize = ok c) :
    c = ConLeche.Level.flatLe (absFlat a) (absFlat b) := by
  sorry

theorem flat_beq_from_sound {a b : alloc.vec.Vec level.FlatPiece} (ha : FlatWF a)
    (hb : FlatWF b) (h : level.flat_beq_from a b 0#usize = ok true) : absFlat a = absFlat b := by
  sorry

end ConRon.Refine.Level
