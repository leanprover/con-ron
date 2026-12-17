/-
`ConRon.Refine.LevelCanon` -- domination and the canonical forms of the port's
normal forms (task #220, con-leche #678): `piece_le` is con-leche's `pieceLe`,
`norm_le` is con-leche's `listLe` of the abstracted lists, and comparing the
minimised normal forms as sets (`nf_minimize`, `nf_canon_eq`) decides equality
at every assignment for `NFOK` normal forms (con-leche's `minimize_ext`, on the
port's lists and set-guards).
-/
import ConRon.Refine.LevelCmpBase

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine.Level

open ConLeche.Level (Key pieceEval evalList Holds pieceLe listLe)

theorem piece_le_refines {a b : level.Piece} (ha : PieceWF a) (hb : PieceWF b) {c : Bool}
    (h : level.piece_le a b = ok c) : c = pieceLe (absKey a) a.k.val (absKey b) b.k.val := by
  sorry

theorem norm_le_refines {a b : alloc.vec.Vec level.Piece} (ha : NFWF a) (hb : NFWF b) {c : Bool}
    (h : level.norm_le a b = ok c) : c = listLe (absNF a) (absNF b) := by
  sorry

/-- **The canonical forms decide equality.** -/
theorem canon_eq_iff {a b ma mb : alloc.vec.Vec level.Piece} (ha : NFWF a) (hoa : NFOK (absNF a))
    (hb : NFWF b) (hob : NFOK (absNF b)) (hma : level.nf_minimize a = ok ma)
    (hmb : level.nf_minimize b = ok mb) {c : Bool} (h : level.nf_canon_eq ma mb = ok c) :
    c = true ↔ ∀ φ, evalList φ (absNF a) = evalList φ (absNF b) := by
  sorry

end ConRon.Refine.Level
