/-
`ConRon.Refine.LevelNF` -- the port's normal form is exact (task #220,
con-leche #678): every operation of `level::norm_go` keeps `NFOK` and computes
con-leche's value (`evalList`), and so does `norm_go`, under the memo's
invariant `MemoInv`.
-/
import ConRon.Refine.LevelCmpBase

open Aeneas Aeneas.Std Result
open ConRon.Generated ConRon.Generated.kernel

namespace ConRon.Refine.Level

open ConLeche.Level (Key pieceEval evalList Holds pieceLe listLe)

/-- What `norm_go l pre` computes: `l`, or `imax u l` where `pre` is the
normal form of `u`. -/
def preEvalL (φ : ConLeche.Name → Nat) : Option (List (Key × Nat)) → ConLeche.Level → Nat
  | none, l => ConLeche.Level.eval φ l
  | some a, l => if ConLeche.Level.eval φ l = 0 then 0 else Max.max (evalList φ a) (ConLeche.Level.eval φ l)

theorem memo_new_inv {m : Memo}
    (h : ron.hashmap.HashMap.new level.Level (alloc.vec.Vec level.Piece) = ok m) : MemoInv m := by
  sorry

theorem norm_go_spec {l : level.Level} {pre : Option (alloc.vec.Vec level.Piece)} {memo : Memo}
    {r : alloc.vec.Vec level.Piece} {memo' : Memo} (hl : LevelWF l)
    (hpre : ∀ a, pre = some a → NFWF a ∧ NFOK (absNF a)) (hm : MemoInv memo)
    (h : level.norm_go l pre memo = ok (r, memo')) :
    MemoInv memo' ∧ NFWF r ∧ NFOK (absNF r) ∧
      ∀ φ, evalList φ (absNF r) = preEvalL φ (pre.map absNF) (absLevel l) := by
  sorry

end ConRon.Refine.Level
