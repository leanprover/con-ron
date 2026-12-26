/- The source of `deep_congruence.ndjson` (task #226), exported with lean4export at v4.37.0 as
   `lean4export DeepCongruence -- deepCongruence`.

   `left n` and `right n` are `n` nested applications of `T.s`, built by two different steps, so the two
   sides are only equal argument by argument: the comparison recurses once per application.  The theorem is
   added without Lean's kernel. -/
import Lean
open Lean Elab Command
inductive T where
  | z
  | s (t : T)
noncomputable def left (n : Nat) : T :=
  Nat.rec (motive := fun _ => T) .z (fun _ r => .s r) n
noncomputable def right (n : Nat) : T :=
  Nat.rec (motive := fun _ => T) .z (fun i r => .s (Nat.rec (motive := fun _ => T) r (fun _ _ => r) i)) n
elab "#thm " n:ident " : " t:term " := " v:term : command => liftTermElabM do
  let t ← Term.elabTermEnsuringType t (mkSort .zero)
  Term.synthesizeSyntheticMVarsNoPostponing
  let t ← instantiateMVars t
  let v ← withOptions (debug.skipKernelTC.set · true) do
    let v ← Term.elabTerm v none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars v
  withOptions (debug.skipKernelTC.set · true) do
    addDecl (.thmDecl { name := n.getId, levelParams := [], type := t, value := v })
#thm deepCongruence : left 800000 = right 800000 := Eq.refl (left 800000)
