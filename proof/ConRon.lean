/-
con-ron's proof library: the Aeneas model of `crates/con-ron-core`
(`ConRon.Generated`, produced by `scripts/extract.sh`), the refinement tier
that is still stated about it (`ConRon.Refine`), and the `DeclC` dump of §3.6.

**Task #97-SWAP moved the checker.**  `crates/con-ron-core` is the ARENA now
(DESIGN.md §8): the `Expr`-tree checker `ConRon.Refine` was grown over is
deleted, and the modules of that proof, set aside as `ConRon.RefineOld` at
the swap, were deleted at task #97-PRUNE (they are in git history).  What is
imported below is the modules whose SUBJECT survived the swap (34 since
task #105's unused-code sweep deleted the ones with nothing live left), in tier
order: the runtime primitives (`Nat`, `HashMap`, `HashMap2`), the
representation-free types (`Name`, `Level`, `PropWhen`, `Expr`, `ExprOps`,
`Env`, `FEnv`, `Canon`), the `core_k` readers and shape guards, the pinned
data (`Basis*`, `StdAxioms`, `TrustAxioms`) and the `con-ron-pins/2` decoder
(`Pins*`); and `Fixpoint`, the `partial_fixpoint` admissibility lemma and
`partial_induct` tactic of task #99-PFIX.  Every one of them is in
`ConRon.MainTheorem.Stages`'s import closure (checked mechanically at task #97-PRUNE),
so every lemma here is on the verified chain.

`ConRon/Refine/README.md` has the tier map.  The arena checker itself is a
separate library root (`ConRonArena`, `ConRon.Arena.*`) and is not imported
here.
-/
import ConRon.Generated
import ConRon.Refine.SimpSets
import ConRon.Refine.Fixpoint
import ConRon.Refine.Abs
import ConRon.Refine.Nat
import ConRon.Refine.HashMap
import ConRon.Refine.HashMapWF
import ConRon.Refine.HashMap2
import ConRon.Refine.HashMap2WF
import ConRon.Refine.Name
import ConRon.Refine.Level
import ConRon.Refine.PropWhen
import ConRon.Refine.Expr
import ConRon.Refine.ExprOps
import ConRon.Refine.ExprOpsFields
import ConRon.Refine.ExprOpsSubst
import ConRon.Refine.ExprOpsMeta
import ConRon.Refine.LevelCmpBase
import ConRon.Refine.LevelFlat
import ConRon.Refine.LevelNF
import ConRon.Refine.LevelCanon
import ConRon.Refine.LevelCmp
import ConRon.Refine.Env
import ConRon.Refine.FEnv
import ConRon.Refine.CoreKBase
import ConRon.Refine.BasisNames
import ConRon.Refine.BasisRaw
import ConRon.Refine.CoreKNames
import ConRon.Refine.PropRead
import ConRon.Refine.PinsDec
import ConRon.Refine.PinsBytes
import ConRon.Refine.PinsAbs
import ConRon.Refine.PinsRecords
import ConRon.Refine.PinsRun
import ConRon.Refine.StdAxioms
import ConRon.Refine.TrustAxioms
import ConRon.Dump.Pins
