/-
# `ConRon.Bridge.Core.Sim.Attr` — the attributes of the `sim` tactic

Registration only (an extension is usable from the next module on):

* `@[sim]` files a lemma under the HEAD CONSTANT of the program it is about: the
  twin's in `Sim … m c` and `Rd … m …`, con-leche's in `Cn … c …`;
* `@[simrel]` files a relation between two PURE terms, `dv st a b`, under the
  head constant of con-leche's `b`;
* `sim_simp` normalises the two programs, `sim_grind` closes conditions.
-/
module

public import Lean

public meta section

open Lean Meta

namespace ConRon.Bridge.Core

/-- con-leche: none — the program a judgement is filed under, by position. -/
def simProgram? (e : Expr) : Option Expr :=
  let args := e.getAppArgs
  match e.getAppFn.constName? with
  | some `ConRon.Bridge.Core.Sim => args[7]?
  | some `ConRon.Bridge.Core.Rd => args[2]?
  | some `ConRon.Bridge.Core.Cn => args[5]?
  | _ => none

abbrev SimIndex := SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name))

def mkSimIndex (n : Name := by exact decl_name%) : IO SimIndex :=
  registerSimpleScopedEnvExtension {
    name := n
    initial := {}
    addEntry := fun m (k, n) => m.insert k ((m.getD k #[]).push n) }

initialize simExt : SimIndex ← mkSimIndex
initialize simrelExt : SimIndex ← mkSimIndex

def addKeyed (ext : SimIndex) (key : Expr → MetaM (Option Expr)) (decl : Name)
    (kind : AttributeKind) : AttrM Unit := do
  let ty := (← getConstInfo decl).type
  let k ← MetaM.run' <| forallTelescope ty fun _ concl => do
    let some p ← key concl | throwError "no program to file this under:{indentExpr concl}"
    let some k := p.getAppFn.constName? | throwError "no head constant:{indentExpr p}"
    pure k
  ext.add (k, decl) kind

initialize registerBuiltinAttribute {
  name := `sim
  descr := "a step of the `sim` tactic"
  add := fun decl _ kind => addKeyed simExt (fun e => pure (simProgram? e)) decl kind }

initialize registerBuiltinAttribute {
  name := `simrel
  descr := "a relation between two pure terms, for the `sim` tactic"
  add := fun decl _ kind => do
    addKeyed simrelExt (fun e => pure (e.getAppArgs.back?)) decl kind
    -- and under the twin's datum, for a goal that asks for con-leche's
    let ty := (← getConstInfo decl).type
    if let some k ← MetaM.run' <| forallTelescope ty fun _ concl =>
        pure (concl.appFn!.appArg!.getAppFn.constName?) then
      simrelExt.add (`twin ++ k, decl) kind }

end ConRon.Bridge.Core

/-- Normalisation of the two programs by `sim`. -/
register_simp_attr sim_simp

/-- Facts for `sim`'s conditions. -/
register_grind_attr sim_grind
