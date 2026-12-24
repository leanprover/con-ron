/-
# `ConRon.Bridge.Core.Sim.Eqs` — con-leche's definitions that `sim` unfolds

In a module of its own, before the bridge's: the attribute makes the definitions'
equation lemmas, and a module that privately imports another one that has made
them cannot make them again.
-/
module

public import ConRon.Bridge.Core.Sim.Attr
public import ConLeche.Cached.CoreC

public section

open ConLeche

attribute [sim_simp] Expr.peelPis Expr.numArgs Expr.binderDom lamProj? Expr.isLit
  Cached.whnfEasy
  Option.map_none Option.map_some Bool.false_or Bool.true_or Bool.true_and
  Bool.false_and Bool.and_true Bool.and_false bind_pure
