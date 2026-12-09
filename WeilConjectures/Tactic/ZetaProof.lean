/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Init
public meta import Lean.Elab.Tactic.BuiltinTactic

/-!
# The tactic `zeta_proof`

`zeta_proof tac` runs the tactic sequence `tac` on the goal, and then replaces every `let` in the
resulting proof term by its value.

The kernel checks a `let` in a proof by adding the bound variable, with its value, to the local
context. When the proof compares a term written with such a variable to the same term written
out (for instance `F.obj C` against `F.obj (G.obj M)`, where `C := G.obj M`), the kernel unfolds
`Functor.obj` on both sides before it tries the arguments, and may evaluate large functors on
concrete objects. After the substitution both sides are written out and agree syntactically.
This is meant for long proofs which name many objects with `let`.
-/

public meta section

namespace ZetaProof

open Lean Meta Elab Tactic

/-- Replace every `let` in `e` by its value. -/
partial def zetaAll (e : Expr) : Expr :=
  e.replace fun
    | .letE _ _ v b _ => some (zetaAll (b.instantiate1 (zetaAll v)))
    | _ => none

/-- `zeta_proof tac` closes the goal with the proof term produced by `tac`, in which every `let`
is replaced by its value. -/
elab "zeta_proof " tac:tacticSeq : tactic => withMainContext do
  let g ← getMainGoal
  let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
  let gs ← Tactic.run m.mvarId! (evalTactic tac)
  unless gs.isEmpty do
    throwError "zeta_proof: the tactics leave {gs.length} unsolved goal(s)"
  let pf ← instantiateMVars m
  if pf.hasExprMVar then
    throwError "zeta_proof: the proof term contains metavariables"
  g.assign (zetaAll pf)
  replaceMainGoal []

end ZetaProof
