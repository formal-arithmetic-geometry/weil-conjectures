/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.Specialization.NormalizePrecoherent

/-!
# `normalize_precoherent` in the local context of the goal

The tactic `normalize_precoherent'` runs `normalize_precoherent` in the local context of the main
goal, so that it can be used after `intro` or inside `have` blocks whose goals mention local
hypotheses.
-/

@[expose] public section

namespace AlgebraicGeometry.ProEtale.CondensedRing

/-- `normalize_precoherent`, run in the local context of the main goal. -/
elab "normalize_precoherent'" : tactic => Lean.Elab.Tactic.withMainContext do
  Lean.Elab.Tactic.evalTactic (← `(tactic| normalize_precoherent))

end AlgebraicGeometry.ProEtale.CondensedRing
