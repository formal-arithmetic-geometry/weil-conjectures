/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalSystemInterfaces

/-!
# The derived open evaluation and the open adjunction units

For a pro-étale compact-support construction `P` over a compactification `c`, the derived open
evaluation `P.openDerivedEvaluation n : P.derivedOpen ⋙ PZ_n ≅ PX_n ⋙ P.levelDerivedOpen n` is
compatible with the units of the system open adjunction `P.derivedOpenAdjunction` and the level
open adjunction `P.levelDerivedOpenAdjunction n`, through the inverse-image evaluation of the
derived open image.

## Main statements

* `AlgebraicGeometry.ExceptionalProCompactSupport.openDerivedEvaluation_unit`: the units of the
  system and level open adjunctions are compatible with the derived open evaluation.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits SheafOfModules
namespace AlgebraicGeometry

attribute [local semireducible] exceptionalProSystemDerived exceptionalProLevelDerived

variable {O : Type (u + 1)} [CommRing O] {ell : O}
  {X Y : Scheme.{u}} {f : X ⟶ Y} {c : Compactification f}
  {PX : ExceptionalProEvaluation X O ell} {PY : ExceptionalProEvaluation Y O ell}
  {PZ : ExceptionalProEvaluation c.Z O ell}

/-- The derived open evaluation is compatible with the units of the system and level open
adjunctions: evaluating the system unit and the inverse-image evaluation is the level unit
followed by the level inverse image of the inverse derived open evaluation. -/
theorem ExceptionalProCompactSupport.openDerivedEvaluation_unit
    (P : ExceptionalProCompactSupport O ell c PX PY PZ) (n : ℕ)
    (M : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology X) O ell)) :
    (PX.evaluation n).map (P.val.derivedOpenAdjunction.unit.app M) ≫
      (P.val.openDerived.inverseEvaluation n).hom.app (P.val.derivedOpen.obj M) =
    (P.val.levelDerivedOpenAdjunction n).unit.app ((PX.evaluation n).obj M) ≫
      (P.val.openDerived.level n).inverse.map ((P.val.openDerivedEvaluation n).inv.app M) := by
  sorry

end AlgebraicGeometry
