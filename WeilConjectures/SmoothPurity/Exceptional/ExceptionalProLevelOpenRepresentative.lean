/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelAdjunctionRealization

/-!
# The representative equation of the level open realization

The level open realization `integralExceptionalProLevelOpen` is selected by its equation on
cochain representatives; this file records this equation for the selected isomorphism.

## Main statements

* `integralExceptionalProLevelOpen_hom_app_Q`: the representative equation.

## Implementation details

The kernel check of the equation compares the selected isomorphism with the predicate of its
`ExistsUnique` statement, which is expensive; the equation is therefore isolated in this file,
and the files using it do not repeat this comparison.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SheafOfModules
namespace WeilConjectures

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
  {PX : ExceptionalProEvaluation X (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PY : ExceptionalProEvaluation Y (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PZ : ExceptionalProEvaluation c.Z (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  (P : ExceptionalProCompactSupport (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) c PX PY PZ)

/-- `integralExceptionalProLevelOpen` on the image of a cochain complex. -/
theorem integralExceptionalProLevelOpen_hom_app_Q (n : ℕ)
    (J : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProLevelOpen l E c P n).hom.app (DerivedCategory.Q.obj J) ≫
        (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
          ((integralExceptionalProRealization l E X n).mapDerivedCategoryFactors.hom.app J) ≫
        (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i
          ).mapDerivedCategoryFactors.hom.app
          (((integralExceptionalProRealization l E X n).mapHomologicalComplex (.up ℤ)).obj J) =
      (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
          ((P.val.levelOpenFactors n).hom.app J) ≫
        (integralExceptionalProRealization l E c.Z n).mapDerivedCategoryFactors.hom.app
          (((P.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (integralExceptionalProOpen l E c P n).inv (.up ℤ)).app J) :=
  (integralExceptionalProLevelOpen_existsUnique l E c P n).exists.choose_spec J

end WeilConjectures
