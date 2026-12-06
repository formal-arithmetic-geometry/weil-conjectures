/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelAdjunctionRealization

/-!
# The representative equation of the level inverse-image realization

The level inverse-image realization `integralExceptionalProLevelInverse` is selected by its
equation on cochain representatives; this file records this equation for the selected
isomorphism.

## Main statements

* `integralExceptionalProLevelInverse_hom_app_Q`: the representative equation.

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

/-- `integralExceptionalProLevelInverse` on the image of a cochain complex. -/
theorem integralExceptionalProLevelInverse_hom_app_Q {T S : Scheme.{u}} (g : T ⟶ S)
    (Q' : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) (n : ℕ)
    (D : CoefficientDerivedImage ((Q'.lift n).modules) (Q'.right n) (Q'.levelAdj n))
    (K : CochainComplex (coefficientLevelModules (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProLevelInverse l E g Q' n D).hom.app (DerivedCategory.Q.obj K) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
        ((integralExceptionalProRealization l E S n).mapDerivedCategoryFactors.hom.app K) ≫
      (ProEtale.upperStar
        (ModuleCat.{u + 1}
          (ULift.{u + 1}
            (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategoryFactors.hom.app
        (((integralExceptionalProRealization l E S n).mapHomologicalComplex (.up ℤ)).obj K) =
    (integralExceptionalProRealization l E T n).mapDerivedCategory.map
      (D.inverseFactors.hom.app K) ≫
      (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app
        (((Q'.lift n).modules.mapHomologicalComplex (.up ℤ)).obj K) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (integralExceptionalProInverse l E g Q' n).inv (.up ℤ)).app K) :=
  (integralExceptionalProLevelInverse_existsUnique l E g Q' n D).exists.choose_spec K

end WeilConjectures
