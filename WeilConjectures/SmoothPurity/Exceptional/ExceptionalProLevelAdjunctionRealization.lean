/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProSupportRealization
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProSupportRealization

/-!
# Realization of the level inverse images

For a morphism `g : T ⟶ S` and a pro-étale ordinary image of `g`, the level-`n` derived inverse
image of a coefficient derived image is compared, through the finite pro-étale realizations `ρ`,
with the exact derived inverse image `D(g^*)` of pro-étale sheaves of
`ULift (𝒪_E/ϖⁿ⁺¹)`-modules.

## Main definitions

* `integralExceptionalProLevelInverse`: the derived inverse-image realization
  `D.inverse ⋙ Dρ_T ≅ Dρ_S ⋙ D(g^*)`, fixed on every cochain representative by
  `integralExceptionalProInverse`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SheafOfModules
namespace WeilConjectures

open ProSupportRealization

attribute [local irreducible] integralExceptionalProRealization ProEtale.upperStar
  ProEtale.lowerStar
attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The derived inverse-image realization `D.inverse ⋙ Dρ_T ≅ Dρ_S ⋙ D(g^*)` exists and is
unique subject to being induced by `integralExceptionalProInverse` on every cochain
representative. -/
theorem integralExceptionalProLevelInverse_existsUnique {T S : Scheme.{u}} (g : T ⟶ S)
    (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) (n : ℕ)
    (D : CoefficientDerivedImage ((P.lift n).modules) (P.right n) (P.levelAdj n)) :
    ∃! e : D.inverse ⋙ (integralExceptionalProRealization l E T n).mapDerivedCategory ≅
      (integralExceptionalProRealization l E S n).mapDerivedCategory ⋙
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory,
      ∀ J, e.hom.app (DerivedCategory.Q.obj J) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
          ((integralExceptionalProRealization l E S n).mapDerivedCategoryFactors.hom.app J) ≫
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g
          ).mapDerivedCategoryFactors.hom.app
          (((integralExceptionalProRealization l E S n).mapHomologicalComplex (.up ℤ)).obj J) =
      (integralExceptionalProRealization l E T n).mapDerivedCategory.map
          (D.inverseFactors.hom.app J) ≫
        (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app
          ((((P.lift n).modules).mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (integralExceptionalProInverse l E g P n).inv (.up ℤ)).app J) :=
  exactSquare ((P.lift n).modules) (integralExceptionalProRealization l E S n)
    (integralExceptionalProRealization l E T n)
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g)
    D.inverse (integralExceptionalProRealization l E S n).mapDerivedCategory
    (integralExceptionalProRealization l E T n).mapDerivedCategory
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory
    (integralExceptionalProRealization l E S n).mapDerivedCategoryFactors
    (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategoryFactors
    D.inverseFactors (integralExceptionalProInverse l E g P n).symm

/-- The derived inverse-image realization `D.inverse ⋙ Dρ_T ≅ Dρ_S ⋙ D(g^*)`, fixed on every
cochain representative by `integralExceptionalProInverse`. -/
def integralExceptionalProLevelInverse {T S : Scheme.{u}} (g : T ⟶ S)
    (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) (n : ℕ)
    (D : CoefficientDerivedImage ((P.lift n).modules) (P.right n) (P.levelAdj n)) :
    D.inverse ⋙ (integralExceptionalProRealization l E T n).mapDerivedCategory ≅
      (integralExceptionalProRealization l E S n).mapDerivedCategory ⋙
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory :=
  (integralExceptionalProLevelInverse_existsUnique l E g P n D).exists.choose

end WeilConjectures
