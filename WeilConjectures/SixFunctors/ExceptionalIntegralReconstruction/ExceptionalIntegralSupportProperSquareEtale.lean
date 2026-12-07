/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportProperSquareCounit
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalFiniteRealization
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalFiniteRealization
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProSupportRealization

/-!
# The étale level inverse-image realization

For a morphism `g : X ⟶ Y` and a strict étale ordinary image of `g`, the level-`n` derived
inverse image of a coefficient derived image is compared, through the finite étale realizations,
with the exact derived inverse image `D(g^*)` of étale sheaves of `ULift (𝒪_E/ϖⁿ⁺¹)`-modules.
The derived direct-image realization `integralExceptionalEtaleDerivedRight` is the mate of the
inverse of this comparison.

## Main definitions

* `integralExceptionalEtaleLevelInverse`: the derived inverse-image realization
  `D.inverse ⋙ DΦ_X ≅ DΦ_Y ⋙ D(g^*)`, fixed on every cochain representative by
  `integralExceptionalEtaleInverse`.

## Main statements

* `integralExceptionalEtaleDerivedRight_hom_app_eq_mateEquiv`: the derived direct-image
  realization is the mate of the inverse of `integralExceptionalEtaleLevelInverse`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SheafOfModules
namespace WeilConjectures

attribute [local instance 5000] AlgebraicGeometry.strictEtaleSystemDerived
  AlgebraicGeometry.strictEtaleLevelDerived

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {X Y : Scheme.{u}} (g : X ⟶ Y)
  (A : StrictEtaleOrdinaryImage (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) g)

/-- The derived inverse-image realization `D.inverse ⋙ DΦ_X ≅ DΦ_Y ⋙ D(g^*)` exists and is
unique subject to being induced by `integralExceptionalEtaleInverse` on every cochain
representative. -/
theorem integralExceptionalEtaleLevelInverse_existsUnique (n : ℕ)
    (B : CoefficientDerivedImage (A.lift n).modules (A.right n) (A.levelAdj n)) :
    ∃! e : B.inverse ⋙ (integralExceptionalEtaleRealization l E X n).mapDerivedCategory ≅
      (integralExceptionalEtaleRealization l E Y n).mapDerivedCategory ⋙
        (Etale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory,
      ∀ J, e.hom.app (DerivedCategory.Q.obj J) ≫
        (Etale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
          ((integralExceptionalEtaleRealization l E Y n).mapDerivedCategoryFactors.hom.app J) ≫
        (Etale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g
          ).mapDerivedCategoryFactors.hom.app
          (((integralExceptionalEtaleRealization l E Y n).mapHomologicalComplex (.up ℤ)).obj J) =
      (integralExceptionalEtaleRealization l E X n).mapDerivedCategory.map
          (B.inverseFactors.hom.app J) ≫
        (integralExceptionalEtaleRealization l E X n).mapDerivedCategoryFactors.hom.app
          ((((A.lift n).modules).mapHomologicalComplex (.up ℤ)).obj J) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (integralExceptionalEtaleInverse l E g A n).hom (.up ℤ)).app J) :=
  ProSupportRealization.exactSquare ((A.lift n).modules)
    (integralExceptionalEtaleRealization l E Y n)
    (integralExceptionalEtaleRealization l E X n)
    (Etale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g)
    B.inverse (integralExceptionalEtaleRealization l E Y n).mapDerivedCategory
    (integralExceptionalEtaleRealization l E X n).mapDerivedCategory
    (Etale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory
    (integralExceptionalEtaleRealization l E Y n).mapDerivedCategoryFactors
    (integralExceptionalEtaleRealization l E X n).mapDerivedCategoryFactors
    (Etale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategoryFactors
    B.inverseFactors (integralExceptionalEtaleInverse l E g A n)

/-- The derived inverse-image realization `D.inverse ⋙ DΦ_X ≅ DΦ_Y ⋙ D(g^*)`, fixed on every
cochain representative by `integralExceptionalEtaleInverse`. -/
def integralExceptionalEtaleLevelInverse (n : ℕ)
    (B : CoefficientDerivedImage (A.lift n).modules (A.right n) (A.levelAdj n)) :
    B.inverse ⋙ (integralExceptionalEtaleRealization l E X n).mapDerivedCategory ≅
      (integralExceptionalEtaleRealization l E Y n).mapDerivedCategory ⋙
        (Etale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory :=
  (integralExceptionalEtaleLevelInverse_existsUnique l E g A n B).exists.choose

/-- `integralExceptionalEtaleLevelInverse` on the image of a cochain complex. -/
theorem integralExceptionalEtaleLevelInverse_hom_app_Q (n : ℕ)
    (B : CoefficientDerivedImage (A.lift n).modules (A.right n) (A.levelAdj n))
    (J : CochainComplex (strictEtaleLevel Y (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalEtaleLevelInverse l E g A n B).hom.app (DerivedCategory.Q.obj J) ≫
      (Etale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
        ((integralExceptionalEtaleRealization l E Y n).mapDerivedCategoryFactors.hom.app J) ≫
      (Etale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g
        ).mapDerivedCategoryFactors.hom.app
        (((integralExceptionalEtaleRealization l E Y n).mapHomologicalComplex (.up ℤ)).obj J) =
    (integralExceptionalEtaleRealization l E X n).mapDerivedCategory.map
        (B.inverseFactors.hom.app J) ≫
      (integralExceptionalEtaleRealization l E X n).mapDerivedCategoryFactors.hom.app
        ((((A.lift n).modules).mapHomologicalComplex (.up ℤ)).obj J) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
        (integralExceptionalEtaleInverse l E g A n).hom (.up ℤ)).app J) :=
  (integralExceptionalEtaleLevelInverse_existsUnique l E g A n B).exists.choose_spec J

/-- The ordinary inverse-image realization is compatible with the counits. -/
theorem integralExceptionalEtaleInverse_counit (n : ℕ)
    (N : strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) :
    (integralExceptionalEtaleInverse l E g A n).hom.app ((A.right n).obj N) ≫
      (Etale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).map
        ((integralExceptionalEtaleRight l E g A n).hom.app N) ≫
      (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).counit.app
        ((integralExceptionalEtaleRealization l E X n).obj N) =
    (integralExceptionalEtaleRealization l E X n).map ((A.levelAdj n).counit.app N) := by
  have h := (integralExceptionalEtaleInverse_existsUnique l E g A n).choose_spec.1
    ((A.right n).obj N) N ((A.levelAdj n).counit.app N)
  rw [(A.levelAdj n).homEquiv_unit, (A.levelAdj n).right_triangle_components] at h
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit] at h
  rw [← h]
  exact Iso.hom_inv_id_app_assoc _ _ _


/-- The derived direct-image realization `integralExceptionalEtaleDerivedRight` is the mate of the
inverse of the derived inverse-image realization `integralExceptionalEtaleLevelInverse`. -/
theorem integralExceptionalEtaleDerivedRight_hom_app_eq_mateEquiv (n : ℕ)
    (B : CoefficientDerivedImage (A.lift n).modules (A.right n) (A.levelAdj n))
    (V : DerivedCategory (strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n)) :
    (integralExceptionalEtaleDerivedRight l E g A n B).hom.app V =
      (mateEquiv B.adjunction (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g
        ).mapDerivedCategoryRightDerivedAdjunction
        (.mk _ _ _ _ (integralExceptionalEtaleLevelInverse l E g A n B).inv)).app V := by
  have : IsGrothendieckAbelian.{u + 1} (strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) := isGrothendieckAbelian_coefficientUniverse _
  exact ExceptionalIntegralReconstruction.realized_eq_mateEquiv B _
    (integralExceptionalEtaleInverse_counit l E g A n)
    (integralExceptionalEtaleLevelInverse_hom_app_Q l E g A n B)
    (fun J ↦ (integralExceptionalEtaleDerivedRight_existsUnique l E g A n B).choose_spec.1 J) V

end WeilConjectures
