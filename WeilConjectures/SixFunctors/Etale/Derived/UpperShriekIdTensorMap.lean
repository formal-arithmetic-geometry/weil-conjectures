/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionTensorMapRightAdjointUniqId
public import WeilConjectures.AlgebraicGeometry.SfIdentityProjectionNormalization
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IdentitySquareBaseChange

/-!
# The tensor map of the exceptional inverse image along an identity

The tensor map `R(𝟙)^! A ⊗ᴸ L(𝟙)^* B ⟶ R(𝟙)^!(A ⊗ᴸ B)`
(`AlgebraicGeometry.Etale.lowerShriekRightAdjointTensorMap`) is, through `R(𝟙)^! ≅ 𝟭`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekIdIso`) and `L(𝟙)^* ≅ 𝟭`, the identity
(`AlgebraicGeometry.Etale.lowerShriekRightAdjointTensorMap_id_comp_rightDerivedUpperShriekIdIso`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale



attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf


variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- **The tensor map of `R(𝟙)^!` is the identity**, through `R(𝟙)^! ≅ 𝟭` and `L(𝟙)^* ≅ 𝟭`: the
transpose under `R(𝟙)_! ⊣ R(𝟙)^!` of `R(𝟙)_!(R(𝟙)^! A ⊗ᴸ L(𝟙)^* B) ≅ R(𝟙)_! R(𝟙)^! A ⊗ᴸ B ⟶ A ⊗ᴸ B`
followed by `R(𝟙)^! ≅ 𝟭` is `(R(𝟙)^! ≅ 𝟭) ⊗ᴸ (L(𝟙)^* ≅ 𝟭)`. -/
lemma rightDerivedUpperShriekAdjunction_id_homEquiv_comp_rightDerivedUpperShriekIdIso
    (X : Scheme.{u})
    (A B : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekAdjunction Λ (𝟙 X)).homEquiv _ _
        (inv ((projectionIso Λ (𝟙 X) ((R(𝟙 X)^![Λ]).obj A)).hom.app B) ≫
          ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
            ((rightDerivedUpperShriekAdjunction Λ (𝟙 X)).counit.app A)).app B) ≫
      (rightDerivedUpperShriekIdIso Λ X).hom.app
        (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj A).obj B) =
      ((derivedTensor (ModuleCat.{u + 1} Λ) X).map
          ((rightDerivedUpperShriekIdIso Λ X).hom.app A)).app _ ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj A).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom.app B) := by
  rw [rightDerivedUpperShriekIdIso_eq]
  refine Adjunction.projectionTensorMap_comp_rightAdjointUniq_id_of_curriedTensor
    (rightDerivedUpperShriekAdjunction Λ (𝟙 X))
    (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X)
    (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X) (derivedTensor (ModuleCat.{u + 1} Λ) X) rfl
    (fun V M ↦ (projectionIso Λ (𝟙 X) V).hom.app M) (fun V M ↦ ?_) A B
  have h := SupportedTrace.identityProjectionNormalization Λ X V M
  have he : rightDerivedLowerShriekIdIsoOfLowerStar (ModuleCat.{u + 1} Λ) X =
      rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) X := rfl
  rw [he] at h
  exact h

end AlgebraicGeometry.Etale
