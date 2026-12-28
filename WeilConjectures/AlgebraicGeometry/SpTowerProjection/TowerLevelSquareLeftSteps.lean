/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelDerivedPullback
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationRepresentativesTensor

/-!
# Steps of the pro-étale side of the compatibility of the realization square

The realization of the tensor comparison of the derived pullback on localizations and the
naturality squares and cancellations entering the pro-étale side of the compatibility of the
realization square (`AlgebraicGeometry.ProEtale.SpTowerProjection.realizationSquare_left`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The realization of the tensor product of the comparisons `upperStarQIso`. -/
theorem realizationSquare_left_tensorHom
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
      ((upperStarQIso A f P).hom ⊗ₘ (upperStarQIso A f Q).hom) =
      (Functor.uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X) ⋙
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory).map
        (Prod.mkHom (upperStarQIso A f P).hom (upperStarQIso A f Q).hom) := by
  rw [MonoidalCategory.tensorHom_def]
  rfl

/-- The realization of the inverse of the representative tensor identification, followed by the
realization of the identification itself, is the identity. -/
theorem realizationSquare_left_μ_tensorIso
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj P))
    (hQ' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj Q)) :
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso X A).inv.app (⟨_, hP'⟩, ⟨_, hQ'⟩)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso X A).hom.app (⟨_, hP'⟩, ⟨_, hQ'⟩)) = 𝟙 _ := by
  rw [← Functor.map_comp]
  exact (congrArg _ ((realizationRepresentativesTensorIso X A).inv_hom_id_app
    (⟨_, hP'⟩, ⟨_, hQ'⟩))).trans (CategoryTheory.Functor.map_id _ _)

/-- The realization of the tensor comparison of the derived pullback on localizations, followed by
the comparison of the realization with its derived functor, with the tensor comparison of the
localization written through the representative tensor identification. -/
theorem realizationSquare_left_comparison_factors
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj P))
    (hQ' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj Q)) :
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        (((ProEtale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1} A))
          f).app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj Q)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((upperStarQIso A f P).hom ⊗ₘ (upperStarQIso A f Q).hom) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso X A).inv.app (⟨_, hP'⟩, ⟨_, hQ'⟩)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
        ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
          (Sheaf (ProEt.topology X)
            (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
            (.up ℤ) (.up ℤ) (.up ℤ))).obj
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj P,
           ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj Q)) =
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).leftDerivedFunctor.map
          (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (upperStarQIso A f (P ⊗ Q)).hom ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj (P ⊗ Q)) ≫
      DerivedCategory.Q.map (((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex
        (.up ℤ)).map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).app P).app Q)) := by
  have h₃ :
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (((ProEtale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1} A))
            f).app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj Q)) ≫
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          ((upperStarQIso A f P).hom ⊗ₘ (upperStarQIso A f Q).hom) ≫
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.μ DerivedCategory.Q
            (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
              (.up ℤ)).obj P)
            (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
              (.up ℤ)).obj Q)) =
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).leftDerivedFunctor.map
            (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)) ≫
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (upperStarQIso A f (P ⊗ Q)).hom ≫
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (DerivedCategory.Q.map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
            (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f)).app P).app Q)) := by
    have h₃ := congrArg (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
      (leftDerivedUpperStarTensorComparison_app_app_Q A f P Q)
    simp only [Functor.map_comp] at h₃
    exact h₃
  have h₄ :
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (DerivedCategory.Q.map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
            (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f)).app P).app Q)) ≫
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
            (Sheaf (ProEt.topology X)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
              (.up ℤ) (.up ℤ) (.up ℤ))).obj
            (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
              (.up ℤ)).obj P,
             ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
              (.up ℤ)).obj Q)) =
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj (P ⊗ Q)) ≫
        DerivedCategory.Q.map (((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex
          (.up ℤ)).map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
            (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).app P).app Q)) := by
    have h₄ := (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.naturality
      (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
        (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f)).app P).app Q)
    simp only [Functor.comp_map] at h₄
    exact h₄
  rw [← h₄]
  exact (reassoc_of% h₃) _


end AlgebraicGeometry.ProEtale.SpTowerProjection
