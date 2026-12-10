/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelSquareChase

/-!
# The pro-étale side of the compatibility of the realization square

On a pair of realization representatives, the pro-étale tensor comparison of the derived pullback
followed by the realization tensor identification is the localization of the realization of the
tensor comparison `δ` of the pullback of complexes (`realizationSquare_left`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The realization of the tensor comparison of the derived pullback on localizations. -/
private lemma realizationSquare_left_comparison
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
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

/-- The naturality of the comparison of the realization with its derived functor with respect
to the tensor comparison `δ` of the pullback. -/
private lemma realizationSquare_left_factors_naturality
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        (DerivedCategory.Q.map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f)).app P).app Q)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app _ =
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

/-- The realization of the tensor product of the comparisons `upperStarQIso`. -/
private lemma realizationSquare_left_tensorHom
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
      ((upperStarQIso A f P).hom ⊗ₘ (upperStarQIso A f Q).hom) =
      (Functor.uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X) ⋙
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory).map
        (Prod.mkHom (upperStarQIso A f P).hom (upperStarQIso A f Q).hom) := by
  rw [MonoidalCategory.tensorHom_def]
  rfl

/-- The realization of the tensor comparison of the localization, followed by the realization of
the representative tensor identification, is the identity. -/
private lemma realizationSquare_left_μ_tensorIso
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj P))
    (hQ' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj Q)) :
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
      (Functor.LaxMonoidal.μ DerivedCategory.Q
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
          (.up ℤ)).obj P)
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
          (.up ℤ)).obj Q)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso X A).hom.app (⟨_, hP'⟩, ⟨_, hQ'⟩)) = 𝟙 _ := by
  rw [← Functor.map_comp]
  exact (congrArg _ ((realizationRepresentativesTensorIso X A).inv_hom_id_app
    (⟨_, hP'⟩, ⟨_, hQ'⟩))).trans (CategoryTheory.Functor.map_id _ _)

/-- The left-hand side of the compatibility of the realization square on representatives,
composed with the identification of the target with the localization of a total tensor. -/
theorem realizationSquare_left
    (CSX : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology X)
      (proEtaleConstantRing X A))
    (TBX : Models.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A) CSX)
    (aX : Functor.uncurry.obj
        (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) X) ⋙
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory) ⋙ CSX.tensor)
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj P))
    (hQ' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj Q))
    (h₂ : (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
            ((realizationRepresentativesTensorIso X A).hom.app (⟨_, hP'⟩, ⟨_, hQ'⟩)) ≫
          aX.hom.app (DerivedCategory.Q.obj
              (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
                (.up ℤ)).obj P), DerivedCategory.Q.obj
              (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
                (.up ℤ)).obj Q)) ≫
          CSX.tensor.map (Prod.mkHom
            ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app _)
            ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app _)) ≫
          TBX.comparison.inv.app (⟨_, hP'.1⟩, ⟨_, hQ'.1⟩) ≫
          DerivedCategory.Q.map ((realizationTotalTensorIso X A).hom.app (_, _)) =
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
            (Sheaf (ProEt.topology X)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
              (.up ℤ) (.up ℤ) (.up ℤ))).obj
            (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
              (.up ℤ)).obj P,
             ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
              (.up ℤ)).obj Q))) :
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        (((ProEtale.leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} (ULift.{u + 1} A))
          f).app (DerivedCategory.Q.obj P)).app (DerivedCategory.Q.obj Q)) ≫
      aX.hom.app ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A))
          f).leftDerivedFunctor.obj (DerivedCategory.Q.obj P),
        (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).leftDerivedFunctor.obj
          (DerivedCategory.Q.obj Q)) ≫
      ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.prod
          (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory ⋙ CSX.tensor).map
        (Prod.mkHom (upperStarQIso A f P).hom (upperStarQIso A f Q).hom) ≫
      CSX.tensor.map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app _)
        ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app _)) ≫
      TBX.comparison.inv.app (⟨_, hP'.1⟩, ⟨_, hQ'.1⟩) ≫
      DerivedCategory.Q.map ((realizationTotalTensorIso X A).hom.app (_, _)) =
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
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).app P).app Q)) :=
  realization_chase_left _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (aX.hom.naturality (Prod.mkHom (upperStarQIso A f P).hom (upperStarQIso A f Q).hom))
    (realizationSquare_left_tensorHom A f P Q)
    (realizationSquare_left_μ_tensorIso A f P Q hP' hQ') h₂
    (realizationSquare_left_comparison A f P Q) (realizationSquare_left_factors_naturality A f P Q)

end AlgebraicGeometry.ProEtale.SpTowerProjection
