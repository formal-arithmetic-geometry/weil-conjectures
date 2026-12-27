/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelDerivedPullback

/-!
# Steps of the level side of the compatibility of the realization square

The naturality squares entering the level side of the compatibility of the
realization square (`AlgebraicGeometry.ProEtale.SpTowerProjection.realizationSquare_right`).
They do not depend on the core of the compatibility, so they are kept apart from it.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The naturality of the comparison of the pullback with its derived functor on complexes with
respect to the realization tensor identification on `Y`. -/
theorem realizationSquare_right_factors_naturality
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
        ((totalTensor.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)).obj
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P,
            ((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)) ≫
      DerivedCategory.Q.map (((proEtaleConstantRingPullback A f).mapHomologicalComplex
        (.up ℤ)).map (realizationTotalIso Y A P Q).hom) =
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        (DerivedCategory.Q.map ((realizationTotalTensorIso Y A).hom.app (P, Q))) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj (P ⊗ Q)) :=
  ((proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.naturality
    ((realizationTotalTensorIso Y A).hom.app (P, Q))).symm

/-- The naturality of the inverse realization square with respect to the tensor comparison of
the localization. -/
theorem realizationSquare_right_square_naturality
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (realizationPullbackSquare A f).inv.app
        (((ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y).obj
          (DerivedCategory.Q.obj P)).obj (DerivedCategory.Q.obj Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)) =
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).leftDerivedFunctor.map
          (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)) ≫
      (realizationPullbackSquare A f).inv.app (DerivedCategory.Q.obj (P ⊗ Q)) :=
  ((realizationPullbackSquare A f).inv.naturality
    (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)).symm

/-- The inverse realization square on a localization, followed by the comparisons with the
derived functors on complexes, is the realization of the comparison `upperStarQIso`. -/
theorem realizationSquare_right_square_Q
    (P : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (realizationPullbackSquare A f).inv.app (DerivedCategory.Q.obj P) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P) ≫
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app P) =
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (upperStarQIso A f P).hom ≫
        (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj P) := by
  rw [← realizationPullbackSquare_hom_app_Q, Iso.inv_hom_id_app_assoc]

/-- The inverse realization square on the tensor comparison of the localization, followed by
the comparisons with the derived functors on complexes. -/
theorem realizationSquare_right_square_μ
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (realizationPullbackSquare A f).inv.app
        (((ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y).obj
          (DerivedCategory.Q.obj P)).obj (DerivedCategory.Q.obj Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app (P ⊗ Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj (P ⊗ Q)) ≫
      DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app (P ⊗ Q)) =
    (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
        ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).leftDerivedFunctor.map
          (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (upperStarQIso A f (P ⊗ Q)).hom ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj (P ⊗ Q)) := by
  rw [reassoc_of% realizationSquare_right_square_naturality A f P Q,
    realizationSquare_right_square_Q A f (P ⊗ Q)]

end AlgebraicGeometry.ProEtale.SpTowerProjection
