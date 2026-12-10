/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelSquareCore

/-!
# The level side of the compatibility of the realization square

On a pair of realization representatives, the conjugate through the realization square of a
tensor comparison `μ` of the derived constant-ring pullback admitting a tensor comparison model with
unit pure ordinary comparison, followed by the realization tensor identification, is the
localization of the realization of the tensor comparison `δ` of the pullback of complexes
(`realizationSquare_right`).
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

/-- The pullback of the realization of the tensor comparison of the localization, followed by the
pullback of the representative tensor identification, is the identity. -/
theorem realizationSquare_right_μ_tensorIso
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q) :
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.μ DerivedCategory.Q P Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
          ((realizationRepresentativesTensorIso Y A).hom.app (⟨P, hP⟩, ⟨Q, hQ⟩))) = 𝟙 _ := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact (congrArg _ ((congrArg _ ((realizationRepresentativesTensorIso Y A).inv_hom_id_app
    (⟨P, hP⟩, ⟨Q, hQ⟩))).trans (CategoryTheory.Functor.map_id _ _))).trans
    (CategoryTheory.Functor.map_id _ _)

/-- The pullback of the hypothesis `hY` of `realizationSquare_right`. -/
theorem realizationSquare_right_pullback_tensor
    (CSY : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology Y)
      (proEtaleConstantRing Y A))
    (TBY : Models.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A) CSY)
    (aY : Functor.uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y) ⋙
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory) ⋙ CSY.tensor)
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q)
    (hY : (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
            ((realizationRepresentativesTensorIso Y A).hom.app (⟨P, hP⟩, ⟨Q, hQ⟩)) ≫
          aY.hom.app (_root_.DerivedCategory.Q.obj P, _root_.DerivedCategory.Q.obj Q) ≫
          CSY.tensor.map (Prod.mkHom
            ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
            ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
          TBY.comparison.inv.app (⟨_, hP.1⟩, ⟨_, hQ.1⟩) ≫
          _root_.DerivedCategory.Q.map ((realizationTotalTensorIso Y A).hom.app (P, Q)) =
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app
          ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
            (Sheaf (ProEt.topology Y)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
              (.up ℤ) (.up ℤ) (.up ℤ))).obj (P, Q))) :
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
          ((realizationRepresentativesTensorIso Y A).hom.app (⟨P, hP⟩, ⟨Q, hQ⟩))) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        (aY.hom.app (DerivedCategory.Q.obj P, DerivedCategory.Q.obj Q)) ≫
      (CSY.tensor ⋙ (proEtaleConstantRingPullback A f).mapDerivedCategory).map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map (TBY.comparison.inv.app
        (⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P, hP.1⟩,
          ⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q,
            hQ.1⟩)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        (DerivedCategory.Q.map ((realizationTotalTensorIso Y A).hom.app (P, Q))) =
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map
      ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app (P ⊗ Q)) := by
  have h := congrArg (proEtaleConstantRingPullback A f).mapDerivedCategory.map hY
  simp only [Functor.map_comp] at h
  exact h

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

open Functor in
/-- The level side of the compatibility of the realization square on representatives, composed
with the identification of the target with the localization of a total tensor. -/
theorem realizationSquare_right
    (CSY : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology Y)
      (proEtaleConstantRing Y A))
    (TBY : Models.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A) CSY)
    (CSX : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology X)
      (proEtaleConstantRing X A))
    (TBX : Models.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A) CSX)
    (μ : CSY.tensor ⋙ (proEtaleConstantRingPullback A f).mapDerivedCategory ≅
      ((proEtaleConstantRingPullback A f).mapDerivedCategory.prod
        (proEtaleConstantRingPullback A f).mapDerivedCategory) ⋙ CSX.tensor)
    (M₀ : TensorComparisonModel.{u + 1, u, u + 1} (ProEt.topology Y) (ProEt.topology X)
      (proEtaleConstantRing Y A) (proEtaleConstantRing X A) (proEtaleConstantRingPullback A f)
      CSY CSX TBY TBX μ)
    (hM₀ : UnitTensorPure A f M₀.ordinary)
    (aY : uncurry.obj (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y) ⋙
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory) ⋙ CSY.tensor)
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q)
    (hY : (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.map
            ((realizationRepresentativesTensorIso Y A).hom.app (⟨P, hP⟩, ⟨Q, hQ⟩)) ≫
          aY.hom.app (_root_.DerivedCategory.Q.obj P, _root_.DerivedCategory.Q.obj Q) ≫
          CSY.tensor.map (Prod.mkHom
            ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
            ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
          TBY.comparison.inv.app (⟨_, hP.1⟩, ⟨_, hQ.1⟩) ≫
          _root_.DerivedCategory.Q.map ((realizationTotalTensorIso Y A).hom.app (P, Q)) =
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app
          ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
            (Sheaf (ProEt.topology Y)
              (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
              (.up ℤ) (.up ℤ) (.up ℤ))).obj (P, Q)))
    (hP' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj P))
    (hQ' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj Q)) :
    (realizationPullbackSquare A f).inv.app
        (((ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) Y).obj
          (DerivedCategory.Q.obj P)).obj (DerivedCategory.Q.obj Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map
        (aY.hom.app (DerivedCategory.Q.obj P, DerivedCategory.Q.obj Q)) ≫
      μ.hom.app ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.obj
          (DerivedCategory.Q.obj P),
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.obj
          (DerivedCategory.Q.obj Q)) ≫
      CSX.tensor.map (Prod.mkHom
        ((realizationPullbackSquare A f).hom.app (DerivedCategory.Q.obj P))
        ((realizationPullbackSquare A f).hom.app (DerivedCategory.Q.obj Q))) ≫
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
          (LaxMonoidal.μ DerivedCategory.Q P Q)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.map
          (upperStarQIso A f (P ⊗ Q)).hom ≫
      (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj (P ⊗ Q)) ≫
      DerivedCategory.Q.map (((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex
        (.up ℤ)).map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).app P).app Q)) := by
  exact realization_chase_rest _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (realizationSquare_core A f CSY TBY CSX TBX μ M₀ hM₀ P Q hP hQ hP' hQ')
    (realizationSquare_right_factors_naturality A f P Q) _
    (realizationSquare_right_μ_tensorIso A f P Q hP hQ)
    (realizationSquare_right_pullback_tensor A f CSY TBY aY P Q hP hQ hY)
    (realizationSquare_right_square_naturality A f P Q)
    (realizationSquare_right_square_Q A f (P ⊗ Q))

end AlgebraicGeometry.ProEtale.SpTowerProjection
