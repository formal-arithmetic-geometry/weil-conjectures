/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelDerivedPullback
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationResolving
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTotalTensor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelSquareDiagramChase

/-!
# The core of the level side of the compatibility of the realization square

On a pair of realization representatives, a tensor comparison `μ` of the derived constant-ring
pullback admitting a tensor comparison model with unit pure ordinary comparison, conjugated by the
realization square and followed by the realization tensor identification, is the localization of
the realization of the tensor comparison `δ` of the pullback of complexes, up to the level tensor
identifications on `Y` (`realizationSquare_core`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A functor out of a product composed after a product of functors, on a pair of morphisms. -/
private theorem comp_prod_map_mkHom {C₁ C₂ D₁ D₂ E : Type*} [Category* C₁] [Category* C₂]
    [Category* D₁] [Category* D₂] [Category* E] (F : C₁ ⥤ D₁) (G : C₂ ⥤ D₂) (T : D₁ × D₂ ⥤ E)
    {a₁ b₁ : C₁} {a₂ b₂ : C₂} (f₁ : a₁ ⟶ b₁) (f₂ : a₂ ⟶ b₂) :
    (F.prod G ⋙ T).map (Prod.mkHom f₁ f₂) = T.map (Prod.mkHom (F.map f₁) (G.map f₂)) :=
  rfl

/-- The tensor of the realization square, followed by the realization of the comparisons of
the pullback with the derived functors on complexes, factors through the comparisons on `Y`. -/
theorem realizationSquare_core_tensor_square
    (CSX : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology X)
      (proEtaleConstantRing X A))
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    CSX.tensor.map (Prod.mkHom
        ((realizationPullbackSquare A f).hom.app (DerivedCategory.Q.obj P))
        ((realizationPullbackSquare A f).hom.app (DerivedCategory.Q.obj Q))) ≫
      ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory.prod
          (sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategory ⋙ CSX.tensor).map
        (Prod.mkHom (upperStarQIso A f P).hom (upperStarQIso A f Q).hom) ≫
      CSX.tensor.map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj P))
        ((sfIntrinsicModuleEquivalence X A).functor.mapDerivedCategoryFactors.hom.app
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj Q))) =
      ((proEtaleConstantRingPullback A f).mapDerivedCategory.prod
          (proEtaleConstantRingPullback A f).mapDerivedCategory ⋙ CSX.tensor).map
        (Prod.mkHom
          ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
          ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
      CSX.tensor.map (Prod.mkHom
        ((proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P))
        ((proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q))) ≫
      CSX.tensor.map (Prod.mkHom
        (DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app P))
        (DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app Q))) := by
  rw [comp_prod_map_mkHom, comp_prod_map_mkHom, prod_map_mkHom_comp₃, prod_map_mkHom_comp₃,
    realizationPullbackSquare_hom_app_Q, realizationPullbackSquare_hom_app_Q]

/-- The naturality of a tensor comparison `μ` of the derived constant-ring pullback with respect
to the comparisons of the realization with the derived functor on complexes. -/
theorem realizationSquare_core_naturality
    (CSY : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology Y)
      (proEtaleConstantRing Y A))
    (CSX : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology X)
      (proEtaleConstantRing X A))
    (μ : CSY.tensor ⋙ (proEtaleConstantRingPullback A f).mapDerivedCategory ≅
      ((proEtaleConstantRingPullback A f).mapDerivedCategory.prod
        (proEtaleConstantRingPullback A f).mapDerivedCategory) ⋙ CSX.tensor)
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    μ.hom.app ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.obj
          (DerivedCategory.Q.obj P),
        (sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategory.obj
          (DerivedCategory.Q.obj Q)) ≫
      ((proEtaleConstantRingPullback A f).mapDerivedCategory.prod
          (proEtaleConstantRingPullback A f).mapDerivedCategory ⋙ CSX.tensor).map
        (Prod.mkHom
          ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
          ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) =
    (CSY.tensor ⋙ (proEtaleConstantRingPullback A f).mapDerivedCategory).map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
      μ.hom.app (DerivedCategory.Q.obj
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P),
        DerivedCategory.Q.obj
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)) :=
  (μ.hom.naturality _).symm

/-- The tensor of the comparisons of the pullback with the derived functor on complexes, and of
their inverses, compose to the identity. -/
theorem realizationSquare_core_tensor_hom_inv
    (CSX : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology X)
      (proEtaleConstantRing X A))
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    CSX.tensor.map (Prod.mkHom
        ((proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P))
        ((proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q))) ≫
      CSX.tensor.map (Prod.mkHom
        ((proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.inv.app
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P))
        ((proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.inv.app
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q))) =
      𝟙 _ := by
  rw [← Functor.map_comp]
  exact (congrArg CSX.tensor.map (by ext <;> simp)).trans (CategoryTheory.Functor.map_id _ _)

/-- The tensor comparison `μ` on the localizations of the realizations of two representatives,
followed by the tensor comparison model, is the pullback of the inverse model comparison on `Y`. -/
theorem realizationSquare_core_model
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
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q) :
    μ.hom.app (DerivedCategory.Q.obj
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P),
        DerivedCategory.Q.obj
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)) ≫
      CSX.tensor.map (Prod.mkHom
        ((proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P))
        ((proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q))) ≫
      TBX.comparison.inv.app (⟨_, M₀.kflat _ hP.1 hP.2⟩, ⟨_, M₀.kflat _ hQ.1 hQ.2⟩) ≫
      DerivedCategory.Q.map (M₀.chain
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P)
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)) =
    (proEtaleConstantRingPullback A f).mapDerivedCategory.map (TBY.comparison.inv.app
        (⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P, hP.1⟩,
          ⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q,
            hQ.1⟩)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
        ((totalTensor.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)).obj
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P,
            ((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)) := by
  have hd := M₀.derived
    (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P)
    (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)
    hP.1 hQ.1 hP.2 hQ.2
  have hiso : (tensorModelIso.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)
      CSX TBX
      (((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).obj
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P))
      (((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).obj
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q))
      (M₀.kflat _ hP.1 hP.2) (M₀.kflat _ hQ.1 hQ.2)).hom =
      TBX.comparison.hom.app (⟨_, M₀.kflat _ hP.1 hP.2⟩, ⟨_, M₀.kflat _ hQ.1 hQ.2⟩) := rfl
  have hisoY : (tensorModelIso.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)
      CSY TBY (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P)
      (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)
      hP.1 hQ.1).inv = TBY.comparison.inv.app
        (⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P, hP.1⟩,
          ⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q,
            hQ.1⟩) := rfl
  rw [hiso, hisoY] at hd
  exact levelSquare_inv_chase _ _
    (μ.hom_inv_id_app (DerivedCategory.Q.obj
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P),
      DerivedCategory.Q.obj
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)))
    _ _ (realizationSquare_core_tensor_hom_inv A f CSX P Q) _ _
    (TBX.comparison.inv_hom_id_app (⟨_, M₀.kflat _ hP.1 hP.2⟩, ⟨_, M₀.kflat _ hQ.1 hQ.2⟩))
    _ _ _ hd

/-- The naturality of the inverse model comparison on `X` with respect to the comparison of the
realization with the pullback. -/
theorem realizationSquare_core_model_naturality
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
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q)
    (hP' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj P))
    (hQ' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj Q)) :
    CSX.tensor.map (Prod.mkHom
        (DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app P))
        (DerivedCategory.Q.map
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app Q))) ≫
      TBX.comparison.inv.app (⟨_, hP'.1⟩, ⟨_, hQ'.1⟩) =
    TBX.comparison.inv.app (⟨_, M₀.kflat _ hP.1 hP.2⟩, ⟨_, M₀.kflat _ hQ.1 hQ.2⟩) ≫
      DerivedCategory.Q.map
        ((totalTensor.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)).map
          (Prod.mkHom
            ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app P)
            ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app Q))) :=
  TBX.comparison.inv.naturality (Prod.mkHom
    (ObjectProperty.homMk (X := ⟨_, M₀.kflat _ hP.1 hP.2⟩) (Y := ⟨_, hP'.1⟩)
      ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app P))
    (ObjectProperty.homMk (X := ⟨_, M₀.kflat _ hQ.1 hQ.2⟩) (Y := ⟨_, hQ'.1⟩)
      ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app Q)))

/-- `chain_realization_model`, with the realization tensor identification on `X` written as a
component of `realizationTotalTensorIso`. -/
theorem realizationSquare_core_chain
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
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    DerivedCategory.Q.map
        ((totalTensor.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)).map
          (Prod.mkHom
            ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app P)
            ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app Q))) ≫
      DerivedCategory.Q.map ((realizationTotalTensorIso X A).hom.app
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj P,
          ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
            (.up ℤ)).obj Q)) =
    DerivedCategory.Q.map (M₀.chain
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P)
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)) ≫
      DerivedCategory.Q.map (((proEtaleConstantRingPullback A f).mapHomologicalComplex
        (.up ℤ)).map (realizationTotalIso Y A P Q).hom) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom
        (.up ℤ)).app (P ⊗ Q)) ≫
      DerivedCategory.Q.map (((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex
        (.up ℤ)).map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).app P).app Q)) :=
  (chain_realization_model A f CSY TBY CSX TBX μ M₀ hM₀ P Q).symm

open Functor in
/-- The core of the level side of the compatibility of the realization square on
representatives. -/
theorem realizationSquare_core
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
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hP : realizationRepresentatives Y A P) (hQ : realizationRepresentatives Y A Q)
    (hP' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj P))
    (hQ' : realizationRepresentatives X A
      (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) f).mapHomologicalComplex
        (.up ℤ)).obj Q)) :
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
    (CSY.tensor ⋙ (proEtaleConstantRingPullback A f).mapDerivedCategory).map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app P)
        ((sfIntrinsicModuleEquivalence Y A).functor.mapDerivedCategoryFactors.hom.app Q)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategory.map (TBY.comparison.inv.app
        (⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P, hP.1⟩,
          ⟨((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q,
            hQ.1⟩)) ≫
      (proEtaleConstantRingPullback A f).mapDerivedCategoryFactors.hom.app
        ((totalTensor.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)).obj
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P,
            ((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)) ≫
      DerivedCategory.Q.map (((proEtaleConstantRingPullback A f).mapHomologicalComplex
        (.up ℤ)).map (realizationTotalIso Y A P Q).hom) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom
        (.up ℤ)).app (P ⊗ Q)) ≫
      DerivedCategory.Q.map (((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex
        (.up ℤ)).map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).app P).app Q)) := by
  exact realization_chase_core _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (realizationSquare_core_tensor_square A f CSX P Q)
    (realizationSquare_core_naturality A f CSY CSX μ P Q)
    (realizationSquare_core_model A f CSY TBY CSX TBX μ M₀ P Q hP hQ)
    (realizationSquare_core_model_naturality A f CSY TBY CSX TBX μ M₀ P Q hP hQ hP' hQ')
    (realizationSquare_core_chain A f CSY TBY CSX TBX μ M₀ hM₀ P Q)

end AlgebraicGeometry.ProEtale.SpTowerProjection
