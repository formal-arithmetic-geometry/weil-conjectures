/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelOrdinaryIdentity
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTotalTensor
public import WeilConjectures.Mathlib.Algebra.Homology.Monoidal

/-!
# The total pullback tensor comparison through the realization

A chain map `TotM(p F_Y P, p F_Y Q) ⟶ p TotM(F_Y P, F_Y Q)` given on every summand by a unit pure
ordinary tensor comparison of the constant-ring pullback `p` is, through the realization squares,
the total tensor comparison of the pullback of pro-étale sheaves.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory Opposite MonoidalCategory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme WeilConjectures.SemilinearSections

variable (A : Type u) [CommRing A] [Finite A] {X Y : Scheme.{u}} (f : X ⟶ Y)

section TotalTensor

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) (R : Sheaf J CommRingCat.{u + 1})

/-- The total tensor product of morphisms of complexes on a summand. -/
theorem tensorSummand_totalTensor_map_f
    {K₁ K₂ L₁ L₂ : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1} J R) ℤ}
    (f₁ : K₁ ⟶ L₁) (f₂ : K₂ ⟶ L₂) (p q k : ℤ) (h : p + q = k) :
    tensorSummand.{u + 1, u, u + 1} J R K₁ K₂ p q k h ≫
      ((totalTensor.{u + 1, u, u + 1} J R).map (Prod.mkHom f₁ f₂)).f k =
    ordinaryTensorHom.{u + 1, u, u + 1} J R (f₁.f p) (f₂.f q) ≫
      tensorSummand.{u + 1, u, u + 1} J R L₁ L₂ p q k h := by
  unfold tensorSummand ordinaryTensorHom totalTensor WeilConjectures.coefficientTotalTensor
  rw [Functor.uncurry_obj_map, HomologicalComplex.comp_f]
  erw [HomologicalComplex.ι_mapBifunctorMap_assoc, HomologicalComplex.ι_mapBifunctorMap]
  simp only [HomologicalComplex.id_f, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp, curriedTensor_map_app, curriedTensor_obj_map]
  rw [MonoidalCategory.whiskerLeft_id]
  erw [Category.id_comp, MonoidalCategory.tensorHom_def,
    Category.assoc]

end TotalTensor

/-- A diagram chase on a summand of a total tensor complex. -/
theorem summand_chase {C : Type*} [Category* C]
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ : C}
    (ι : a₀ ⟶ a₁) (c : a₁ ⟶ a₂) (t : a₂ ⟶ a₃) (an : a₃ ⟶ a₄) (d : a₄ ⟶ a₅)
    (o : a₀ ⟶ b₁) (pι : b₁ ⟶ a₂) (x : b₁ ⟶ b₂) (y : b₂ ⟶ a₃) (aa : b₂ ⟶ b₃) (z : b₃ ⟶ a₄)
    (δ' : b₃ ⟶ b₄) (ι' : b₄ ⟶ a₅) (m : a₁ ⟶ a₆) (aa₂ : a₀ ⟶ b₅) (ι'' : b₅ ⟶ a₆)
    (tX : a₆ ⟶ a₅) (tX' : b₅ ⟶ b₄)
    (h₁ : ι ≫ c = o ≫ pι) (h₂ : pι ≫ t = x ≫ y) (h₃ : y ≫ an = aa ≫ z)
    (h₄ : z ≫ d = δ' ≫ ι') (h₅ : ι ≫ m = aa₂ ≫ ι'') (h₆ : ι'' ≫ tX = tX' ≫ ι')
    (h : o ≫ x ≫ aa ≫ δ' = aa₂ ≫ tX') :
    ι ≫ c ≫ t ≫ an ≫ d = ι ≫ m ≫ tX := by
  rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄, reassoc_of% h₅, h₆, ← reassoc_of% h]

/-- **The total pullback tensor comparison through the realization.** A chain map
`TotM(p F_Y P, p F_Y Q) ⟶ p TotM(F_Y P, F_Y Q)` given on every summand by the inverse of a unit
pure ordinary comparison `μ` of the constant-ring pullback `p` is, through the realization square
`pullbackRealizationIso` and the total realization comparisons, the total tensor comparison `δ` of
the pullback of pro-étale sheaves. -/
theorem chain_realization
    (μ : ∀ M N : WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
        (ProEt.topology Y) (proEtaleConstantRing Y A),
      (proEtaleConstantRingPullback A f).obj (ordinaryTensor.{u + 1, u, u + 1} _ _ M N) ≅
        ordinaryTensor.{u + 1, u, u + 1} _ _
          ((proEtaleConstantRingPullback A f).obj M)
          ((proEtaleConstantRingPullback A f).obj N))
    (hμ : UnitTensorPure A f μ)
    (P Q : CochainComplex (Sheaf (ProEt.topology Y) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (chain : (totalTensor.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)).obj
      (((sfIntrinsicModuleEquivalence Y A).functor ⋙
          proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ) |>.obj P,
        ((sfIntrinsicModuleEquivalence Y A).functor ⋙
          proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ) |>.obj Q) ⟶
      ((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).obj
        ((totalTensor.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)).obj
          (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P,
            ((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)))
    (hchain : ∀ (p q k : ℤ) (h : p + q = k),
      tensorSummand.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)
          (((sfIntrinsicModuleEquivalence Y A).functor ⋙
            proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ) |>.obj P)
          (((sfIntrinsicModuleEquivalence Y A).functor ⋙
            proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ) |>.obj Q) p q k h ≫
          chain.f k =
        (μ ((sfIntrinsicModuleEquivalence Y A).functor.obj (P.X p))
          ((sfIntrinsicModuleEquivalence Y A).functor.obj (Q.X q))).inv ≫
          (proEtaleConstantRingPullback A f).map
          (tensorSummand.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)
            (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P)
            (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)
            p q k h)) :
    chain ≫ ((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).map
        (realizationTotalIso Y A P Q).hom ≫
      (NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app
        (P ⊗ Q) ≫
      ((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex (.up ℤ)).map
        (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).app P).app Q) =
    (totalTensor.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)).map
        (Prod.mkHom
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app P)
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app Q)) ≫
      (realizationTotalIso X A
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
          (.up ℤ)).obj P)
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
          (.up ℤ)).obj Q)).hom := by
  ext k : 1
  apply HomologicalComplex.mapBifunctor.hom_ext
  intro p q h
  simp only [HomologicalComplex.comp_f]
  have h₂ : (proEtaleConstantRingPullback A f).map
      (tensorSummand.{u + 1, u, u + 1} (ProEt.topology Y) (proEtaleConstantRing Y A)
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P)
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)
        p q k h) ≫
      (((proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ)).map
        (realizationTotalIso Y A P Q).hom).f k =
      (proEtaleConstantRingPullback A f).map ((realizationTensorIso Y A).inv.app (P.X p, Q.X q)) ≫
        (proEtaleConstantRingPullback A f).map ((sfIntrinsicModuleEquivalence Y A).functor.map
          (HomologicalComplex.ιMapBifunctor P Q (curriedTensor _) (.up ℤ) p q k h)) := by
    rw [Functor.mapHomologicalComplex_map_f, ← Functor.map_comp,
      tensorSummand_realizationTotalIso_hom_f, Functor.map_comp]
  have h₃ : (proEtaleConstantRingPullback A f).map ((sfIntrinsicModuleEquivalence Y A).functor.map
      (HomologicalComplex.ιMapBifunctor P Q (curriedTensor _) (.up ℤ) p q k h)) ≫
      ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app (P ⊗ Q)).f k =
      (pullbackRealizationIso A f).hom.app (P.X p ⊗ Q.X q) ≫
        (sfIntrinsicModuleEquivalence X A).functor.map
          ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).map
            (HomologicalComplex.ιMapBifunctor P Q (curriedTensor _) (.up ℤ) p q k h)) :=
    (pullbackRealizationIso A f).hom.naturality
      (HomologicalComplex.ιMapBifunctor P Q (curriedTensor _) (.up ℤ) p q k h)
  have h₄ : (sfIntrinsicModuleEquivalence X A).functor.map
      ((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).map
        (HomologicalComplex.ιMapBifunctor P Q (curriedTensor _) (.up ℤ) p q k h)) ≫
      (((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex (.up ℤ)).map
        (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).app P).app Q)).f k =
      (sfIntrinsicModuleEquivalence X A).functor.map (Functor.OplaxMonoidal.δ
        (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f) (P.X p) (Q.X q)) ≫
      (sfIntrinsicModuleEquivalence X A).functor.map
        (HomologicalComplex.ιMapBifunctor
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
            (.up ℤ)).obj P)
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
            (.up ℤ)).obj Q) (curriedTensor _) (.up ℤ) p q k h) := by
    rw [Functor.mapHomologicalComplex_map_f, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (sfIntrinsicModuleEquivalence X A).functor.map
      (HomologicalComplex.map_ιMapBifunctor_mapBifunctorComparisonX _ _ _ _ _ _ _ h)
  have h₅ : tensorSummand.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)
      (((sfIntrinsicModuleEquivalence Y A).functor ⋙
        proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ) |>.obj P)
      (((sfIntrinsicModuleEquivalence Y A).functor ⋙
        proEtaleConstantRingPullback A f).mapHomologicalComplex (.up ℤ) |>.obj Q) p q k h ≫
      ((totalTensor.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)).map
        (Prod.mkHom
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app P)
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app Q))).f k =
      ordinaryTensorHom.{u + 1, u, u + 1} _ _ ((pullbackRealizationIso A f).hom.app (P.X p))
        ((pullbackRealizationIso A f).hom.app (Q.X q)) ≫
      tensorSummand.{u + 1, u, u + 1} (ProEt.topology X) (proEtaleConstantRing X A)
        (((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex (.up ℤ)).obj
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
            (.up ℤ)).obj P))
        (((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex (.up ℤ)).obj
          (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
            (.up ℤ)).obj Q)) p q k h :=
    tensorSummand_totalTensor_map_f _ _ _ _ _ _ _ h
  have h₆ := tensorSummand_realizationTotalIso_hom_f X A
    (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
      (.up ℤ)).obj P)
    (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
      (.up ℤ)).obj Q) p q k h
  have hOI := unitTensorPure_realization A f μ hμ (P.X p) (Q.X q)
  refine summand_chase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (hchain p q k h) h₂ h₃ h₄ h₅ h₆ ?_
  rw [Iso.inv_comp_eq, reassoc_of% hOI]
  erw [Iso.hom_inv_id_app, Category.comp_id]

/-- `chain_realization` for the chain map of a tensor comparison model of the constant-ring
pullback with unit pure ordinary comparison. -/
theorem chain_realization_model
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
    DerivedCategory.Q.map (M₀.chain
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P)
        (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q)) ≫
      DerivedCategory.Q.map (((proEtaleConstantRingPullback A f).mapHomologicalComplex
        (.up ℤ)).map (realizationTotalIso Y A P Q).hom) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom
        (.up ℤ)).app (P ⊗ Q)) ≫
      DerivedCategory.Q.map (((sfIntrinsicModuleEquivalence X A).functor.mapHomologicalComplex
        (.up ℤ)).map (((Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans (.up ℤ)
          (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f)).app P).app Q)) =
    DerivedCategory.Q.map ((totalTensor.{u + 1, u, u + 1} (ProEt.topology X)
        (proEtaleConstantRing X A)).map (Prod.mkHom
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app P)
          ((NatTrans.mapHomologicalComplex (pullbackRealizationIso A f).hom (.up ℤ)).app Q))) ≫
      DerivedCategory.Q.map (realizationTotalIso X A
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
          (.up ℤ)).obj P)
        (((ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) f).mapHomologicalComplex
          (.up ℤ)).obj Q)).hom := by
  have hc := chain_realization A f M₀.ordinary hM₀ P Q
    (M₀.chain (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P)
      (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q))
    (fun p q k h ↦ M₀.summand
      (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj P)
      (((sfIntrinsicModuleEquivalence Y A).functor.mapHomologicalComplex (.up ℤ)).obj Q) p q k h)
  simp only [← Functor.map_comp]
  exact congrArg DerivedCategory.Q.map hc

end AlgebraicGeometry.ProEtale.SpTowerProjection
