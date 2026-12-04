/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSystemLeftBridge
public import WeilConjectures.SmoothPurity.Pur.PurReductionLimitShiftUnique
public import WeilConjectures.CategoryTheory.Adjunction.SmoothPurity.ExactDerivedAdjunctionUnitShift
import all WeilConjectures.SmoothPurity.SequenceKInjectiveComparison.SequenceKInjectiveComparisonShifts
import all WeilConjectures.SixFunctors.Integral.IntegralScalarExtensionWellDefined
import all WeilConjectures.SmoothPurity.Integral.IntegralOperationsWellDefinedSupplement
import all WeilConjectures.SixFunctors.IntegralSystemRealization.Reduction.IntegralReductionPullbackModel

/-!
# Shift compatibility of the integral proper/open realization

The comparisons entering the realization of the integral left operation by the integral
proper/open word `Rg_* j_!` commute with shifts.

## Main statements

* `reductionModel_commShift`: the reduction model of good complexes commutes with shifts, for
  any reduction shift adjoint to the total limit shift.
* `reductionPull_commShift`: the reduction/pullback interchange of a realization model commutes
  with shifts.
* `push_commShift`, `openReduction_commShift`: its proper direct-image conjugate and its open
  mate commute with shifts.
* `openRealization_commShift_of_app`: an open comparison normalized by the reduction unit
  commutes with shifts.
* `realizationRest_commShift`: the realization after the reconstruction comparison commutes
  with shifts.

## References

* [Zheng, Section 5, Construction 5.25 and Proposition 5.24]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local implicit_reducible] WeilConjectures.PurCompactSupport.completed
  WeilConjectures.pullbackTensorSequenceDerived WeilConjectures.integralOperationsGoodLocalization

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

section LimitUnit

variable (W : Scheme.{u})

attribute [local instance] SequenceKInjectiveComparison.totalLimitCommShift

/-- The unit of a right derived functor on cochain complexes, as a natural transformation. -/
def rightDerivedUnitQ {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D] [Abelian.HasKInjectiveResolutions C]
    (F : C ⥤ D) [F.Additive] :
    F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ F.rightDerivedFunctor where
  app K := F.rightDerivedFunctorUnitQ K
  naturality _ _ f := Functor.rightDerivedFunctorUnitQ_naturality F f

instance rightDerivedUnitQ_commShift {C D : Type*} [Category C] [Category D] [Abelian C]
    [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    [Abelian.HasKInjectiveResolutions C] (F : C ⥤ D) [F.Additive] :
    NatTrans.CommShift (rightDerivedUnitQ F) ℤ :=
  WeilConjectures.SequenceKInjectiveComparison.unitQNat_shift F

/-- The right-derived shift on the constant-tower limit. -/
instance towerLimitShift : (coefficientConstantTowerLimit l E W).CommShift ℤ := by
  unfold coefficientConstantTowerLimit
  infer_instance

/-- The canonical comparison from the ordinary limit to the total derived limit. -/
def limitUnitNat :
    (pullbackTensorOrdinaryLimit l E W).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ coefficientSequenceLimit l E W :=
  letI := pullbackTensorConstantLimit_additive l E W
  Functor.whiskerRight (Functor.mapHomologicalComplexCompIso
      (Iso.refl (coefficientSequenceRestriction l E W ⋙ pullbackTensorConstantLimit l E W))
      (.up ℤ)).inv DerivedCategory.Q ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ))
      (rightDerivedUnitQ (pullbackTensorConstantLimit l E W)) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.inv
      (coefficientConstantTowerLimit l E W) ≫
    (Functor.associator _ _ _).hom

theorem limitUnitNat_app (C : CochainComplex (coefficientSequenceModules l E W) ℤ) :
    (limitUnitNat l E W).app C = pullbackTensorLimitUnit l E W C := by
  simp [limitUnitNat, pullbackTensorLimitUnit, rightDerivedUnitQ]

instance limitUnitNat_commShift : NatTrans.CommShift (limitUnitNat l E W) ℤ := by
  let := pullbackTensorConstantLimit_additive l E W
  have h1 : NatTrans.CommShift (Functor.mapHomologicalComplexCompIso
      (Iso.refl (coefficientSequenceRestriction l E W ⋙ pullbackTensorConstantLimit l E W))
      (.up ℤ)).inv ℤ := by infer_instance
  have h2 : NatTrans.CommShift
      (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.inv ℤ := by
    infer_instance
  have h3 : NatTrans.CommShift (rightDerivedUnitQ (pullbackTensorConstantLimit l E W)) ℤ := by
    infer_instance
  have h4 : NatTrans.CommShift (Functor.whiskerRight
      (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.inv
      (coefficientConstantTowerLimit l E W)) ℤ := by infer_instance
  have h5 : NatTrans.CommShift (Functor.whiskerLeft
      ((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ))
      (rightDerivedUnitQ (pullbackTensorConstantLimit l E W))) ℤ := by infer_instance
  have h6 : NatTrans.CommShift (Functor.whiskerRight (Functor.mapHomologicalComplexCompIso
      (Iso.refl (coefficientSequenceRestriction l E W ⋙ pullbackTensorConstantLimit l E W))
      (.up ℤ)).inv DerivedCategory.Q) ℤ := by infer_instance
  dsimp only [limitUnitNat]
  infer_instance

/-- The transpose of the reduction model: the ordinary quotient unit followed by the
limit comparison. -/
def reductionModelTranspose :
    (DerivedCategory.Q : CochainComplex (integralTowerModules l E W) ℤ ⥤ _) ⟶
      (pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ) ⋙
        DerivedCategory.Q ⋙ coefficientSequenceLimit l E W :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight
      ((pullbackTensorOrdinaryAdjunction l E W).mapHomologicalComplex (.up ℤ)).unit
      DerivedCategory.Q ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ))
      (limitUnitNat l E W)

instance reductionModelTranspose_commShift :
    NatTrans.CommShift (reductionModelTranspose l E W) ℤ := by
  have : NatTrans.CommShift
      ((pullbackTensorOrdinaryAdjunction l E W).mapHomologicalComplex (.up ℤ)).unit ℤ := by
    infer_instance
  dsimp only [reductionModelTranspose]
  infer_instance

theorem reductionModelTranspose_app (P : (integralOperationsGoodComplex l E W).FullSubcategory) :
    (pullbackTensorCalculus l E W).adjunction.homEquiv _ _
        ((pullbackTensorReductionModel l E W).hom.app P) =
      (reductionModelTranspose l E W).app P.obj := by
  refine ((pullbackTensorReductionModel_existsUnique l E W).exists.choose_spec P).trans ?_
  simp [reductionModelTranspose, limitUnitNat_app]

/-- Transposing a shifted map through an adjunction commuting with shifts. -/
theorem homEquiv_commShiftIso {C D : Type*} [Category C] [Category D] [HasShift C ℤ]
    [HasShift D ℤ] {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [G.CommShift ℤ] (adj : F ⊣ G)
    [adj.CommShift ℤ] (r : ℤ) {X : C} {Y : D} (f : F.obj X ⟶ Y) :
    adj.homEquiv _ _ ((F.commShiftIso r).hom.app X ≫ f⟦r⟧') =
      (adj.homEquiv _ _ f)⟦r⟧' ≫ (G.commShiftIso r).inv.app Y := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp]
  have h := adj.unit_app_commShiftIso_hom_app (A := ℤ) r X
  rw [Functor.commShiftIso_comp_hom_app] at h
  have hn := (G.commShiftIso r).hom.naturality f
  simp only [Functor.comp_map] at hn
  rw [← cancel_mono ((G.commShiftIso r).hom.app Y)]
  simp only [Category.assoc, Iso.inv_hom_id_app]
  rw [hn, reassoc_of% h]
  erw [Category.comp_id]

set_option maxHeartbeats 400000 in
-- The defeq checks between good complexes and their images are slow.
/-- The reduction model commutes with shifts, for any reduction shift making the
reconstruction adjunction commute with shifts. -/
theorem reductionModel_shift [(pullbackTensorCalculus l E W).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E W).adjunction.CommShift ℤ]
    (P : (integralOperationsGoodComplex l E W).FullSubcategory) (r : ℤ)
    (hP : integralOperationsGoodComplex l E W (P.obj⟦r⟧)) :
    (pullbackTensorCalculus l E W).reduction.map
        ((DerivedCategory.Q.commShiftIso r).hom.app P.obj) ≫
      ((pullbackTensorCalculus l E W).reduction.commShiftIso r).hom.app
        (DerivedCategory.Q.obj P.obj) ≫
      ((pullbackTensorReductionModel l E W).hom.app P)⟦r⟧' =
    (pullbackTensorReductionModel l E W).hom.app ⟨P.obj⟦r⟧, hP⟩ ≫
      DerivedCategory.Q.map ((((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex
        (.up ℤ)).commShiftIso r).hom.app P.obj) ≫
      (DerivedCategory.Q.commShiftIso r).hom.app
        (((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ)).obj P.obj) := by
  let adj := (pullbackTensorCalculus l E W).adjunction
  apply (adj.homEquiv _ _).injective
  have hL := (adj.homEquiv_naturality_left
      ((DerivedCategory.Q.commShiftIso r).hom.app P.obj) _).trans
    (congrArg (fun k ↦ (DerivedCategory.Q.commShiftIso r).hom.app P.obj ≫ k)
      ((homEquiv_commShiftIso adj r ((pullbackTensorReductionModel l E W).hom.app P)).trans
        (congrArg (fun k ↦ k⟦r⟧' ≫ _) (reductionModelTranspose_app l E W P))))
  have hR := (adj.homEquiv_naturality_right
      ((pullbackTensorReductionModel l E W).hom.app ⟨P.obj⟦r⟧, hP⟩)
      (DerivedCategory.Q.map ((((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex
        (.up ℤ)).commShiftIso r).hom.app P.obj) ≫
      (DerivedCategory.Q.commShiftIso r).hom.app
        (((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex (.up ℤ)).obj P.obj))).trans
    (congrArg (fun k ↦ k ≫ _) (reductionModelTranspose_app l E W ⟨P.obj⟦r⟧, hP⟩))
  refine hL.trans (Eq.trans ?_ hR.symm)
  have h := NatTrans.shift_app_comm (reductionModelTranspose l E W) r P.obj
  simp only [Functor.commShiftIso_comp_hom_app, Functor.comp_map] at h
  rw [← cancel_mono (((coefficientSequenceLimit l E W).commShiftIso r).hom.app
    (DerivedCategory.Q.obj (((pullbackTensorOrdinaryReduction l E W).mapHomologicalComplex
      (.up ℤ)).obj P.obj)))]
  simp only [Category.assoc, Functor.map_comp]
  erw [Iso.inv_hom_id_app, Category.comp_id]
  exact h

/-- Good complexes are stable under shifts. -/
theorem goodComplex_isStableUnderShift :
    (integralOperationsGoodComplex l E W).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    { le_shift K hK := by
        unfold integralOperationsGoodComplex at hK ⊢
        exact WeilConjectures.IntegralScalarAux.goodShift
          (completedIntegralCommRingSheafUnrestricted l E W) K hK n }

attribute [local instance] goodComplex_isStableUnderShift

/-- The shift on the localization from good complexes. -/
@[instance_reducible]
def goodLocalizationShift : (integralOperationsGoodLocalization l E W).CommShift ℤ :=
  inferInstanceAs (((integralOperationsGoodComplex l E W).ι ⋙ DerivedCategory.Q).CommShift ℤ)

attribute [local instance] goodLocalizationShift

/-- The reduction model commutes with shifts, as a transformation of functors on good
complexes. -/
theorem reductionModel_commShift [(pullbackTensorCalculus l E W).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E W).adjunction.CommShift ℤ] :
    NatTrans.CommShift (pullbackTensorReductionModel l E W).hom ℤ where
  shift_comm r := by
    ext P
    let ι := (integralOperationsGoodComplex l E W).ι
    let P' : (integralOperationsGoodComplex l E W).FullSubcategory :=
      ⟨P.obj⟦r⟧, (integralOperationsGoodComplex l E W).le_shift r _ P.property⟩
    let g : P⟦r⟧ ⟶ P' := ObjectProperty.homMk ((ι.commShiftIso r).hom.app P)
    have hg := (pullbackTensorReductionModel l E W).hom.naturality g
    have hA := reductionModel_shift l E W P r P'.property
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.commShiftIso_comp_hom_app, Category.assoc]
    have hL : ((integralOperationsGoodLocalization l E W).commShiftIso r).hom.app P =
        DerivedCategory.Q.map ((ι.commShiftIso r).hom.app P) ≫
          (DerivedCategory.Q.commShiftIso r).hom.app P.obj :=
      Functor.commShiftIso_comp_hom_app ι DerivedCategory.Q r P
    rw [hL, Functor.map_comp, Category.assoc]
    erw [hA]
    erw [reassoc_of% hg]
    rfl

end LimitUnit

section Pull

attribute [local instance] goodComplex_isStableUnderShift goodLocalizationShift
  SequenceKInjectiveComparison.totalLimitCommShift

/-- The reduction/pullback interchange of a realization model commutes with shifts. -/
theorem reductionPull_commShift (o : Operations l E) (m : RealizationModel l E o)
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [(pullbackTensorCalculus l E X).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E X).adjunction.CommShift ℤ]
    [(pullbackTensorCalculus l E Y).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E Y).adjunction.CommShift ℤ] :
    letI := systemPullShift l E f
    NatTrans.CommShift (m.reductionPull f).hom ℤ := by
  let := systemPullShift l E f
  have : (pullbackTensorOrdinaryReduction l E X).Additive :=
    (pullbackTensorOrdinary_additive l E X).1
  have : (pullbackTensorOrdinaryReduction l E Y).Additive :=
    (pullbackTensorOrdinary_additive l E Y).1
  let F := integralOrdinaryPull l E f
  let S := pullbackTensorSequenceInverse l E f
  let RX := (pullbackTensorOrdinaryReduction l E X).mapHomologicalComplex (.up ℤ)
  let RY := (pullbackTensorOrdinaryReduction l E Y).mapHomologicalComplex (.up ℤ)
  let ιX := (integralOperationsGoodComplex l E X).ι
  let ιY := (integralOperationsGoodComplex l E Y).ι
  let redX := (pullbackTensorCalculus l E X).reduction
  let redY := (pullbackTensorCalculus l E Y).reduction
  let G := (integralOperationsGoodComplex l E X).lift (ιY ⋙ F.mapHomologicalComplex (.up ℤ))
    (fun P ↦ WeilConjectures.IntegralSystemRealization.pull_good l E f P)
  let e : integralOperationsGoodLocalization l E Y ⋙ (F.mapDerivedCategory ⋙ redX) ≅
      ιY ⋙ F.mapHomologicalComplex (.up ℤ) ⋙ RX ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator ιY DerivedCategory.Q F.mapDerivedCategory) redX ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerLeft ιY F.mapDerivedCategoryFactors) redX ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _).symm redX ≪≫
      Functor.isoWhiskerRight (Functor.isoWhiskerRight
        ((integralOperationsGoodComplex l E X).liftCompιIso _ _).symm DerivedCategory.Q) redX ≪≫
      Functor.isoWhiskerRight (Functor.associator G ιX DerivedCategory.Q) redX ≪≫
      (Functor.associator G (integralOperationsGoodLocalization l E X) redX) ≪≫
      Functor.isoWhiskerLeft G (pullbackTensorReductionModel l E X) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((integralOperationsGoodComplex l E X).liftCompιIso _ _) _ ≪≫
      Functor.associator _ _ _
  let e' : integralOperationsGoodLocalization l E Y ⋙ (redY ⋙ S.mapDerivedCategory) ≅
      ιY ⋙ RY ⋙ S.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (pullbackTensorReductionModel l E Y) S.mapDerivedCategory ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft ιY (Functor.associator _ _ _) ≪≫
      Functor.isoWhiskerLeft ιY (Functor.isoWhiskerLeft RY S.mapDerivedCategoryFactors)
  let ρ : F.mapHomologicalComplex (.up ℤ) ⋙ RX ⟶ RY ⋙ S.mapHomologicalComplex (.up ℤ) :=
    (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).hom ≫
      NatTrans.mapHomologicalComplex (m.ordinary.reductionPull l E f).hom (.up ℤ) ≫
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).inv
  let σ : ιY ⋙ F.mapHomologicalComplex (.up ℤ) ⋙ RX ⋙ DerivedCategory.Q ⟶
      ιY ⋙ RY ⋙ S.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
    Functor.whiskerLeft ιY ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight ρ DerivedCategory.Q ≫ (Functor.associator _ _ _).hom)
  have he : NatTrans.CommShift e.hom ℤ := by
    have := reductionModel_commShift l E X
    simp only [e, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  have he' : NatTrans.CommShift e'.hom ℤ := by
    have := reductionModel_commShift l E Y
    simp only [e', Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom]
    infer_instance
  have hσ : NatTrans.CommShift σ ℤ := by
    simp only [σ, ρ]
    infer_instance
  have hEq : Functor.whiskerLeft (integralOperationsGoodLocalization l E Y)
      (m.reductionPull f).hom ≫ e'.hom = e.hom ≫ σ := by
    ext P
    have h := m.model f P (WeilConjectures.IntegralSystemRealization.pull_good l E f P)
    simp only [e, e', σ, ρ, NatTrans.comp_app, Iso.trans_hom, Iso.symm_hom,
      Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Category.id_comp, Category.comp_id]
    have hρ : (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).hom.app (ιY.obj P) ≫
        (NatTrans.mapHomologicalComplex (m.ordinary.reductionPull l E f).hom (.up ℤ)).app
          (ιY.obj P) ≫
        (Functor.mapHomologicalComplexCompIso (Iso.refl _) (.up ℤ)).inv.app (ιY.obj P) =
        OrdinaryLimitModel.reductionPullComplex l E m.ordinary f P.obj := by
      ext i
      simp [OrdinaryLimitModel.reductionPullComplex]
      rfl
    rw [hρ]
    simp only [ObjectProperty.liftCompιIso, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app,
      CategoryTheory.Functor.map_id]
    simp only [Functor.comp_obj, Category.id_comp]
    repeat erw [Category.id_comp]
    repeat erw [CategoryTheory.Functor.map_id]
    repeat erw [Category.id_comp]
    erw [Category.comp_id]
    simp only [Category.assoc]
    exact h
  have hτ : Functor.whiskerLeft (integralOperationsGoodLocalization l E Y)
      (m.reductionPull f).hom = e.hom ≫ σ ≫ e'.inv := by
    rw [← Category.assoc, ← hEq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have : NatTrans.CommShift (Functor.whiskerLeft (integralOperationsGoodLocalization l E Y)
      (m.reductionPull f).hom) ℤ := by
    rw [hτ]
    infer_instance
  have := WeilConjectures.integralOperationsGoodLocalization_isLocalization l E Y
  let := goodLocalizationShift l E Y
  have : (integralOperationsGoodLocalization l E Y).EssSurj :=
    Localization.essSurj _ ((HomologicalComplex.quasiIso _ (.up ℤ)).inverseImage
      (integralOperationsGoodComplex l E Y).ι)
  exact NatTrans.CommShift.of_whiskerLeft _ (integralOperationsGoodLocalization l E Y)
    (fun X ↦ ⟨_, ((integralOperationsGoodLocalization l E Y).objObjPreimageIso X).inv,
      inferInstance⟩)

/-- The right-derived shift on the integral proper direct image. -/
@[instance_reducible]
def ringedPushShift {X Y : Scheme.{u}} (f : X ⟶ Y) : (ringedPush l E f).CommShift ℤ := by
  dsimp only [ringedPush, PurCompactSupport.push, proEtaleRingDerivedDirectImage]
  infer_instance

attribute [local instance] ringedPushShift


/-- The proper direct-image realization of a model commutes with shifts. -/
theorem push_commShift (o : Operations l E) (m : RealizationModel l E o)
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    [(pullbackTensorCalculus l E X).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E X).adjunction.CommShift ℤ]
    [(pullbackTensorCalculus l E Y).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E Y).adjunction.CommShift ℤ] :
    letI := systemPullShift l E f
    letI := systemPushShift l E o f
    letI := ringedPushShift l E f
    letI := SequenceKInjectiveComparison.totalLimitCommShift l E X
    NatTrans.CommShift (m.push l E f).hom ℤ := by
  let := systemPullShift l E f
  let := systemPushShift l E o f
  let := ringedPushShift l E f
  let := SequenceKInjectiveComparison.totalLimitCommShift l E X
  have := reductionPull_commShift l E o m f
  have : (o.direct f).adj.CommShift ℤ := (o.direct f).adj.commShift_of_leftAdjoint ℤ
  have : (ringedAdj l E f).CommShift ℤ := by
    unfold ringedAdj proEtaleRingDerivedAdjunction
    exact canonicalRightDerivedAdjunctionShift _
  exact NatTrans.CommShift.conjugateEquiv (A := ℤ)
    ((pullbackTensorCalculus l E Y).adjunction.comp (o.direct f).adj)
    ((ringedAdj l E f).comp (pullbackTensorCalculus l E X).adjunction) (m.reductionPull f).hom


/-- The inverse mate of a natural transformation commuting with shifts, with respect to
adjunctions commuting with shifts, commutes with shifts. -/
theorem _root_.CategoryTheory.NatTrans.CommShift.mateEquiv_symm {A : Type*} [AddMonoid A]
    {C D E' F : Type*} [Category* C] [Category* D] [Category* E'] [Category* F]
    [HasShift C A] [HasShift D A] [HasShift E' A] [HasShift F A]
    {G : C ⥤ D} {H : E' ⥤ F} {L₁ : C ⥤ E'} {R₁ : E' ⥤ C} {L₂ : D ⥤ F} {R₂ : F ⥤ D}
    [G.CommShift A] [H.CommShift A] [L₁.CommShift A] [R₁.CommShift A] [L₂.CommShift A]
    [R₂.CommShift A] (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) [adj₁.CommShift A] [adj₂.CommShift A]
    (β : R₁ ⋙ G ⟶ H ⋙ R₂) [NatTrans.CommShift β A] :
    NatTrans.CommShift ((mateEquiv adj₁ adj₂).symm β) A := by
  dsimp only [mateEquiv, Equiv.coe_fn_symm_mk]
  infer_instance

/-- The localized open adjunction commutes with shifts. -/
theorem ringedOpenAdj_commShift {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j] :
    (ringedOpenAdj l E j).CommShift ℤ := by
  unfold ringedOpenAdj PurCompactSupport.openDerivedAdjunction
  exact Adjunction.CommShift.mk' _ _
    ((PurCompactSupport.openAdjunction _ j).mapExactDerivedCategory_unit_commShift).2

/-- The system open adjunction commutes with shifts. -/
theorem openAdj_commShift (o : Operations l E) {U X : Scheme.{u}} (j : U ⟶ X)
    [IsOpenImmersion j] :
    letI := systemOpenShift l E o j
    letI := systemPullShift l E j
    (o.extension j).adj.CommShift ℤ := by
  let := systemOpenShift l E o j
  let := systemPullShift l E j
  unfold Open.adj SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
  exact Adjunction.CommShift.mk' _ _
    ((o.extension j).adjunction.mapExactDerivedCategory_unit_commShift).2

/-- The open reduction of a realization model commutes with shifts. -/
theorem openReduction_commShift (o : Operations l E) (m : RealizationModel l E o)
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    [(pullbackTensorCalculus l E U).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E U).adjunction.CommShift ℤ]
    [(pullbackTensorCalculus l E X).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E X).adjunction.CommShift ℤ] :
    letI := systemOpenShift l E o j
    NatTrans.CommShift (m.openReduction l E j) ℤ := by
  let := systemPullShift l E j
  let := systemOpenShift l E o j
  have := reductionPull_commShift l E o m j
  have := ringedOpenAdj_commShift l E j
  have := openAdj_commShift l E o j
  exact NatTrans.CommShift.mateEquiv_symm (ringedOpenAdj l E j) (o.extension j).adj
    (m.reductionPull j).hom


/-- A natural transformation commutes with shifts if its composite with a componentwise
monomorphic natural transformation commuting with shifts does. -/
theorem _root_.CategoryTheory.NatTrans.CommShift.of_comp_mono {C D : Type*} [Category* C]
    [Category* D] [HasShift C ℤ] [HasShift D ℤ] {F G H : C ⥤ D} [F.CommShift ℤ]
    [G.CommShift ℤ] [H.CommShift ℤ] (τ : F ⟶ G) (β : G ⟶ H) [NatTrans.CommShift (τ ≫ β) ℤ]
    [NatTrans.CommShift β ℤ] (hβ : ∀ X, Mono (β.app X)) : NatTrans.CommShift τ ℤ where
  shift_comm a := by
    ext X
    have h₁ := NatTrans.shift_app_comm (τ ≫ β) a X
    have h₂ := NatTrans.shift_app_comm β a X
    dsimp at h₁ h₂ ⊢
    have := hβ X
    rw [← cancel_mono ((β.app X)⟦a⟧'), Category.assoc, ← Functor.map_comp, h₁,
      Category.assoc, Category.assoc, h₂]

/-- A comparison `F ⋙ red ⋙ j_! ⋙ R lim ≅ F ⋙ j_!` whose composite with the reduction unit is
the open reduction commutes with shifts. -/
theorem openRealization_commShift_of_app (o : Operations l E) (m : RealizationModel l E o)
    {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]
    [(pullbackTensorCalculus l E U).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E U).adjunction.CommShift ℤ]
    [(pullbackTensorCalculus l E X).reduction.CommShift ℤ]
    [(pullbackTensorCalculus l E X).adjunction.CommShift ℤ]
    {C : Type*} [Category* C] [HasShift C ℤ]
    (F : C ⥤ DerivedCategory (scalarReductionSource l E U)) [F.CommShift ℤ]
    (e : F ⋙ (pullbackTensorCalculus l E U).reduction ⋙ Operations.shriek l E o j ⋙
      coefficientSequenceLimit l E X ≅ F ⋙ ringedOpen l E j)
    (hiso : ∀ K, IsIso ((pullbackTensorCalculus l E X).adjunction.unit.app
      ((ringedOpen l E j).obj (F.obj K))))
    (h : ∀ K, e.hom.app K ≫ (pullbackTensorCalculus l E X).adjunction.unit.app
      ((ringedOpen l E j).obj (F.obj K)) =
      (coefficientSequenceLimit l E X).map ((m.openReduction l E j).app (F.obj K))) :
    letI := systemOpenShift l E o j
    NatTrans.CommShift e.hom ℤ := by
  let := systemOpenShift l E o j
  have := openReduction_commShift l E o m j
  let β : F ⋙ ringedOpen l E j ⟶ (F ⋙ ringedOpen l E j) ⋙
      (pullbackTensorCalculus l E X).reduction ⋙ coefficientSequenceLimit l E X :=
    (Functor.rightUnitor _).inv ≫
      Functor.whiskerLeft _ (pullbackTensorCalculus l E X).adjunction.unit
  have hβ : e.hom ≫ β = Functor.whiskerLeft F ((Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (m.openReduction l E j) (coefficientSequenceLimit l E X) ≫
      (Functor.associator _ _ _).hom) ≫ (Functor.associator _ _ _).inv := by
    ext K
    simpa [β] using h K
  have : NatTrans.CommShift (e.hom ≫ β) ℤ := by
    rw [hβ]
    infer_instance
  refine NatTrans.CommShift.of_comp_mono e.hom β fun K ↦ ?_
  have := hiso K
  dsimp [β]
  infer_instance


/-- The part of the integral realization after the reconstruction comparison: the
identification `eL` of a system word with the system operations, the proper direct-image
comparison of a model, and an open comparison `eO`. -/
def realizationRest (o : Operations l E) (m : RealizationModel l E o) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (c : Compactification f) {C : Type*} [Category* C]
    (F : C ⥤ DerivedCategory (scalarReductionSource l E X))
    (sL : coefficientSequenceDerived l E X ⥤ coefficientSequenceDerived l E Y)
    (eL : sL ≅ Operations.shriek l E o c.i ⋙ Operations.push l E o c.g)
    (eO : F ⋙ (pullbackTensorCalculus l E X).reduction ⋙ Operations.shriek l E o c.i ⋙
      coefficientSequenceLimit l E c.Z ≅ F ⋙ ringedOpen l E c.i) :
    F ⋙ (pullbackTensorCalculus l E X).reduction ⋙ sL ⋙ coefficientSequenceLimit l E Y ≅
      F ⋙ PurCompactSupport.image (PurCompactSupport.completed l E) c :=
  Functor.isoWhiskerLeft (F ⋙ (pullbackTensorCalculus l E X).reduction)
      (Functor.isoWhiskerRight eL (coefficientSequenceLimit l E Y)) ≪≫
    Functor.isoWhiskerLeft
      (F ⋙ (pullbackTensorCalculus l E X).reduction ⋙ Operations.shriek l E o c.i)
      (m.push l E c.g) ≪≫
    Functor.isoWhiskerRight eO (ringedPush l E c.g)


/-- The realization after the reconstruction comparison commutes with shifts, for the
reduction shift on the source and the limit shift on the target of reduction/limit shift
data, and the right-derived proper/open shift. -/
theorem realizationRest_commShift (o : Operations l E) (m : RealizationModel l E o)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) {C : Type*} [Category* C]
    [HasShift C ℤ] (F : C ⥤ DerivedCategory (scalarReductionSource l E X)) [F.CommShift ℤ]
    (sL : coefficientSequenceDerived l E X ⥤ coefficientSequenceDerived l E Y)
    [sL.CommShift ℤ] (eL : sL ≅ Operations.shriek l E o c.i ⋙ Operations.push l E o c.g)
    (eO : F ⋙ (pullbackTensorCalculus l E X).reduction ⋙ Operations.shriek l E o c.i ⋙
      coefficientSequenceLimit l E c.Z ≅ F ⋙ ringedOpen l E c.i)
    (shX : PurReductionLimitShiftData l E X (pullbackTensorCalculus l E X))
    (shY : PurReductionLimitShiftData l E Y (pullbackTensorCalculus l E Y))
    (hL : letI := systemOpenShift l E o c.i
      letI := systemPushShift l E o c.g
      NatTrans.CommShift eL.hom ℤ)
    (hiso : ∀ K, IsIso ((pullbackTensorCalculus l E c.Z).adjunction.unit.app
      ((ringedOpen l E c.i).obj (F.obj K))))
    (h : ∀ K, eO.hom.app K ≫ (pullbackTensorCalculus l E c.Z).adjunction.unit.app
      ((ringedOpen l E c.i).obj (F.obj K)) =
      (coefficientSequenceLimit l E c.Z).map ((m.openReduction l E c.i).app (F.obj K))) :
    letI := shX.reduction_shift
    letI := shY.limit_shift
    letI : (PurCompactSupport.image (PurCompactSupport.completed l E) c).CommShift ℤ :=
      (integralShifts l E).compactSupport f c
    NatTrans.CommShift (realizationRest l E o m c F sL eL eO).hom ℤ := by
  rw [shY.limit_shift_eq]
  let := shX.reduction_shift
  let := shY.reduction_shift
  have : (pullbackTensorCalculus l E X).adjunction.CommShift ℤ := by
    have := shX.adjunction_commShift
    rwa [shX.limit_shift_eq] at this
  have : (pullbackTensorCalculus l E Y).adjunction.CommShift ℤ := by
    have := shY.adjunction_commShift
    rwa [shY.limit_shift_eq] at this
  let := (pullbackTensorCalculus l E c.Z).adjunction.leftAdjointCommShift ℤ
  have := (pullbackTensorCalculus l E c.Z).adjunction.commShift_of_rightAdjoint ℤ
  let := systemOpenShift l E o c.i
  let := systemPushShift l E o c.g
  let := systemPullShift l E c.g
  let := ringedPushShift l E c.g
  let := SequenceKInjectiveComparison.totalLimitCommShift l E c.Z
  have := hL
  have := push_commShift l E o m c.g
  have := openRealization_commShift_of_app l E o m c.i F eO hiso h
  have e : (realizationRest l E o m c F sL eL eO).hom =
      (Functor.associator F (pullbackTensorCalculus l E X).reduction
        (sL ⋙ coefficientSequenceLimit l E Y)).inv ≫
      Functor.whiskerLeft (F ⋙ (pullbackTensorCalculus l E X).reduction)
        (Functor.whiskerRight eL.hom (coefficientSequenceLimit l E Y)) ≫
      Functor.whiskerLeft (F ⋙ (pullbackTensorCalculus l E X).reduction)
        (Functor.associator (Operations.shriek l E o c.i) (Operations.push l E o c.g)
          (coefficientSequenceLimit l E Y)).hom ≫
      (Functor.associator F (pullbackTensorCalculus l E X).reduction
        (Operations.shriek l E o c.i ⋙ Operations.push l E o c.g ⋙
          coefficientSequenceLimit l E Y)).hom ≫
      Functor.whiskerLeft F
        (Functor.associator (pullbackTensorCalculus l E X).reduction
          (Operations.shriek l E o c.i)
          (Operations.push l E o c.g ⋙ coefficientSequenceLimit l E Y)).inv ≫
      (Functor.associator F
        ((pullbackTensorCalculus l E X).reduction ⋙ Operations.shriek l E o c.i)
        (Operations.push l E o c.g ⋙ coefficientSequenceLimit l E Y)).inv ≫
      Functor.whiskerLeft
        (F ⋙ (pullbackTensorCalculus l E X).reduction ⋙ Operations.shriek l E o c.i)
        (m.push l E c.g).hom ≫
      (Functor.associator
        (F ⋙ (pullbackTensorCalculus l E X).reduction ⋙ Operations.shriek l E o c.i)
        (coefficientSequenceLimit l E c.Z) (ringedPush l E c.g)).inv ≫
      Functor.whiskerRight (Functor.associator F
        ((pullbackTensorCalculus l E X).reduction ⋙ Operations.shriek l E o c.i)
        (coefficientSequenceLimit l E c.Z)).hom (ringedPush l E c.g) ≫
      Functor.whiskerRight (Functor.whiskerLeft F
        (Functor.associator (pullbackTensorCalculus l E X).reduction
          (Operations.shriek l E o c.i) (coefficientSequenceLimit l E c.Z)).hom)
        (ringedPush l E c.g) ≫
      Functor.whiskerRight eO.hom (ringedPush l E c.g) ≫
      (Functor.associator F (ringedOpen l E c.i) (ringedPush l E c.g)).hom := by
    ext K
    simp [realizationRest]
  rw [e]
  infer_instance

end Pull

end WeilConjectures.ExceptionalIntegralReconstruction
