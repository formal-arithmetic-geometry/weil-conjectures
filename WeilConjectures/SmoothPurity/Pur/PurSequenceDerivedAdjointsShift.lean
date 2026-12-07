/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Pur.PurSequenceAdjointResolutionData
public import WeilConjectures.AlgebraicGeometry.SmoothPurity.SequenceSiteCompletionProjectionSupplement
public import WeilConjectures.Algebra.Homology.System.SystemRingedSequenceSite
public import Mathlib.CategoryTheory.Shift.Adjunction
public import WeilConjectures.Compactification.FiniteFieldDatum.FiniteFieldFiberSupplement
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import WeilConjectures.SmoothPurity.Pur.PurSequenceDerivedAdjointsConstruction
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryAdjunctionShift
import WeilConjectures.SmoothPurity.Pur.PurSequenceOrdinaryFactorization
import WeilConjectures.Algebra.Homology.DerivedChangeOfRingsCochainModel
import WeilConjectures.Algebra.Homology.DerivedChangeOfRingsIndependentCoefficients
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
import WeilConjectures.Algebra.Homology.KFlatIndependentCoefficients
import WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
import WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Homology.BifunctorShift
import Mathlib.Algebra.Homology.QuasiIso
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.EssentiallySmall
import WeilConjectures.FromJoel.CategoryTheory.Monoidal.KFlat
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived
import Mathlib.CategoryTheory.Adjunction.Additive
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import WeilConjectures.FromJoel.Algebra.Homology.BifunctorMappingCone
import WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle
import WeilConjectures.FromJoel.Algebra.Homology.ShortComplex.HomologicalComplex
import WeilConjectures.Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import WeilConjectures.Algebra.Homology.KFlatResolutionIndependentCoefficients
import WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.Basic
import Mathlib.CategoryTheory.Monoidal.Closed.Basic
import Mathlib.CategoryTheory.Limits.ExactFunctor
import WeilConjectures.CategoryTheory.Abelian.Flat.Basic
import WeilConjectures.FromJoel.CategoryTheory.Abelian.Flat.KFlat
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Free
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.RingTheory.Flat.CategoryTheory
import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFromResolvingClass
import WeilConjectures.CategoryTheory.RingedSiteModules
import Mathlib.CategoryTheory.Limits.Final
import WeilConjectures.CategoryTheory.K.KInjectiveDerivedMapComputation
import WeilConjectures.CategoryTheory.RingedStrictTowerHomotopyLimitIndependentCoefficients
import WeilConjectures.CategoryTheory.Ringed.RingedStrictTowerHomotopyLimitOfUniverses
import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
import WeilConjectures.Algebra.Homology.KInjectiveProductsTermwise
import Mathlib.Algebra.Homology.HomologicalComplexLimits
import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
import Mathlib.Algebra.Homology.DerivedCategory.KInjective
import WeilConjectures.Algebra.Homology.HomotopyCategory.Products
import WeilConjectures.Mathlib.CategoryTheory.Limits.Shapes.Products
import WeilConjectures.Algebra.Homology.TowerEvaluationKInjective
import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolutionInjective
import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import WeilConjectures.CategoryTheory.GrothendieckAbelian.KInjectiveResolution
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives
import Mathlib.Algebra.BigOperators.Ring.Finset
public import WeilConjectures.Algebra.Homology.SequenceProjection.SequenceProjectionDerivedAdjunction
import WeilConjectures.Algebra.Homology.SequenceProjection.SequencePushforwardLimitProjections
import WeilConjectures.CategoryTheory.SixFunctors.ResolvingDerivedAdjunction
import WeilConjectures.CategoryTheory.RingedToposDerivedPushforwardComposition
import WeilConjectures.CategoryTheory.Ringed.RingedToposMorphismSupplement
import Mathlib.CategoryTheory.Functor.Derived.RightDerived
import WeilConjectures.CategoryTheory.RingedSiteKInjectiveResolutions
import WeilConjectures.Mathlib.Algebra.Homology.GrothendieckAbelian
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Flat
import WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Defs
import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import WeilConjectures.Algebra.Homology.KFlatResolution
import WeilConjectures.CategoryTheory.RingedToposKFlatPullback
import WeilConjectures.CategoryTheory.AlgebraicInverseImage
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.Ring.Limits
import Mathlib.Algebra.Category.Grp.Limits
import Mathlib.CategoryTheory.Sites.Whiskering
import WeilConjectures.CategoryTheory.GeometricModuleConstruction
import WeilConjectures.CategoryTheory.RingedToposRingData
import WeilConjectures.CategoryTheory.AdjunctionRingOperations
import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.CategoryTheory.Monoidal.CommGrp_
import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Mod
import WeilConjectures.CategoryTheory.GeometricModuleTransport
import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
import Mathlib.CategoryTheory.Adjunction.Limits
import WeilConjectures.CategoryTheory.GeometricRingTransport
import Mathlib.CategoryTheory.Sites.Limits
import WeilConjectures.CategoryTheory.SheavesAlgebraicStructuresRingCore
import WeilConjectures.CategoryTheory.SheafRingObjectReconstruction
import WeilConjectures.CategoryTheory.Adjunction.FiniteProductRingFunctor
import WeilConjectures.Algebra.Homology.Module.ModulePullbackPushforwardAdjunctionSupplement
import WeilConjectures.AlgebraicGeometry.KFlatRingedToposPullback
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSite
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
import Mathlib.Algebra.Homology.HomologicalComplex
import Mathlib.Algebra.Homology.Additive
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.RingedToposFlatPullback
import WeilConjectures.CategoryTheory.AlgebraicInverseImageOfUniverses
import Mathlib.CategoryTheory.Types.Basic
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatAlgebraicInverseImageOfUniverses
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatEquationalCriterionOfUniverses
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatLocalRelationsOfUniverses
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
import WeilConjectures.CategoryTheory.Sites.WeakSheafifyAddCommGrpLeftExact
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
import Mathlib.LinearAlgebra.TensorProduct.Vanishing
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import WeilConjectures.CategoryTheory.Sites.InverseImageLocalFamilies
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Functor.EpiMono
import Mathlib.CategoryTheory.Limits.Types.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.ScalarTensorComparisonOfUniverses
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic
import WeilConjectures.Algebra.Homology.TensorColimitsIndependentCoefficients
import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import WeilConjectures.Algebra.Homology.RingedToposAdaptedFlatResolution
import WeilConjectures.Algebra.Homology.RingedToposPullbackFilteredColimits
import Mathlib.CategoryTheory.Sites.PreservesSheafification
import Mathlib.CategoryTheory.Limits.Preserves.Limits
import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
import Mathlib.Algebra.Homology.Embedding.CochainComplex
import WeilConjectures.Algebra.Homology.RingedToposAcyclicKFlatPullback
import WeilConjectures.Algebra.Homology.BoundedFlatIndependentCoefficients
import Mathlib.CategoryTheory.Monoidal.Preadditive
import WeilConjectures.AlgebraicGeometry.RingedTopoiDerivedPullback
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import WeilConjectures.Algebra.Homology.ChangeOfRingsKFlatQuasiIso
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.CategoryTheory.Sites.Abelian
import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.MonoidalClosed
import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
import WeilConjectures.CategoryTheory.RingedSiteKInjectiveResolutionsOfUniverses
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
import Mathlib.CategoryTheory.Yoneda
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Generator.Basic

/-! # Shifts of the derived sequence-site adjoints

The derived adjoints `PurSequenceOrdinaryAdjoints.derivedAdjoints` commute with shifts. The
total limit carries the composite shift `coefficientSequenceLimitCommShift` of exact restriction
and the right-derived inverse limit, the reduction carries the left adjoint shift, and each
finite derived scalar extension carries the shift transported along the finite evaluation of
the reduction.

## Main statements

* `PurSequenceOrdinaryAdjoints.derivedAdjoints_left_resolution`,
  `PurSequenceOrdinaryAdjoints.derivedAdjoints_right_resolution`: the derived units commute with
  shifts on representatives.
* `CoefficientDerivedSystemCalculus.finiteReductionModel_shift`: the finite reduction models
  commute with shifts.

## Implementation details

The derived units are composites of transformations commuting with shifts: the units of the
ordinary adjunction on complexes, the right-derived unit of the inverse limit, the comparison
for exact restriction and the counit of the adjunction of the calculus.

The statements are proved for an arbitrary shift of the constant-tower limit commuting with
its right-derived unit and an arbitrary shift of the reduction compatible with the adjunction;
the representative equation for the total limit is deduced from a statement about arbitrary
functors commuting with shifts. Instantiating them only substitutes the concrete shifts, which
keeps kernel checking cheap.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe t u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

/-- The shift equation of a transformation commuting with shifts, between composite functors,
with both composite shift isomorphisms expanded. -/
theorem CategoryTheory.NatTrans.shift_app_comm_comp {C D C' T : Type*} [Category C]
    [Category D] [Category C'] [Category T] [HasShift C ℤ] [HasShift D ℤ] [HasShift C' ℤ]
    [HasShift T ℤ] {A : C ⥤ D} {F : D ⥤ T} {B : C ⥤ C'} {G : C' ⥤ T} [A.CommShift ℤ]
    [F.CommShift ℤ] [B.CommShift ℤ] [G.CommShift ℤ] (τ : A ⋙ F ⟶ B ⋙ G)
    [NatTrans.CommShift τ ℤ] (r : ℤ) (X : C) :
    F.map ((A.commShiftIso r).hom.app X) ≫ (F.commShiftIso r).hom.app (A.obj X) ≫
        (τ.app X)⟦r⟧' =
      τ.app (X⟦r⟧) ≫ G.map ((B.commShiftIso r).hom.app X) ≫
        (G.commShiftIso r).hom.app (B.obj X) := by
  have h := NatTrans.shift_app_comm τ r X
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  exact h

section RightDerivedModel

variable {KA DA KB DB KC DC : Type*} [Category KA] [Category DA] [Category KB] [Category DB]
  [Category KC] [Category DC] [HasShift KA ℤ] [HasShift DA ℤ] [HasShift KB ℤ] [HasShift DB ℤ]
  [HasShift KC ℤ] [HasShift DC ℤ]
  {QA : KA ⥤ DA} {QB : KB ⥤ DB} {QC : KC ⥤ DC} {U : KA ⥤ KB} {Ud : DA ⥤ DB}
  {L : KB ⥤ KC} {C : DB ⥤ DC}
  [QA.CommShift ℤ] [QB.CommShift ℤ] [QC.CommShift ℤ] [U.CommShift ℤ] [Ud.CommShift ℤ]
  [L.CommShift ℤ] [C.CommShift ℤ]

/-- A composite of an exact comparison `φ` and of the inverse of a unit `u` commuting with
shifts commutes with shifts, for the shifted replacement. -/
theorem CategoryTheory.Functor.shift_model_of_unit (φ : QA ⋙ Ud ≅ U ⋙ QB)
    [NatTrans.CommShift φ.hom ℤ] (u : L ⋙ QC ⟶ QB ⋙ C) [NatTrans.CommShift u ℤ]
    (N : KA) (J : KB) (j : U.obj N ⟶ J) [IsIso (QB.map j)]
    (m : C.obj (QB.obj J) ≅ QC.obj (L.obj J)) (hm : u.app J ≫ m.hom = 𝟙 _)
    (r : ℤ) [IsIso (QB.map ((U.commShiftIso r).hom.app N ≫ j⟦r⟧'))]
    (m' : C.obj (QB.obj (J⟦r⟧)) ≅ QC.obj (L.obj (J⟦r⟧)))
    (hm' : u.app (J⟦r⟧) ≫ m'.hom = 𝟙 _) :
    (Ud ⋙ C).map ((QA.commShiftIso r).hom.app N) ≫
      ((Ud ⋙ C).commShiftIso r).hom.app (QA.obj N) ≫
      (C.mapIso (φ.app N ≪≫ asIso (QB.map j)) ≪≫ m).hom⟦r⟧' =
    (C.mapIso (φ.app (N⟦r⟧) ≪≫ asIso (QB.map ((U.commShiftIso r).hom.app N ≫ j⟦r⟧'))) ≪≫
        m').hom ≫ QC.map ((L.commShiftIso r).hom.app J) ≫
      (QC.commShiftIso r).hom.app (L.obj J) := by
  have hu := NatTrans.shift_app_comm_comp u r J
  have hφ := NatTrans.shift_app_comm_comp φ.hom r N
  have hmi : u.app J = m.inv := by
    rw [← cancel_mono m.hom, hm, Iso.inv_hom_id]
  have hmi' : u.app (J⟦r⟧) = m'.inv := by
    rw [← cancel_mono m'.hom, hm', Iso.inv_hom_id]
  rw [hmi, hmi'] at hu
  have hu2 : m'.hom ≫ QC.map ((L.commShiftIso r).hom.app J) ≫
      (QC.commShiftIso r).hom.app (L.obj J) =
      C.map ((QB.commShiftIso r).hom.app J) ≫ (C.commShiftIso r).hom.app (QB.obj J) ≫
        m.hom⟦r⟧' := by
    rw [← cancel_epi m'.inv, Iso.inv_hom_id_assoc, ← reassoc_of% hu, ← Functor.map_comp,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, asIso_hom, Functor.map_comp,
    Category.assoc, Functor.commShiftIso_comp_hom_app, Functor.comp_map]
  rw [hu2]
  have key : φ.hom.app (N⟦r⟧) ≫ QB.map ((U.commShiftIso r).hom.app N) ≫
      QB.map (j⟦r⟧') ≫ (QB.commShiftIso r).hom.app J =
      Ud.map ((QA.commShiftIso r).hom.app N) ≫ (Ud.commShiftIso r).hom.app (QA.obj N) ≫
        (φ.hom.app N ≫ QB.map j)⟦r⟧' := by
    rw [Functor.commShiftIso_hom_naturality, ← reassoc_of% hφ, Functor.map_comp]
  have key2 := congrArg C.map key
  simp only [Functor.map_comp] at key2
  rw [reassoc_of% key2]
  simp only [Functor.commShiftIso_hom_naturality_assoc]

end RightDerivedModel

namespace WeilConjectures

variable {l : ℕ} [Fact l.Prime] {E : Type u} [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] {W : Scheme.{t}}

/-- The right-derived shift on the constant-tower limit. -/
@[instance_reducible]
def coefficientConstantTowerLimitCommShift :
    (coefficientConstantTowerLimit l E W).CommShift ℤ := by
  unfold coefficientConstantTowerLimit
  infer_instance

theorem coefficientSequenceRestrictionFactors_commShift :
    NatTrans.CommShift (coefficientSequenceRestrictionFactors (l := l) (E := E) (W := W)).hom ℤ :=
  inferInstanceAs
    (NatTrans.CommShift (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.hom ℤ)

/-- The right-derived unit of the inverse limit of towers, on cochain complexes. -/
def coefficientConstantTowerLimitUnit :
    (lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
      scalarReductionSource l E W).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ coefficientConstantTowerLimit l E W :=
  (lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
    scalarReductionSource l E W).rightDerivedFunctorUnitComplexes

theorem coefficientConstantTowerLimitUnit_commShift :
    letI := coefficientConstantTowerLimitCommShift (l := l) (E := E) (W := W)
    NatTrans.CommShift (coefficientConstantTowerLimitUnit (l := l) (E := E) (W := W)) ℤ := by
  let := coefficientConstantTowerLimitCommShift (l := l) (E := E) (W := W)
  exact Functor.commShift_rightDerivedFunctorUnitComplexes _

theorem coefficientConstantTowerLimitUnit_app_model
    (J : CochainComplex (ℕᵒᵖ ⥤ scalarReductionSource l E W) ℤ) [J.IsKInjective] :
    coefficientConstantTowerLimitUnit.app J ≫ (purSequenceTowerLimitModel l E W J).hom =
      𝟙 _ := by
  rw [show coefficientConstantTowerLimitUnit.app J = (purSequenceTowerLimitModel l E W J).inv
    from Functor.rightDerivedFunctorUnitQ_eq _ J]
  exact Iso.inv_hom_id _

theorem constantLimitUnit_app (K : CochainComplex (ℕᵒᵖ ⥤ scalarReductionSource l E W) ℤ) :
    (OrdinaryQuotient.constantLimitUnit l E W).app K =
      DerivedCategory.Q.map ((OrdinaryQuotient.termwiseLimitComparison l E W).inv.app K) ≫
        coefficientConstantTowerLimitUnit.app K := by
  rw [show coefficientConstantTowerLimitUnit.app K =
    (lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
      scalarReductionSource l E W).rightDerivedFunctorUnitComplexes.app K from rfl,
    Functor.rightDerivedFunctorUnitComplexes_app]
  simp only [OrdinaryQuotient.constantLimitUnit, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.trans_hom, Iso.symm_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.mapHomotopyCategoryFactors_inv_app, Category.id_comp, Category.assoc]
  erw [DerivedCategory.Qh.map_id, Category.id_comp]
  rfl

/-- The unit of the total limit on complexes of systems, through the right-derived unit of the
inverse limit. -/
def sequenceLimitUnit :
    (OrdinaryQuotient.ordinaryLimit l E W).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ coefficientSequenceLimit l E W :=
  Functor.whiskerRight (Functor.mapHomologicalComplexCompIso
      (Iso.refl (OrdinaryQuotient.ordinaryLimit l E W)) (.up ℤ)).inv DerivedCategory.Q ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft ((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ))
      coefficientConstantTowerLimitUnit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight coefficientSequenceRestrictionFactors.inv
      (coefficientConstantTowerLimit l E W) ≫
    (Functor.associator _ _ _).hom

theorem sequenceLimitUnit_app (I : CochainComplex (coefficientSequenceModules l E W) ℤ) :
    sequenceLimitUnit.app I =
      coefficientConstantTowerLimitUnit.app
        (((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).obj I) ≫
        (coefficientConstantTowerLimit l E W).map
          (coefficientSequenceRestrictionFactors.inv.app I) := by
  have h : (Functor.mapHomologicalComplexCompIso
      (Iso.refl (OrdinaryQuotient.ordinaryLimit l E W)) (.up ℤ)).inv.app I = 𝟙 _ := by
    ext i
    simp [Functor.mapHomologicalComplexCompIso]
  simp only [sequenceLimitUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app, h,
    Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

theorem PurSequenceOrdinaryAdjoints.systemLimitUnit_eq (O : PurSequenceOrdinaryAdjoints l E W) :
    OrdinaryQuotient.systemLimitUnit l E W O.ordinaryModel
      (OrdinaryQuotient.constantLimitUnit l E W) = sequenceLimitUnit := by
  ext I
  rw [sequenceLimitUnit_app]
  simp only [OrdinaryQuotient.systemLimitUnit, PurSequenceOrdinaryAdjoints.ordinaryModel,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.isoWhiskerLeft_hom, constantLimitUnit_app, ← Category.assoc, ← Functor.map_comp,
    Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

namespace CoefficientDerivedSystemCalculus

variable (S : CoefficientDerivedSystemCalculus l E W)

section

variable [S.reduction.CommShift ℤ]

/-- The shift of the finite derived scalar extension transported along the finite evaluation
of the reduction. -/
@[instance_reducible]
def finiteCommShift (n : ℕ) : (coefficientFiniteDerivedExtension l E W n).CommShift ℤ :=
  Functor.CommShift.ofIso (S.reductionEvaluation n) ℤ

theorem reductionEvaluation_commShift (n : ℕ) :
    letI := S.finiteCommShift n
    NatTrans.CommShift (S.reductionEvaluation n).hom ℤ :=
  Functor.CommShift.ofIso_compatibility (S.reductionEvaluation n) ℤ

end

/-- The finite evaluations of the reduction commute with shifts. -/
theorem reductionEvaluation_shift (h : S.reduction.CommShift ℤ) (n : ℕ)
    (P : DerivedCategory (scalarReductionSource l E W)) (r : ℤ) :
    (S.reductionEvaluation n).hom.app (P⟦r⟧) ≫
        (purSequenceShiftIso (coefficientFiniteDerivedExtension l E W n)
          (@finiteCommShift _ _ _ _ _ _ _ S h n) r).hom.app P =
      (coefficientSequenceDerivedEvaluation l E W n).map
          ((purSequenceShiftIso S.reduction h r).hom.app P) ≫
        ((coefficientSequenceDerivedEvaluation l E W n).commShiftIso r).hom.app
          (S.reduction.obj P) ≫ ((S.reductionEvaluation n).hom.app P)⟦r⟧' := by
  let := h
  let := S.finiteCommShift n
  have := S.reductionEvaluation_commShift n
  have h' := NatTrans.shift_app_comm (S.reductionEvaluation n).hom r P
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h'
  exact h'.symm

end CoefficientDerivedSystemCalculus

namespace PurSequenceOrdinaryAdjoints

variable (O : PurSequenceOrdinaryAdjoints l E W) (S : CoefficientDerivedSystemCalculus l E W)

/-- The comparison of finite derived scalar extension with the termwise scalar extension,
through the finite evaluation of the reduction comparison. -/
def finiteReductionUnit (n : ℕ) :
    DerivedCategory.Q ⋙ coefficientFiniteDerivedExtension l E W n ⟶
      (scalarReductionExtension l E W n).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.whiskerLeft DerivedCategory.Q (S.reductionEvaluation n).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (O.reductionUnit S) (coefficientSequenceDerivedEvaluation l E W n) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (O.pullback.mapHomologicalComplex (.up ℤ))
      (coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.mapHomologicalComplexCompIso (O.tensor n) (.up ℤ)).hom
      DerivedCategory.Q

theorem finiteReductionUnit_app (n : ℕ) (Q : CochainComplex (scalarReductionSource l E W) ℤ) :
    (O.finiteReductionUnit S n).app Q =
      (S.reductionEvaluation n).inv.app (DerivedCategory.Q.obj Q) ≫
        (coefficientSequenceDerivedEvaluation l E W n).map ((O.reductionUnit S).app Q) ≫
        (coefficientSequenceEvaluation l E W n).mapDerivedCategoryFactors.hom.app
          ((O.pullback.mapHomologicalComplex (.up ℤ)).obj Q) ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (O.tensor n) (.up ℤ)).hom.app Q) := by
  have h : (Functor.mapHomologicalComplexCompIso (O.tensor n) (.up ℤ)).hom.app Q =
      (NatIso.mapHomologicalComplex (O.tensor n) (.up ℤ)).hom.app Q := by
    ext i
    simp [Functor.mapHomologicalComplexCompIso]
  simp [finiteReductionUnit, h]

theorem finiteReductionUnit_app_eq (n : ℕ) (Q : CochainComplex (scalarReductionSource l E W) ℤ)
    (hQ : Q.IsKFlatIndependentCoefficients) :
    (O.finiteReductionUnit S n).app Q = (coefficientFiniteReductionModel l E W Q hQ n).hom := by
  rw [finiteReductionUnit_app]
  exact OrdinaryQuotient.finiteComparison_of_unitProjection l E W O.ordinaryModel
    (OrdinaryQuotient.termwiseLimitComparison l E W)
    (OrdinaryQuotient.termwiseLimitComparison_projection l E W)
    (OrdinaryQuotient.constantLimitUnit l E W)
    (OrdinaryQuotient.constantLimitUnit_normalization l E W) S.reduction S.adjunction
    (fun n ↦ (S.reductionEvaluation n).inv) S.unit_projection (O.reductionUnit S)
    (O.homEquiv_reductionUnit_app S) Q hQ n

/-- The shift of the derived left adjoint is compatible with its identification with the
reduction. -/
theorem derivedAdjoints_left_comparison (h : S.reduction.CommShift ℤ)
    (P : DerivedCategory (scalarReductionSource l E W)) (r : ℤ) :
    (purSequenceShiftIso (O.derivedAdjoints S).L h r).hom.app P ≫
        ((O.derivedAdjoints S).left.hom.app P)⟦r⟧' =
      (O.derivedAdjoints S).left.hom.app (P⟦r⟧) ≫
        (purSequenceShiftIso S.reduction h r).hom.app P := by
  simp [derivedAdjoints, purSequenceShiftIso]

/-- The shift of the derived right adjoint is compatible with its identification with the
total limit. -/
theorem derivedAdjoints_right_comparison (h : (coefficientSequenceLimit l E W).CommShift ℤ)
    (N : coefficientSequenceDerived l E W) (r : ℤ) :
    (purSequenceShiftIso (O.derivedAdjoints S).R h r).hom.app N ≫
        ((O.derivedAdjoints S).right.hom.app N)⟦r⟧' =
      (O.derivedAdjoints S).right.hom.app (N⟦r⟧) ≫
        (purSequenceShiftIso (coefficientSequenceLimit l E W) h r).hom.app N := by
  simp [derivedAdjoints, purSequenceShiftIso]

end PurSequenceOrdinaryAdjoints

section Shifts

variable [(coefficientConstantTowerLimit l E W).CommShift ℤ]
  [NatTrans.CommShift (coefficientConstantTowerLimitUnit (l := l) (E := E) (W := W)) ℤ]

/-- The shift of the total limit: exact restriction followed by the inverse limit. -/
@[instance_reducible]
def coefficientSequenceLimitCommShift : (coefficientSequenceLimit l E W).CommShift ℤ :=
  Functor.CommShift.comp (F := coefficientSequenceDerivedRestriction l E W)
    (G := coefficientConstantTowerLimit l E W)

attribute [local instance] coefficientSequenceLimitCommShift

instance sequenceLimitUnit_commShift :
    NatTrans.CommShift (sequenceLimitUnit (l := l) (E := E) (W := W)) ℤ := by
  have h1 : NatTrans.CommShift (Functor.mapHomologicalComplexCompIso
      (Iso.refl (OrdinaryQuotient.ordinaryLimit l E W)) (.up ℤ)).inv ℤ := by infer_instance
  have := coefficientSequenceRestrictionFactors_commShift (l := l) (E := E) (W := W)
  have h2 : NatTrans.CommShift
      (coefficientSequenceRestrictionFactors (l := l) (E := E) (W := W)).inv ℤ :=
    NatTrans.CommShift.of_iso_inv _ _
  dsimp only [sequenceLimitUnit]
  infer_instance

namespace PurSequenceOrdinaryAdjoints

variable (O : PurSequenceOrdinaryAdjoints l E W)

instance limitUnit_commShift : NatTrans.CommShift O.limitUnit ℤ := by
  dsimp only [limitUnit]
  rw [systemLimitUnit_eq]
  infer_instance

instance reductionAdjunct_commShift : NatTrans.CommShift O.reductionAdjunct ℤ := by
  have h1 : NatTrans.CommShift
      (O.ordinaryModel.adjunction.mapHomologicalComplex (.up ℤ)).unit ℤ :=
    Adjunction.commShift_mapHomologicalComplex_unit _
  dsimp only [reductionAdjunct]
  rw [systemLimitUnit_eq]
  infer_instance

end PurSequenceOrdinaryAdjoints

namespace CoefficientDerivedSystemCalculus

variable (S : CoefficientDerivedSystemCalculus l E W)

/-- The shift of the reduction of a calculus, left adjoint to the shift of the total limit. -/
@[instance_reducible]
def reductionCommShift : S.reduction.CommShift ℤ :=
  S.adjunction.leftAdjointCommShift ℤ

omit [NatTrans.CommShift (coefficientConstantTowerLimitUnit (l := l) (E := E) (W := W)) ℤ] in
theorem adjunction_commShift :
    letI := S.reductionCommShift
    S.adjunction.CommShift ℤ :=
  S.adjunction.commShift_of_rightAdjoint ℤ

omit [NatTrans.CommShift (coefficientConstantTowerLimitUnit (l := l) (E := E) (W := W)) ℤ] in
theorem unitShiftCompatibility (r : ℤ) :
    purSequenceUnitShiftCompatibility S.adjunction S.reductionCommShift
      coefficientSequenceLimitCommShift r := by
  unfold purSequenceUnitShiftCompatibility purSequenceShiftIso
  let := S.reductionCommShift
  have := S.adjunction_commShift
  intro X
  have h := S.adjunction.unit_app_commShiftIso_hom_app (A := ℤ) r X
  rw [Functor.commShiftIso_comp_hom_app] at h
  exact h.symm

omit [NatTrans.CommShift (coefficientConstantTowerLimitUnit (l := l) (E := E) (W := W)) ℤ] in
theorem counitShiftCompatibility (r : ℤ) :
    purSequenceCounitShiftCompatibility S.adjunction S.reductionCommShift
      coefficientSequenceLimitCommShift r :=
  Adjunction.CommShift.compatibilityCounit_of_compatibilityUnit S.adjunction _ _
    (S.unitShiftCompatibility r)

end CoefficientDerivedSystemCalculus

namespace PurSequenceOrdinaryAdjoints

variable (O : PurSequenceOrdinaryAdjoints l E W) (S : CoefficientDerivedSystemCalculus l E W)

section

variable [S.reduction.CommShift ℤ] [S.adjunction.CommShift ℤ]

theorem reductionUnit_commShift : NatTrans.CommShift (O.reductionUnit S) ℤ := by
  dsimp only [reductionUnit]
  infer_instance

theorem finiteReductionUnit_commShift (n : ℕ) :
    letI := S.finiteCommShift n
    NatTrans.CommShift (O.finiteReductionUnit S n) ℤ := by
  let := S.finiteCommShift n
  have := S.reductionEvaluation_commShift n
  have := O.reductionUnit_commShift S
  have : NatTrans.CommShift (S.reductionEvaluation n).inv ℤ :=
    NatTrans.CommShift.of_iso_inv _ _
  dsimp only [finiteReductionUnit]
  infer_instance

end

/-- The derived left adjoint commutes with shifts on representatives. -/
theorem derivedAdjoints_left_resolution (h₁ : (O.derivedAdjoints S).L.CommShift ℤ)
    (h₂ : letI : S.reduction.CommShift ℤ := h₁; S.adjunction.CommShift ℤ)
    (Q : CochainComplex (scalarReductionSource l E W) ℤ) (r : ℤ) :
    (O.derivedAdjoints S).L.map ((DerivedCategory.Q.commShiftIso r).hom.app Q) ≫
      (purSequenceShiftIso (O.derivedAdjoints S).L h₁ r).hom.app (DerivedCategory.Q.obj Q) ≫
        ((O.derivedAdjoints S).ε.app Q)⟦r⟧' =
    (O.derivedAdjoints S).ε.app (Q⟦r⟧) ≫ DerivedCategory.Q.map
      (((O.pullback.mapHomologicalComplex (.up ℤ)).commShiftIso r).hom.app Q) ≫
      (DerivedCategory.Q.commShiftIso r).hom.app
        ((O.pullback.mapHomologicalComplex (.up ℤ)).obj Q) := by
  let : S.reduction.CommShift ℤ := h₁
  have := O.reductionUnit_commShift S
  exact NatTrans.shift_app_comm_comp (O.reductionUnit S) r Q

/-- The total-limit models on K-injective replacements commute with shifts. -/
theorem derivedAdjoints_right_resolution
    (N : CochainComplex (coefficientSequenceModules l E W) ℤ)
    (J : CochainComplex (ℕᵒᵖ ⥤ scalarReductionSource l E W) ℤ)
    (j : ((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).obj N ⟶ J)
    [J.IsKInjective] [QuasiIso j] (r : ℤ) [(J⟦r⟧).IsKInjective]
    [QuasiIso ((((coefficientSequenceRestriction l E W).mapHomologicalComplex
      (.up ℤ)).commShiftIso r).hom.app N ≫ j⟦r⟧')] :
    (coefficientSequenceLimit l E W).map ((DerivedCategory.Q.commShiftIso r).hom.app N) ≫
      (purSequenceShiftIso (coefficientSequenceLimit l E W) coefficientSequenceLimitCommShift
        r).hom.app (DerivedCategory.Q.obj N) ≫ ((O.derivedAdjoints S).model N J j).hom⟦r⟧' =
    ((O.derivedAdjoints S).model (N⟦r⟧) (J⟦r⟧)
      ((((coefficientSequenceRestriction l E W).mapHomologicalComplex
        (.up ℤ)).commShiftIso r).hom.app N ≫ j⟦r⟧')).hom ≫
      DerivedCategory.Q.map ((((lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
        scalarReductionSource l E W).mapHomologicalComplex (.up ℤ)).commShiftIso r).hom.app J) ≫
      (DerivedCategory.Q.commShiftIso r).hom.app
        (((lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
          scalarReductionSource l E W).mapHomologicalComplex (.up ℤ)).obj J) := by
  have := coefficientSequenceRestrictionFactors_commShift (l := l) (E := E) (W := W)
  exact Functor.shift_model_of_unit coefficientSequenceRestrictionFactors
    coefficientConstantTowerLimitUnit N J j _ (coefficientConstantTowerLimitUnit_app_model J) r _
    (coefficientConstantTowerLimitUnit_app_model (J⟦r⟧))

end PurSequenceOrdinaryAdjoints

namespace CoefficientDerivedSystemCalculus

variable (S : CoefficientDerivedSystemCalculus l E W)

/-- The finite reduction models commute with shifts. -/
theorem finiteReductionModel_shift (h₁ : S.reduction.CommShift ℤ)
    (h₂ : letI := h₁; S.adjunction.CommShift ℤ) (n : ℕ)
    (Q : CochainComplex (scalarReductionSource l E W) ℤ) (r : ℤ)
    (hQ : Q.IsKFlatIndependentCoefficients) (hQr : (Q⟦r⟧).IsKFlatIndependentCoefficients) :
    (coefficientFiniteDerivedExtension l E W n).map
        ((DerivedCategory.Q.commShiftIso r).hom.app Q) ≫
      (purSequenceShiftIso (coefficientFiniteDerivedExtension l E W n)
        (@finiteCommShift _ _ _ _ _ _ _ S h₁ n) r).hom.app (DerivedCategory.Q.obj Q) ≫
      (coefficientFiniteReductionModel l E W Q hQ n).hom⟦r⟧' =
    (coefficientFiniteReductionModel l E W (Q⟦r⟧) hQr n).hom ≫
      DerivedCategory.Q.map
        ((((scalarReductionExtension l E W n).mapHomologicalComplex (.up ℤ)).commShiftIso r).hom.app
          Q) ≫ (DerivedCategory.Q.commShiftIso r).hom.app
            (((scalarReductionExtension l E W n).mapHomologicalComplex (.up ℤ)).obj Q) := by
  obtain ⟨O, -⟩ := purSequenceOrdinaryFactorization l E W
  let := h₁
  let := S.finiteCommShift n
  have := O.finiteReductionUnit_commShift S n
  rw [← O.finiteReductionUnit_app_eq S n Q hQ, ← O.finiteReductionUnit_app_eq S n _ hQr]
  exact NatTrans.shift_app_comm_comp (O.finiteReductionUnit S n) r Q

end CoefficientDerivedSystemCalculus

end Shifts

end WeilConjectures
