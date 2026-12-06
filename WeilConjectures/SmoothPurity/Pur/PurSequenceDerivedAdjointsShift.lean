/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Pur.PurSequenceDerivedAdjointsConstruction
public import WeilConjectures.SmoothPurity.SequenceKInjectiveComparison.SequenceKInjectiveComparisonShifts
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryAdjunctionShift
import WeilConjectures.SmoothPurity.Pur.PurSequenceOrdinaryFactorization

/-! # Shifts of the derived sequence-site adjoints

The derived adjoints `PurSequenceOrdinaryAdjoints.derivedAdjoints` commute with shifts. The
total limit carries its composite shift `SequenceKInjectiveComparison.totalLimitCommShift`, the
reduction carries the left adjoint shift, and each finite derived scalar extension carries the
shift transported along the finite evaluation of the reduction.

## Main statements

* `PurSequenceOrdinaryAdjoints.limitUnit_commShift`,
  `PurSequenceOrdinaryAdjoints.reductionUnit_commShift`: the derived units commute with shifts.

## Implementation details

The derived units are composites of transformations commuting with shifts: the units of the
ordinary adjunction on complexes, the right-derived unit of the inverse limit, the comparison
for exact restriction and the counit of the adjunction of the calculus.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe t u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace WeilConjectures

variable {l : ℕ} [Fact l.Prime] {E : Type u} [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] {W : Scheme.{t}}

/-- The right-derived shift on the constant-tower limit. -/
@[instance_reducible]
def coefficientConstantTowerLimitCommShift :
    (coefficientConstantTowerLimit l E W).CommShift ℤ := by
  unfold coefficientConstantTowerLimit
  infer_instance

attribute [local instance] coefficientConstantTowerLimitCommShift

theorem constantLimitUnit_app (K : CochainComplex (ℕᵒᵖ ⥤ scalarReductionSource l E W) ℤ) :
    (OrdinaryQuotient.constantLimitUnit l E W).app K =
      DerivedCategory.Q.map ((OrdinaryQuotient.termwiseLimitComparison l E W).inv.app K) ≫
        (lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
          scalarReductionSource l E W).rightDerivedFunctorUnitComplexes.app K := by
  rw [Functor.rightDerivedFunctorUnitComplexes_app]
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
      (lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
        scalarReductionSource l E W).rightDerivedFunctorUnitComplexes ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.inv
      (coefficientConstantTowerLimit l E W) ≫
    (Functor.associator _ _ _).hom

instance sequenceLimitUnit_commShift :
    NatTrans.CommShift (sequenceLimitUnit (l := l) (E := E) (W := W)) ℤ := by
  have h1 : NatTrans.CommShift (Functor.mapHomologicalComplexCompIso
      (Iso.refl (OrdinaryQuotient.ordinaryLimit l E W)) (.up ℤ)).inv ℤ := by infer_instance
  have h2 : NatTrans.CommShift
      (coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.inv ℤ := by
    infer_instance
  dsimp only [sequenceLimitUnit]
  infer_instance

theorem sequenceLimitUnit_app (I : CochainComplex (coefficientSequenceModules l E W) ℤ) :
    sequenceLimitUnit.app I =
      (lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
          scalarReductionSource l E W).rightDerivedFunctorUnitComplexes.app
        (((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).obj I) ≫
        (coefficientConstantTowerLimit l E W).map
          ((coefficientSequenceRestriction l E W).mapDerivedCategoryFactors.inv.app I) := by
  have h : (Functor.mapHomologicalComplexCompIso
      (Iso.refl (OrdinaryQuotient.ordinaryLimit l E W)) (.up ℤ)).inv.app I = 𝟙 _ := by
    ext i
    simp [Functor.mapHomologicalComplexCompIso]
  simp only [sequenceLimitUnit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app, h,
    Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

namespace PurSequenceOrdinaryAdjoints

variable (O : PurSequenceOrdinaryAdjoints l E W)

theorem systemLimitUnit_eq :
    OrdinaryQuotient.systemLimitUnit l E W O.ordinaryModel
      (OrdinaryQuotient.constantLimitUnit l E W) = sequenceLimitUnit := by
  ext I
  rw [sequenceLimitUnit_app]
  simp only [OrdinaryQuotient.systemLimitUnit, ordinaryModel, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.isoWhiskerLeft_hom,
    constantLimitUnit_app, ← Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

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

theorem adjunction_commShift :
    letI := S.reductionCommShift
    S.adjunction.CommShift ℤ :=
  S.adjunction.commShift_of_rightAdjoint ℤ

end CoefficientDerivedSystemCalculus

namespace PurSequenceOrdinaryAdjoints

variable (O : PurSequenceOrdinaryAdjoints l E W) (S : CoefficientDerivedSystemCalculus l E W)

theorem reductionUnit_commShift :
    letI := S.reductionCommShift
    NatTrans.CommShift (O.reductionUnit S) ℤ := by
  let := S.reductionCommShift
  have := S.adjunction_commShift
  dsimp only [reductionUnit]
  infer_instance

end PurSequenceOrdinaryAdjoints

/-- The shift equation of a transformation commuting with shifts, between composite functors,
with both composite shift isomorphisms expanded. -/
theorem NatTrans.shift_app_comm_comp {C D C' T : Type*} [Category C] [Category D]
    [Category C'] [Category T] [HasShift C ℤ] [HasShift D ℤ] [HasShift C' ℤ] [HasShift T ℤ]
    {A : C ⥤ D} {F : D ⥤ T} {B : C ⥤ C'} {G : C' ⥤ T} [A.CommShift ℤ] [F.CommShift ℤ]
    [B.CommShift ℤ] [G.CommShift ℤ] (τ : A ⋙ F ⟶ B ⋙ G) [NatTrans.CommShift τ ℤ] (r : ℤ)
    (X : C) :
    F.map ((A.commShiftIso r).hom.app X) ≫ (F.commShiftIso r).hom.app (A.obj X) ≫
        (τ.app X)⟦r⟧' =
      τ.app (X⟦r⟧) ≫ G.map ((B.commShiftIso r).hom.app X) ≫
        (G.commShiftIso r).hom.app (B.obj X) := by
  have h := NatTrans.shift_app_comm τ r X
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  exact h

namespace CoefficientDerivedSystemCalculus

variable (S : CoefficientDerivedSystemCalculus l E W)

/-- The shift of the finite derived scalar extension transported along the finite evaluation
of the reduction. -/
@[instance_reducible]
def finiteCommShift (n : ℕ) : (coefficientFiniteDerivedExtension l E W n).CommShift ℤ :=
  letI := S.reductionCommShift
  Functor.CommShift.ofIso (S.reductionEvaluation n) ℤ

theorem reductionEvaluation_commShift (n : ℕ) :
    letI := S.reductionCommShift
    letI := S.finiteCommShift n
    NatTrans.CommShift (S.reductionEvaluation n).hom ℤ := by
  let := S.reductionCommShift
  exact Functor.CommShift.ofIso_compatibility (S.reductionEvaluation n) ℤ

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

theorem finiteReductionUnit_commShift (n : ℕ) :
    letI := S.finiteCommShift n
    NatTrans.CommShift (O.finiteReductionUnit S n) ℤ := by
  let := S.reductionCommShift
  let := S.finiteCommShift n
  have := S.reductionEvaluation_commShift n
  have := O.reductionUnit_commShift S
  have : NatTrans.CommShift (S.reductionEvaluation n).inv ℤ :=
    NatTrans.CommShift.of_iso_inv _ _
  dsimp only [finiteReductionUnit]
  infer_instance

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

/-- The reduction comparison commutes with shifts. -/
theorem reductionUnit_shift (Q : CochainComplex (scalarReductionSource l E W) ℤ) (r : ℤ) :
    letI := S.reductionCommShift
    S.reduction.map ((DerivedCategory.Q.commShiftIso r).hom.app Q) ≫
      (S.reduction.commShiftIso r).hom.app (DerivedCategory.Q.obj Q) ≫
      ((O.reductionUnit S).app Q)⟦r⟧' =
    (O.reductionUnit S).app (Q⟦r⟧) ≫ DerivedCategory.Q.map
      (((O.pullback.mapHomologicalComplex (.up ℤ)).commShiftIso r).hom.app Q) ≫
      (DerivedCategory.Q.commShiftIso r).hom.app
        ((O.pullback.mapHomologicalComplex (.up ℤ)).obj Q) := by
  let := S.reductionCommShift
  have := O.reductionUnit_commShift S
  exact NatTrans.shift_app_comm_comp (O.reductionUnit S) r Q

end PurSequenceOrdinaryAdjoints

namespace CoefficientDerivedSystemCalculus

variable (S : CoefficientDerivedSystemCalculus l E W)

/-- The finite reduction models commute with shifts. -/
theorem finiteReductionModel_shift (n : ℕ) (Q : CochainComplex (scalarReductionSource l E W) ℤ)
    (r : ℤ) (hQ : Q.IsKFlatIndependentCoefficients)
    (hQr : (Q⟦r⟧).IsKFlatIndependentCoefficients) :
    letI := S.finiteCommShift n
    (coefficientFiniteDerivedExtension l E W n).map
        ((DerivedCategory.Q.commShiftIso r).hom.app Q) ≫
      ((coefficientFiniteDerivedExtension l E W n).commShiftIso r).hom.app
        (DerivedCategory.Q.obj Q) ≫
      (coefficientFiniteReductionModel l E W Q hQ n).hom⟦r⟧' =
    (coefficientFiniteReductionModel l E W (Q⟦r⟧) hQr n).hom ≫
      DerivedCategory.Q.map
        ((((scalarReductionExtension l E W n).mapHomologicalComplex (.up ℤ)).commShiftIso r).hom.app
          Q) ≫ (DerivedCategory.Q.commShiftIso r).hom.app
            (((scalarReductionExtension l E W n).mapHomologicalComplex (.up ℤ)).obj Q) := by
  obtain ⟨O, -⟩ := purSequenceOrdinaryFactorization l E W
  let := S.finiteCommShift n
  have := O.finiteReductionUnit_commShift S n
  rw [← O.finiteReductionUnit_app_eq S n Q hQ, ← O.finiteReductionUnit_app_eq S n _ hQr]
  exact NatTrans.shift_app_comm_comp (O.finiteReductionUnit S n) r Q

end CoefficientDerivedSystemCalculus

namespace PurSequenceOrdinaryAdjoints

theorem limitModel_eq (N : CochainComplex (coefficientSequenceModules l E W) ℤ)
    (J : CochainComplex (ℕᵒᵖ ⥤ scalarReductionSource l E W) ℤ)
    (j : ((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).obj N ⟶ J)
    [J.IsKInjective] [QuasiIso j] :
    limitModel N J j = SequenceKInjectiveComparison.comparisonIso
      (coefficientSequenceRestriction l E W)
      (lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤ scalarReductionSource l E W) N J j := by
  ext
  simp [limitModel, SequenceKInjectiveComparison.comparisonIso, purSequenceTowerLimitModel,
    coefficientConstantTowerLimit]

/-- The total-limit models on K-injective replacements commute with shifts. -/
theorem limitModel_shift (N : CochainComplex (coefficientSequenceModules l E W) ℤ)
    (J : CochainComplex (ℕᵒᵖ ⥤ scalarReductionSource l E W) ℤ)
    (j : ((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).obj N ⟶ J)
    [J.IsKInjective] [QuasiIso j] (r : ℤ) [(J⟦r⟧).IsKInjective]
    [QuasiIso ((((coefficientSequenceRestriction l E W).mapHomologicalComplex
      (.up ℤ)).commShiftIso r).hom.app N ≫ j⟦r⟧')] :
    (coefficientSequenceLimit l E W).map ((DerivedCategory.Q.commShiftIso r).hom.app N) ≫
      ((coefficientSequenceLimit l E W).commShiftIso r).hom.app (DerivedCategory.Q.obj N) ≫
      (limitModel N J j).hom⟦r⟧' =
    (limitModel (N⟦r⟧) (J⟦r⟧) ((((coefficientSequenceRestriction l E W).mapHomologicalComplex
      (.up ℤ)).commShiftIso r).hom.app N ≫ j⟦r⟧')).hom ≫
      DerivedCategory.Q.map ((((lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
        scalarReductionSource l E W).mapHomologicalComplex (.up ℤ)).commShiftIso r).hom.app J) ≫
      (DerivedCategory.Q.commShiftIso r).hom.app
        (((lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤
          scalarReductionSource l E W).mapHomologicalComplex (.up ℤ)).obj J) := by
  rw [limitModel_eq, limitModel_eq]
  exact (SequenceKInjectiveComparison.comparisonIso_shifts
    (coefficientSequenceRestriction l E W)
    (lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤ scalarReductionSource l E W) N J j r).symm

end PurSequenceOrdinaryAdjoints

namespace CoefficientDerivedSystemCalculus

variable (S : CoefficientDerivedSystemCalculus l E W)

/-- The finite evaluations of the reduction commute with shifts. -/
theorem reductionEvaluation_shift (n : ℕ) (P : DerivedCategory (scalarReductionSource l E W))
    (r : ℤ) :
    letI := S.reductionCommShift
    letI := S.finiteCommShift n
    (S.reductionEvaluation n).hom.app (P⟦r⟧) ≫
        ((coefficientFiniteDerivedExtension l E W n).commShiftIso r).hom.app P =
      (coefficientSequenceDerivedEvaluation l E W n).map
          ((S.reduction.commShiftIso r).hom.app P) ≫
        ((coefficientSequenceDerivedEvaluation l E W n).commShiftIso r).hom.app
          (S.reduction.obj P) ≫ ((S.reductionEvaluation n).hom.app P)⟦r⟧' := by
  let := S.reductionCommShift
  let := S.finiteCommShift n
  have := S.reductionEvaluation_commShift n
  have h := NatTrans.shift_app_comm (S.reductionEvaluation n).hom r P
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  exact h.symm

theorem unitShiftCompatibility (r : ℤ) :
    purSequenceUnitShiftCompatibility S.adjunction S.reductionCommShift
      (SequenceKInjectiveComparison.totalLimitCommShift l E W) r :=
  Adjunction.LeftAdjointCommShift.compatibilityUnit_iso S.adjunction r

theorem counitShiftCompatibility (r : ℤ) :
    purSequenceCounitShiftCompatibility S.adjunction S.reductionCommShift
      (SequenceKInjectiveComparison.totalLimitCommShift l E W) r :=
  Adjunction.CommShift.compatibilityCounit_of_compatibilityUnit S.adjunction _ _
    (S.unitShiftCompatibility r)

end CoefficientDerivedSystemCalculus

end WeilConjectures
