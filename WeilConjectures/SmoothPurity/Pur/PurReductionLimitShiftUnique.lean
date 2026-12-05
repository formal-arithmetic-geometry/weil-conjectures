/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.Supporting.PurReductionLimitShiftData
import WeilConjectures.SmoothPurity.Pur.PurCoefficientRoosShiftNormalization
import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
import WeilConjectures.CategoryTheory.DerivedCategory.Shift.ExactFunctor

/-!
# Uniqueness of the limit shift of reduction/limit shift data

The resolution equation `limit_shift_resolution` of `PurReductionLimitShiftData` determines
the shift of the total limit: it is the canonical composite shift `totalLimitCommShift`.

## Main statements

* `PurReductionLimitShiftData.limit_shift_eq`: the limit shift of any reduction/limit shift
  data is the canonical composite shift.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe t u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace WeilConjectures

variable {l : ℕ} [Fact l.Prime] {E : Type u} [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] {W : Scheme.{t}}

/-- The limit shift of reduction/limit shift data is the canonical composite shift of the
total limit: both satisfy the resolution equation on every K-injective replacement. -/
theorem PurReductionLimitShiftData.limit_shift_eq {S : CoefficientDerivedSystemCalculus l E W}
    (sh : PurReductionLimitShiftData l E W S) :
    sh.limit_shift = SequenceKInjectiveComparison.totalLimitCommShift l E W := by
  let := sh.products
  obtain ⟨hcan, -⟩ := purCoefficientRoosShiftNormalization l E W
  have key (r : ℤ) (N : CochainComplex (coefficientSequenceModules l E W) ℤ) :
      ((coefficientSequenceLimit l E W).commShiftIso (self := sh.limit_shift) r).hom.app
          (DerivedCategory.Q.obj N) =
        ((coefficientSequenceLimit l E W).commShiftIso
          (self := SequenceKInjectiveComparison.totalLimitCommShift l E W) r).hom.app
          (DerivedCategory.Q.obj N) := by
    obtain ⟨I, _, j, -, _⟩ := Abelian.HasKInjectiveResolutions.exists_isKInjective
      (((coefficientSequenceRestriction l E W).mapHomologicalComplex (.up ℤ)).obj N)
    have : QuasiIso (purCoefficientShiftedResolution l E W N I j r) := by
      unfold purCoefficientShiftedResolution
      infer_instance
    have h := (sh.limit_shift_resolution N I j r).trans (hcan N I j r).symm
    exact (cancel_mono ((shiftFunctor _ r).mapIso (purCoefficientLimitModel l E W N I j)).hom).1
      ((cancel_epi ((coefficientSequenceLimit l E W).mapIso
        ((DerivedCategory.Q.commShiftIso r).app N)).hom).1 h)
  cases h₁ : sh.limit_shift with
  | mk iso₁ zero₁ add₁ =>
  cases h₂ : SequenceKInjectiveComparison.totalLimitCommShift l E W with
  | mk iso₂ zero₂ add₂ =>
  congr 1
  funext r
  refine Iso.ext (Localization.natTrans_ext
    (DerivedCategory.Q (C := coefficientSequenceModules l E W))
    (HomologicalComplex.quasiIso _ (.up ℤ)) fun N ↦ ?_)
  have := key r N
  rw [h₁, h₂] at this
  exact this

/-- The total limit is triangulated for the limit shift of reduction/limit shift data. -/
theorem PurReductionLimitShiftData.isTriangulated_limit
    {S : CoefficientDerivedSystemCalculus l E W} (sh : PurReductionLimitShiftData l E W S) :
    letI := sh.limit_shift
    (coefficientSequenceLimit l E W).IsTriangulated := by
  rw [sh.limit_shift_eq]
  unfold SequenceKInjectiveComparison.totalLimitCommShift coefficientSequenceLimit
    coefficientSequenceDerivedRestriction coefficientConstantTowerLimit
  let := HasDerivedCategory.standard (ℕᵒᵖ ⥤ scalarReductionSource l E W)
  have h : ((coefficientSequenceRestriction l E W).mapDerivedCategory ⋙ Functor.rightDerivedFunctor
      (lim : (ℕᵒᵖ ⥤ scalarReductionSource l E W) ⥤ scalarReductionSource l E W)).IsTriangulated :=
    inferInstance
  exact h

/-- The reduction/limit adjunction commutes with the shifts of reduction/limit shift data. -/
theorem PurReductionLimitShiftData.adjunction_commShift
    {S : CoefficientDerivedSystemCalculus l E W} (sh : PurReductionLimitShiftData l E W S) :
    letI := sh.reduction_shift
    letI := sh.limit_shift
    S.adjunction.CommShift ℤ := by
  let := sh.reduction_shift
  let := sh.limit_shift
  refine Adjunction.CommShift.mk' _ _ ⟨fun r ↦ ?_⟩
  ext K
  dsimp
  simpa only [Functor.commShiftIso_id_hom_app, Functor.comp_obj, Functor.id_obj,
    Category.id_comp, Functor.commShiftIso_comp_hom_app] using sh.unit_shift r K

/-- Reduction is triangulated for the reduction shift of reduction/limit shift data. -/
theorem PurReductionLimitShiftData.isTriangulated_reduction
    {S : CoefficientDerivedSystemCalculus l E W} (sh : PurReductionLimitShiftData l E W S) :
    letI := sh.reduction_shift
    S.reduction.IsTriangulated := by
  let := sh.reduction_shift
  let := sh.limit_shift
  have := sh.adjunction_commShift
  have := sh.isTriangulated_limit
  exact S.adjunction.isTriangulated_leftAdjoint

end WeilConjectures
