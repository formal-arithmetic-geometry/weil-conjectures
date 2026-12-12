/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitShift
public import WeilConjectures.CategoryTheory.DerivedCategory.Shift.ExactFunctor
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwist
public import WeilConjectures.Mathlib.CategoryTheory.Shift.Adjunction
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientMate

/-!
# The comparisons of `Ψ` with `ν^*` and `Rν_*` commute with the shifts

Let `φ : Λ →+* Λ'` be a surjective morphism of rings with principal kernel and `Ψ` the derived
extensions of scalars along `φ` of étale and pro-étale sheaves, with the shift structures
inherited, as left adjoints, from the derived restrictions of scalars. This file shows:

- `ProEtale.commShift_derivedComparisonAdjunction`: the adjunction `ν^* ⊣ Rν_*` commutes with the
  shifts, being the derived adjunction `Adjunction.mapDerivedCategoryRightDerivedAdjunction`;
- `ProEtale.commShift_comparisonUpperStarDerivedExtendScalarsIso_hom`: the commutation
  `ν^* Ψ ≅ Ψ ν^*` commutes with the shifts;
- `ProEtale.commShift_derivedExtendScalarsComparisonLowerStarMap`: the base change map
  `Ψ Rν_* ⟶ Rν_* Ψ` commutes with the shifts.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits

open scoped CategoryTheory.Functor

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

/-- The small étale site of a scheme is essentially small. -/
local instance (X : Scheme.{u}) : EssentiallySmall.{u + 1} X.Etale :=
  have : LocallySmall.{u + 1} X.Etale :=
    @locallySmall_of_univLE X.Etale _ (@univLE_of_max.{u, u + 1} UnivLE.self)
  essentiallySmall_of_small_of_locallySmall _

section Comparison

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] (X : Scheme.{u})

/-- The adjunction `ν^* ⊣ Rν_*` is the derived adjunction
`Adjunction.mapDerivedCategoryRightDerivedAdjunction` of `ν^* ⊣ ν_*`. -/
lemma derivedComparisonAdjunction_eq :
    derivedComparisonAdjunction A X =
      (comparisonAdjunction A X).mapDerivedCategoryRightDerivedAdjunction := by
  refine Adjunction.ext (Localization.natTrans_ext DerivedCategory.Qh
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) (fun Y ↦ ?_))
  rw [← cancel_mono ((R(ν_*(X)[A])).map ((ν^*(X)[A]).mapDerivedCategoryFactorsh.hom.app Y))]
  have h₁ := (comparisonAdjunction A X).derivedAdjunction_unit_app_Qh_fac Y
  have h₂ := ((comparisonAdjunction A X).mapHomotopyCategory (ComplexShape.up ℤ)).derivedη_fac_app
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) (ν^*(X)[A]).mapDerivedCategoryFactorsh.hom
    (ν_*(X)[A]).rightDerivedFunctorUnit Y
  have h₃ := NatTrans.congr_app (ν^*(X)[A]).leftDerivedFunctorIsoMapDerivedCategory_hom_fac Y
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h₃
  simp only [derivedComparisonAdjunction, Adjunction.ofNatIsoLeft_unit, NatTrans.comp_app,
    Functor.whiskerRight_app, Category.assoc]
  erw [← Functor.map_comp, h₃, h₁]
  exact h₂.symm

/-- The adjunction `ν^* ⊣ Rν_*` commutes with the shifts. -/
instance commShift_derivedComparisonAdjunction : (derivedComparisonAdjunction A X).CommShift ℤ := by
  rw [derivedComparisonAdjunction_eq]
  infer_instance

end Comparison

section ExtendScalars

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {φ : Λ →+* Λ'}
  (hφ : Function.Surjective φ) {a : Λ} (ha : RingHom.ker φ = Ideal.span {a}) (X : Scheme.{u})

/-- The derived extension of scalars of pro-étale sheaves commutes with the shifts: the structure
inherited, as a left adjoint, from the one of the derived restriction of scalars. -/
noncomputable instance commShift_derivedExtendScalars :
    (ProEtale.derivedExtendScalars hφ ha X).CommShift ℤ :=
  (ProEtale.derivedExtendScalarsAdjunction hφ ha X).leftAdjointCommShift ℤ

/-- The adjunction `Ψ ⊣ Res` on pro-étale sheaves is compatible with the shifts. -/
instance commShift_derivedExtendScalarsAdjunction :
    (ProEtale.derivedExtendScalarsAdjunction hφ ha X).CommShift ℤ :=
  (ProEtale.derivedExtendScalarsAdjunction hφ ha X).commShift_of_rightAdjoint ℤ

attribute [local instance] Etale.derivedExtendScalarsCommShift

/-- The adjunction `Ψ ⊣ Res` on étale sheaves is compatible with the shifts. -/
instance _root_.AlgebraicGeometry.Etale.commShift_derivedExtendScalarsAdjunction :
    (Etale.derivedExtendScalarsAdjunction hφ ha X).CommShift ℤ :=
  (Etale.derivedExtendScalarsAdjunction hφ ha X).commShift_of_rightAdjoint ℤ

instance commShift_derivedRestrictScalarsCompComparisonUpperStarIso_hom :
    NatTrans.CommShift (derivedRestrictScalarsCompComparisonUpperStarIso φ X).hom ℤ := by
  dsimp only [derivedRestrictScalarsCompComparisonUpperStarIso,
    Functor.mapDerivedCategorySquareIso]
  simp only [Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- The commutation `ν^* Ψ ≅ Ψ ν^*` commutes with the shifts: it is the mate of the commutation
of `Res` with `ν^*` (`comparisonUpperStarDerivedExtendScalarsIso_hom_eq`). -/
instance commShift_comparisonUpperStarDerivedExtendScalarsIso_hom :
    NatTrans.CommShift (comparisonUpperStarDerivedExtendScalarsIso hφ ha X).hom ℤ := by
  rw [comparisonUpperStarDerivedExtendScalarsIso_hom_eq]
  exact NatTrans.CommShift.mateEquiv_symm _ _ _

/-- The base change map `Ψ(Rν_* L) ⟶ Rν_*(Ψ L)` commutes with the shifts. -/
instance commShift_derivedExtendScalarsComparisonLowerStarMap :
    NatTrans.CommShift (derivedExtendScalarsComparisonLowerStarMap hφ ha X) ℤ :=
  NatTrans.CommShift.mateEquiv _ _ (TwoSquare.mk _ _ _ _
    (comparisonUpperStarDerivedExtendScalarsIso hφ ha X).inv)

end ExtendScalars

end AlgebraicGeometry.ProEtale
