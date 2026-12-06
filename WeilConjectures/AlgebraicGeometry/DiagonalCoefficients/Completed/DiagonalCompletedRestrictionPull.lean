/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackEndpoints
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackScalars

/-! # Restriction of completed modules to discrete scalars and inverse image

Let `f : X ⟶ S`. The restriction of completed `ℤ_ℓ`-modules to the discrete scalars commutes with
inverse image: the comparison `diagonalCompletedRestrictionPull` is the inverse-image mate of the
section-preserving comparison of completed direct image with restriction. This file defines it
and computes its adjoint transpose, both formally and on sections.

## Main definitions

* `diagonalCompletedRestrictionPull`: the comparison of restriction with inverse image.

## Main statements

* `diagonalCompletedRestrictionPull_homEquiv`: its adjoint transpose is the restriction of the
  unit of the completed inverse-image adjunction, followed by the section-preserving comparison.
* `diagonalCompletedRestrictionPull_homEquiv_section`: on sections, its adjoint transpose is the
  unit of the completed inverse-image adjunction.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients
open DiagonalTrace

variable (l : ℕ) [Fact l.Prime]

/-- The canonical comparison of the restriction of completed modules to the discrete scalars
with inverse image along `f`: the inverse-image mate of the section-preserving comparison of
completed direct image with restriction. -/
def diagonalCompletedRestrictionPull {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S] :
    diagonalCompletedRestriction l S ⋙ diagonalRlimPull l f ≅
      diagonalRealizationPull l f ⋙ diagonalCompletedRestriction l X :=
  have := diagonalCompletedScalarMate_isIso l f _
    (diagonalCompletedScalarPush_exists l f).choose_spec
  asIso ((mateEquiv (Scheme.proEtaleRingModuleAdjunction f
      (Scheme.purTwistZlCompletion S l) (Scheme.purTwistZlCompletion X l)
      (asIso (diagonalCompletedCoefficientMap l f)))
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f)).symm
    (TwoSquare.mk _ _ _ _ (diagonalCompletedScalarPush_exists l f).choose.hom))

/-- The adjoint transpose of `diagonalCompletedRestrictionPull` at `M` is the restriction of the
unit of the completed inverse-image adjunction at `M`, followed by the section-preserving
comparison of completed direct image with restriction. -/
theorem diagonalCompletedRestrictionPull_homEquiv {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S]
    (M : DiagonalCompleted l S) :
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).homEquiv _ _
        ((diagonalCompletedRestrictionPull l f).hom.app M) =
      (diagonalCompletedRestriction l S).map ((Scheme.proEtaleRingModuleAdjunction f
          (Scheme.purTwistZlCompletion S l) (Scheme.purTwistZlCompletion X l)
          (asIso (diagonalCompletedCoefficientMap l f))).unit.app M) ≫
        (diagonalCompletedScalarPush_exists l f).choose.hom.app
          ((diagonalRealizationPull l f).obj M) := by
  rw [Adjunction.homEquiv_unit]
  exact (unit_mateEquiv_symm (Scheme.proEtaleRingModuleAdjunction f
    (Scheme.purTwistZlCompletion S l) (Scheme.purTwistZlCompletion X l)
    (asIso (diagonalCompletedCoefficientMap l f)))
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f)
    (TwoSquare.mk _ _ _ _ (diagonalCompletedScalarPush_exists l f).choose.hom) M).symm

/-- On sections, the adjoint transpose of `diagonalCompletedRestrictionPull` at `M` is the unit
of the completed inverse-image adjunction at `M`. -/
theorem diagonalCompletedRestrictionPull_homEquiv_section {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S]
    (M : DiagonalCompleted l S) (U : S.ProEtᵒᵖ)
    (x : ((diagonalCompletedRestriction l S).obj M).obj.obj U) :
    HEq (((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).homEquiv
        _ _ ((diagonalCompletedRestrictionPull l f).hom.app M)).hom.app U x)
      (((diagonalCompletedRestriction l S).map ((Scheme.proEtaleRingModuleAdjunction f
          (Scheme.purTwistZlCompletion S l) (Scheme.purTwistZlCompletion X l)
          (asIso (diagonalCompletedCoefficientMap l f))).unit.app M)).hom.app U x) := by
  rw [diagonalCompletedRestrictionPull_homEquiv, ObjectProperty.FullSubcategory.comp_hom,
    NatTrans.comp_app,
    ModuleCat.comp_apply]
  exact (diagonalCompletedScalarPush_exists l f).choose_spec
    ((diagonalRealizationPull l f).obj M) U _

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
