/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalTowerSystemInterface
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.UpperLowerStar.Defs

/-! # Extension of scalars to `ℤ_ℓ` commutes with inverse image

The extension of scalars `diagonalScalarExtension` from integral to `ℤ_ℓ`-module pro-étale
sheaves commutes with inverse image: both composites are left adjoint to the same functor,
direct image followed by forgetting the scalars (`diagonalScalarPullIso`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale

/-- Extension of scalars to `ℤ_ℓ` commutes with inverse image, as the conjugate of the
identity of direct image followed by forgetting the scalars. -/
def diagonalScalarPullIso (l : ℕ) [Fact l.Prime] {W W' : Scheme.{u}} (f : W' ⟶ W) :
    diagonalScalarExtension l W ⋙ upperStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f ≅
      upperStar Ab.{u + 1} f ⋙ diagonalScalarExtension l W' :=
  (conjugateIsoEquiv
    ((upperStarLowerStarAdjunction Ab.{u + 1} f).comp (diagonalScalarAdjunction l W'))
    ((diagonalScalarAdjunction l W).comp
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f))).symm
    (Iso.refl _)

/-- The scalar pullback comparison is compatible with the units of the adjunctions. -/
theorem diagonalScalarPullIso_unit (l : ℕ) [Fact l.Prime] {W W' : Scheme.{u}} (f : W' ⟶ W)
    (X : DiagonalAb W) :
    (diagonalScalarAdjunction l W).unit.app X ≫ (diagonalForget l W).map
      ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).unit.app
          ((diagonalScalarExtension l W).obj X) ≫
        (lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f).map
          ((diagonalScalarPullIso l f).hom.app X)) =
      (upperStarLowerStarAdjunction Ab.{u + 1} f).unit.app X ≫
        (lowerStar Ab.{u + 1} f).map
          ((diagonalScalarAdjunction l W').unit.app ((upperStar Ab.{u + 1} f).obj X)) := by
  have h := unit_conjugateEquiv
    ((upperStarLowerStarAdjunction Ab.{u + 1} f).comp (diagonalScalarAdjunction l W'))
    ((diagonalScalarAdjunction l W).comp
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f))
    (diagonalScalarPullIso l f).hom X
  have hc : conjugateEquiv
      ((upperStarLowerStarAdjunction Ab.{u + 1} f).comp (diagonalScalarAdjunction l W'))
      ((diagonalScalarAdjunction l W).comp
        (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f))
      (diagonalScalarPullIso l f).hom = 𝟙 _ := by
    unfold diagonalScalarPullIso
    rw [← conjugateIsoEquiv_apply_hom]
    erw [Equiv.apply_symm_apply]
    rfl
  rw [hc, NatTrans.id_app] at h
  erw [Category.comp_id] at h
  simp only [Adjunction.comp_unit_app, Functor.comp_map, Category.assoc] at h
  rw [Functor.map_comp, h]

end AlgebraicGeometry.ProEtale
