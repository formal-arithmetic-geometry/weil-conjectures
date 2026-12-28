/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensorComparison
public import WeilConjectures.AlgebraicGeometry.MixedRepForward.FiniteCoefficientInstances

/-!
# The inverse realization tensor comparison on pure tensors

The inverse of the ordinary tensor comparison `realizationTensorComponent` of the realization
sends the pure tensor of the realizations of two sections to the realization of their pure tensor.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- The inverse ordinary tensor comparison of the realization sends the pure tensor of the
realizations of `x` and `y` to the realization of the pure tensor `x ⊗ y`. -/
theorem realizationTensorComponent_inv_tensorSection
    (M N : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (U : T.ProEtᵒᵖ) (x : M.obj.obj U) (y : N.obj.obj U) :
    (realizationTensorComponent T A M N).inv.val.app U
        (WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1}
          (ProEt.topology T) (proEtaleConstantRing T A)
          ((finiteCoefficientIntrinsicRealization T A).obj M)
          ((finiteCoefficientIntrinsicRealization T A).obj N) U
          (sfIntrinsicRealizationUnit T A M U x) (sfIntrinsicRealizationUnit T A N U y)) =
      sfIntrinsicRealizationUnit T A (MonoidalCategory.tensorObj M N) U
        ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y)) := by
  rw [← realizationTensorIso_pure, realizationTensorComponent, Iso.app_inv]
  erw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, ← SheafOfModules.comp_val,
    Iso.hom_inv_id_app]
  rfl



end AlgebraicGeometry.ProEtale
