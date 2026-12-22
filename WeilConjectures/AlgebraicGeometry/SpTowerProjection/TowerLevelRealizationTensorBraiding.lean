/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTensorRightCanonical
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTotalTensor

/-!
# The realization tensor comparison and the braidings

Let `F` be the realization of pro-étale sheaves of `A`-modules as modules over the constant ring
sheaf. Maps out of `F (M ⊗ N)` are determined by their values on the realizations of pure
tensors (`AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicRealization_tensor_hom_ext`), and
the realization tensor comparison `F (M ⊗ N) ≅ F M ⊗ F N` is compatible with the braidings
(`AlgebraicGeometry.ProEtale.map_braiding_hom_comp_realizationTensorIso_hom_app`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- **Maps out of the realization of a tensor product.** Two maps out of `F (M ⊗ N)` agree if they
agree on the realizations of the pure tensors `x ⊗ y`. -/
theorem finiteCoefficientIntrinsicRealization_tensor_hom_ext
    (M N : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    {Y : proEtaleRingModules T (proEtaleConstantRing T A)}
    {f g : (finiteCoefficientIntrinsicRealization T A).obj (M ⊗ N) ⟶ Y}
    (h : ∀ (U : T.ProEtᵒᵖ) (x : M.obj.obj U) (y : N.obj.obj U),
      f.val.app U (sfIntrinsicRealizationUnit T A (M ⊗ N) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y))) =
        g.val.app U (sfIntrinsicRealizationUnit T A (M ⊗ N) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y)))) :
    f = g := by
  apply ((sfIntrinsicModuleEquivalence T A).toAdjunction.homEquiv _ _).injective
  refine Sheaf.tensor_hom_ext_of_tmul _ _ (fun U x y ↦ ?_)
  apply sfIntrinsicRealizationUnit_injective T A _ U
  apply sfIntrinsicModuleEquivalence_counit_app_injective T A Y U
  exact (counit_app_sfIntrinsicRealizationUnit_homEquiv T A f _ _).trans
    ((h U x y).trans (counit_app_sfIntrinsicRealizationUnit_homEquiv T A g _ _).symm)

attribute [local instance] SheafOfModules.isMonoidal_W_independentCoefficients
  SheafOfModules.monoidalCategory SheafOfModules.symmetricCategory

/-- The realization tensor comparison is compatible with the braidings. -/
theorem map_braiding_hom_comp_realizationTensorIso_hom_app
    (M N : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) :
    (finiteCoefficientIntrinsicRealization T A).map (β_ M N).hom ≫
        (realizationTensorIso T A).hom.app (N, M) =
      (realizationTensorIso T A).hom.app (M, N) ≫ (β_ _ _).hom := by
  refine finiteCoefficientIntrinsicRealization_tensor_hom_ext T A M N (fun U x y ↦ ?_)
  have hμ : (β_ M N).hom.hom.app U
      ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y)) =
      (Functor.LaxMonoidal.μ (sheafToPresheaf _ _) N M).app U (y ⊗ₜ x) := by
    have h := congrArg (fun φ ↦ φ.app U (x ⊗ₜ y))
      (Functor.LaxBraided.braided (F := sheafToPresheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) M N)
    exact h
  change ((realizationTensorIso T A).hom.app (N, M)).val.app U
      (((finiteCoefficientIntrinsicRealization T A).map (β_ M N).hom).val.app U
        (sfIntrinsicRealizationUnit T A (M ⊗ N) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y)))) =
    (β_ ((finiteCoefficientIntrinsicRealization T A).obj M)
      ((finiteCoefficientIntrinsicRealization T A).obj N)).hom.val.app U
        (((realizationTensorIso T A).hom.app (M, N)).val.app U
        (sfIntrinsicRealizationUnit T A (M ⊗ N) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y))))
  erw [sfIntrinsicRealizationUnit_naturality]
  erw [hμ]
  rw [realizationTensorIso_pure, realizationTensorIso_pure]
  exact (WeilConjectures.braiding_hom_tensorSection.{u, u + 1, u} _ _ _ _ U _ _).symm

end AlgebraicGeometry.ProEtale
