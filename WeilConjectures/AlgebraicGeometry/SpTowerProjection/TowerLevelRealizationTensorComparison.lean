/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.RingedTopoiCanonicalTensorPullback
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensor
import all WeilConjectures.AlgebraicGeometry.Finite.FiniteIntrinsicDirectTensorComparison
import all WeilConjectures.Algebra.Homology.OpenTensorNormalization.OpenOperationModels
import all WeilConjectures.AlgebraicGeometry.ModuleCupCanonicalHZeroIdentification
import all Mathlib.CategoryTheory.Limits.HasLimits
import all Mathlib.Logic.Small.Defs

/-!
# The tensor comparison of the ordinary realization

The ordinary realization `F` of pro-étale sheaves of `O_E/ℓ^{n+1}`-modules carries the tensor
product of sheaves to the tensor product of modules over the constant ring sheaf
(`AlgebraicGeometry.ProEtale.realizationTensorIso`), normalized on pure tensors. Its signed total
on complexes is the total tensor comparison `AlgebraicGeometry.ProEtale.realizationTotalTensorIso`.
-/

public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- The ordinary realization tensor comparison `F(M ⊗ N) ≅ F M ⊗ F N`, normalized on pure
tensors (`AlgebraicGeometry.ProEtale.realizationTensorIso_pure`). -/
@[expose] def realizationTensorIso :
    MonoidalCategory.tensor _ ⋙ finiteCoefficientIntrinsicRealization T A ≅
      (finiteCoefficientIntrinsicRealization T A).prod
        (finiteCoefficientIntrinsicRealization T A) ⋙
        @MonoidalCategory.tensor _ _ (SheafOfModules.monoidalCategory (proEtaleConstantRing T A)) :=
  Classical.choose (exists_finiteCoefficientIntrinsicRealization_tensorIso_pure T A)

/-- The realization tensor comparison sends the realization of a pure tensor `x ⊗ y` to the pure
tensor of the realizations of `x` and `y`. -/
theorem realizationTensorIso_pure
    (M N : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (U : T.ProEtᵒᵖ) (x : M.obj.obj U) (y : N.obj.obj U) :
    ((realizationTensorIso T A).hom.app (M, N)).val.app U
        (sfIntrinsicRealizationUnit T A (MonoidalCategory.tensorObj M N) U
          ((Functor.LaxMonoidal.μ (sheafToPresheaf _ _) M N).app U (x ⊗ₜ y))) =
      WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1}
        (ProEt.topology T) (proEtaleConstantRing T A)
        ((finiteCoefficientIntrinsicRealization T A).obj M)
        ((finiteCoefficientIntrinsicRealization T A).obj N) U
        (sfIntrinsicRealizationUnit T A M U x) (sfIntrinsicRealizationUnit T A N U y) :=
  Classical.choose_spec (exists_finiteCoefficientIntrinsicRealization_tensorIso_pure T A)
    M N U x y

/-- The ordinary realization tensor comparison `F(M ⊗ N) ≅ F M ⊗ F N`, as a family. -/
@[expose] def realizationTensorComponent :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    ∀ M N : Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A)),
      (finiteCoefficientIntrinsicRealization T A).obj (MonoidalCategory.tensorObj M N) ≅
        MonoidalCategory.tensorObj ((finiteCoefficientIntrinsicRealization T A).obj M)
          ((finiteCoefficientIntrinsicRealization T A).obj N) :=
  fun M N ↦ (realizationTensorIso T A).app (M, N)

/-- The total tensor comparison of the realization on complexes. -/
def realizationTotalTensorIso :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).prod
        ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ))) ⋙
        Functor.uncurry.obj ((MonoidalCategory.curriedTensor
          (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1} (ProEt.topology T)
            (proEtaleConstantRing T A))).map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ)) ≅
      Functor.uncurry.obj ((MonoidalCategory.curriedTensor
          (Sheaf (ProEt.topology T)
            (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
            (.up ℤ) (.up ℤ) (.up ℤ)) ⋙
        (finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ) := by
  letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  let F := finiteCoefficientIntrinsicRealization T A
  let : F.IsEquivalence := (finiteCoefficientIntrinsicRealization_exact T A).1
  let : F.Additive := (finiteCoefficientIntrinsicRealization_exact T A).2.1
  let e := realizationTensorIso T A
  exact _root_.SheafOfModules.OpenTensorNormalization.exactTensorTotalIso F
    (realizationTensorComponent T A)
    (fun f g ↦ e.hom.naturality (Prod.mkHom f g)) F.inv F.asEquivalence.toAdjunction

/-- The total tensor comparison of the realization is the signed total of the inverse ordinary
comparisons `realizationTensorComponent`. -/
theorem realizationTotalTensorIso_hom_app
    (P Q : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    (realizationTotalTensorIso T A).hom.app (P, Q) =
      tensorPullbackTotal (finiteCoefficientIntrinsicRealization T A)
        (realizationTensorComponent T A)
        (fun f g ↦ (realizationTensorIso T A).hom.naturality (Prod.mkHom f g)) P Q := by
  let := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  let F := finiteCoefficientIntrinsicRealization T A
  let : F.IsEquivalence := (finiteCoefficientIntrinsicRealization_exact T A).1
  let : F.Additive := (finiteCoefficientIntrinsicRealization_exact T A).2.1
  exact _root_.SheafOfModules.OpenTensorNormalization.exactTensorTotalIso_hom_app F
    (realizationTensorComponent T A)
    (fun f g ↦ (realizationTensorIso T A).hom.naturality (Prod.mkHom f g)) F.inv
    F.asEquivalence.toAdjunction P Q

end AlgebraicGeometry.ProEtale
