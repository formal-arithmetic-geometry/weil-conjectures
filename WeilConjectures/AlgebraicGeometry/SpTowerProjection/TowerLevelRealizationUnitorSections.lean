/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensorSections
public import WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleSheafLeftUnitorSections
public import WeilConjectures.AlgebraicGeometry.RingedTopoiCanonicalTensorPullbackLeftUnitor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPullbackRealization
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorSection

/-!
# The realization of the left unitor of complexes on pure tensors

Through an identification `c` of the realization of the unit complex with a complex `Y₀`, the
chain map `Y₀ ⊗ F P ⟶ F P` induced by the left unitor of complexes of pro-étale sheaves sends the
pure tensor `s ⊗ x` to `x`, when `c⁻¹ s` is the realization of the unit section `1`
(`AlgebraicGeometry.ProEtale.realizationUnitorChain_tensorSection`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- The elementwise part of `realizationUnitorChain_tensorSection`. -/
theorem realizationUnitorChain_tensorSection_aux
    (Y₀ : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology T) (proEtaleConstantRing T A)) ℤ)
    (c : ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj
      (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)) ≅ Y₀)
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (k : ℤ) (U : T.ProEtᵒᵖ) (s : (Y₀.X 0).val.obj U)
    (hs : (c.inv.f 0).val.app U s = sfIntrinsicRealizationUnit T A
      ((𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)).X 0) U
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (𝟙_ (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))))).inv.hom.app U
          ((Functor.LaxMonoidal.ε (sheafToPresheaf (ProEt.topology T)
            (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).app U (1 : ULift.{u + 1, u} A))))
    (y : (P.X k).obj.obj U) :
    (WeilConjectures.SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} (ProEt.topology T)
          (proEtaleConstantRing T A) (c.inv.f 0)
          (𝟙 ((finiteCoefficientIntrinsicRealization T A).obj (P.X k))) ≫
        (realizationTensorComponent T A
          (((HomologicalComplex.single _ (.up ℤ) 0).obj (𝟙_ _)).X 0) (P.X k)).inv ≫
        (finiteCoefficientIntrinsicRealization T A).map
          (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ _)).hom ▷ P.X k) ≫
            (λ_ (P.X k)).hom)).val.app U
      (WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1} (ProEt.topology T)
          (proEtaleConstantRing T A) (Y₀.X 0)
          ((finiteCoefficientIntrinsicRealization T A).obj (P.X k)) U s
          (sfIntrinsicRealizationUnit T A (P.X k) U y)) =
      sfIntrinsicRealizationUnit T A (P.X k) U y := by
  simp only [SheafOfModules.comp_val, PresheafOfModules.comp_app, ConcreteCategory.comp_apply]
  erw [SpTowerProjection.ordinaryTensorHom_tensorSection]
  rw [hs]
  erw [realizationTensorComponent_inv_tensorSection]
  erw [Scheme.sfIntrinsicRealizationUnit_naturality A T]
  exact congrArg (sfIntrinsicRealizationUnit T A (P.X k) U)
    (whiskerRight_singleObjXSelf_leftUnitor_hom_app T A P k U y)
end AlgebraicGeometry.ProEtale
