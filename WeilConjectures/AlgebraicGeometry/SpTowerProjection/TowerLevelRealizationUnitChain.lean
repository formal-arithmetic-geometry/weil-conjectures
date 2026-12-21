/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitIso
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitorSummand
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitorSections

/-!
# The realization of the left unitor of complexes is unit scalar

For a complex `P` of pro-étale sheaves of `O_E/ℓ^{n+1}`-modules, the chain map
`ev_n O ⊗ F P ⟶ F P` induced through the realization `F` by the left unitor of complexes
(`realizationUnitorChain`) sends `1 ⊗ x` to `x`: it is unit scalar
(`isUnitScalar_realizationUnitorChain`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

attribute [local instance] SheafOfModules.isMonoidal_W_independentCoefficients
  SheafOfModules.monoidalCategory

/-- The chain map `Y₀ ⊗ F P ⟶ F P` induced by the left unitor of complexes of pro-étale sheaves
through the realization `F` and an identification `c : F 𝟙 ≅ Y₀` of the realization of the unit
complex: `c⁻¹ ⊗ 1`, the total tensor comparison of `F`, and `F` of the left unitor. -/
def realizationUnitorChainOf
    (Y₀ : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology T) (proEtaleConstantRing T A)) ℤ)
    (c : ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj
      (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)) ≅ Y₀)
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
        (proEtaleConstantRing T A)).obj
        (Y₀, ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P) ⟶
      ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P :=
  (WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A)).map (Prod.mkHom c.inv (𝟙 _)) ≫
    (realizationTotalTensorIso T A).hom.app
      (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ), P) ≫
    ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map (λ_ P).hom

/-- Precomposing `realizationUnitorChainOf c` with `c ⊗ 1` gives the total tensor comparison of
the realization followed by the realization of the left unitor. -/
theorem totalTensor_map_comp_realizationUnitorChainOf
    (Y₀ : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology T) (proEtaleConstantRing T A)) ℤ)
    (c : ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj
      (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)) ≅ Y₀)
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
        (proEtaleConstantRing T A)).map (Prod.mkHom c.hom (𝟙 _)) ≫
      realizationUnitorChainOf T A Y₀ c P =
    (realizationTotalTensorIso T A).hom.app
      (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ), P) ≫
      ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
        (λ_ P).hom := by
  rw [realizationUnitorChainOf, ← Functor.map_comp_assoc, prod_comp, Iso.hom_inv_id,
    Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]

end AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open Scheme SpTowerShriek SpTowerClasses SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]


/-- The chain map `ev_n O ⊗ F P ⟶ F P` induced by the left unitor of complexes of pro-étale
sheaves through the realization `F`: the identification `realizationTensorUnitChainIso` of the
realization of the unit, the total tensor comparison of `F`, and `F` of the left unitor. -/
def realizationUnitorChain (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)]
    (P : CochainComplex (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ) :
    (WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
        (B l E T n)).obj (levelUnitComplex l E T n,
          ((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex
            (.up ℤ)).obj P) ⟶
      ((finiteCoefficientIntrinsicRealization T (R l E n)).mapHomologicalComplex (.up ℤ)).obj P :=
  realizationUnitorChainOf T (R l E n) (levelUnitComplex l E T n)
    (realizationTensorUnitChainIso l E T n) P

theorem isUnitScalar_realizationUnitorChain (T : Scheme.{u}) (n : ℕ) [Finite (R l E n)]
    (P : CochainComplex (Sheaf (ProEt.topology T)
      (ModuleCat.{u + 1} (ULift.{u + 1, u} (R l E n)))) ℤ) :
    IsUnitScalar l E T n (realizationUnitorChain l E T n P) := by
  intro k hk U x
  obtain ⟨y, rfl⟩ := Scheme.sfIntrinsicRealizationUnit_surjective (R l E n) T (P.X k) U x
  have hinv (z) : ((realizationTensorUnitChainIso l E T n).inv.f 0).val.app U
      (((realizationTensorUnitChainIso l E T n).hom.f 0).val.app U z) = z := by
    rw [← ConcreteCategory.comp_apply, ← PresheafOfModules.comp_app, ← SheafOfModules.comp_val,
      ← HomologicalComplex.comp_f, Iso.hom_inv_id]
    rfl
  have hs := (congrArg _ (realizationTensorUnitChainIso_hom_f_unit l E T n U).symm).trans (hinv _)
  have key := congrArg (fun g ↦ g.val.app U
    (WeilConjectures.SemilinearSections.tensorSection.{u + 1, u, u + 1} (ProEt.topology T)
      (B l E T n) ((levelUnitComplex l E T n).X 0)
      ((finiteCoefficientIntrinsicRealization T (R l E n)).obj (P.X k)) U
      ((HomologicalComplex.singleObjXSelf (.up ℤ) 0
        (coefficient T (Arings l E T))).inv.val.app (op (n, U.unop))
          (1 : (systemRing l E T).obj.obj (op (n, U.unop))))
      (sfIntrinsicRealizationUnit T (R l E n) (P.X k) U y)))
    (tensorSummand_realizationUnitorChain T (R l E n) (levelUnitComplex l E T n)
      (realizationTensorUnitChainIso l E T n) P k hk)
  exact key.trans (realizationUnitorChain_tensorSection_aux T (R l E n) _
    (realizationTensorUnitChainIso l E T n) P k U _ hs y)

end AlgebraicGeometry.ProEtale.SpTowerProjection
