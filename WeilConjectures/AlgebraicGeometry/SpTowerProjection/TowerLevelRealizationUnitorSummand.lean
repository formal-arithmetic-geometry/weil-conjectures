/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensorSections
public import WeilConjectures.AlgebraicGeometry.RingedTopoiCanonicalTensorPullbackLeftUnitor
public import WeilConjectures.Tactic.TransportExact

/-!
# The realization of the left unitor of complexes on a total summand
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

/-- On the summand of degree `(0, k)`, the chain map `Y₀ ⊗ F P ⟶ F P` induced by the left unitor
of complexes through an identification `c` of the realization of the unit complex with `Y₀` is
`c⁻¹ ⊗ 1`, followed by the inverse realization tensor comparison and the realization of the left
unitor of `P.X k`. -/
theorem tensorSummand_realizationUnitorChain
    (Y₀ : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology T) (proEtaleConstantRing T A)) ℤ)
    (c : ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj
      (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)) ≅ Y₀)
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (k : ℤ) (hk : 0 + k = k) :
    WeilConjectures.SemilinearSections.tensorSummand.{u + 1, u, u + 1} (ProEt.topology T)
        (proEtaleConstantRing T A) Y₀
        (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)
        0 k k hk ≫
      ((WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
        (proEtaleConstantRing T A)).map (Prod.mkHom c.inv (𝟙 _))).f k ≫
      ((realizationTotalTensorIso T A).hom.app (𝟙_ _, P) ≫
        ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
          (λ_ P).hom).f k =
    WeilConjectures.SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} (ProEt.topology T)
          (proEtaleConstantRing T A) (c.inv.f 0) (𝟙 _) ≫
        (realizationTensorComponent T A
          (((HomologicalComplex.single _ (.up ℤ) 0).obj (𝟙_ _)).X 0) (P.X k)).inv ≫
        (finiteCoefficientIntrinsicRealization T A).map
          (((HomologicalComplex.singleObjXSelf (.up ℤ) 0 (𝟙_ _)).hom ▷ P.X k) ≫
            (λ_ (P.X k)).hom) := by
  have h₂ := ιMapBifunctor_tensorPullbackTotal_map_leftUnitor_hom_f
    (finiteCoefficientIntrinsicRealization T A) (realizationTensorComponent T A)
    (fun f g ↦ (realizationTensorIso T A).hom.naturality (Prod.mkHom f g)) P k hk
  rw [← realizationTotalTensorIso_hom_app] at h₂
  have h₁ : WeilConjectures.SemilinearSections.tensorSummand.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) Y₀
        (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex
          (.up ℤ)).obj P) 0 k k hk ≫
        ((WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
          (proEtaleConstantRing T A)).map (Prod.mkHom c.inv (𝟙 _))).f k =
      WeilConjectures.SemilinearSections.ordinaryTensorHom.{u + 1, u, u + 1} (ProEt.topology T)
          (proEtaleConstantRing T A) (c.inv.f 0) (𝟙 _) ≫
        CochainComplex.ιMapBifunctor (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex
            (.up ℤ)).obj (𝟙_ (HomologicalComplex _ (.up ℤ))))
          (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex
            (.up ℤ)).obj P) (curriedTensor _) 0 k k hk := by
    simp only [WeilConjectures.SemilinearSections.tensorSummand,
      WeilConjectures.SemilinearSections.totalTensor,
      WeilConjectures.coefficientTotalTensor, WeilConjectures.SemilinearSections.ordinaryTensorHom,
      Functor.uncurry_obj_map, CategoryTheory.Functor.map_id, Category.comp_id]
    simp only [Functor.map₂HomologicalComplex]
    erw [HomologicalComplex.ι_mapBifunctorMap]
    simp [MonoidalCategory.tensorHom_id]
  have h₃ := (reassoc_of% h₁) (((realizationTotalTensorIso T A).hom.app (𝟙_ _, P) ≫
    ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
      (λ_ P).hom).f k)
  rw [h₂] at h₃
  exact h₃

end AlgebraicGeometry.ProEtale
