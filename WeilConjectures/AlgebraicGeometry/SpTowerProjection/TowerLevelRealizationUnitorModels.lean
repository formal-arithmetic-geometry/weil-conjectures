/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitor

/-!
# The realization of the pro-étale left unitor through K-flat models

Let `A` be a finite commutative ring, `F` the realization of pro-étale sheaves of
`A`-modules as modules over the constant ring sheaf, `CS` a closed tensor structure with K-flat
total tensor models `TB`, and `a` a normalized identification of the realized derived tensor
product with `CS` (`AlgebraicGeometry.ProEtale.RealizationTensorNormalized`). Let `ρ` be a unit
constraint of `CS` with unit `U'`, computed on models: through an identification `c : F 𝟙 ≅ Y₀`
of the realized unit complex with a K-flat complex `Y₀` and a map `v : Y₀ ⟶ U'`, the model of
`ρ` at a realization representative `P` is the chain map `realizationUnitorChainOf c P`. Then the
derived realization carries the left unitor of `P` to `a`, followed by the unit comparison and
`ρ` (`AlgebraicGeometry.ProEtale.map_leftUnitor_hom_Q_of_models`).

The statement is generic in `A`: specialized to the coefficient rings of the tower calculus, the
kernel checks of its proof are much more expensive.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

/-- **The realization of the pro-étale left unitor through K-flat models.** For a normalized
identification `a` of the realized derived tensor product with a closed tensor structure `CS`,
and a unit constraint `ρ` of `CS` whose model at a realization representative `P` is
`realizationUnitorChainOf c P` (hypothesis `hχ`), the derived realization of the left unitor of
`Q P` is `a`, followed by `u ⊗ 1` and `ρ`, where `u` is the unit comparison of `Q`, the
comparison of the realization with the localization, `Q c` and `v`. -/
theorem map_leftUnitor_hom_Q_of_models
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (a : Functor.uncurry.obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) ⋙
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory) ⋙ CS.tensor)
    (ha : RealizationTensorNormalized T A CS TB a)
    {U' : _root_.DerivedCategory (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology T) (proEtaleConstantRing T A))}
    (ρ : (Functor.curry.obj CS.tensor).obj U' ⟶ 𝟭 _)
    (Y₀ : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology T) (proEtaleConstantRing T A)) ℤ)
    (hY₀ : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) Y₀)
    (c : ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj
      (𝟙_ (CochainComplex (Sheaf (ProEt.topology T)
        (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)) ≅ Y₀)
    (v : _root_.DerivedCategory.Q.obj Y₀ ⟶ U')
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (h1 : realizationRepresentatives T A (𝟙_ _)) (hrep : realizationRepresentatives T A P)
    (hχ : TB.comparison.inv.app (⟨Y₀, hY₀⟩, ⟨_, hrep.1⟩) ≫
        _root_.DerivedCategory.Q.map (realizationUnitorChainOf T A Y₀ c P) =
      CS.tensor.map (Prod.mkHom v (𝟙 _)) ≫
        ρ.app (_root_.DerivedCategory.Q.obj
          (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P))) :
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        (λ_ (_root_.DerivedCategory.Q.obj P)).hom =
      a.hom.app (𝟙_ _, _root_.DerivedCategory.Q.obj P) ≫
        CS.tensor.map (Prod.mkHom
          ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
              (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q) ≫
            (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app (𝟙_ _) ≫
            _root_.DerivedCategory.Q.map c.hom ≫ v) (𝟙 _)) ≫
        ρ.app ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.obj
          (_root_.DerivedCategory.Q.obj P)) := by
  have hm := ha (𝟙_ _) P h1 hrep
  have hμ : (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        (Functor.LaxMonoidal.μ _root_.DerivedCategory.Q (𝟙_ _) P) ≫
      (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso T A).hom.app (⟨𝟙_ _, h1⟩, ⟨P, hrep⟩)) =
        𝟙 _ := by
    rw [← Functor.map_comp]
    transport_exact (congrArg (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
      ((realizationRepresentativesTensorIso T A).inv_hom_id_app
        (⟨𝟙_ _, h1⟩, ⟨P, hrep⟩))).trans
      ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map_id _)
  have hp := Functor.comp_comp_eq_of_hom_inv_id _ _ hμ _ _ _ _ _ hm
    (_root_.DerivedCategory.Q.map
      (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
        (λ_ P).hom))
  refine Functor.eq_comp_map_unitor_of_models CS.tensor ρ _
    ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
      (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q ▷ _root_.DerivedCategory.Q.obj P))
    _ ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.app P) _ _
    ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
      (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q)) _ _ _
    (_root_.DerivedCategory.Q.map
      ((WeilConjectures.SemilinearSections.totalTensor.{u + 1, u, u + 1} (ProEt.topology T)
        (proEtaleConstantRing T A)).map (Prod.mkHom c.hom (𝟙 _))))
    (_root_.DerivedCategory.Q.map (realizationUnitorChainOf T A Y₀ c P))
    (_root_.DerivedCategory.Q.map c.hom)
    (TB.comparison.inv.app (⟨_, hY₀⟩, ⟨_, hrep.1⟩)) v ?_ ?_ hp ?_ ?_ hχ
  · transport_exact Functor.map_leftUnitor_hom_eq_of_laxMonoidal_iso _ _ _ _
      (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors P
  · have hn := a.hom.naturality (X := (𝟙_ _, _root_.DerivedCategory.Q.obj P))
      (Prod.mkHom (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q) (𝟙 _))
    dsimp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map] at hn
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id] at hn
    have hmor : ((ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).map
        (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q)).app (_root_.DerivedCategory.Q.obj P) =
      Functor.LaxMonoidal.ε _root_.DerivedCategory.Q ▷ _root_.DerivedCategory.Q.obj P := rfl
    rw [hmor] at hn
    transport_exact hn
  · transport_exact ((_root_.DerivedCategory.Q.map_comp _ _).symm.trans
      (congrArg _root_.DerivedCategory.Q.map
        (totalTensor_map_comp_realizationUnitorChainOf T A Y₀ c P)).symm).trans
      (_root_.DerivedCategory.Q.map_comp _ _)
  · have hn := NatTrans.naturality_prod_id_right TB.comparison.inv
      (X := ⟨_, h1.1⟩) (X' := ⟨_, hY₀⟩) (ObjectProperty.homMk c.hom) ⟨_, hrep.1⟩
    transport_exact hn.symm

end AlgebraicGeometry.ProEtale
