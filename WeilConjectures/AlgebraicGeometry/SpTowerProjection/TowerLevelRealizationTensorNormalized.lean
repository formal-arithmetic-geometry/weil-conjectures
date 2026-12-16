/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationDerivedTensor
public import WeilConjectures.Tactic.TransportExact

/-!
# Normalized realizations of the pro-étale derived tensor product

An identification `a` of the realization of the pro-étale derived tensor product with a closed
tensor structure `CS` is *normalized* (`AlgebraicGeometry.ProEtale.RealizationTensorNormalized`) if
it is computed on realization representatives by the total tensor comparison of the ordinary
realization, as in `AlgebraicGeometry.ProEtale.exists_realizationDerivedTensorIso`. We record two
consequences: the realization of the tensor comparison `μ` of the localization on representatives
(`AlgebraicGeometry.ProEtale.map_μ_comp_mapDerivedCategoryFactors_hom_app`) and the realization of
the left unitor of a localization (`AlgebraicGeometry.ProEtale.map_leftUnitor_hom_Q`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]
/-- An identification `a` of the realization of the pro-étale derived tensor product with a
closed tensor structure `CS` is *normalized* by K-flat total tensor models `TB` of `CS` if, on
pairs of realization representatives, it is the localization of the total tensor comparison of
the ordinary realization (as in `AlgebraicGeometry.ProEtale.exists_realizationDerivedTensorIso`). -/
def RealizationTensorNormalized
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (a : Functor.uncurry.obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T) ⋙
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory) ⋙ CS.tensor) : Prop :=
  ∀ (X Y : CochainComplex
      (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (hX : realizationRepresentatives T A X) (hY : realizationRepresentatives T A Y),
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso T A).hom.app (⟨X, hX⟩, ⟨Y, hY⟩)) ≫
      a.hom.app (_root_.DerivedCategory.Q.obj X, _root_.DerivedCategory.Q.obj Y) ≫
      CS.tensor.map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app X)
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app Y)) ≫
      TB.comparison.inv.app (⟨_, hX.1⟩, ⟨_, hY.1⟩) ≫
      _root_.DerivedCategory.Q.map ((realizationTotalTensorIso T A).hom.app (X, Y)) =
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app
      ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
        (Sheaf (ProEt.topology T)
          (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))).map₂HomologicalComplex
          (.up ℤ) (.up ℤ) (.up ℤ))).obj (X, Y))

/-- The identifications of `AlgebraicGeometry.ProEtale.exists_realizationDerivedTensorIso` are
normalized. -/
theorem exists_realizationTensorNormalized
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS) :
    ∃ a, RealizationTensorNormalized T A CS TB a :=
  exists_realizationDerivedTensorIso T A CS TB

/-- The derived realization of the left unitor of the localization of a complex `P`, through the
lax monoidal structure of the localization and the comparison of the derived realization with the
termwise realization. -/
theorem map_leftUnitor_hom_Q
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ) :
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        (λ_ (_root_.DerivedCategory.Q.obj P)).hom =
      (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
          (Functor.LaxMonoidal.ε _root_.DerivedCategory.Q ▷ _root_.DerivedCategory.Q.obj P) ≫
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
            (Functor.LaxMonoidal.μ _root_.DerivedCategory.Q (𝟙_ _) P) ≫
          (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app
            ((𝟙_ _) ⊗ P) ≫
          _root_.DerivedCategory.Q.map
            (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
              (λ_ P).hom)) ≫
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.app P).inv := by
  have hn := (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.naturality
    (λ_ P).hom
  dsimp only [Functor.comp_map] at hn
  rw [Functor.LaxMonoidal.left_unitality _root_.DerivedCategory.Q P, Functor.map_comp,
    Functor.map_comp, Iso.app_inv]
  simp only [Category.assoc]
  erw [← reassoc_of% hn]
  rw [Iso.hom_inv_id_app]
  exact (congrArg _ (congrArg _ (Category.comp_id _))).symm

/-- For a normalized identification `a`, the derived realization of the tensor comparison of the
localization at a pair of realization representatives, followed by the comparison with the
termwise realization, is `a`, followed by the comparisons with the termwise realizations, the
inverse total tensor model and the localization of the total tensor comparison of the realization.
-/
theorem map_μ_comp_mapDerivedCategoryFactors_hom_app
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
    (P : CochainComplex (Sheaf (ProEt.topology T) (ModuleCat.{u + 1} (ULift.{u + 1, u} A))) ℤ)
    (h1 : realizationRepresentatives T A (𝟙_ _)) (hP : realizationRepresentatives T A P) :
    (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        (Functor.LaxMonoidal.μ _root_.DerivedCategory.Q (𝟙_ _) P) ≫
      (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app
        ((𝟙_ _) ⊗ P) ≫
      _root_.DerivedCategory.Q.map
        (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
          (λ_ P).hom) =
    a.hom.app (_root_.DerivedCategory.Q.obj (𝟙_ _), _root_.DerivedCategory.Q.obj P) ≫
      CS.tensor.map (Prod.mkHom
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.hom.app (𝟙_ _))
        ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategoryFactors.app P).hom) ≫
      TB.comparison.inv.app (⟨_, h1.1⟩, ⟨_, hP.1⟩) ≫
      _root_.DerivedCategory.Q.map ((realizationTotalTensorIso T A).hom.app (𝟙_ _, P) ≫
        ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
          (λ_ P).hom) := by
  have hm := ha (𝟙_ _) P h1 hP
  have hμ : (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        (Functor.LaxMonoidal.μ _root_.DerivedCategory.Q (𝟙_ _) P) ≫
      (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
        ((realizationRepresentativesTensorIso T A).hom.app (⟨𝟙_ _, h1⟩, ⟨P, hP⟩)) =
        𝟙 _ := by
    rw [← Functor.map_comp]
    transport_exact (congrArg (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
      ((realizationRepresentativesTensorIso T A).inv_hom_id_app
        (⟨𝟙_ _, h1⟩, ⟨P, hP⟩))).trans
      ((sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map_id _)
  have key := congrArg (fun f ↦ (sfIntrinsicModuleEquivalence T A).functor.mapDerivedCategory.map
    (Functor.LaxMonoidal.μ _root_.DerivedCategory.Q (𝟙_ _) P) ≫ f) hm
  dsimp only at key
  rw [reassoc_of% hμ] at key
  have key2 := key =≫ _root_.DerivedCategory.Q.map
    (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).map
      (λ_ P).hom)
  simp only [Category.assoc] at key2
  rw [Functor.map_comp]
  transport_exact key2.symm

end AlgebraicGeometry.ProEtale
