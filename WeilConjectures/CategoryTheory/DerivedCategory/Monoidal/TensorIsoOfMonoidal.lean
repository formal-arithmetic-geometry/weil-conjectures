/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnit
public import WeilConjectures.CategoryTheory.Monoidal.TensorIsoLeftUnit
public import WeilConjectures.PoincareDuality.Biduality.EtaleReadingHomTensor

/-!
# The derived tensor isomorphism of a monoidal equivalence

Let `F : C ⥤ D` be an additive equivalence of monoidal Grothendieck abelian categories with a
tensor isomorphism `τ : F (A ⊗ B) ≅ F A ⊗ F B`. If `F` carries a strong monoidal structure whose
comonoidal structure is `τ`, the tensor isomorphism of `D(F)` deduced from `τ`
(`CategoryTheory.Functor.mapDerivedCategoryTensorIsoOfTensorIso`) is the tensor comparison of
the oplax monoidal functor `D(F)` (`CategoryTheory.Functor.mapDerivedCategoryTensorComparison`)
(`CategoryTheory.Functor.mapDerivedCategoryTensorIsoOfTensorIso_iso_hom`). Consequently, these
tensor isomorphisms are compatible with the left unitors
(`CategoryTheory.Functor.leftUnitality_mapDerivedCategoryTensorIsoOfTensorIso`) and, for braided
`F`, with the derived braidings
(`CategoryTheory.Functor.braiding_mapDerivedCategoryTensorIsoOfTensorIso`).
-/

@[expose] public section

universe u u₁ u₂

open CategoryTheory Abelian Limits MonoidalCategory DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D]

section

variable (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Monoidal] (τ : F.TensorIso)

omit [HasFunctorialFlatResolution C] [HasFunctorialFlatResolution D] in
/-- If the comonoidal structure of `F` is `τ`, the comparison of homotopy categories deduced
from `τ` is the comonoidal structure of `K(F)`. -/
lemma mapHomotopyCategoryTensorHom_eq
    (hτ : ∀ X Y : C, (τ.iso X Y).hom = OplaxMonoidal.δ F X Y) :
    mapHomotopyCategoryTensorHom F τ = OplaxMonoidal.mapHomotopyCategoryδNatTrans (.up ℤ) F := by
  have h : τ.hom = OplaxMonoidal.δNatTrans F := by
    ext X Y
    exact hτ X Y
  unfold mapHomotopyCategoryTensorHom OplaxMonoidal.mapHomotopyCategoryδNatTrans
    OplaxMonoidal.mapHomologicalComplexδNatTrans
  rw [h]

/-- If the comonoidal structure of `F` is `τ`, the derived comparison deduced from `τ` is the
derived comparison of the monoidal functor `F`. -/
lemma leftDerivedTensorComparisonOfTensorIso_eq [F.PreservesFlat]
    (hτ : ∀ X Y : C, (τ.iso X Y).hom = OplaxMonoidal.δ F X Y) :
    F.leftDerivedTensorComparisonOfTensorIso τ = F.leftDerivedTensorComparison := by
  unfold leftDerivedTensorComparisonOfTensorIso leftDerivedTensorComparison
  rw [mapHomotopyCategoryTensorHom_eq F τ hτ]

/-- **The derived tensor isomorphism of a monoidal equivalence is its derived tensor
comparison**: if the comonoidal structure of `F` is `τ`, the tensor isomorphism of `D(F)`
deduced from `τ` is `CategoryTheory.Functor.mapDerivedCategoryTensorComparison`. -/
lemma mapDerivedCategoryTensorIsoOfTensorIso_iso_hom [F.PreservesFlat]
    (hτ : ∀ X Y : C, (τ.iso X Y).hom = OplaxMonoidal.δ F X Y) (K M : DerivedCategory C) :
    ((F.mapDerivedCategoryTensorIsoOfTensorIso τ).iso K M).hom =
      (F.mapDerivedCategoryTensorComparison.app K).app M := by
  rw [mapDerivedCategoryTensorComparison_app_app, mapDerivedCategoryTensorIsoOfTensorIso,
    TensorIso.ofIso_iso_hom]
  exact congrArg (_ ≫ · ≫ _)
    (congrArg (fun t ↦ (t.app K).app M) (leftDerivedTensorComparisonOfTensorIso_eq F τ hτ))

/-- If the comonoidal structure of `F` is `τ` and `e : F 𝟙 ≅ 𝟙` is its unit comparison, the
tensor isomorphism of `D(F)` deduced from `τ` and the isomorphism `D(F) 𝟙 ≅ 𝟙` deduced from `e`
(`CategoryTheory.Functor.mapDerivedCategoryObjUnitIso`) are compatible with the left unitors. -/
lemma leftUnitality_mapDerivedCategoryTensorIsoOfTensorIso [F.PreservesFlat]
    (hτ : ∀ X Y : C, (τ.iso X Y).hom = OplaxMonoidal.δ F X Y) (e : F.obj (𝟙_ C) ≅ 𝟙_ D)
    (he : e.hom = OplaxMonoidal.η F) :
    (F.mapDerivedCategoryTensorIsoOfTensorIso τ).LeftUnitality
      (F.mapDerivedCategoryObjUnitIso e) := by
  let := F.mapDerivedCategoryOplaxMonoidal
  exact TensorIso.leftUnitality_of_oplaxMonoidal _ _
    (mapDerivedCategoryTensorIsoOfTensorIso_iso_hom F τ hτ)
    (F.mapDerivedCategoryObjUnitIso_hom_eq e he)

end

section

variable (G : C ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [G.PreservesFlat] [G.IsLeftAdjoint] [G.Monoidal]

/-- For an exact monoidal functor `G` preserving flat objects, with unit comparison
`e : G 𝟙 ≅ 𝟙`, the derived tensor comparison of `D(G)` and the isomorphism `D(G) 𝟙 ≅ 𝟙`
deduced from `e` (`CategoryTheory.Functor.mapDerivedCategoryObjUnitIso`) are compatible with
the left unitors. -/
lemma leftUnitality_mapDerivedCategoryTensorComparison (e : G.obj (𝟙_ C) ≅ 𝟙_ D)
    (he : e.hom = OplaxMonoidal.η G) :
    TensorIso.LeftUnitality (asIso G.mapDerivedCategoryTensorComparison)
      (G.mapDerivedCategoryObjUnitIso e) := by
  let := G.mapDerivedCategoryOplaxMonoidal
  exact TensorIso.leftUnitality_of_oplaxMonoidal _ _ (fun _ _ ↦ rfl)
    (G.mapDerivedCategoryObjUnitIso_hom_eq e he)

section Braided

attribute [local instance] DerivedCategory.braidedCategory'

/-- For an exact monoidal functor `G` preserving flat objects whose comonoidal structure is
compatible with the braidings, the derived tensor comparison of `D(G)` is compatible with the
derived braidings `DerivedCategory.braidedCategory'`. -/
lemma braiding_mapDerivedCategoryTensorComparison
    (hG : ∀ X Y : C, G.map (β_ X Y).hom ≫ OplaxMonoidal.δ G Y X =
      OplaxMonoidal.δ G X Y ≫ (β_ (G.obj X) (G.obj Y)).hom) :
    TensorIso.Braiding (asIso G.mapDerivedCategoryTensorComparison) := by
  intro K M
  let := G.leftDerivedFunctorMonoidal
  have h := G.leftDerivedFunctor_map_braiding_hom_δ hG K M
  rw [leftDerivedFunctorMonoidal_δ, leftDerivedFunctorMonoidal_δ] at h
  change D(G).map (β_ K M).hom ≫ (G.mapDerivedCategoryTensorComparison.app M).app K =
    (G.mapDerivedCategoryTensorComparison.app K).app M ≫ _
  rw [mapDerivedCategoryTensorComparison_app_app, mapDerivedCategoryTensorComparison_app_app]
  erw [G.leftDerivedFunctorIsoMapDerivedCategory.inv.naturality_assoc, reassoc_of% h]
  simp only [Category.assoc, BraidedCategory.braiding_naturality]

omit [PreservesFiniteLimits G] [PreservesFiniteColimits G] [G.PreservesFlat] [G.IsLeftAdjoint]
  [G.Monoidal] in
/-- If the comonoidal structure of an equivalence `F` is `τ` and is compatible with the
braidings, the tensor isomorphism of `D(F)` deduced from `τ` is compatible with the derived
braidings. -/
lemma braiding_mapDerivedCategoryTensorIsoOfTensorIso (F : C ⥤ D) [F.IsEquivalence]
    [F.Additive] [F.Monoidal] (τ : F.TensorIso) [F.PreservesFlat]
    (hτ : ∀ X Y : C, (τ.iso X Y).hom = OplaxMonoidal.δ F X Y)
    (hF : ∀ X Y : C, F.map (β_ X Y).hom ≫ OplaxMonoidal.δ F Y X =
      OplaxMonoidal.δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom) :
    (F.mapDerivedCategoryTensorIsoOfTensorIso τ).Braiding := by
  intro K M
  rw [mapDerivedCategoryTensorIsoOfTensorIso_iso_hom F τ hτ,
    mapDerivedCategoryTensorIsoOfTensorIso_iso_hom F τ hτ]
  exact braiding_mapDerivedCategoryTensorComparison F hF K M

end Braided
end

end CategoryTheory.Functor
