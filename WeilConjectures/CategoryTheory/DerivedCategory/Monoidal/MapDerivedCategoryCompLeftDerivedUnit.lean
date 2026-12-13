/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.CompExact
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.CompPreservesFlat
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.UnitOfCounit
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnit

/-!
# Exact functors commuting with left derived functors, and the units

Consider a square of monoidal functors between monoidal Grothendieck abelian categories
```
C₁ ──G──▶ C₂
│F₁       │F₂
▼         ▼
D₁ ──G'─▶ D₂
```
with `F₁`, `F₂` exact and an isomorphism `c : F₁ ⋙ G' ≅ G ⋙ F₂` compatible with the unit
comparisons. The left derived functors `LG`, `LG'` then commute with `D(F₁)`, `D(F₂)`: both
`D(F₁) ⋙ LG'` and `LG ⋙ D(F₂)` are left derived functors of `G ⋙ F₂`, whence an isomorphism
`α : D(F₁) ⋙ LG' ≅ LG ⋙ D(F₂)` (`CategoryTheory.Functor.leftDerivedUnique`). This file shows
that `α` is compatible with the unit comparisons: the composite
```
LG'(𝟙) ──LG'(D(F₁)(𝟙) ≅ 𝟙)⁻¹──▶ LG'(D(F₁) 𝟙) ──α──▶ D(F₂)(LG 𝟙) ──D(F₂)(η)──▶ D(F₂)(𝟙) ──≅──▶ 𝟙
```
is the unit comparison of `LG'`
(`CategoryTheory.Functor.leftDerivedFunctor_map_mapDerivedCategoryObjUnitIso_inv_comp`).

All unit comparisons are computed through the counits of the derived functors
(`CategoryTheory.Functor.app_unit_comp_map_comp_eq_of_counit`). The statement is proved for
arbitrary categories, so that its instances only unfold the definitions of the isomorphisms
involved, and not their constructions.
-/

@[expose] public section

universe u u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
open _root_.DerivedCategory

namespace CategoryTheory.Functor

variable {C₁ : Type u₁} [Category.{u + 1} C₁] [Abelian C₁] [IsGrothendieckAbelian.{u + 1} C₁]
  [MonoidalCategory C₁] [MonoidalPreadditive C₁] [MonoidalClosed C₁] [BraidedCategory C₁]
  [Abelian.HasFunctorialFlatResolution C₁]
  {C₂ : Type u₂} [Category.{u + 1} C₂] [Abelian C₂] [IsGrothendieckAbelian.{u + 1} C₂]
  [MonoidalCategory C₂] [MonoidalPreadditive C₂] [MonoidalClosed C₂] [BraidedCategory C₂]
  [Abelian.HasFunctorialFlatResolution C₂]
  {D₁ : Type u₃} [Category.{u + 1} D₁] [Abelian D₁] [IsGrothendieckAbelian.{u + 1} D₁]
  [MonoidalCategory D₁] [MonoidalPreadditive D₁] [MonoidalClosed D₁] [BraidedCategory D₁]
  [Abelian.HasFunctorialFlatResolution D₁]
  {D₂ : Type u₄} [Category.{u + 1} D₂] [Abelian D₂] [IsGrothendieckAbelian.{u + 1} D₂]
  [MonoidalCategory D₂] [MonoidalPreadditive D₂] [MonoidalClosed D₂] [BraidedCategory D₂]
  [Abelian.HasFunctorialFlatResolution D₂]
  (F₁ : C₁ ⥤ D₁) [F₁.Additive] [Limits.PreservesFiniteLimits F₁]
  [Limits.PreservesFiniteColimits F₁]
  (F₂ : C₂ ⥤ D₂) [F₂.Additive] [Limits.PreservesFiniteLimits F₂]
  [Limits.PreservesFiniteColimits F₂]
  (G : C₁ ⥤ C₂) [G.Additive] [G.PreservesKFlatQuasiIso]
  (G' : D₁ ⥤ D₂) [G'.Additive] [G'.PreservesKFlatQuasiIso]
  (c : F₁ ⋙ G' ≅ G ⋙ F₂)
  [(F₁.mapDerivedCategory ⋙ G'.leftDerivedFunctor).IsLeftDerivedFunctor
    (F₁.mapDerivedCategoryCompLeftDerivedFunctorCounit G' c)
    (HomotopyCategory.quasiIso C₁ (.up ℤ))]

omit [MonoidalCategory C₂] [MonoidalPreadditive C₂] [MonoidalClosed C₂] [BraidedCategory C₂]
  [Abelian.HasFunctorialFlatResolution C₂] [MonoidalCategory D₂] [MonoidalPreadditive D₂]
  [MonoidalClosed D₂] [BraidedCategory D₂] [Abelian.HasFunctorialFlatResolution D₂] in
/-- The isomorphism `α : D(F₁) ⋙ LG' ≅ LG ⋙ D(F₂)` is induced through the counits of the left
derived functors by `c : F₁ ⋙ G' ≅ G ⋙ F₂`. -/
lemma leftDerivedUnique_inv_app_comp_counit (K : HomotopyCategory C₁ (.up ℤ)) :
    (leftDerivedUnique (G.leftDerivedFunctor ⋙ F₂.mapDerivedCategory)
        (F₁.mapDerivedCategory ⋙ G'.leftDerivedFunctor)
        (F₁.mapDerivedCategoryCompLeftDerivedFunctorCounit G' c)
        (G.leftDerivedFunctorCompMapDerivedCategoryRightCounit F₂)
        (HomotopyCategory.quasiIso C₁ (.up ℤ))).inv.app (Qh.obj K) ≫
        G'.leftDerivedFunctor.map (F₁.mapDerivedCategoryFactorsh.hom.app K) ≫
        G'.leftDerivedFunctorCounit.app ((F₁.mapHomotopyCategory (.up ℤ)).obj K) =
      F₂.mapDerivedCategory.map (G.leftDerivedFunctorCounit.app K) ≫
        F₂.mapDerivedCategoryFactorsh.hom.app ((G.mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K ≫
          (Functor.mapHomotopyCategoryCompIso c (.up ℤ)).inv.app K) := by
  have h := Functor.leftDerivedNatTrans_app _ _
    (G.leftDerivedFunctorCompMapDerivedCategoryRightCounit F₂)
    (F₁.mapDerivedCategoryCompLeftDerivedFunctorCounit G' c)
    (HomotopyCategory.quasiIso _ (.up ℤ)) (Iso.refl _).inv K
  have h₁ : (F₁.mapDerivedCategoryCompLeftDerivedFunctorCounit G' c).app K =
      G'.leftDerivedFunctor.map (F₁.mapDerivedCategoryFactorsh.hom.app K) ≫
        G'.leftDerivedFunctorCounit.app ((F₁.mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso c (.up ℤ)).hom.app K) := by
    simp only [Functor.mapDerivedCategoryCompLeftDerivedFunctorCounit, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Category.id_comp]
  have h₂ : (G.leftDerivedFunctorCompMapDerivedCategoryRightCounit F₂).app K =
      F₂.mapDerivedCategory.map (G.leftDerivedFunctorCounit.app K) ≫
        F₂.mapDerivedCategoryFactorsh.hom.app ((G.mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K) := by
    simp only [Functor.leftDerivedFunctorCompMapDerivedCategoryRightCounit, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Category.id_comp]
  rw [h₁, h₂, Iso.refl_inv, NatTrans.id_app, Category.comp_id] at h
  rw [Functor.map_comp, ← reassoc_of% h]
  simp only [← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

variable [F₁.IsLeftAdjoint] [F₁.Monoidal] [F₂.IsLeftAdjoint] [F₂.Monoidal]
  [G.PreservesFlat] [G.IsLeftAdjoint] [G.Monoidal]
  [G'.PreservesFlat] [G'.IsLeftAdjoint] [G'.Monoidal]

omit [Abelian.HasFunctorialFlatResolution C₁] [Abelian.HasFunctorialFlatResolution C₂]
  [Abelian.HasFunctorialFlatResolution D₁] [Abelian.HasFunctorialFlatResolution D₂]
  [Limits.PreservesFiniteLimits F₁] [Limits.PreservesFiniteColimits F₁]
  [Limits.PreservesFiniteLimits F₂] [Limits.PreservesFiniteColimits F₂]
  [G.PreservesKFlatQuasiIso] [G'.PreservesKFlatQuasiIso] [G.PreservesFlat] [G'.PreservesFlat]
  [(F₁.mapDerivedCategory ⋙ G'.leftDerivedFunctor).IsLeftDerivedFunctor
    (F₁.mapDerivedCategoryCompLeftDerivedFunctorCounit G' c)
    (HomotopyCategory.quasiIso C₁ (.up ℤ))] in
/-- The isomorphism `K(F₁) ⋙ K(G') ≅ K(G) ⋙ K(F₂)` on homotopy categories induced by `c` is
compatible with the unit comparisons, when `c` is. -/
lemma mapHomotopyCategoryCompIso_inv_app_unit_comp_η
    (hc : c.inv.app (𝟙_ C₁) ≫ G'.map (η F₁) ≫ η G' = F₂.map (η G) ≫ η F₂) :
    ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app (𝟙_ _) ≫
        (Functor.mapHomotopyCategoryCompIso c (.up ℤ)).inv.app (𝟙_ _)) ≫
        (G'.mapHomotopyCategory (.up ℤ)).map (η (F₁.mapHomotopyCategory (.up ℤ))) ≫
        η (G'.mapHomotopyCategory (.up ℤ)) =
      (F₂.mapHomotopyCategory (.up ℤ)).map (η (G.mapHomotopyCategory (.up ℤ))) ≫
        η (F₂.mapHomotopyCategory (.up ℤ)) := by
  rw [Functor.mapHomotopyCategory_map_η_comp_η, Functor.mapHomotopyCategory_map_η_comp_η,
    Functor.mapHomotopyCategoryCompIso_refl_hom_app, Category.id_comp]
  refine (?_ : (NatTrans.mapHomotopyCategory c.inv (.up ℤ)).app (𝟙_ _) ≫ _ = _)
  refine Functor.natTransMapHomotopyCategory_app_unit_comp_η_of_unit _ ?_
  rw [Functor.OplaxMonoidal.comp_η, Functor.OplaxMonoidal.comp_η]
  exact hc

/-- **The commutation of exact functors with left derived functors is compatible with the
units.** For `c : F₁ ⋙ G' ≅ G ⋙ F₂` compatible with the unit comparisons, the composite
`LG'(𝟙) ≅ LG'(D(F₁) 𝟙) ≅ D(F₂)(LG 𝟙) ⟶ D(F₂)(𝟙) ≅ 𝟙` of the identification
`D(F₁)(𝟙) ≅ 𝟙` read through `e₁ : F₁(𝟙) ≅ 𝟙`, the isomorphism `D(F₁) ⋙ LG' ≅ LG ⋙ D(F₂)`, the
unit comparison of `LG` and the identification `D(F₂)(𝟙) ≅ 𝟙` is the unit comparison of `LG'`. -/
theorem leftDerivedFunctor_map_mapDerivedCategoryObjUnitIso_inv_comp
    (hc : c.inv.app (𝟙_ C₁) ≫ G'.map (η F₁) ≫ η G' = F₂.map (η G) ≫ η F₂)
    (e₁ : F₁.obj (𝟙_ C₁) ≅ 𝟙_ D₁) (he₁ : e₁.hom = η F₁)
    (e₂ : F₂.obj (𝟙_ C₂) ≅ 𝟙_ D₂) (he₂ : e₂.hom = η F₂) :
    letI := G.leftDerivedFunctorOplaxMonoidal
    G'.leftDerivedFunctor.map (F₁.mapDerivedCategoryObjUnitIso e₁).inv ≫
        (leftDerivedUnique (G.leftDerivedFunctor ⋙ F₂.mapDerivedCategory)
          (F₁.mapDerivedCategory ⋙ G'.leftDerivedFunctor)
          (F₁.mapDerivedCategoryCompLeftDerivedFunctorCounit G' c)
          (G.leftDerivedFunctorCompMapDerivedCategoryRightCounit F₂)
          (HomotopyCategory.quasiIso C₁ (.up ℤ))).hom.app (𝟙_ _) ≫
        F₂.mapDerivedCategory.map (η G.leftDerivedFunctor) ≫
        (F₂.mapDerivedCategoryObjUnitIso e₂).hom =
      G'.leftDerivedFunctorObjUnitIso.hom := by
  have := isIso_ε_Qh C₁
  have := isIso_ε_Qh C₂
  have := isIso_ε_Qh D₁
  have := isIso_ε_Qh D₂
  have h := Functor.app_unit_comp_map_comp_eq_of_counit
    F₁.mapDerivedCategoryFactorsh.hom G'.leftDerivedFunctorCounit G.leftDerivedFunctorCounit
    F₂.mapDerivedCategoryFactorsh.hom
    (asIso (ε Qh)) (asIso (ε Qh)) (asIso (ε Qh)) (asIso (ε Qh))
    (η (F₁.mapHomotopyCategory (.up ℤ))) (η (G'.mapHomotopyCategory (.up ℤ)))
    (η (G.mapHomotopyCategory (.up ℤ))) (η (F₂.mapHomotopyCategory (.up ℤ)))
    (leftDerivedUnique (G.leftDerivedFunctor ⋙ F₂.mapDerivedCategory)
      (F₁.mapDerivedCategory ⋙ G'.leftDerivedFunctor)
      (F₁.mapDerivedCategoryCompLeftDerivedFunctorCounit G' c)
      (G.leftDerivedFunctorCompMapDerivedCategoryRightCounit F₂)
      (HomotopyCategory.quasiIso C₁ (.up ℤ))).symm
    (fun K ↦ (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K ≫
      (Functor.mapHomotopyCategoryCompIso c (.up ℤ)).inv.app K)
    (leftDerivedUnique_inv_app_comp_counit F₁ F₂ G G' c)
    (mapHomotopyCategoryCompIso_inv_app_unit_comp_η F₁ F₂ G G' c hc)
  rw [← F₁.mapDerivedCategoryObjUnitIso_hom_eq e₁ he₁,
    ← F₂.mapDerivedCategoryObjUnitIso_hom_eq e₂ he₂,
    ← G'.leftDerivedFunctorOplaxMonoidal_η_eq, ← G.leftDerivedFunctorOplaxMonoidal_η_eq] at h
  rw [leftDerivedFunctorObjUnitIso_hom, ← h, Iso.symm_hom, Iso.hom_inv_id_app_assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end CategoryTheory.Functor
