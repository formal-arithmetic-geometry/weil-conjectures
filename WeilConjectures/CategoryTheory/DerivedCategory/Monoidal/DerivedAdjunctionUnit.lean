/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnit
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.DerivedAdjunctionSingleFlat

/-!
# Units of derived adjunctions and of exact functors, read in degree zero

For an exact functor `G : D ⥤ C` between monoidal Grothendieck abelian categories and a morphism
`e : 𝟙 ⟶ G 𝟙`, write `D(G)ᵤ(e) : 𝟙 ⟶ D(G)(𝟙)` for `e` placed in degree zero, read through the
identifications `𝟙[0] ≅ 𝟙` (`CategoryTheory.Functor.mapDerivedCategoryUnitMap`).

* For an adjunction `f ⊣ g` with `f` monoidal and `g` exact, the unit of the derived adjunction
  `Lf ⊣ D(g)` at `𝟙`, followed by `D(g)` of the unit comparison `Lf(𝟙) ≅ 𝟙`, is `D(g)ᵤ` of the
  unit `𝟙 ⟶ g (f 𝟙)` followed by `g` of the unit comparison of `f`
  (`CategoryTheory.Adjunction.derivedAdjunction_unit_app_comp_map_leftDerivedFunctorObjUnitIso`).
* For exact functors `E₁`, `E₀`, `c`, `r` with `c ⋙ E₁ ≅ E₀ ⋙ r` and unit identifications
  `E₁ 𝟙 ≅ 𝟙`, `E₀ 𝟙 ≅ 𝟙` compatible with maps `𝟙 ⟶ c 𝟙` and `𝟙 ⟶ r 𝟙`, the derived functors
  are compatible in the same way
  (`CategoryTheory.Functor.mapDerivedCategoryObjUnitIso_hom_comp_mapDerivedCategoryUnitMap`).
-/

@[expose] public section

universe u u₁ u₂ u₃ u₄

open CategoryTheory MonoidalCategory Limits Functor.OplaxMonoidal
open _root_.DerivedCategory

namespace CategoryTheory

section Unit

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [Abelian.HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [Abelian.HasFunctorialFlatResolution D]

/-- For an exact functor `G` and a morphism `e : 𝟙 ⟶ G 𝟙`, the morphism `𝟙 ⟶ D(G)(𝟙)` given by `e`
placed in degree zero, through the identifications `𝟙[0] ≅ 𝟙`. -/
noncomputable def Functor.mapDerivedCategoryUnitMap (G : D ⥤ C) [G.Additive]
    [PreservesFiniteLimits G] [PreservesFiniteColimits G] (e : 𝟙_ C ⟶ G.obj (𝟙_ D)) :
    𝟙_ (DerivedCategory C) ⟶ G.mapDerivedCategory.obj (𝟙_ _) :=
  (singleFunctorObjUnitIso C).inv ≫ (singleFunctor C 0).map e ≫
    (G.mapDerivedCategorySingleFunctor 0).inv.app (𝟙_ D) ≫
    G.mapDerivedCategory.map (singleFunctorObjUnitIso D).hom

/-- **The unit of a derived adjunction at the unit object.** For an adjunction `f ⊣ g` with `f`
monoidal and `g` exact, the unit of `Lf ⊣ D(g)` at `𝟙`, followed by `D(g)` of the unit comparison
`Lf(𝟙) ≅ 𝟙`, is the unit `𝟙 ⟶ g (f 𝟙)` followed by `g` of the unit comparison `f 𝟙 ≅ 𝟙`, placed
in degree zero. -/
lemma Adjunction.derivedAdjunction_unit_app_comp_map_leftDerivedFunctorObjUnitIso
    {f : C ⥤ D} {g : D ⥤ C} [f.Additive] [f.PreservesKFlatQuasiIso] [f.PreservesFlat]
    [f.IsLeftAdjoint] [f.Monoidal] [g.Additive] [PreservesFiniteLimits g]
    [PreservesFiniteColimits g] (adj : f ⊣ g) :
    (adj.derivedAdjunction.ofNatIsoRight g.rightDerivedFunctorIsoMapDerivedCategory).unit.app
        (𝟙_ _) ≫ g.mapDerivedCategory.map f.leftDerivedFunctorObjUnitIso.hom =
      g.mapDerivedCategoryUnitMap (adj.unit.app (𝟙_ C) ≫ g.map (η f)) := by
  rw [Functor.leftDerivedFunctorObjUnitIso_hom_eq]
  exact adj.derivedAdjunction_ofNatIsoRight_unit_app_comp_map_singleFunctor _
    (singleFunctorObjUnitIso C).symm (Functor.Monoidal.εIso f).symm
    (singleFunctorObjUnitIso D).symm

end Unit

namespace Functor

variable {A₁ : Type u₁} [Category.{u + 1} A₁] [Abelian A₁] [IsGrothendieckAbelian.{u + 1} A₁]
  [MonoidalCategory A₁] [MonoidalPreadditive A₁] [MonoidalClosed A₁] [BraidedCategory A₁]
  [Abelian.HasFunctorialFlatResolution A₁]
  {A₀ : Type u₂} [Category.{u + 1} A₀] [Abelian A₀] [IsGrothendieckAbelian.{u + 1} A₀]
  [MonoidalCategory A₀] [MonoidalPreadditive A₀] [MonoidalClosed A₀] [BraidedCategory A₀]
  [Abelian.HasFunctorialFlatResolution A₀]
  {B₁ : Type u₃} [Category.{u + 1} B₁] [Abelian B₁] [IsGrothendieckAbelian.{u + 1} B₁]
  [MonoidalCategory B₁] [MonoidalPreadditive B₁] [MonoidalClosed B₁] [BraidedCategory B₁]
  [Abelian.HasFunctorialFlatResolution B₁]
  {B₀ : Type u₄} [Category.{u + 1} B₀] [Abelian B₀] [IsGrothendieckAbelian.{u + 1} B₀]
  [MonoidalCategory B₀] [MonoidalPreadditive B₀] [MonoidalClosed B₀] [BraidedCategory B₀]
  [Abelian.HasFunctorialFlatResolution B₀]
  {E₁ : A₁ ⥤ B₁} {E₀ : A₀ ⥤ B₀} {c : A₀ ⥤ A₁} {r : B₀ ⥤ B₁}
  [E₁.Additive] [PreservesFiniteLimits E₁] [PreservesFiniteColimits E₁]
  [E₀.Additive] [PreservesFiniteLimits E₀] [PreservesFiniteColimits E₀]
  [c.Additive] [PreservesFiniteLimits c] [PreservesFiniteColimits c]
  [r.Additive] [PreservesFiniteLimits r] [PreservesFiniteColimits r]

/-- **Exact functors carry unit compatibilities to derived categories.** Let `c ⋙ E₁ ≅ E₀ ⋙ r`
be a square of exact functors, `U₁ : E₁ 𝟙 ≅ 𝟙` and `U₀ : E₀ 𝟙 ≅ 𝟙`, and `εc : 𝟙 ⟶ c 𝟙`,
`εr : 𝟙 ⟶ r 𝟙` with `U₁ ≫ εr = E₁(εc) ≫ (c ⋙ E₁ ≅ E₀ ⋙ r) ≫ r(U₀)`. Then the same holds for the
derived functors, the derived unit identifications `D(E_i)(𝟙) ≅ 𝟙` and the maps `εc`, `εr` placed
in degree zero. -/
lemma mapDerivedCategoryObjUnitIso_hom_comp_mapDerivedCategoryUnitMap
    (cI : c ⋙ E₁ ≅ E₀ ⋙ r) (U₁ : E₁.obj (𝟙_ A₁) ≅ 𝟙_ B₁) (U₀ : E₀.obj (𝟙_ A₀) ≅ 𝟙_ B₀)
    (εc : 𝟙_ A₁ ⟶ c.obj (𝟙_ A₀)) (εr : 𝟙_ B₁ ⟶ r.obj (𝟙_ B₀))
    (h : U₁.hom ≫ εr = E₁.map εc ≫ cI.hom.app (𝟙_ A₀) ≫ r.map U₀.hom) :
    (E₁.mapDerivedCategoryObjUnitIso U₁).hom ≫ r.mapDerivedCategoryUnitMap εr =
      E₁.mapDerivedCategory.map (c.mapDerivedCategoryUnitMap εc) ≫
        (mapDerivedCategorySquareIso cI).hom.app (𝟙_ _) ≫
        r.mapDerivedCategory.map (E₀.mapDerivedCategoryObjUnitIso U₀).hom := by
  have hsq := (mapDerivedCategorySquareIso cI).hom.naturality (singleFunctorObjUnitIso A₀).hom
  have h₁ := mapDerivedCategoryCompIso_hom_app_singleFunctor c E₁ (𝟙_ A₀)
  have h₂ := mapDerivedCategoryCompIso_hom_app_singleFunctor E₀ r (𝟙_ A₀)
  have h₃ := mapDerivedCategoryNatIso_hom_app_singleFunctor cI (𝟙_ A₀)
  have key : D(E₁).map ((c.mapDerivedCategorySingleFunctor 0).inv.app (𝟙_ A₀)) ≫
      (mapDerivedCategorySquareIso cI).hom.app ((singleFunctor A₀ 0).obj (𝟙_ A₀)) ≫
      D(r).map ((E₀.mapDerivedCategorySingleFunctor 0).hom.app (𝟙_ A₀)) =
      (E₁.mapDerivedCategorySingleFunctor 0).hom.app (c.obj (𝟙_ A₀)) ≫
        (singleFunctor B₁ 0).map (cI.hom.app (𝟙_ A₀)) ≫
        (r.mapDerivedCategorySingleFunctor 0).inv.app (E₀.obj (𝟙_ A₀)) := by
    rw [← cancel_mono ((r.mapDerivedCategorySingleFunctor 0).hom.app (E₀.obj (𝟙_ A₀)))]
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app]
    erw [h₂, h₃, Category.comp_id]
    rw [← h₁]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc,
      Iso.inv_hom_id_app, Functor.map_id, Category.id_comp]
  have hE := (E₁.mapDerivedCategorySingleFunctor 0).hom.naturality εc
  have hr := (r.mapDerivedCategorySingleFunctor 0).inv.naturality U₀.hom
  simp only [comp_obj, comp_map] at hE hr
  simp only [comp_obj, comp_map] at hsq
  generalize mapDerivedCategorySquareIso cI = S at hsq key ⊢
  simp only [mapDerivedCategoryObjUnitIso, mapDerivedCategoryUnitMap, Iso.trans_hom, mapIso_hom,
    Iso.symm_hom, Iso.app_hom, Category.assoc, map_comp]
  rw [reassoc_of% hsq, ← Functor.map_comp_assoc D(r) (D(E₀).map _), ← Functor.map_comp,
    Iso.hom_inv_id, Functor.map_id, Functor.map_id, Category.id_comp, reassoc_of% key,
    reassoc_of% hE, ← reassoc_of% hr, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, h]
  rw [Category.assoc]

end Functor

end CategoryTheory
