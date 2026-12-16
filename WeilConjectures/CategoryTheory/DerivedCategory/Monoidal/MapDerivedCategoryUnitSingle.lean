/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnit
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFunctor
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryCounitQuotient
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence

/-!
# The isomorphism `D(F)(𝟙) ≅ 𝟙` through the comparison with the homotopy categories

For an exact functor `F` and an isomorphism `e : F(𝟙) ≅ 𝟙`, the isomorphism `D(F)(𝟙) ≅ 𝟙`
(`CategoryTheory.Functor.mapDerivedCategoryObjUnitIso`) is the comparison
`D(F) ∘ Qh ≅ Qh ∘ K(F)` at the unit followed by the morphism `F(𝟙[0]) ⟶ 𝟙[0]` induced by `e`
(`CategoryTheory.Functor.mapDerivedCategoryObjUnitIso_hom_eq_singleHom`).
-/

@[expose] public section

universe u u₁ u₂

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
open _root_.DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [Abelian.HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [Abelian.HasFunctorialFlatResolution D]
  (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]

/-- For an exact functor `F` and an isomorphism `e : F(𝟙) ≅ 𝟙`, the isomorphism `D(F)(𝟙) ≅ 𝟙` is
the comparison `D(F) ∘ Qh ≅ Qh ∘ K(F)` at the unit followed by the morphism `F(𝟙[0]) ⟶ 𝟙[0]`
induced by `e`. -/
lemma mapDerivedCategoryObjUnitIso_hom_eq_singleHom (e : F.obj (𝟙_ C) ≅ 𝟙_ D) :
    (F.mapDerivedCategoryObjUnitIso e).hom =
      F.mapDerivedCategoryFactorsh.hom.app (𝟙_ _) ≫
        Qh.map (mapHomotopyCategorySingleHom F e.hom) := by
  have hεC : ε (HomotopyCategory.quotient C (.up ℤ)) = 𝟙 _ := rfl
  have hηD : η (HomotopyCategory.quotient D (.up ℤ)) = 𝟙 _ := rfl
  have h₁ : ε (Qh (C := C)) = 𝟙 _ := rfl
  have h₁' : ε (Qh (C := D)) = 𝟙 _ := rfl
  simp only [mapDerivedCategoryObjUnitIso, singleFunctorObjUnitIso, Iso.trans_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.app_hom, Iso.trans_inv, Iso.symm_inv, asIso_hom,
    Functor.mapIso_inv, Functor.Monoidal.εIso_hom, Functor.Monoidal.εIso_inv, Iso.app_inv,
    asIso_inv, Category.assoc, Functor.map_comp, mapDerivedCategorySingleFunctor_hom_app_eq,
    mapHomotopyCategorySingleHom, mapHomotopyCategoryFactors_hom_app_eq_id, hεC, hηD]
  simp only [h₁, h₁', IsIso.inv_id, Functor.map_id, Category.id_comp]
  have hs : (singleFunctor D 0).map e.hom =
      Q.map ((HomologicalComplex.single D (.up ℤ) 0).map e.hom) := rfl
  have hm : (F.mapCochainComplexSingleFunctor 0).hom.app (𝟙_ C) =
      (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app (𝟙_ C) := rfl
  have hi : (singleFunctorIsoCompQ C 0).inv.app (𝟙_ C) = 𝟙 _ := rfl
  have hi' : (singleFunctorIsoCompQ D 0).hom.app (𝟙_ D) = 𝟙 _ := rfl
  rw [hi, hi', hs, hm]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id]
  rw [← Q.map_comp_assoc, F.mapDerivedCategory_map_comp_mapDerivedCategoryFactors_hom_app,
    mapHomotopyCategoryFactors_hom_app_eq_id]
  simp only [Functor.map_comp]
  rfl

end CategoryTheory.Functor
