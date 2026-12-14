/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnit
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.HomComparison
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullMonoidalUnit

/-!
# The identification `D(ν^*) Λ ≅ Λ` through the comparison with the homotopy categories

For an exact monoidal functor `F`, the isomorphism `D(F)(𝟙) ≅ 𝟙` induced by the unit comparison
`e : F(𝟙) ≅ 𝟙` is the comparison `D(F) ∘ Qh ≅ Qh ∘ K(F)` at the unit followed by the morphism
`F(𝟙[0]) ⟶ 𝟙[0]` induced by `e`
(`CategoryTheory.Functor.mapDerivedCategoryObjUnitIso_hom_eq_singleHom`).
In particular, this computes the identification `D(ν^*) Λ ≅ Λ` of the comparison pullback
(`AlgebraicGeometry.ProEtale.DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq`).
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
  [F.IsLeftAdjoint] [F.Monoidal]

/-- For an exact monoidal functor `F` and `e : F(𝟙) ≅ 𝟙` given by the unit comparison of `F`, the
isomorphism `D(F)(𝟙) ≅ 𝟙` is the comparison `D(F) ∘ Qh ≅ Qh ∘ K(F)` at the unit followed by the
morphism `F(𝟙[0]) ⟶ 𝟙[0]` induced by `e`. -/
lemma mapDerivedCategoryObjUnitIso_hom_eq_singleHom (e : F.obj (𝟙_ C) ≅ 𝟙_ D)
    (he : e.hom = η F) :
    (F.mapDerivedCategoryObjUnitIso e).hom =
      F.mapDerivedCategoryFactorsh.hom.app (𝟙_ _) ≫
        Qh.map (mapHomotopyCategorySingleHom F e.hom) := by
  have hC : ε (Qh (C := C)) = 𝟙 _ := rfl
  have hD : ε (Qh (C := D)) = 𝟙 _ := rfl
  rw [mapDerivedCategoryObjUnitIso_hom_eq F e he, he, ← Monoidal.εIso_inv,
    mapHomotopyCategorySingleHom_εIso_inv]
  simp only [asIso_hom, asIso_inv, hC, hD, IsIso.inv_id, Functor.map_id, Category.id_comp]
  erw [Category.comp_id]

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The identification `D(ν^*) Λ ≅ Λ` is the comparison `D(ν^*) ∘ Qh ≅ Qh ∘ K(ν^*)` at the unit
followed by the morphism induced by the identification `ν^* Λ ≅ Λ`. -/
lemma mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq (X : Scheme.{u}) :
    (mapDerivedCategoryComparisonUpperStarUnitIso Λ X).hom =
      (comparisonUpperStar (ModuleCat.{u + 1} Λ) X).mapDerivedCategoryFactorsh.hom.app (𝟙_ _) ≫
        Qh.map (Functor.mapHomotopyCategorySingleHom (comparisonUpperStar (ModuleCat.{u + 1} Λ) X)
          (comparisonUpperStarUnitIso Λ X).hom) :=
  Functor.mapDerivedCategoryObjUnitIso_hom_eq_singleHom _ _ rfl

attribute [local instance high] SymmetricCategory.toBraidedCategory in
/-- The identification `D(ν^*) Λ ≅ Λ` is the comparison `D(ν^*) ∘ Qh ≅ Qh ∘ K(ν^*)` at the unit
followed by the morphism induced by the unit comparison `ν^* Λ ⟶ Λ` of the oplax monoidal functor
`ν^*`. -/
lemma mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq_η (X : Scheme.{u}) :
    (mapDerivedCategoryComparisonUpperStarUnitIso Λ X).hom =
      ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).mapDerivedCategoryFactorsh.hom.app _ ≫
        Qh.map (Functor.mapHomotopyCategorySingleHom (comparisonUpperStar (ModuleCat.{u + 1} Λ) X)
          (η (comparisonUpperStar (ModuleCat.{u + 1} Λ) X))) : _ ⟶ 𝟙_ _) :=
  mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq Λ X

end AlgebraicGeometry.ProEtale.DerivedCategory
