/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnitSingle
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.HomComparison

/-!
# The identification `D(ν^*) Λ ≅ Λ` through the comparison with the homotopy categories

The identification `D(ν^*) Λ ≅ Λ` of the comparison pullback is the comparison
`D(ν^*) ∘ Qh ≅ Qh ∘ K(ν^*)` at the unit followed by the morphism `ν^*(Λ[0]) ⟶ Λ[0]` induced by
`ν^* Λ ≅ Λ`
(`AlgebraicGeometry.ProEtale.DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq`),
an instance of `CategoryTheory.Functor.mapDerivedCategoryObjUnitIso_hom_eq_singleHom`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
open _root_.DerivedCategory

namespace AlgebraicGeometry.ProEtale.DerivedCategory

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The identification `D(ν^*) Λ ≅ Λ` is the comparison `D(ν^*) ∘ Qh ≅ Qh ∘ K(ν^*)` at the unit
followed by the morphism induced by the identification `ν^* Λ ≅ Λ`. -/
lemma mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq (X : Scheme.{u}) :
    (mapDerivedCategoryComparisonUpperStarUnitIso Λ X).hom =
      (comparisonUpperStar (ModuleCat.{u + 1} Λ) X).mapDerivedCategoryFactorsh.hom.app (𝟙_ _) ≫
        Qh.map (Functor.mapHomotopyCategorySingleHom (comparisonUpperStar (ModuleCat.{u + 1} Λ) X)
          (comparisonUpperStarUnitIso Λ X).hom) :=
  Functor.mapDerivedCategoryObjUnitIso_hom_eq_singleHom _ _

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
