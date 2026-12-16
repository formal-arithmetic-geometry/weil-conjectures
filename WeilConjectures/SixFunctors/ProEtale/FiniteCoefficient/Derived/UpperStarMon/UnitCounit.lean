/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryCounitQuotient
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.UpperStarMon.Comparison
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.UpperStarUnitCoherence

/-!
# The unit comparison of the pro-étale derived pullback through the counit

For `g : Z ⟶ Y`, the unit comparison `Lg^* Λ_Y ≅ Λ_Z` of the derived pullback of pro-étale
sheaves (`AlgebraicGeometry.ProEtale.leftDerivedUpperStarUnitIso`) is the counit of the left
derived functor at the unit followed by the morphism `g^*(Λ_Y[0]) ⟶ Λ_Z[0]` induced by the unit
comparison of `g^*` (`AlgebraicGeometry.ProEtale.leftDerivedUpperStarUnitIso_hom_eq`).
-/

@[expose] public section

universe u' u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.ProEtale

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- The unit comparison `Lg^* Λ_Y ≅ Λ_Z` of the pro-étale derived pullback is the counit of the
left derived functor at the unit followed by the morphism induced by the unit comparison of
`g^*`. -/
lemma leftDerivedUpperStarUnitIso_hom_eq :
    (leftDerivedUpperStarUnitIso A g).hom =
      (g)^*[A].leftDerivedFunctorCounit.app (𝟙_ _) ≫
        DerivedCategory.Qh.map (Functor.mapHomotopyCategorySingleHom (g)^*[A]
          (Functor.Monoidal.εIso (g)^*[A]).inv) :=
  (g)^*[A].leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_mapDerivedCategoryFactors_hom_app
    _ _

end AlgebraicGeometry.ProEtale
