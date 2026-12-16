/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateUnitIso
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarDerivedUnit
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarUnitIso

/-!
# The base change morphism for `Rν_*` and the unit comparisons

For a morphism of schemes `g : Z ⟶ Y` and a finite commutative ring `Λ`, the base change morphism
`Lg^*_{ét} Rν_* ⟶ Rν_* Lg^*_{proét}` (`ProEtale.rightDerivedComparisonBaseChange`) carries the
identification `Rν_* Λ ≅ Λ` (`ProEtale.rightDerivedComparisonLowerStarUnitIso`) on `Y` to the one
on `Z`, through the unit comparisons `Lg^* Λ ≅ Λ` of the étale and pro-étale derived pullbacks
(`ProEtale.rightDerivedComparisonBaseChange_app_unit_comp`). The base change morphism is the mate
of the commutation `D(ν_Y^*) ⋙ Lg^*_{proét} ≅ Lg^*_{ét} ⋙ D(ν_Z^*)`, which is compatible with the
unit comparisons (`ProEtale.derivedComparisonUpperStarUpperStarIso_hom_app_unit_comp`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

/-- **The base change morphism for `Rν_*` is compatible with the unit comparisons**: for
`g : Z ⟶ Y`, `Lg^* Rν_* ⟶ Rν_* Lg^*` carries the identification `Rν_* Λ ≅ Λ` on `Y`
(`ProEtale.rightDerivedComparisonLowerStarUnitIso`) to the one on `Z`, through the unit comparisons
`Lg^* Λ ≅ Λ` of the étale and pro-étale derived pullbacks. -/
theorem rightDerivedComparisonBaseChange_app_unit_comp [Finite Λ] :
    (rightDerivedComparisonBaseChange (ModuleCat.{u + 1} Λ) g).app (𝟙_ _) ≫
        R(ν_*(Z)[ModuleCat.{u + 1} Λ]).map
          (ProEtale.leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom ≫
        (rightDerivedComparisonLowerStarUnitIso Z Λ).hom =
      L(Etale.upperStar (ModuleCat.{u + 1} Λ) g).map
          (rightDerivedComparisonLowerStarUnitIso Y Λ).hom ≫
        (Etale.leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom := by
  have := isIso_derivedComparisonAdjunction_unit_app (ModuleCat.{u + 1} Λ) Y (𝟙_ _)
    ⟨0, _root_.DerivedCategory.TStructure.t.isGE_of_iso
      (_root_.DerivedCategory.singleFunctorObjUnitIso _) 0⟩
  have := isIso_derivedComparisonAdjunction_unit_app (ModuleCat.{u + 1} Λ) Z (𝟙_ _)
    ⟨0, _root_.DerivedCategory.TStructure.t.isGE_of_iso
      (_root_.DerivedCategory.singleFunctorObjUnitIso _) 0⟩
  have hD := derivedComparisonUpperStarUpperStarIso_hom_app_unit_comp_of_eq (ModuleCat.{u + 1} Λ) g
    (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq_η Λ Y)
    (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq_η Λ Z)
  have h := mateEquiv_inv_app_comp_map_comp_of_unit
    (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ) Y)
    (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ) Z)
    (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) g)
    (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ Y)
    (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ Z)
    (Etale.leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom
    (ProEtale.leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) g).hom hD
  simp only [rightDerivedComparisonLowerStarUnitIso, Iso.trans_hom, Functor.mapIso_hom,
    Iso.symm_hom, asIso_inv]
  exact h

end AlgebraicGeometry.ProEtale
