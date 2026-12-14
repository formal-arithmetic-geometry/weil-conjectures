/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.UnitCounit
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarUnit
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.UpperStarComparisonCoherence
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.UpperStarMon.UnitCounit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullMonoidalUnit

/-!
# The commutation of `D(ν^*)` with the derived pullbacks and the unit comparisons

For a morphism of schemes `g : Z ⟶ Y`, the commutation
`D(ν_Y^*) ⋙ Lg^*_{proét} ≅ Lg^*_{ét} ⋙ D(ν_Z^*)` (`ProEtale.derivedComparisonUpperStarUpperStarIso`)
is compatible with the unit comparisons
(`ProEtale.derivedComparisonUpperStarUpperStarIso_hom_app_unit_comp`). All these unit comparisons
are computed through the counits of the derived functors, as the morphisms `F(Λ[0]) ⟶ Λ[0]` of
the homotopy categories induced by the underived unit comparisons
(`CategoryTheory.Functor.mapHomotopyCategorySingleHom`), so this follows from the underived
statement `ProEtale.comparisonUpperStarUpperStarIso_hom_app_unit_comp_η`, through its version on
homotopy categories
(`ProEtale.mapHomotopyCategoryComparisonUpperStarUpperStarIso_hom_app_singleHom`).

## Implementation details

The morphisms of the homotopy categories are kept in the form
`CategoryTheory.Functor.mapHomotopyCategorySingleHom` rather than as the unit comparisons of the
monoidal functors induced on the homotopy categories, and the coefficient category is kept
general: rewriting between the two forms, or comparing the instances found for a concrete
coefficient category such as `ModuleCat Λ`, makes the kernel unfold the monoidal structures,
which costs several gigabytes.
-/

@[expose] public section

universe u' u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme _root_.DerivedCategory

section Generic

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] {Z Y : Scheme.{u}} (g : Z ⟶ Y)

section Underived

attribute [local instance] Sheaf.monoidalCategory Sheaf.braidedCategory

omit [MonoidalPreadditive A] [Abelian.HasFunctorialFlatResolution A] in
/-- The underived commutation `g^*_{proét} ν_Y^* ≅ ν_Z^* g^*_{ét}` on homotopy categories is
compatible with the morphisms `F(Λ[0]) ⟶ Λ[0]` induced by the unit comparisons. -/
lemma mapHomotopyCategoryComparisonUpperStarUpperStarIso_hom_app_singleHom :
    (mapHomotopyCategoryComparisonUpperStarUpperStarIso A g).hom.app _ ≫
        ((comparisonUpperStar A Z).mapHomotopyCategory (.up ℤ)).map
          (Functor.mapHomotopyCategorySingleHom (Etale.upperStar A g) (η (Etale.upperStar A g))) ≫
        Functor.mapHomotopyCategorySingleHom (comparisonUpperStar A Z)
          (η (comparisonUpperStar A Z)) =
      ((ProEtale.upperStar A g).mapHomotopyCategory (.up ℤ)).map
          (Functor.mapHomotopyCategorySingleHom (comparisonUpperStar A Y)
            (η (comparisonUpperStar A Y))) ≫
        Functor.mapHomotopyCategorySingleHom (ProEtale.upperStar A g)
          (η (ProEtale.upperStar A g)) := by
  have h := Functor.mapHomotopyCategorySingleHom_comp
    (𝟙 (comparisonUpperStar A Y ⋙ ProEtale.upperStar A g)) (η (comparisonUpperStar A Y))
    (η (ProEtale.upperStar A g))
  rw [NatTrans.mapHomotopyCategory_id, NatTrans.id_app, NatTrans.id_app] at h
  erw [Category.id_comp, Category.id_comp] at h
  rw [h]
  simp only [mapHomotopyCategoryComparisonUpperStarUpperStarIso, Iso.trans_hom,
    NatTrans.comp_app, Iso.symm_hom, Functor.mapHomotopyCategoryCompIso_refl_hom_app,
    Functor.mapHomotopyCategoryCompIso_refl_inv_app, Category.id_comp, Category.comp_id]
  rw [Functor.mapHomotopyCategorySingleHom_comp,
    comparisonUpperStarUpperStarIso_hom_app_unit_comp_η]

end Underived

/-- **`D(ν^*)` commutes with the derived pullbacks compatibly with the units**: the commutation
`D(ν_Y^*) ⋙ Lg^*_{proét} ≅ Lg^*_{ét} ⋙ D(ν_Z^*)` carries the composite
`D(ν^*)(Lg^* Λ) ⟶ D(ν^*) Λ ⟶ Λ` of the unit comparisons to `Lg^*(D(ν^*) Λ) ⟶ Lg^* Λ ⟶ Λ`, the
comparison `D(ν^*) Λ ⟶ Λ` being computed through `D(ν^*) ∘ Qh ≅ Qh ∘ K(ν^*)`. -/
theorem derivedComparisonUpperStarUpperStarIso_hom_app_unit_comp :
    ((derivedComparisonUpperStarUpperStarIso A g).hom.app (𝟙_ _) ≫
        D(ν^*(Z)[A]).map (Etale.leftDerivedUpperStarUnitIso A g).hom ≫
        ((ν^*(Z)[A]).mapDerivedCategoryFactorsh.hom.app _ ≫
        Qh.map (Functor.mapHomotopyCategorySingleHom (comparisonUpperStar A Z)
          (η (comparisonUpperStar A Z))) : _ ⟶ 𝟙_ _) : _ ⟶ 𝟙_ _) =
      L(ProEtale.upperStar A g).map ((ν^*(Y)[A]).mapDerivedCategoryFactorsh.hom.app _ ≫
          Qh.map (Functor.mapHomotopyCategorySingleHom (comparisonUpperStar A Y)
            (η (comparisonUpperStar A Y))) : _ ⟶ 𝟙_ _) ≫
        (ProEtale.leftDerivedUpperStarUnitIso A g).hom := by
  rw [Etale.leftDerivedUpperStarUnitIso_hom_eq, leftDerivedUpperStarUnitIso_hom_eq,
    Functor.Monoidal.εIso_inv, Functor.Monoidal.εIso_inv]
  exact Functor.app_unit_comp_map_comp_eq_of_counit_of_obj _ _ _ _ _ _ _ _
    (derivedComparisonUpperStarUpperStarIso A g)
    (fun K ↦ (mapHomotopyCategoryComparisonUpperStarUpperStarIso A g).hom.app K)
    (derivedComparisonUpperStarUpperStarIso_hom_app_comp_counit A g)
    (mapHomotopyCategoryComparisonUpperStarUpperStarIso_hom_app_singleHom A g)

/-- `ProEtale.derivedComparisonUpperStarUpperStarIso_hom_app_unit_comp` for any morphisms
`D(ν^*) Λ ⟶ Λ` equal to the comparisons computed through `D(ν^*) ∘ Qh ≅ Qh ∘ K(ν^*)`. -/
theorem derivedComparisonUpperStarUpperStarIso_hom_app_unit_comp_of_eq
    {uY : D(ν^*(Y)[A]).obj (𝟙_ _) ⟶ 𝟙_ _} {uZ : D(ν^*(Z)[A]).obj (𝟙_ _) ⟶ 𝟙_ _}
    (hY : uY = ((ν^*(Y)[A]).mapDerivedCategoryFactorsh.hom.app _ ≫
      Qh.map (Functor.mapHomotopyCategorySingleHom (comparisonUpperStar A Y)
        (η (comparisonUpperStar A Y))) : _ ⟶ 𝟙_ _))
    (hZ : uZ = ((ν^*(Z)[A]).mapDerivedCategoryFactorsh.hom.app _ ≫
      Qh.map (Functor.mapHomotopyCategorySingleHom (comparisonUpperStar A Z)
        (η (comparisonUpperStar A Z))) : _ ⟶ 𝟙_ _)) :
    (derivedComparisonUpperStarUpperStarIso A g).hom.app (𝟙_ _) ≫
        D(ν^*(Z)[A]).map (Etale.leftDerivedUpperStarUnitIso A g).hom ≫ uZ =
      L(ProEtale.upperStar A g).map uY ≫ (ProEtale.leftDerivedUpperStarUnitIso A g).hom := by
  subst hY hZ
  exact derivedComparisonUpperStarUpperStarIso_hom_app_unit_comp A g
end Generic

end AlgebraicGeometry.ProEtale
