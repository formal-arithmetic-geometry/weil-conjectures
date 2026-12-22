/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.BraidingShift
public import WeilConjectures.CategoryTheory.Monoidal.DerivedSymmetric

/-!
# The symmetric braiding of the derived tensor product and shifts of the first factor

For a symmetric abelian monoidal category `C`, the Koszul braiding of `D(C)` commutes with the
shift of the first factor: braiding `X⟦y⟧ ⊗ᴸ Y` and moving the shift out of the second factor
is moving the shift out of the first factor and braiding `X ⊗ᴸ Y`
(`DerivedCategory.braiding_hom_shift_comp_commShiftIso_hom_app`). This follows from
`DerivedCategory.braiding_hom_commShiftIso_hom_app` by the symmetry of the braiding.
-/

@[expose] public section

universe w v

open CategoryTheory Limits MonoidalCategory

namespace DerivedCategory

variable {C : Type*} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{w} C] [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C]
  [SymmetricCategory C] [Abelian.HasFunctorialFlatResolution C]

local instance hasColimitsOfSize_braidingShiftLeft : HasColimitsOfSize.{0, 0} C :=
  hasColimitsOfSizeShrink C

variable [Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

attribute [local instance] DerivedCategory.braidedCategory'

/-- The Koszul braiding of the derived tensor product with a shifted first factor: braiding
`X⟦y⟧ ⊗ᴸ Y` and moving the shift out of the second factor is moving the shift out of the first
factor and braiding `X ⊗ᴸ Y`. -/
@[reassoc]
lemma braiding_hom_shift_comp_commShiftIso_hom_app (X Y : DerivedCategory C) (y : ℤ) :
    (β_ (X⟦y⟧) Y).hom ≫ (((curriedTensor (DerivedCategory C)).obj Y).commShiftIso y).hom.app X =
      (((curriedTensor (DerivedCategory C)).flip.obj Y).commShiftIso y).hom.app X ≫
        ((β_ X Y).hom)⟦y⟧' := by
  have h := braiding_hom_commShiftIso_hom_app Y X y
  have hs (Z W : DerivedCategory C) : (β_ Z W).hom ≫ (β_ W Z).hom = 𝟙 _ :=
    DerivedCategory.braiding_hom_braiding_hom C (fun _ _ ↦ SymmetricCategory.symmetry _ _) Z W
  rw [← cancel_epi (β_ Y (X⟦y⟧)).hom, reassoc_of% (hs Y (X⟦y⟧)), reassoc_of% h,
    ← Functor.map_comp, hs]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

end DerivedCategory
