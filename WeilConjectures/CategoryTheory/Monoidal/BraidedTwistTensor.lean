/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Twisting by a tensor factor in a braided category

Let `C` be a braided monoidal category, `T : C ⥤ C` a functor with a natural map
`r V : T V ⟶ V ⊗ U` (for instance a twist `T V = V(m)[2m]` with `U = 𝟙(m)[2m]`), and
`ξ : U ⟶ ω`. This file records how the composites `T V ⟶ V ⊗ U ⟶ V ⊗ ω ⟶ ω ⊗ V` behave:
they are natural in `V`, and two successive such composites combine into one along a
reassociation of the twists.

## Main statements

- `CategoryTheory.BraidedCategory.yang_baxter_tensor`: a form of the Yang–Baxter equation in which
  two of the braidings are merged into braidings with a tensor product.
- `CategoryTheory.BraidedCategory.twistTensor_naturality`: naturality of
  `T V ⟶ V ⊗ U ⟶ V ⊗ ω ⟶ ω ⊗ V`.
- `CategoryTheory.BraidedCategory.twistTensor_twistTensor`: two successive twists, each followed
  by a map out of the twisting object, through a reassociation of the twists.
-/

@[expose] public section

namespace CategoryTheory.BraidedCategory

open MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C]

/-- A form of the Yang–Baxter equation in which the braidings of `W` past `B` and of `A` past `B`
are merged into the braiding of `A ⊗ W` past `B`, and the braidings of `W` past `B` and `A` into
the braiding of `W` past `B ⊗ A`. Unlike `CategoryTheory.BraidedCategory.yang_baxter'`, this is
not a mere reassociation of `CategoryTheory.BraidedCategory.yang_baxter`: it also uses the
hexagon identities. -/
@[reassoc]
lemma yang_baxter_tensor (W A B : C) :
    (α_ W A B).inv ≫ (β_ W A).hom ▷ B ≫ (β_ (A ⊗ W) B).hom ≫ (α_ B A W).inv =
      W ◁ (β_ A B).hom ≫ (β_ W (B ⊗ A)).hom := by
  rw [braiding_tensor_left_hom, braiding_tensor_right_hom]
  rw [← cancel_mono (α_ B A W).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact yang_baxter W A B

/-- The composite `T V ⟶ V ⊗ U ⟶ V ⊗ ω ⟶ ω ⊗ V` is natural in `V`. -/
lemma twistTensor_naturality {T : C ⥤ C} {U ω : C} (r : ∀ V, T.obj V ⟶ V ⊗ U)
    (hr : ∀ {V V'} (v : V ⟶ V'), T.map v ≫ r V' = r V ≫ v ▷ U) (ξ : U ⟶ ω)
    {V V' : C} (v : V ⟶ V') :
    T.map v ≫ r V' ≫ V' ◁ ξ ≫ (β_ V' ω).hom = (r V ≫ V ◁ ξ ≫ (β_ V ω).hom) ≫ ω ◁ v := by
  rw [reassoc_of% (hr v), ← whisker_exchange_assoc, braiding_naturality_left]
  simp only [Category.assoc]

/-- Pulling `W` out of two successive twists: twisting `W` by `Ue`, applying `χ : Ue ⟶ ω'` and the
braiding, then twisting by `Ud` (through `Td`), applying `ξ : Ud ⟶ ωf` and the braiding is, given
a reassociation `hTW` of the twists into a single twist by `Ude`, that single twist followed by
`ζ : Ude ⟶ Ue ⊗ Ud`, the braiding, `ξ ⊗ χ` and the braiding. -/
lemma twistTensor_twistTensor {Td : C ⥤ C} {Ud Ue Ude W ω' ωf S Te : C}
    (rD : ∀ V, Td.obj V ⟶ V ⊗ Ud) (hrD : ∀ {V V'} (v : V ⟶ V'), Td.map v ≫ rD V' = rD V ≫ v ▷ Ud)
    (σ : S ⟶ Td.obj Te) (rE : Te ⟶ W ⊗ Ue) (rDE : S ⟶ W ⊗ Ude) (ζ : Ude ⟶ Ue ⊗ Ud)
    (hTW : σ ≫ Td.map rE ≫ rD (W ⊗ Ue) = rDE ≫ W ◁ ζ ≫ (α_ W Ue Ud).inv)
    (χ : Ue ⟶ ω') (ξ : Ud ⟶ ωf) :
    σ ≫ Td.map (rE ≫ W ◁ χ ≫ (β_ W ω').hom) ≫ rD (ω' ⊗ W) ≫ (ω' ⊗ W) ◁ ξ ≫
        (β_ (ω' ⊗ W) ωf).hom ≫ (α_ ωf ω' W).inv =
      rDE ≫ W ◁ (ζ ≫ (β_ Ue Ud).hom ≫ (ξ ⊗ₘ χ)) ≫ (β_ W (ωf ⊗ ω')).hom := by
  rw [braiding_naturality_right, Td.map_comp, Td.map_comp]
  simp only [Category.assoc]
  rw [reassoc_of% (hrD (χ ▷ W)), ← whisker_exchange_assoc,
    braiding_naturality_left_assoc, associator_inv_naturality_middle,
    braiding_naturality_right_assoc, associator_inv_naturality_left_assoc,
    reassoc_of% (hrD (β_ W Ue).hom), reassoc_of% hTW, reassoc_of% (yang_baxter_tensor W Ue Ud)]
  rw [← comp_whiskerRight, ← MonoidalCategory.tensorHom_def,
    ← braiding_naturality_right,
    whiskerLeft_comp, whiskerLeft_comp]
  simp only [Category.assoc]

end CategoryTheory.BraidedCategory
