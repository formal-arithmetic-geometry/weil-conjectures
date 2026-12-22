/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category

/-!
# Moving a tensor product of isomorphisms across an equation

`CategoryTheory.MonoidalCategory.eq_comp_tensorHom_of_eq_comp_whiskerRight_whiskerLeft`: an
equation `x₁ ≫ x₂ = p ≫ q ≫ r ≫ i⁻¹ ▷ B' ≫ A ◁ j⁻¹` gives `p ≫ q ≫ r = x₁ ≫ x₂ ≫ (i ⊗ j)`. This is
the form in which compatibilities of comparison isomorphisms with tensor products, stated with
whiskerings (`CategoryTheory.Adjunction.ComparisonCompatible`), are read as explicit equations.
-/

@[expose] public section

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category* C] [MonoidalCategory C]

/-- Moving an isomorphism of the form `i ⊗ j` across an equation. -/
lemma eq_comp_tensorHom_of_eq_comp_whiskerRight_whiskerLeft {Z P Q A A' B B' : C} (p : Z ⟶ P)
    (q : P ⟶ Q) (r : Q ⟶ A' ⊗ B') {W : C} (x₁ : Z ⟶ W) (x₂ : W ⟶ A ⊗ B) (i : A ≅ A')
    (j : B ≅ B') (h : x₁ ≫ x₂ = p ≫ q ≫ r ≫ i.inv ▷ B' ≫ A ◁ j.inv) :
    p ≫ q ≫ r = x₁ ≫ x₂ ≫ (i.hom ⊗ₘ j.hom) := by
  rw [reassoc_of% h]
  simp [tensorHom_def']

end CategoryTheory.MonoidalCategory
