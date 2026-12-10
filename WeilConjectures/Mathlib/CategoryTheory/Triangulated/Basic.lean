/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Triangulated.Basic

/-!
# Vanishing of morphisms into a negative shift

In a preadditive category with an additive shift by `ℤ`, there is no nonzero morphism
`T ⟶ Z⟦-1⟧` as soon as there is no nonzero morphism `T⟦1⟧ ⟶ Z`
(`CategoryTheory.eq_zero_of_shift_neg_one`).
-/

@[expose] public section

namespace CategoryTheory

/-- Shifting a vanishing statement: no nonzero morphism `T ⟶ Z⟦-1⟧` if there is no nonzero
morphism `T⟦1⟧ ⟶ Z`. -/
lemma eq_zero_of_shift_neg_one {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] [HasShift 𝒞 ℤ]
    [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] {T Z : 𝒞}
    (h : ∀ ψ : T⟦(1 : ℤ)⟧ ⟶ Z, ψ = 0) (φ : T ⟶ Z⟦(-1 : ℤ)⟧) : φ = 0 := by
  apply (shiftFunctor 𝒞 (1 : ℤ)).map_injective
  rw [Functor.map_zero]
  have := h ((shiftFunctor 𝒞 (1 : ℤ)).map φ ≫ (shiftFunctorCompIsoId 𝒞 (-1 : ℤ) 1
    (neg_add_cancel 1)).hom.app Z)
  rwa [Preadditive.IsIso.comp_right_eq_zero] at this

end CategoryTheory
