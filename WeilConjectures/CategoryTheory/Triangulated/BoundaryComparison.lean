/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Comparing the boundaries of two distinguished triangles

Let `A ⟶ B ⟶ K ⟶ A[1]` and `P ⟶ L ⟶ R ⟶ P[1]` be distinguished triangles, and let
`a' : A ⟶ L`, `a : B ⟶ R` be compatible with the first maps. If `Hom(A[1], P[1]) = 0`, then the
unique `c : K ⟶ P[1]` with `g ≫ c = a ≫ δ` satisfies `c ≫ ε[1] = -(h ≫ a'[1])`
(`CategoryTheory.Pretriangulated.comp_shift_map_eq_neg_of_distTriang`).

Applied to the open–closed triangle `j_! j^* Λ ⟶ Λ ⟶ i_* i^* Λ ⟶` and the supported
localization triangle `Ri_! Ri^! L ⟶ L ⟶ Rj_* j^* L ⟶`, this computes the boundary of the
latter on a class `Λ ⟶ Rj_* j^* L` in terms of the extension class of the former.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory.Pretriangulated

variable {C : Type*} [Category C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `A ⟶ B ⟶ K ⟶ A[1]` and `P ⟶ L ⟶ R ⟶ P[1]` be distinguished triangles and
`a' : A ⟶ L`, `a : B ⟶ R` with `f ≫ a = a' ≫ η`. If `Hom(A[1], P[1])` is trivial, any
`c : K ⟶ P[1]` with `g ≫ c = a ≫ δ` satisfies `c ≫ ε[1] = -(h ≫ a'[1])`. -/
theorem comp_shift_map_eq_neg_of_distTriang {A B K P L R : C} {f : A ⟶ B} {g : B ⟶ K}
    {h : K ⟶ A⟦(1 : ℤ)⟧} (hT : Triangle.mk f g h ∈ distTriang C) {ε : P ⟶ L} {η : L ⟶ R}
    {δ : R ⟶ P⟦(1 : ℤ)⟧} (hS : Triangle.mk ε η δ ∈ distTriang C) (a' : A ⟶ L) (a : B ⟶ R)
    (ha : f ≫ a = a' ≫ η) (hA : ∀ k : A⟦(1 : ℤ)⟧ ⟶ P⟦(1 : ℤ)⟧, k = 0) (c : K ⟶ P⟦(1 : ℤ)⟧)
    (hc : g ≫ c = a ≫ δ) :
    c ≫ ε⟦(1 : ℤ)⟧' = -(h ≫ a'⟦(1 : ℤ)⟧') := by
  obtain ⟨c', hc'₁, hc'₂⟩ : ∃ c' : K ⟶ P⟦(1 : ℤ)⟧,
      g ≫ c' = a ≫ δ ∧ h ≫ a'⟦(1 : ℤ)⟧' = c' ≫ (-ε⟦(1 : ℤ)⟧') :=
    complete_distinguished_triangle_morphism _ _ hT (rot_of_distTriang _ hS) a' a ha
  obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ hT (c - c') (by
    dsimp
    rw [Preadditive.comp_sub, hc, hc'₁, sub_self])
  rw [hA k, comp_zero, sub_eq_zero] at hk
  rw [hk, hc'₂, Preadditive.comp_neg, neg_neg]

end CategoryTheory.Pretriangulated
