/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Category.Basic

/-!
# Congruence of composition

`CategoryTheory.comp_congr`: equal morphisms have equal composites. Applied with `refine`, it
splits an equation of composites whose middle objects are only definitionally equal into
equations between the factors.
-/

@[expose] public section

namespace CategoryTheory

/-- Composites of equal morphisms are equal. -/
lemma comp_congr {C : Type*} [Category C] {X Y Z : C} {f f' : X ⟶ Y} {g g' : Y ⟶ Z}
    (hf : f = f') (hg : g = g') : f ≫ g = f' ≫ g' := by
  rw [hf, hg]

end CategoryTheory
