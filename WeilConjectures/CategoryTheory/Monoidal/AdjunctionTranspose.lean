/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Transposes under a monoidal adjunction

For a monoidal adjunction `F ⊣ G` (`F` oplax monoidal, `G` lax monoidal), the transpose of the
tensor product of two morphisms `fᵢ : Xᵢ ⟶ G Yᵢ`, followed by the tensor map of `G`, is the
comonoidal map `δ` of `F` followed by the tensor product of the transposes
(`CategoryTheory.Adjunction.map_tensorHom_μ_comp_counit_app_tensor`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.OplaxMonoidal] [G.LaxMonoidal] [adj.IsMonoidal]

/-- The transpose of `(f₁ ⊗ f₂) ≫ μ G` under a monoidal adjunction is `δ F` followed by the
tensor product of the transposes of `f₁` and `f₂`. -/
@[reassoc]
lemma map_tensorHom_μ_comp_counit_app_tensor {X₁ X₂ : C} {Y₁ Y₂ : D} (f₁ : X₁ ⟶ G.obj Y₁)
    (f₂ : X₂ ⟶ G.obj Y₂) :
    F.map ((f₁ ⊗ₘ f₂) ≫ μ G Y₁ Y₂) ≫ adj.counit.app (Y₁ ⊗ Y₂) =
      δ F X₁ X₂ ≫ ((F.map f₁ ≫ adj.counit.app Y₁) ⊗ₘ (F.map f₂ ≫ adj.counit.app Y₂)) := by
  rw [F.map_comp, Category.assoc, map_μ_comp_counit_app_tensor, ← δ_natural_assoc,
    tensorHom_comp_tensorHom]

end CategoryTheory.Adjunction
