/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Conjugates of exchange maps between composite adjunctions

Let `U₁ ⊣ L₁`, `S₁ ⊣ R₁`, `U₂ ⊣ L₂`, `S₂ ⊣ R₂` be adjunctions together with identifications
`I₁ : S₁ ≅ L₁` and `I₂ : S₂ ≅ L₂`, the abstract shape of `Lf^* ⊣ Rf_*`, `Rf_! ⊣ Rf^!` and
`Rf_! ≅ Rf_*` for proper morphisms. If the adjunct of an exchange map `e : S₂ ⋙ U₂ ⟶ U₁ ⋙ S₁` under
`U₂ ⊣ L₂` is `S₂ (η₁) ≫ S₂ (I₁⁻¹) ≫ I₂`, then the conjugate `R₁ ⋙ L₁ ⟶ L₂ ⋙ R₂` of `e` is
`L₁ R₁ ≅ S₁ R₁ ⟶ 𝟭 ⟶ R₂ S₂ ≅ R₂ L₂`
(`CategoryTheory.conjugateEquiv_comp_app_of_unit_comp_map`). This is the shape of dual base
change along a square of isomorphisms.
-/

@[expose] public section

namespace CategoryTheory

variable {C₁ C₂ C₃ : Type*} [Category C₁] [Category C₂] [Category C₃]

/-- If the adjunct of `e : S₂ ⋙ U₂ ⟶ U₁ ⋙ S₁` under `U₂ ⊣ L₂` is `S₂ (η₁) ≫ S₂ (I₁⁻¹) ≫ I₂`, the
conjugate of `e` along `U₁ ⋙ S₁ ⊣ R₁ ⋙ L₁` and `S₂ ⋙ U₂ ⊣ L₂ ⋙ R₂` is
`L₁ R₁ ≅ S₁ R₁ ⟶ 𝟭 ⟶ R₂ S₂ ≅ R₂ L₂`. -/
lemma conjugateEquiv_comp_app_of_unit_comp_map {U₁ : C₂ ⥤ C₁} {L₁ S₁ : C₁ ⥤ C₂}
    {R₁ : C₂ ⥤ C₁} {U₂ : C₃ ⥤ C₂} {L₂ S₂ : C₂ ⥤ C₃} {R₂ : C₃ ⥤ C₂} (a₁ : U₁ ⊣ L₁)
    (b₁ : S₁ ⊣ R₁) (a₂ : U₂ ⊣ L₂) (b₂ : S₂ ⊣ R₂) (I₁ : S₁ ≅ L₁) (I₂ : S₂ ≅ L₂)
    (e : S₂ ⋙ U₂ ⟶ U₁ ⋙ S₁)
    (he : ∀ X, a₂.unit.app (S₂.obj X) ≫ L₂.map (e.app X) =
      S₂.map (a₁.unit.app X) ≫ S₂.map (I₁.inv.app (U₁.obj X)) ≫ I₂.hom.app (S₁.obj (U₁.obj X)))
    (N : C₂) :
    (conjugateEquiv (a₁.comp b₁) (b₂.comp a₂) e).app N =
      I₁.inv.app (R₁.obj N) ≫ b₁.counit.app N ≫ b₂.unit.app N ≫ R₂.map (I₂.hom.app N) := by
  rw [conjugateEquiv_apply_app, Adjunction.comp_unit_app, Adjunction.comp_counit_app]
  simp only [Functor.comp_obj, Functor.comp_map, Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc, he]
  simp only [Category.assoc, ← Functor.map_comp]
  have key : a₁.unit.app (L₁.obj (R₁.obj N)) ≫ I₁.inv.app (U₁.obj (L₁.obj (R₁.obj N))) ≫
      S₁.map (a₁.counit.app (R₁.obj N)) = I₁.inv.app (R₁.obj N) := by
    rw [← I₁.inv.naturality, Adjunction.right_triangle_components_assoc]
    rfl
  rw [← I₂.hom.naturality]
  simp only [← Functor.map_comp_assoc]
  rw [reassoc_of% key, Functor.map_comp, ← Functor.comp_map, ← b₂.unit.naturality_assoc]
  simp only [Functor.id_map, Category.assoc]

end CategoryTheory
