/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Whiskering

/-!
# Natural transformations into a composite, transported along an equality

Given natural transformations `p₁ : F₁ ⟶ G₁ ⋙ F₁` and `p₂ : F₂ ⟶ G₂ ⋙ F₂`, an equality
`G₁ = G₂` and an isomorphism `F₁ ≅ F₂` relating them, we read the relation off on components
(`CategoryTheory.NatTrans.app_comp_map_eqToHom_comp_of_eq`).
-/

@[expose] public section

namespace CategoryTheory

/-- Components of natural transformations `p₁ : F₁ ⟶ G₁ ⋙ F₁` and `p₂ : F₂ ⟶ G₂ ⋙ F₂` related by
an equality `G₁ = G₂` and an isomorphism `F₁ ≅ F₂`, followed by a morphism `w : G₂ K ⟶ N`. -/
lemma NatTrans.app_comp_map_eqToHom_comp_of_eq {C D : Type*} [Category* C] [Category* D]
    {F₁ F₂ : C ⥤ D} {G₁ G₂ : C ⥤ C} (p₁ : F₁ ⟶ G₁ ⋙ F₁) (p₂ : F₂ ⟶ G₂ ⋙ F₂)
    (eG : G₁ = G₂) (c : F₁ ≅ F₂)
    (h : p₁ ≫ Functor.whiskerRight (eqToHom eG) F₁ ≫ Functor.whiskerLeft G₂ c.hom = c.hom ≫ p₂)
    (K : C) {N : C} (w : G₂.obj K ⟶ N) :
    p₁.app K ≫ F₁.map (eqToHom (by rw [eG]) ≫ w) ≫ c.hom.app N =
      c.hom.app K ≫ p₂.app K ≫ F₂.map w := by
  subst eG
  have e := NatTrans.congr_app h K
  simp only [eqToHom_refl, Functor.whiskerRight_id', Category.id_comp, NatTrans.comp_app,
    Functor.whiskerLeft_app] at e
  simp only [eqToHom_refl, Category.id_comp]
  rw [c.hom.naturality w, reassoc_of% e]

end CategoryTheory
