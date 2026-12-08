/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Closed.Basic

/-!
# Transposes followed by the functoriality of the internal hom

For a monoidal closed category, the transpose `curry' f : 𝟙 ⟶ [A, B]` of `f : A ⟶ B`, followed
by the functoriality of the internal hom `internalHom : Cᵒᵖ ⥤ C ⥤ C` in either variable, is the
transpose of the corresponding composite
(`CategoryTheory.MonoidalClosed.curry'_comp_internalHom_map_app`,
`CategoryTheory.MonoidalClosed.curry'_comp_internalHom_obj_map`), and similarly along
isomorphisms in both variables (`CategoryTheory.MonoidalClosed.curry'_comp_internalHom_mapIso`).
-/

@[expose] public section

namespace CategoryTheory.MonoidalClosed

open MonoidalCategory Opposite

variable {C : Type*} [Category C] [MonoidalCategory C] [MonoidalClosed C]

/-- The transpose of `f : A ⟶ B` followed by the precomposition with `g : A' ⟶ A` is the transpose
of `g ≫ f`. -/
@[reassoc]
lemma curry'_comp_internalHom_map_app {A A' B : C} (f : A ⟶ B) (g : A' ⟶ A) :
    curry' f ≫ (internalHom.map g.op).app B = curry' (g ≫ f) := by
  rw [internalHom_map, Quiver.Hom.unop_op, curry', curry_pre_app, curry',
    ← rightUnitor_naturality_assoc]

/-- The transpose of `f : A ⟶ B` followed by the postcomposition with `g : B ⟶ B'` is the
transpose of `f ≫ g`. -/
@[reassoc]
lemma curry'_comp_internalHom_obj_map {A B B' : C} (f : A ⟶ B) (g : B ⟶ B') :
    curry' f ≫ (internalHom.obj (op A)).map g = curry' (f ≫ g) :=
  curry'_ihom_map f g

/-- The transpose of `f : A₀ ⟶ B₀`, followed by the functoriality of the internal hom in both
variables along isomorphisms `A₁ ≅ A₀`, `B₀ ≅ B₁`, `A₁ ≅ A₂` and `B₁ ≅ B₂`, is the transpose of
the transported morphism `A₂ ⟶ B₂`, written through the adjunction `A₂ ⊗ - ⊣ [A₂, -]`. -/
lemma curry'_comp_internalHom_mapIso {A₀ A₁ A₂ B₀ B₁ B₂ Z : C} (f : A₀ ⟶ B₀) (e₁ : A₁ ≅ A₀)
    (e₂ : B₀ ≅ B₁) (e₃ : A₁ ≅ A₂) (e₄ : B₁ ≅ B₂) (t : (internalHom.obj (op A₂)).obj B₂ ⟶ Z)
    (k : A₂ ⟶ B₂) (hk : e₃.inv ≫ e₁.hom ≫ f ≫ e₂.hom ≫ e₄.hom = k) :
    curry' f ≫ ((internalHom.mapIso e₁.op).app B₀).hom ≫
      ((internalHom.obj (op A₁)).mapIso e₂).hom ≫
      ((internalHom.mapIso e₃.symm.op).app B₁).hom ≫
      ((internalHom.obj (op A₂)).mapIso e₄).hom ≫ t =
    (internalHomAdjunction₂.adj A₂).homEquiv _ _ ((ρ_ A₂).hom ≫ k) ≫ t := by
  subst hk
  rw [Iso.app_hom, Functor.mapIso_hom, Iso.op_hom, curry'_comp_internalHom_map_app_assoc,
    Functor.mapIso_hom, curry'_comp_internalHom_obj_map_assoc, Iso.app_hom, Functor.mapIso_hom,
    Iso.op_hom, Iso.symm_hom, curry'_comp_internalHom_map_app_assoc, Functor.mapIso_hom,
    curry'_comp_internalHom_obj_map_assoc]
  simp only [Category.assoc]
  rfl

end CategoryTheory.MonoidalClosed
