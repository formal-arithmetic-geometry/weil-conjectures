/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Whiskering

/-!
# Bifunctors: extensionality on essential images and currying of isomorphisms

## Main definitions

* `CategoryTheory.curriedIsoOfUncurried`: an isomorphism `uncurry T_C ⋙ N ≅ (N × N) ⋙ T_D` of
  bifunctors gives an isomorphism of the curried bifunctors.

## Main statements

* `CategoryTheory.NatTrans.ext_of_essSurj_prod`: a natural transformation of bifunctors
  `D × D ⥤ E` is determined by its components at pairs of objects in the image of an essentially
  surjective functor; `CategoryTheory.NatTrans.ext₂_of_essSurj` is the curried version.
-/

@[expose] public section

set_option autoImplicit false

namespace CategoryTheory

open _root_.CategoryTheory.Functor

namespace NatTrans

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- A natural transformation of bifunctors `D × D ⥤ E` is determined by its components at pairs
of objects in the image of an essentially surjective functor `G : C ⥤ D`. -/
theorem ext_of_essSurj_prod (G : C ⥤ D) [G.EssSurj] {F₁ F₂ : D × D ⥤ E}
    {α β : F₁ ⟶ F₂}
    (h : ∀ a b : C, α.app (G.obj a, G.obj b) = β.app (G.obj a, G.obj b)) : α = β := by
  ext ⟨x, y⟩
  let e : (G.obj (G.objPreimage x), G.obj (G.objPreimage y)) ≅ (x, y) :=
    Iso.prod (G.objObjPreimageIso x) (G.objObjPreimageIso y)
  rw [← cancel_epi (F₁.map e.hom), α.naturality, β.naturality, h]

/-- A natural transformation of curried bifunctors `D ⥤ D ⥤ E` is determined by its components
at pairs of objects in the image of an essentially surjective functor `G : C ⥤ D`. -/
theorem ext₂_of_essSurj (G : C ⥤ D) [G.EssSurj] {P Q : D ⥤ D ⥤ E} {f g : P ⟶ Q}
    (h : ∀ x y : C, (f.app (G.obj x)).app (G.obj y) = (g.app (G.obj x)).app (G.obj y)) :
    f = g := by
  have hu : uncurry.map f = uncurry.map g := ext_of_essSurj_prod G h
  ext a b
  exact NatTrans.congr_app hu (a, b)

end NatTrans

/-- Currying of an isomorphism of uncurried bifunctors precomposed by a functor on both sides. -/
def curriedIsoOfUncurried {C D : Type*} [Category* C] [Category* D]
    {T_C : C ⥤ C ⥤ C} {N : C ⥤ D} {T_D : D × D ⥤ D}
    (a : uncurry.obj T_C ⋙ N ≅ (N.prod N) ⋙ T_D) :
    (postcompose₂.obj N).obj T_C ≅
      (((whiskeringLeft₂ D).obj N).obj N).obj (curry.obj T_D) :=
  NatIso.ofComponents
    (fun x ↦ NatIso.ofComponents (fun y ↦ a.app (x, y))
      (fun {y y'} g ↦ by simpa using a.hom.naturality (Prod.mkHom (𝟙 x) g)))
    (fun {x x'} f ↦ by
      ext y
      simpa using a.hom.naturality (Prod.mkHom f (𝟙 y)))

@[simp]
lemma curriedIsoOfUncurried_hom_app_app {C D : Type*} [Category* C] [Category* D]
    {T_C : C ⥤ C ⥤ C} {N : C ⥤ D} {T_D : D × D ⥤ D}
    (a : uncurry.obj T_C ⋙ N ≅ (N.prod N) ⋙ T_D) (x y : C) :
    ((curriedIsoOfUncurried a).hom.app x).app y = a.hom.app (x, y) :=
  rfl

end CategoryTheory
