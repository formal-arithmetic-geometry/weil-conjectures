/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Functor.Category

/-! # Heterogeneous congruence for functors and natural transformations

Congruence lemmas for functors, natural transformations and isomorphisms between categories that
are equal but not syntactically identical, for instance because their instance arguments are
presented differently.
-/

@[expose] public section
set_option autoImplicit false

namespace CategoryTheory

universe u₁ v₁ u₂ v₂ u₃ v₃

variable {C C' : Type u₁} {D D' : Type u₂} [iC : Category.{v₁} C] [iC' : Category.{v₁} C']
  [iD : Category.{v₂} D] [iD' : Category.{v₂} D']

/-- Identified functors between identified categories send identified objects to identified
objects. -/
theorem Functor.obj_heq_of_heq (hC : C = C') (hD : D = D') (hiC : HEq iC iC')
    (hiD : HEq iD iD') {F : C ⥤ D} {F' : C' ⥤ D'} (hF : HEq F F') {A : C} {A' : C'}
    (hA : HEq A A') : HEq (F.obj A) (F'.obj A') := by
  subst hC hD
  cases hiC; cases hiD; cases hF; cases hA
  rfl

/-- Identified functors between identified categories send identified arrows to identified
arrows. -/
theorem Functor.map_heq_of_heq (hC : C = C') (hD : D = D') (hiC : HEq iC iC')
    (hiD : HEq iD iD') {F : C ⥤ D} {F' : C' ⥤ D'} (hF : HEq F F') {A B : C} (g : A ⟶ B)
    {A' B' : C'} (g' : A' ⟶ B') (hA : HEq A A') (hB : HEq B B') (hg : HEq g g') :
    HEq (F.map g) (F'.map g') := by
  subst hC hD
  cases hiC; cases hiD; cases hF; cases hA; cases hB; cases hg
  rfl

/-- Identified natural transformations between identified functors have identified components
at identified objects. -/
theorem NatTrans.app_heq_of_heq (hC : C = C') (hD : D = D') (hiC : HEq iC iC')
    (hiD : HEq iD iD') {F G : C ⥤ D} {F' G' : C' ⥤ D'} (hF : HEq F F') (hG : HEq G G')
    (α : F ⟶ G) (α' : F' ⟶ G') (hα : HEq α α') {A : C} {A' : C'} (hA : HEq A A') :
    HEq (α.app A) (α'.app A') := by
  subst hC hD
  cases hiC; cases hiD; cases hF; cases hG; cases hα; cases hA
  rfl

/-- Identified isomorphisms between identified functors have identified underlying natural
transformations. -/
theorem Iso.hom_heq_of_heq (hC : C = C') (hD : D = D') (hiC : HEq iC iC') (hiD : HEq iD iD')
    {F G : C ⥤ D} {F' G' : C' ⥤ D'} (hF : HEq F F') (hG : HEq G G') (e : F ≅ G)
    (e' : F' ≅ G') (he : HEq e e') : HEq e.hom e'.hom := by
  subst hC hD
  cases hiC; cases hiD; cases hF; cases hG; cases he
  rfl

/-- Composites of identified functors between identified categories are identified. -/
theorem Functor.comp_heq_of_heq {E E' : Type u₃} [iE : Category.{v₃} E]
    [iE' : Category.{v₃} E'] (hC : C = C') (hD : D = D') (hE : E = E') (hiC : HEq iC iC')
    (hiD : HEq iD iD') (hiE : HEq iE iE') {F : C ⥤ D} {F' : C' ⥤ D'} {G : D ⥤ E}
    {G' : D' ⥤ E'} (hF : HEq F F') (hG : HEq G G') : HEq (F ⋙ G) (F' ⋙ G') := by
  subst hC hD hE
  cases hiC; cases hiD; cases hiE; cases hF; cases hG
  rfl

end CategoryTheory
