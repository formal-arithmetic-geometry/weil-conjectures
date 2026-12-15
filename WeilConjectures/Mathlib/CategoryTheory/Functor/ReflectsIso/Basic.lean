/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.MorphismProperty.Basic

/-! # Functors reflecting isomorphisms detect arrows isomorphic to isomorphisms -/

@[expose] public section

namespace CategoryTheory

/-- A functor reflecting isomorphisms detects an arrow whose image is isomorphic, as an arrow,
to an isomorphism. -/
theorem isIso_of_reflected_arrowIso {C D : Type*} [Category* C] [Category* D]
    (F : C ⥤ D) [F.ReflectsIsomorphisms]
    {A B : C} (f : A ⟶ B) {A' B' : D} {g : A' ⟶ B'}
    (e : Nonempty (Arrow.mk (F.map f) ≅ Arrow.mk g)) (hg : IsIso g) : IsIso f := by
  have hm : IsIso (F.map f) :=
    ((MorphismProperty.isomorphisms D).arrow_mk_iso_iff e.some).mpr hg
  exact isIso_of_reflects_iso f F

end CategoryTheory
