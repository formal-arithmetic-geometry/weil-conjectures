/-
Copyright (c) 2026 The Weil Conjectures contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.EqToHom
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Transport of comparison maps along equalities of functors

For an equality `h : F = G` of functors, the comparison maps of `F` and `G` (the unit and tensor
comparisons of oplax monoidal functors, the components of natural isomorphisms built from them)
agree up to `eqToHom`. These statements are useful when `F` and `G` are definitionally but not
syntactically equal, and checking their definitional equality after applying them to objects is
expensive: the equality `h` is then proved by `rfl` at the level of the functors.
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory Functor.OplaxMonoidal

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- Transport of the components of a natural isomorphism along equalities of its source and
target functors. -/
lemma Iso.hom_app_eq_eqToHom_comp_of_heq {A₁ B₁ A₂ B₂ : C ⥤ D} (e₁ : A₁ ≅ B₁) (e₂ : A₂ ≅ B₂)
    (hA : A₁ = A₂) (hB : B₁ = B₂) (he : HEq e₁ e₂) (X : C) :
    e₁.hom.app X = eqToHom (by rw [hA]) ≫ e₂.hom.app X ≫ eqToHom (by rw [hB]) := by
  subst hA hB
  cases eq_of_heq he
  simp

/-- The tensor product of two `eqToHom`s is an `eqToHom`. -/
lemma MonoidalCategory.eqToHom_tensorHom_eqToHom [MonoidalCategory C] {X X' Y Y' : C}
    (h : X = X') (h' : Y = Y') :
    eqToHom h ⊗ₘ eqToHom h' = eqToHom (by rw [h, h']) := by
  subst h h'
  simp

variable [MonoidalCategory C] [MonoidalCategory D]

/-- Transport of the unit comparison along an equality of oplax monoidal functors. -/
lemma Functor.OplaxMonoidal.η_eq_eqToHom_comp_of_eq {F G : C ⥤ D} [iF : F.OplaxMonoidal]
    [iG : G.OplaxMonoidal] (h : F = G) (hm : h ▸ iF = iG) :
    η F = eqToHom (by rw [h]) ≫ η G := by
  subst h hm
  simp

/-- Transport of the tensor comparison along an equality of oplax monoidal functors. -/
lemma Functor.OplaxMonoidal.δ_eq_eqToHom_comp_of_eq {F G : C ⥤ D} [iF : F.OplaxMonoidal]
    [iG : G.OplaxMonoidal] (h : F = G) (hm : h ▸ iF = iG) (X Y : C) :
    δ F X Y = eqToHom (by rw [h]) ≫ δ G X Y ≫ eqToHom (by rw [h]) := by
  subst h hm
  simp

end CategoryTheory
