/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import WeilConjectures.Mathlib.CategoryTheory.Conj

/-!
# Scalar endomorphisms in linear categories

In an `R`-linear category, we record how scalar endomorphisms `r • 𝟙` behave:

- `CategoryTheory.Linear.comp_algebraMap_asHom`: composing with the image of `c` in `End Z` is
  multiplying by `c`;
- `CategoryTheory.Iso.conjRingEquiv_mapEndRingHom_asHom`: a linear functor followed by a
  conjugation sends the scalar `r` to the scalar `r`;
- `CategoryTheory.Functor.map_comp_eq_smul_of_iso`: a functor isomorphic to `F ⋙ S`, with `S`
  linear and `F` sending `x` to the scalar `r`, also sends `x` to the scalar `r`.
-/

@[expose] public section

namespace CategoryTheory

/-- Composing with the image of the scalar `c` in `End Z` is multiplying by `c`. -/
lemma Linear.comp_algebraMap_asHom {R : Type*} [CommRing R] {C : Type*} [Category* C]
    [Preadditive C] [Linear R C] (c : R) {Y Z : C} (φ : Y ⟶ Z) :
    φ ≫ (algebraMap R (End Z) c).asHom = c • φ := by
  rw [Algebra.algebraMap_eq_smul_one, End.smul_asHom, End.one_asHom, Linear.comp_smul,
    Category.comp_id]

/-- A linear functor followed by a conjugation sends the scalar `r` to the scalar `r`. -/
lemma Iso.conjRingEquiv_mapEndRingHom_asHom {R : Type*} [Ring R] {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] [Linear R C] [Linear R D] (F : C ⥤ D)
    [F.Additive] [F.Linear R] {X : C} {Y : D} (α : F.obj X ≅ Y) {x : End X} {r : R}
    (hx : x.asHom = r • 𝟙 X) : (α.conjRingEquiv (F.mapEndRingHom X x)).asHom = r • 𝟙 Y := by
  rw [Iso.conjRingEquiv_apply]
  change α.inv ≫ F.map x.asHom ≫ α.hom = _
  rw [hx, Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Iso.inv_hom_id]

/-- If `P ≅ F ⋙ S` with `S` linear and `F` sends `x` to the scalar `r`, then so does `P`. -/
lemma Functor.map_comp_eq_smul_of_iso {R : Type*} [Ring R] {C A D : Type*} [Category* C]
    [Category* A] [Category* D] [Preadditive A] [Preadditive D] [CategoryTheory.Linear R A]
    [CategoryTheory.Linear R D]
    {P : C ⥤ D} {F : C ⥤ A} {S : A ⥤ D} [S.Additive] [S.Linear R] (ψ : P ≅ F ⋙ S) {X : C}
    (x : X ⟶ X) (r : R) (hx : F.map x = r • 𝟙 _) {Y : D} (φ : P.obj X ⟶ Y) :
    P.map x ≫ φ = r • φ := by
  have h₁ : P.map x = ψ.hom.app X ≫ (F ⋙ S).map x ≫ ψ.inv.app X := by
    rw [← NatTrans.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  have h₂ : (F ⋙ S).map x = r • 𝟙 ((F ⋙ S).obj X) := by
    rw [Functor.comp_map, hx, Functor.map_smul, CategoryTheory.Functor.map_id]
    rfl
  rw [h₁, h₂, Linear.smul_comp, Category.id_comp, Linear.comp_smul, Linear.smul_comp,
    Iso.hom_inv_id_app, Category.id_comp]

end CategoryTheory
