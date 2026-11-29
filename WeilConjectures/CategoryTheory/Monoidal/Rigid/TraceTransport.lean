/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.EndTensorUnit
public import WeilConjectures.Mathlib.CategoryTheory.Monoidal.Rigid.Braided

/-!
# Transporting traces along a comparison of braided functors

Let `F₁ : C ⥤ X` and `F₂ : D ⥤ X` be braided monoidal functors and `P : C ⥤ D` a functor, with
a natural transformation `τ : P ⋙ F₂ ⟶ F₁`. If an isomorphism `P N ≅ M` intertwines `P f` with
`g`, and `τ` is invertible at `N`, then the images of the traces of `f` and of `g` in the
endomorphisms of the unit of `X` agree (`CategoryTheory.MonoidalCategory.trace_transport`).
If moreover `P` carries an endomorphism `t` of the unit of `C` to an endomorphism `s` of the
unit of `D` up to an isomorphism `P 𝟙 ≅ 𝟙`, and `τ` is invertible at the unit, then `t` and `s`
have the same image (`CategoryTheory.MonoidalCategory.unit_transport`); this rests on the fact
that conjugating an endomorphism of an object `Z ≅ 𝟙` into `End 𝟙` does not depend on the
isomorphism, the endomorphisms of the unit commuting with each other
(`CategoryTheory.MonoidalCategory.inv_comp_comp_hom_eq_of_tensorUnit`).
-/

@[expose] public section

namespace CategoryTheory.MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

section Unit

variable {X : Type*} [Category X] [MonoidalCategory X]

/-- Transporting an endomorphism of an object isomorphic to the unit to an endomorphism of the
unit does not depend on the isomorphism, since the endomorphisms of the unit commute. -/
lemma inv_comp_comp_hom_eq_of_tensorUnit {Z : X} (u v : Z ≅ 𝟙_ X) (s : Z ⟶ Z) :
    u.inv ≫ s ≫ u.hom = v.inv ≫ s ≫ v.hom := by
  have h := tensorUnit_endo_comm (u.inv ≫ s ≫ u.hom) (u.inv ≫ v.hom)
  calc u.inv ≫ s ≫ u.hom = (v.inv ≫ u.hom) ≫ ((u.inv ≫ v.hom) ≫ (u.inv ≫ s ≫ u.hom)) := by
        simp
    _ = (v.inv ≫ u.hom) ≫ ((u.inv ≫ s ≫ u.hom) ≫ (u.inv ≫ v.hom)) := by rw [h]
    _ = v.inv ≫ s ≫ v.hom := by simp

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]
  (F₁ : C ⥤ X) (F₂ : D ⥤ X) [F₁.Monoidal] [F₂.Monoidal] (P : C ⥤ D) (τ : P ⋙ F₂ ⟶ F₁)

/-- If `τ : P ⋙ F₂ ⟶ F₁` is invertible at the unit and `P` carries the endomorphism `t` of the
unit of `C` to the endomorphism `s` of the unit of `D`, up to an isomorphism `P 𝟙 ≅ 𝟙`, then the
monoidal functors `F₁` and `F₂` send `t` and `s` to the same endomorphism of the unit of `X`. -/
lemma unit_transport [IsIso (τ.app (𝟙_ C))] (t : 𝟙_ C ⟶ 𝟙_ C) (s : 𝟙_ D ⟶ 𝟙_ D)
    (γ : P.obj (𝟙_ C) ≅ 𝟙_ D) (hγ : P.map t ≫ γ.hom = γ.hom ≫ s) :
    ε F₁ ≫ F₁.map t ≫ η F₁ = ε F₂ ≫ F₂.map s ≫ η F₂ := by
  let v : F₂.obj (𝟙_ D) ≅ 𝟙_ X :=
    F₂.mapIso γ.symm ≪≫ asIso (τ.app (𝟙_ C)) ≪≫ (Functor.Monoidal.εIso F₁).symm
  have hs : F₂.map s = F₂.map γ.inv ≫ F₂.map (P.map t) ≫ F₂.map γ.hom := by
    rw [← F₂.map_comp, ← F₂.map_comp, hγ, Iso.inv_hom_id_assoc]
  have hτ := τ.naturality t
  dsimp only [Functor.comp_map] at hτ
  have h₁ : ε F₁ ≫ F₁.map t ≫ η F₁ = v.inv ≫ F₂.map s ≫ v.hom := by
    simp only [v, hs, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
      Functor.mapIso_inv, Functor.mapIso_hom, asIso_inv, asIso_hom, Functor.Monoidal.εIso_hom,
      Functor.Monoidal.εIso_inv, Category.assoc, ← F₂.map_comp_assoc, Iso.hom_inv_id,
      F₂.map_id, Category.id_comp]
    rw [Iso.hom_inv_id_assoc, reassoc_of% hτ, IsIso.inv_hom_id_assoc]
  rw [h₁, inv_comp_comp_hom_eq_of_tensorUnit v (Functor.Monoidal.εIso F₂).symm]
  rfl

end Unit

section Trace

variable {C D X : Type*} [Category C] [Category D] [Category X] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory X] [BraidedCategory C] [BraidedCategory D]
  [BraidedCategory X] (F₁ : C ⥤ X) (F₂ : D ⥤ X) [F₁.Braided] [F₂.Braided] (P : C ⥤ D)
  (τ : P ⋙ F₂ ⟶ F₁)

/-- **Transport of traces**: if an isomorphism `e : P N ≅ M` intertwines `P f` with `g` and
`τ : P ⋙ F₂ ⟶ F₁` is invertible at `N`, then the braided functors `F₂` and `F₁` send the traces
of `g` and of `f` to the same endomorphism of the unit of `X`. -/
lemma trace_transport {N : C} [HasRightDual N] {M : D} [HasRightDual M] [IsIso (τ.app N)]
    (f : N ⟶ N) (g : M ⟶ M) (e : P.obj N ≅ M) (h : P.map f ≫ e.hom = e.hom ≫ g) :
    ε F₂ ≫ F₂.map (trace g) ≫ η F₂ = ε F₁ ≫ F₁.map (trace f) ≫ η F₁ := by
  let : HasRightDual (F₁.obj N) := @HasRightDual.mk _ _ _ _ (F₁.obj Nᘁ) (ExactPairing.map F₁ N Nᘁ)
  let : HasRightDual (F₂.obj M) := @HasRightDual.mk _ _ _ _ (F₂.obj Mᘁ) (ExactPairing.map F₂ M Mᘁ)
  rw [← F₁.map_trace f, ← F₂.map_trace g]
  refine trace_eq_of_iso (F₂.mapIso e.symm ≪≫ asIso (τ.app N)) _ _ ?_
  have hτ := τ.naturality f
  dsimp only [Functor.comp_map] at hτ
  have hg : g ≫ e.inv = e.inv ≫ P.map f := by
    rw [← cancel_epi e.hom, ← reassoc_of% h, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom, asIso_hom, ← F₂.map_comp_assoc,
    hg, F₂.map_comp, Category.assoc, hτ]

end Trace

end CategoryTheory.MonoidalCategory
