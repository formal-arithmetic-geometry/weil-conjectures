/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.NatIso

/-!
# Representing pairs after an endomorphism of the target

Let `L : C ⥤ D` be a functor, `P : C`, `T : D` and `ε : L P ⟶ T`. Call `(P, ε)` a representing
pair if `g ↦ L g ≫ ε` is a bijection `Hom(X, P) ≃ Hom(L X, T)` for all `X`.

Suppose that `ε` intertwines an endomorphism `γ` of `P` with an endomorphism `c` of `T`:
`L γ ≫ ε = ε ≫ c`. If `(P, ε ≫ c)` is a representing pair, then `γ` is an isomorphism
(`CategoryTheory.Functor.isIso_of_bijective_map_comp_comp`), and `(P, ε)` is a representing pair
too (`CategoryTheory.Functor.bijective_map_comp_of_bijective_map_comp_comp`). No invertibility of
`c` is needed.

This applies to trace counits `ε_t` of traces `t`: if `t₀ = t ≫ c` for an endomorphism `c` of the
unit and `ε_{t₀}` is the counit of an adjunction, then so is `ε_t` up to an automorphism.
-/

@[expose] public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (L : C ⥤ D) {P : C} {T : D}
  (ε : L.obj P ⟶ T) (γ : P ⟶ P) (c : T ⟶ T)

/-- If `L γ ≫ ε = ε ≫ c` and `g ↦ L g ≫ ε ≫ c` is bijective on endomorphisms of `P`, then `γ` is
an isomorphism. -/
theorem isIso_of_bijective_map_comp_comp (h : L.map γ ≫ ε = ε ≫ c)
    (hb : Function.Bijective fun g : P ⟶ P ↦ L.map g ≫ ε ≫ c) : IsIso γ := by
  obtain ⟨β, hβ⟩ := hb.2 ε
  dsimp only at hβ
  refine ⟨β, hb.1 ?_, hb.1 ?_⟩
  · dsimp only
    rw [L.map_comp, Category.assoc, hβ, h, L.map_id, Category.id_comp]
  · dsimp only
    rw [L.map_comp, Category.assoc, reassoc_of% h, reassoc_of% hβ, L.map_id, Category.id_comp]

/-- **Representing pairs after an endomorphism of the target.** If `L γ ≫ ε = ε ≫ c` and
`g ↦ L g ≫ ε ≫ c` is bijective on `Hom(P, P)` and on `Hom(X, P)`, then so is `g ↦ L g ≫ ε` on
`Hom(X, P)`. -/
theorem bijective_map_comp_of_bijective_map_comp_comp (h : L.map γ ≫ ε = ε ≫ c)
    (hP : Function.Bijective fun g : P ⟶ P ↦ L.map g ≫ ε ≫ c) {X : C}
    (hX : Function.Bijective fun g : X ⟶ P ↦ L.map g ≫ ε ≫ c) :
    Function.Bijective fun g : X ⟶ P ↦ L.map g ≫ ε := by
  have := L.isIso_of_bijective_map_comp_comp ε γ c h hP
  have key : (fun g : X ⟶ P ↦ L.map g ≫ ε ≫ c) =
      (fun g : X ⟶ P ↦ L.map g ≫ ε) ∘ (asIso γ).homToEquiv := by
    ext g
    simp [h]
  rw [← Function.Bijective.of_comp_iff _ (asIso γ).homToEquiv.bijective, ← key]
  exact hX

/-- Representing pairs are transported along a functor `J` isomorphic to the identity: if
`γ ↦ L γ ≫ R` is bijective on `Hom(J N, Y)`, then `β ↦ L (J β ≫ a) ≫ R` is bijective on
`Hom(N, X)` for any isomorphism `a : J X ⟶ Y`. -/
theorem bijective_map_comp_of_isoId {C' : Type*} [Category* C'] (L : C' ⥤ D) (J : C' ⥤ C')
    (ι : J ≅ 𝟭 C') {X Y N : C'} (a : J.obj X ⟶ Y) [IsIso a] {T : D} (R : L.obj Y ⟶ T)
    (h : Function.Bijective fun γ : J.obj N ⟶ Y ↦ L.map γ ≫ R) :
    Function.Bijective fun β : N ⟶ X ↦ L.map (J.map β ≫ a) ≫ R := by
  have key : (fun β : N ⟶ X ↦ L.map (J.map β ≫ a) ≫ R) =
      (fun γ : J.obj N ⟶ Y ↦ L.map γ ≫ R) ∘
        (Iso.homCongr (ι.app N).symm (asIso (ι.inv.app X ≫ a))) := by
    ext β
    have := ι.hom.naturality β
    dsimp at this
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.app_hom, asIso_hom]
    rw [← reassoc_of% this, Iso.hom_inv_id_app_assoc]
  rw [key]
  exact h.comp (Equiv.bijective _)

end CategoryTheory.Functor
