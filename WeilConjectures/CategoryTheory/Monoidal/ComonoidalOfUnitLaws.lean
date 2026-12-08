/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Comonoidality of an identification `G ≅ 𝟭` from the unit laws of a comultiplication

Let `G : C ⥤ C` be an oplax monoidal endofunctor of a monoidal category, with invertible
comonoidal structure, together with a natural isomorphism `ι : G ≅ 𝟭` and a natural transformation
`c : G ⟶ G ⋙ G` compatible with the comonoidal structures and satisfying the two unit laws
`c ≫ ι G = 𝟙` and `c ≫ G ι = 𝟙` (for instance the composition isomorphism
`L(𝟙 ≫ 𝟙)^* ≅ L(𝟙)^* ⋙ L(𝟙)^*` of derived pullbacks, with `ι : L(𝟙)^* ≅ 𝟭`). Then `ι` is
comonoidal (`CategoryTheory.Functor.OplaxMonoidal.δ_comp_tensorHom_of_unitLaws`).

Along an isomorphism `e : F ⋙ G ≅ 𝟭` compatible with the comonoidal structures, the image of a
morphism out of a tensor product is computed by `e`
(`CategoryTheory.Functor.LaxMonoidal.μ_map_map_comp_of_comonoidal`).

If `ι : G ≅ 𝟭` is comonoidal at `(𝟙_, 𝟙_)`, then the counit `η` of `G` is `ι` at the unit
(`CategoryTheory.Functor.OplaxMonoidal.η_eq_of_δ_comp_tensorHom`).

## Implementation details

Writing `D = δ ≫ (ι ⊗ ι)`, the compatibility of `c` and the unit laws give
`D = c ≫ G D ≫ D`, and also `ι = c ≫ G ι ≫ ι`. For `w = ι⁻¹ ≫ D` this reads `w = w ≫ w`, so the
automorphism `w` is the identity.
-/

@[expose] public section

namespace CategoryTheory.Functor

open MonoidalCategory LaxMonoidal OplaxMonoidal

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- **Comonoidality from the unit laws.** For an oplax monoidal endofunctor `G` with invertible
comonoidal structure, a natural isomorphism `ι : G ≅ 𝟭` and a natural transformation
`c : G ⟶ G ⋙ G` compatible with the comonoidal structures and satisfying the unit laws
`c ≫ ι G = 𝟙` and `c ≫ G ι = 𝟙`, the isomorphism `ι` is comonoidal. -/
theorem OplaxMonoidal.δ_comp_tensorHom_of_unitLaws (G : C ⥤ C) [G.OplaxMonoidal]
    [∀ X Y, IsIso (δ G X Y)] (ι : G ≅ 𝟭 C) (c : G ⟶ G ⋙ G)
    (hl : ∀ X, c.app X ≫ ι.hom.app (G.obj X) = 𝟙 _)
    (hr : ∀ X, c.app X ≫ G.map (ι.hom.app X) = 𝟙 _)
    (hc : ∀ X Y, δ G X Y ≫ (c.app X ⊗ₘ c.app Y) =
      c.app (X ⊗ Y) ≫ G.map (δ G X Y) ≫ δ G (G.obj X) (G.obj Y)) (X Y : C) :
    δ G X Y ≫ (ι.hom.app X ⊗ₘ ι.hom.app Y) = ι.hom.app (X ⊗ Y) := by
  -- `D = c ≫ G D ≫ D`
  have hD : δ G X Y ≫ (ι.hom.app X ⊗ₘ ι.hom.app Y) =
      c.app (X ⊗ Y) ≫ G.map (δ G X Y ≫ (ι.hom.app X ⊗ₘ ι.hom.app Y)) ≫
        δ G X Y ≫ (ι.hom.app X ⊗ₘ ι.hom.app Y) := by
    have h₁ := hc X Y =≫ ((ι.hom.app (G.obj X) ⊗ₘ ι.hom.app (G.obj Y)) ≫
      (ι.hom.app X ⊗ₘ ι.hom.app Y))
    have hnX := ι.hom.naturality (ι.hom.app X)
    have hnY := ι.hom.naturality (ι.hom.app Y)
    simp only [Functor.id_map, Functor.id_obj] at hnX hnY
    have hδ := OplaxMonoidal.δ_natural G (ι.hom.app X) (ι.hom.app Y)
    simp only [Category.assoc, tensorHom_comp_tensorHom_assoc, hl, tensorHom_id,
      id_whiskerRight, Category.id_comp] at h₁
    refine h₁.trans ?_
    rw [tensorHom_comp_tensorHom, ← hnX, ← hnY, ← tensorHom_comp_tensorHom,
      reassoc_of% hδ, Functor.map_comp_assoc]
  -- `D = ι ≫ w` for an automorphism `w` with `w = w ≫ w`
  obtain ⟨w, hw⟩ : ∃ w, δ G X Y ≫ (ι.hom.app X ⊗ₘ ι.hom.app Y) = ι.hom.app (X ⊗ Y) ≫ w :=
    ⟨_, (Iso.hom_inv_id_app_assoc ι (X ⊗ Y) _).symm⟩
  have : IsIso w := by
    rw [← IsIso.inv_comp_eq] at hw
    rw [← hw]
    infer_instance
  have hn := ι.hom.naturality w
  simp only [Functor.id_map] at hn
  have hww : w = w ≫ w := by
    rw [← cancel_epi (ι.hom.app (X ⊗ Y)), ← hw]
    conv_lhs => rw [hD, hw, Functor.map_comp, Category.assoc, reassoc_of% (hr (X ⊗ Y)),
      reassoc_of% hn]
  rw [hw, (cancel_mono w).1 (hww.symm.trans (Category.id_comp w).symm), Category.comp_id]

/-- The image of a morphism `g : M ⊗ L ⟶ Z` under `G ⋙ F` for monoidal `F` and `G`, read through
a natural transformation `e : G ⋙ F ⟶ 𝟭` compatible with the comonoidal structures, is
`(e M ⊗ e L) ≫ g`. -/
lemma LaxMonoidal.μ_map_map_comp_of_comonoidal {P S : Type*} [Category P] [Category S]
    [MonoidalCategory P] [MonoidalCategory S] (F : P ⥤ S) [F.Monoidal] (G : S ⥤ P) [G.Monoidal]
    (e : ∀ X, F.obj (G.obj X) ⟶ X) {M L Z : S} (g : M ⊗ L ⟶ Z)
    (hnat : F.map (G.map g) ≫ e Z = e (M ⊗ L) ≫ g)
    (htens : F.map (δ G M L) ≫ δ F _ _ ≫ (e M ⊗ₘ e L) = e (M ⊗ L)) :
    μ F _ _ ≫ F.map (μ G M L) ≫ F.map (G.map g) ≫ e Z = (e M ⊗ₘ e L) ≫ g := by
  rw [hnat, ← htens]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Monoidal.μ_δ, Functor.map_id, Category.id_comp,
    Monoidal.μ_δ_assoc]

/-- For an oplax monoidal endofunctor `G` with invertible `δ` at `(𝟙_, 𝟙_)` and a natural
isomorphism `ι : G ≅ 𝟭` which is comonoidal at `(𝟙_, 𝟙_)`, the counit `η` of `G` is `ι` at the
unit. -/
lemma OplaxMonoidal.η_eq_of_δ_comp_tensorHom (G : C ⥤ C) [G.OplaxMonoidal]
    [IsIso (δ G (𝟙_ C) (𝟙_ C))] (ι : G ≅ 𝟭 C)
    (h : δ G (𝟙_ C) (𝟙_ C) ≫ (ι.hom.app (𝟙_ C) ⊗ₘ ι.hom.app (𝟙_ C)) =
      ι.hom.app (𝟙_ C ⊗ 𝟙_ C)) :
    η G = ι.hom.app (𝟙_ C) := by
  have hn := ι.hom.naturality (λ_ (𝟙_ C)).hom
  simp only [Functor.id_map] at hn
  rw [← left_unitality_hom G (𝟙_ C), ← h] at hn
  simp only [Category.assoc] at hn
  have h₁ := (cancel_epi (δ G (𝟙_ C) (𝟙_ C))).1 hn
  rw [MonoidalCategory.tensorHom_def, Category.assoc] at h₁
  simp only [Functor.id_obj, MonoidalCategory.leftUnitor_naturality] at h₁
  have h₂ : η G ▷ G.obj (𝟙_ C) = ι.hom.app (𝟙_ C) ▷ G.obj (𝟙_ C) := by
    apply (cancel_mono ((λ_ (G.obj (𝟙_ C))).hom ≫ ι.hom.app (𝟙_ C))).1
    simpa only [Category.assoc, Functor.id_obj] using h₁
  have h₃ : η G ▷ 𝟙_ C = ι.hom.app (𝟙_ C) ▷ 𝟙_ C := by
    have hw := MonoidalCategory.whisker_exchange (η G) (ι.hom.app (𝟙_ C))
    have hw' := MonoidalCategory.whisker_exchange (ι.hom.app (𝟙_ C)) (ι.hom.app (𝟙_ C))
    dsimp only [Functor.id_obj] at hw hw' ⊢
    rw [← cancel_epi (G.obj (𝟙_ C) ◁ ι.hom.app (𝟙_ C)), hw, hw', h₂]
  rw [← cancel_mono (ρ_ (𝟙_ C)).inv]
  simpa only [MonoidalCategory.rightUnitor_inv_naturality] using
    congrArg (fun t ↦ (ρ_ _).inv ≫ t) h₃

end CategoryTheory.Functor
