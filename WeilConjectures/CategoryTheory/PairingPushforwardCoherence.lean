/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Abstract lemmas for the Künneth–Verdier pairings and proper pushforward

Abstract identities in categories, monoidal categories and adjunctions, used to compare the
Künneth–Verdier pairings of a proper scheme and of the point. They are stated over arbitrary
categories, with the category and monoidal structures as implicit arguments, so that they are
instantiated by unification with the instances of the goal.
-/

@[expose] public section

namespace CategoryTheory

namespace Adjunction

/-- The transpose along `F ⊣ G` of `F g₁ ≫ k♭ ≫ x`, followed by `ξ`, where `k♭` is the transpose
of `k`, is `g₁ ≫ k ≫ G x ≫ ξ`. -/
lemma homEquiv_comp_eq_of_eq {C D : Type*} {_ : Category C} {_ : Category D} {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {T T₁ M : C} {Z Y : D} (g₁ : T ⟶ T₁) (k : T₁ ⟶ G.obj Z)
    (x : Z ⟶ Y) (ξ : G.obj Y ⟶ M) (y : T₁ ⟶ M) (r : T ⟶ M) (L : F.obj T ⟶ Y)
    (hL : L = F.map g₁ ≫ (adj.homEquiv _ _).symm k ≫ x) (hA : k ≫ G.map x ≫ ξ = y)
    (hR : g₁ ≫ y = r) : adj.homEquiv _ _ L ≫ ξ = r := by
  subst hL hA hR
  rw [homEquiv_naturality_left, homEquiv_naturality_right, Equiv.apply_symm_apply,
    Category.assoc]
  simp only [Category.assoc]

end Adjunction

namespace MonoidalCategory

/-- Cancelling `i ▷ B ≫ A' ◁ χ ≫ j ▷ B' ≫ A ◁ τ` against `A ◁ (χ ≫ τ)` for `i ≫ j = 𝟙`. -/
lemma comp_whiskerRight_whiskerLeft_eq {C : Type*} {_ : Category C} {_ : MonoidalCategory C}
    {W₀ W₁ W₂ W₃ A A' B B' D Z : C} (c₁ : W₀ ⟶ W₁) (c₂ : W₁ ⟶ W₂) (c₃ : W₂ ⟶ W₃)
    (c₄ : W₃ ⟶ A ⊗ B) (i : A ⟶ A') (j : A' ⟶ A) (hij : i ≫ j = 𝟙 A) (χ : B ⟶ B')
    (τ : B' ⟶ D) (ev : B ⟶ D) (h : χ ≫ τ = ev) (post : A ⊗ D ⟶ Z) :
    (c₁ ≫ c₂ ≫ c₃ ≫ c₄ ≫ i ▷ B ≫ A' ◁ χ) ≫ (j ▷ B' ≫ A ◁ τ ≫ post) =
      c₁ ≫ c₂ ≫ c₃ ≫ c₄ ≫ A ◁ ev ≫ post := by
  subst h
  simp only [Category.assoc, whiskerLeft_comp]
  rw [← whisker_exchange_assoc, ← comp_whiskerRight_assoc, hij, id_whiskerRight,
    Category.id_comp]

end MonoidalCategory

end CategoryTheory

namespace CategoryTheory.Adjunction

/-- The inverse transpose of `f ≫ g`, for `g` the transpose of `k`, is `F f ≫ k`. -/
lemma homEquiv_symm_comp_eq {C D : Type*} {_ : Category C} {_ : Category D} {F : C ⥤ D}
    {G : D ⥤ C} (adj : F ⊣ G) {X' X : C} {Y : D} (f : X' ⟶ X) (g : X ⟶ G.obj Y)
    (k : F.obj X ⟶ Y) (h : (adj.homEquiv _ _).symm g = k) :
    (adj.homEquiv _ _).symm (f ≫ g) = F.map f ≫ k := by
  rw [homEquiv_naturality_left_symm, h]

end CategoryTheory.Adjunction

namespace CategoryTheory.MonoidalCategory

variable {𝒮 𝒯 : Type*} {_ : Category 𝒮} {_ : MonoidalCategory 𝒮} {_ : BraidedCategory 𝒮}
  {_ : Category 𝒯} {_ : MonoidalCategory 𝒯} {_ : BraidedCategory 𝒯}

/-- Coherence of a braided comparison `F (X ⊗ Y) ⟶ F X ⊗ F Y` with the exchange of the first two
factors of a triple tensor product. -/
lemma tensorComparison_exchange (F : 𝒮 ⥤ 𝒯) (tc : ∀ X Y : 𝒮, F.obj (X ⊗ Y) ⟶ F.obj X ⊗ F.obj Y)
    (tc_natl : ∀ {X X' : 𝒮} (f : X ⟶ X') (Y : 𝒮),
      F.map (f ▷ Y) ≫ tc X' Y = tc X Y ≫ F.map f ▷ F.obj Y)
    (tc_assoc : ∀ X Y Z : 𝒮, tc (X ⊗ Y) Z ≫ tc X Y ▷ F.obj Z ≫ (α_ _ _ _).hom =
      F.map (α_ X Y Z).hom ≫ tc X (Y ⊗ Z) ≫ F.obj X ◁ tc Y Z)
    (tc_braid : ∀ X Y : 𝒮, F.map (β_ X Y).hom ≫ tc Y X = tc X Y ≫ (β_ _ _).hom)
    (X₁ X₂ D : 𝒮) :
    tc X₂ (X₁ ⊗ D) ≫ F.obj X₂ ◁ tc X₁ D ≫ (α_ _ _ _).inv ≫ (β_ _ _).hom ▷ F.obj D ≫
        (α_ _ _ _).hom =
      F.map ((α_ X₂ X₁ D).inv ≫ (β_ X₂ X₁).hom ▷ D ≫ (α_ X₁ X₂ D).hom) ≫
        tc X₁ (X₂ ⊗ D) ≫ F.obj X₁ ◁ tc X₂ D := by
  have h₁ : tc X₂ (X₁ ⊗ D) ≫ F.obj X₂ ◁ tc X₁ D ≫ (α_ _ _ _).inv =
      F.map (α_ X₂ X₁ D).inv ≫ tc (X₂ ⊗ X₁) D ≫ tc X₂ X₁ ▷ F.obj D := by
    rw [← cancel_epi (F.map (α_ X₂ X₁ D).hom), ← F.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, ← reassoc_of% (tc_assoc X₂ X₁ D),
      Iso.hom_inv_id, Category.comp_id]
  have h₂ := tc_natl (β_ X₂ X₁).hom D
  rw [reassoc_of% h₁, F.map_comp, F.map_comp, Category.assoc, Category.assoc, ← tc_assoc,
    reassoc_of% h₂, ← comp_whiskerRight_assoc, ← tc_braid, comp_whiskerRight_assoc]

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {𝒮 𝒯 : Type*} {_ : Category 𝒮} {_ : MonoidalCategory 𝒮} {_ : BraidedCategory 𝒮}
  {_ : Category 𝒯} {_ : MonoidalCategory 𝒯} {_ : BraidedCategory 𝒯}

omit [BraidedCategory 𝒮] in
/-- Naturality of the exchange `A₂ ⊗ (A₁ ⊗ A₃) ≅ A₁ ⊗ (A₂ ⊗ A₃)` of the first two factors. -/
@[reassoc]
lemma whiskerRight_whiskerLeft_comp_exchange {A₁ A₂ A₃ B₁ B₂ B₃ : 𝒯} (f₁ : A₁ ⟶ B₁)
    (f₂ : A₂ ⟶ B₂) (f₃ : A₃ ⟶ B₃) :
    f₂ ▷ (A₁ ⊗ A₃) ≫ B₂ ◁ (f₁ ▷ A₃) ≫ B₂ ◁ (B₁ ◁ f₃) ≫ (α_ B₂ B₁ B₃).inv ≫ (β_ B₂ B₁).hom ▷ B₃ ≫
        (α_ B₁ B₂ B₃).hom =
      (α_ A₂ A₁ A₃).inv ≫ (β_ A₂ A₁).hom ▷ A₃ ≫ (α_ A₁ A₂ A₃).hom ≫ f₁ ▷ (A₂ ⊗ A₃) ≫
        B₁ ◁ (f₂ ▷ A₃) ≫ B₁ ◁ (B₂ ◁ f₃) := by
  have h1 : f₂ ▷ (A₁ ⊗ A₃) ≫ B₂ ◁ (f₁ ▷ A₃) ≫ B₂ ◁ (B₁ ◁ f₃) = f₂ ⊗ₘ (f₁ ⊗ₘ f₃) := by
    simp [tensorHom_def]
  have h2 : f₁ ▷ (A₂ ⊗ A₃) ≫ B₁ ◁ (f₂ ▷ A₃) ≫ B₁ ◁ (B₂ ◁ f₃) = f₁ ⊗ₘ (f₂ ⊗ₘ f₃) := by
    simp [tensorHom_def]
  rw [reassoc_of% h1, h2, associator_inv_naturality_assoc, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, BraidedCategory.braiding_naturality, Category.comp_id,
    ← Category.id_comp f₃, ← tensorHom_comp_tensorHom_assoc, associator_naturality, tensorHom_id,
    Category.id_comp]

/-- **The Künneth–Verdier pairing read through a braided comparison.** Let
`tc : F (X ⊗ Y) ⟶ F X ⊗ F Y` be a natural, associative and braided comparison. A pairing
`F (X₂ ⊗ (X₁ ⊗ D)) ⟶ k₂ ⊗ (k₁ ⊗ e) ⟶ k₁ ⊗ (k₂ ⊗ e) ⟶ k₁ ⊗ w` built from `v₂ : F X₂ ⟶ k₂` and a
transposed Künneth map `r` factors as `F` of the pairing in the source followed by the transposed
Künneth map `kb`, provided the second factors are compatible (`hχ`). -/
lemma pairing_comp_eq (F : 𝒮 ⥤ 𝒯)
    (tc : ∀ X Y : 𝒮, F.obj (((curriedTensor 𝒮).obj X).obj Y) ⟶
      ((curriedTensor 𝒯).obj (F.obj X)).obj (F.obj Y))
    (tc_natl : ∀ {X X' : 𝒮} (f : X ⟶ X') (Y : 𝒮),
      F.map (((curriedTensor 𝒮).map f).app Y) ≫ tc X' Y =
        tc X Y ≫ ((curriedTensor 𝒯).map (F.map f)).app (F.obj Y))
    (tc_natr : ∀ (X : 𝒮) {Y Y' : 𝒮} (g : Y ⟶ Y'),
      F.map (((curriedTensor 𝒮).obj X).map g) ≫ tc X Y' =
        tc X Y ≫ ((curriedTensor 𝒯).obj (F.obj X)).map (F.map g))
    (tc_assoc : ∀ X Y Z : 𝒮, tc (X ⊗ Y) Z ≫ tc X Y ▷ F.obj Z ≫ (α_ _ _ _).hom =
      F.map (α_ X Y Z).hom ≫ tc X (Y ⊗ Z) ≫ F.obj X ◁ tc Y Z)
    (tc_braid : ∀ X Y : 𝒮, F.map (β_ X Y).hom ≫ tc Y X = tc X Y ≫ (β_ _ _).hom)
    {X₂ X₁ Y₁ D D' M Y₂ : 𝒮} {k₁ k₂ e w n Z : 𝒯} (v₂ : F.obj X₂ ⟶ k₂)
    (r : F.obj (((curriedTensor 𝒮).obj X₁).obj D) ⟶ ((curriedTensor 𝒯).obj k₁).obj e)
    (ι₁ : X₁ ⟶ Y₁) (ex : D ⟶ D') (u₁ : F.obj Y₁ ⟶ k₁) (ue : F.obj D' ⟶ e)
    (hr : r = F.map (((curriedTensor 𝒮).map ι₁).app D) ≫
      F.map (((curriedTensor 𝒮).obj Y₁).map ex) ≫ tc Y₁ D' ≫
      ((curriedTensor 𝒯).map u₁).app (F.obj D') ≫ ((curriedTensor 𝒯).obj k₁).map ue)
    (mS : X₂ ⊗ D ⟶ M) (gχ : M ⟶ Y₂) (uω : F.obj Y₂ ⟶ w) (mP : k₂ ⊗ e ⟶ n) (ev : n ⟶ w)
    (kb : F.obj (((curriedTensor 𝒮).obj Y₁).obj Y₂) ⟶ ((curriedTensor 𝒯).obj k₁).obj w)
    (hkb : kb = tc Y₁ Y₂ ≫ ((curriedTensor 𝒯).map u₁).app (F.obj Y₂) ≫
      ((curriedTensor 𝒯).obj k₁).map uω)
    (hχ : tc X₂ D ≫ v₂ ▷ F.obj D ≫ k₂ ◁ (F.map ex ≫ ue) ≫ mP ≫ ev =
      F.map mS ≫ F.map gχ ≫ uω)
    (post : k₁ ⊗ w ⟶ Z) :
    tc X₂ (((curriedTensor 𝒮).obj X₁).obj D) ≫
        ((curriedTensor 𝒯).map v₂).app (F.obj (((curriedTensor 𝒮).obj X₁).obj D)) ≫
        ((curriedTensor 𝒯).obj k₂).map r ≫ (α_ k₂ k₁ e).inv ≫ (β_ k₂ k₁).hom ▷ e ≫
        (α_ k₁ k₂ e).hom ≫ k₁ ◁ mP ≫ k₁ ◁ ev ≫ post =
      F.map ((α_ X₂ X₁ D).inv ≫ (β_ X₂ X₁).hom ▷ D ≫ (α_ X₁ X₂ D).hom ≫ X₁ ◁ mS ≫
        ι₁ ▷ M ≫ Y₁ ◁ gχ) ≫ kb ≫ post := by
  subst hr hkb
  simp only [curriedTensor_obj_obj, curriedTensor_map_app, curriedTensor_obj_map] at tc_natl tc_natr ⊢
  have e₁ : F.map (ι₁ ▷ D) ≫ F.map (Y₁ ◁ ex) ≫ tc Y₁ D' =
      tc X₁ D ≫ F.map ι₁ ▷ F.obj D ≫ F.obj Y₁ ◁ F.map ex := by
    rw [tc_natr, reassoc_of% tc_natl]
  have e₂ : F.map (X₁ ◁ mS) ≫ F.map (ι₁ ▷ M) ≫ F.map (Y₁ ◁ gχ) ≫ tc Y₁ Y₂ =
      tc X₁ (X₂ ⊗ D) ≫ F.obj X₁ ◁ F.map mS ≫ F.map ι₁ ▷ F.obj M ≫ F.obj Y₁ ◁ F.map gχ := by
    rw [tc_natr, reassoc_of% tc_natl, reassoc_of% tc_natr]
  have ex₃ := tensorComparison_exchange F tc tc_natl tc_assoc tc_braid X₁ X₂ D
  simp only [Functor.map_comp, Category.assoc] at ex₃ ⊢
  rw [reassoc_of% e₂, reassoc_of% e₁]
  have hRHS : F.obj X₁ ◁ F.map mS ≫ F.map ι₁ ▷ F.obj M ≫ F.obj Y₁ ◁ F.map gχ ≫
      u₁ ▷ F.obj Y₂ ≫ k₁ ◁ uω ≫ post =
      (F.map ι₁ ≫ u₁) ▷ F.obj (X₂ ⊗ D) ≫ k₁ ◁ (F.map mS ≫ F.map gχ ≫ uω) ≫ post := by
    simp only [whisker_exchange_assoc, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  have hin : tc X₁ D ≫ F.map ι₁ ▷ F.obj D ≫ F.obj Y₁ ◁ F.map ex ≫ u₁ ▷ F.obj D' ≫ k₁ ◁ ue =
      tc X₁ D ≫ (F.map ι₁ ≫ u₁) ▷ F.obj D ≫ k₁ ◁ (F.map ex ≫ ue) := by
    simp only [whisker_exchange_assoc, comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [hRHS, hin]
  conv_lhs =>
    rw [whiskerLeft_comp, Category.assoc, ← whisker_exchange_assoc, whiskerLeft_comp]
  dsimp only [curriedTensor_obj_obj]
  simp only [Category.assoc]
  conv_lhs =>
    rw [whiskerRight_whiskerLeft_comp_exchange_assoc, reassoc_of% ex₃, whisker_exchange_assoc]
  simp only [← whiskerLeft_comp_assoc, ← hχ]

end CategoryTheory.MonoidalCategory
