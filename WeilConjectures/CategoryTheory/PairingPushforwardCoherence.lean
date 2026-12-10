/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionTensorMap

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
  simp only [curriedTensor_obj_obj, curriedTensor_map_app] at tc_natl
  simp only [curriedTensor_obj_obj, curriedTensor_obj_map] at tc_natr
  simp only [curriedTensor_obj_obj, curriedTensor_map_app, curriedTensor_obj_map]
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

namespace CategoryTheory.MonoidalCategory

variable {𝒮₀ 𝒮 𝒳 𝒯 : Type*} {_ : Category 𝒮₀} {_ : MonoidalCategory 𝒮₀} {_ : Category 𝒮}
  {_ : MonoidalCategory 𝒮} {_ : Category 𝒳} {_ : MonoidalCategory 𝒳} {_ : Category 𝒯}
  {_ : MonoidalCategory 𝒯}

/-- **Monoidality of a base change counit.** For pullbacks `G : 𝒮₀ ⥤ 𝒮`, `F : 𝒮 ⥤ 𝒯`,
`A : 𝒮₀ ⥤ 𝒳`, `H : 𝒳 ⥤ 𝒯` and `J ≅ G ⋙ F`, `J ≅ A ⋙ H` compatible with the tensor comparisons,
and an adjunction `A ⊣ R` whose cup product `R K ⊗ R L ⟶ R (K ⊗ L)` is the transpose of the
tensor comparison followed by the counits, the base change counit
`F G R M ≅ J R M ≅ H A R M ⟶ H M` is monoidal: read through the comparisons, the cup product
followed by an evaluation `K ⊗ L ⟶ ω` corresponds to the tensor product of the counits followed
by `H` of the evaluation. -/
lemma tensorComparison_comp_baseChangeCounit_eq (G : 𝒮₀ ⥤ 𝒮) (F : 𝒮 ⥤ 𝒯) (A : 𝒮₀ ⥤ 𝒳)
    (R : 𝒳 ⥤ 𝒮₀) (adj : A ⊣ R) (H : 𝒳 ⥤ 𝒯) (J : 𝒮₀ ⥤ 𝒯)
    (tF : ∀ X Y : 𝒮, F.obj (((curriedTensor 𝒮).obj X).obj Y) ⟶
      ((curriedTensor 𝒯).obj (F.obj X)).obj (F.obj Y))
    (tF_natl : ∀ {X X' : 𝒮} (f : X ⟶ X') (Y : 𝒮),
      F.map (((curriedTensor 𝒮).map f).app Y) ≫ tF X' Y =
        tF X Y ≫ ((curriedTensor 𝒯).map (F.map f)).app (F.obj Y))
    (tF_natr : ∀ (X : 𝒮) {Y Y' : 𝒮} (g : Y ⟶ Y'),
      F.map (((curriedTensor 𝒮).obj X).map g) ≫ tF X Y' =
        tF X Y ≫ ((curriedTensor 𝒯).obj (F.obj X)).map (F.map g))
    (tG : ∀ X Y : 𝒮₀, G.obj (((curriedTensor 𝒮₀).obj X).obj Y) ⟶
      ((curriedTensor 𝒮).obj (G.obj X)).obj (G.obj Y))
    (tA : ∀ X Y : 𝒮₀, A.obj (((curriedTensor 𝒮₀).obj X).obj Y) ⟶
      ((curriedTensor 𝒳).obj (A.obj X)).obj (A.obj Y))
    (tH : ∀ X Y : 𝒳, H.obj (((curriedTensor 𝒳).obj X).obj Y) ⟶
      ((curriedTensor 𝒯).obj (H.obj X)).obj (H.obj Y))
    (tH_natl : ∀ {X X' : 𝒳} (f : X ⟶ X') (Y : 𝒳),
      H.map (((curriedTensor 𝒳).map f).app Y) ≫ tH X' Y =
        tH X Y ≫ ((curriedTensor 𝒯).map (H.map f)).app (H.obj Y))
    (tH_natr : ∀ (X : 𝒳) {Y Y' : 𝒳} (g : Y ⟶ Y'),
      H.map (((curriedTensor 𝒳).obj X).map g) ≫ tH X Y' =
        tH X Y ≫ ((curriedTensor 𝒯).obj (H.obj X)).map (H.map g))
    (tJ : ∀ X Y : 𝒮₀, J.obj (((curriedTensor 𝒮₀).obj X).obj Y) ⟶
      ((curriedTensor 𝒯).obj (J.obj X)).obj (J.obj Y))
    (μG : ∀ X Y : 𝒮₀, G.obj X ⊗ G.obj Y ⟶ G.obj (X ⊗ Y))
    (hμG : ∀ X Y : 𝒮₀, μG X Y ≫ tG X Y = 𝟙 _)
    (μG_natl : ∀ {X X' : 𝒮₀} (f : X ⟶ X') (Y : 𝒮₀),
      G.map f ▷ G.obj Y ≫ μG X' Y = μG X Y ≫ G.map (f ▷ Y))
    (μG_natr : ∀ (X : 𝒮₀) {Y Y' : 𝒮₀} (g : Y ⟶ Y'),
      G.obj X ◁ G.map g ≫ μG X Y' = μG X Y ≫ G.map (X ◁ g))
    (μH : ∀ X Y : 𝒳, H.obj X ⊗ H.obj Y ⟶ H.obj (X ⊗ Y))
    (hμH : ∀ X Y : 𝒳, tH X Y ≫ μH X Y = 𝟙 _)
    (c₁ : J ≅ G ⋙ F)
    (hc₁ : ∀ X Y : 𝒮₀, tJ X Y ≫ ((curriedTensor 𝒯).map (c₁.hom.app X)).app _ ≫
      ((curriedTensor 𝒯).obj _).map (c₁.hom.app Y) =
        c₁.hom.app (((curriedTensor 𝒮₀).obj X).obj Y) ≫ F.map (tG X Y) ≫ tF _ _)
    (c₂ : J ≅ A ⋙ H)
    (hc₂ : ∀ X Y : 𝒮₀, tJ X Y ≫ ((curriedTensor 𝒯).map (c₂.hom.app X)).app _ ≫
      ((curriedTensor 𝒯).obj _).map (c₂.hom.app Y) =
        c₂.hom.app (((curriedTensor 𝒮₀).obj X).obj Y) ≫ H.map (tA X Y) ≫ tH _ _)
    (cup : ∀ K L : 𝒳, ((curriedTensor 𝒮₀).obj (R.obj K)).obj (R.obj L) ⟶
      R.obj (((curriedTensor 𝒳).obj K).obj L))
    (hcup : ∀ K L : 𝒳, A.map (cup K L) ≫ adj.counit.app (K ⊗ L) =
      tA _ _ ≫ ((curriedTensor 𝒳).map (adj.counit.app K)).app _ ≫
        ((curriedTensor 𝒳).obj K).map (adj.counit.app L))
    (tbc : ∀ M : 𝒳, F.obj (G.obj (R.obj M)) ⟶ H.obj M)
    (htbc : ∀ M : 𝒳, tbc M = c₁.inv.app (R.obj M) ≫ c₂.hom.app (R.obj M) ≫
      H.map (adj.counit.app M))
    {K L ω : 𝒳} {B D₀ : 𝒮₀} (ι : B ⟶ R.obj K) (exch : D₀ ⟶ R.obj L) (ev : K ⊗ L ⟶ ω)
    (v₂ : F.obj (G.obj B) ⟶ H.obj K) (hv : v₂ = F.map (G.map ι) ≫ tbc K) :
    tF (G.obj B) (G.obj D₀) ≫ v₂ ▷ F.obj (G.obj D₀) ≫
        H.obj K ◁ (F.map (G.map exch) ≫ tbc L) ≫ μH K L ≫ H.map ev =
      F.map (μG B D₀) ≫ F.map (G.map (((curriedTensor 𝒮₀).map ι).app D₀ ≫
        ((curriedTensor 𝒮₀).obj (R.obj K)).map exch ≫ cup K L ≫ R.map ev)) ≫ tbc ω := by
  subst hv
  simp only [curriedTensor_obj_obj, curriedTensor_map_app, curriedTensor_obj_map] at tF_natl tF_natr
  simp only [curriedTensor_obj_obj, curriedTensor_map_app, curriedTensor_obj_map] at tH_natl tH_natr
  simp only [curriedTensor_obj_obj, curriedTensor_map_app, curriedTensor_obj_map] at hc₁ hc₂ hcup ⊢
  have tbc_nat : ∀ {M M' : 𝒳} (f : M ⟶ M'), F.map (G.map (R.map f)) ≫ tbc M' = tbc M ≫ H.map f := by
    intro M M' f
    rw [htbc, htbc]
    have n₁ := c₁.inv.naturality (R.map f)
    have n₂ := c₂.hom.naturality (R.map f)
    have n₃ := adj.counit.naturality f
    simp only [Functor.comp_map, Functor.id_map] at n₁ n₂ n₃
    rw [reassoc_of% n₁, reassoc_of% n₂, ← H.map_comp, n₃, H.map_comp]
    simp only [Category.assoc]
  -- the monoidality of the counit
  have F3 : F.map (μG (R.obj K) (R.obj L)) ≫ F.map (G.map (cup K L)) ≫ tbc (K ⊗ L) =
      tF _ _ ≫ tbc K ▷ _ ≫ _ ◁ tbc L ≫ μH K L := by
    have hc₁' : c₁.inv.app (R.obj K ⊗ R.obj L) ≫ tJ (R.obj K) (R.obj L) =
        F.map (tG _ _) ≫ tF _ _ ≫ c₁.inv.app (R.obj K) ▷ _ ≫ _ ◁ c₁.inv.app (R.obj L) := by
      rw [← cancel_epi (c₁.hom.app _), Iso.hom_inv_id_app_assoc, ← reassoc_of% (hc₁ _ _)]
      simp only [whisker_exchange_assoc, ← comp_whiskerRight_assoc, Iso.hom_inv_id_app]
      simp
    have key : F.map (μG (R.obj K) (R.obj L)) ≫ F.map (G.map (cup K L)) ≫ tbc (K ⊗ L) ≫
        tH K L = tF _ _ ≫ tbc K ▷ _ ≫ _ ◁ tbc L := by
      have n₁ := c₁.inv.naturality (cup K L)
      have n₂ := c₂.hom.naturality (cup K L)
      simp only [Functor.comp_map, curriedTensor_obj_obj] at n₁ n₂
      rw [htbc, htbc, htbc]
      simp only [Category.assoc]
      rw [reassoc_of% n₁, reassoc_of% n₂, ← H.map_comp_assoc, hcup,
        H.map_comp_assoc, H.map_comp_assoc]
      erw [tH_natr, reassoc_of% tH_natl, reassoc_of% (hc₂ _ _).symm]
      rw [
        reassoc_of% hc₁', ← F.map_comp_assoc, hμG,
        CategoryTheory.Functor.map_id, Category.id_comp]
      simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
      simp only [whisker_exchange_assoc, Functor.id_obj]
    have h := key =≫ μH K L
    simp only [Category.assoc] at h
    erw [hμH, Category.comp_id] at h
    exact h
  simp only [Functor.map_comp, Category.assoc]
  rw [tbc_nat, ← F.map_comp_assoc (μG B D₀), ← μG_natl, F.map_comp_assoc,
    ← F.map_comp_assoc (μG _ D₀), ← μG_natr, F.map_comp_assoc, reassoc_of% F3,
    reassoc_of% tF_natr, reassoc_of% tF_natl]
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc, whisker_exchange_assoc]

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.Adjunction

open MonoidalCategory

/-- The transpose of a base change map followed by a tensor map of a right adjoint with an
invertible projection map: for `L ⊣ R` with projection map `π`, the transpose of
`x ≫ (bc ▷ F N) ≫ τ(A, N) ≫ R ν` is `L x` followed by the inverse projection map, the transpose
of `bc` and `ν`. -/
lemma map_comp_map_whiskerRight_projectionTensorMap_comp_counit {C D : Type*} {_ : Category C}
    {_ : Category D} {_ : MonoidalCategory C} {_ : MonoidalCategory D} {F : D ⥤ C}
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (π : ∀ (M : C) (N : D), L.obj M ⊗ N ⟶ L.obj (M ⊗ F.obj N))
    [hπi : ∀ M N, IsIso (π M N)]
    (hπ : ∀ {M M' : C} (φ : M ⟶ M') (N : D), L.map φ ▷ N ≫ π M' N = π M N ≫ L.map (φ ▷ F.obj N))
    {W₀ W : C} {V : C} {A N M : D} (x₀ : W₀ ⟶ W) (x : W ⟶ V ⊗ F.obj N) (bc : V ⟶ R.obj A)
    (ν : A ⊗ N ⟶ M) :
    L.map x₀ ≫ L.map x ≫ L.map (((curriedTensor C).map bc).app (F.obj N)) ≫
        L.map (adj.projectionTensorMap π A N) ≫ L.map (R.map ν) ≫ adj.counit.app M =
      L.map x₀ ≫ L.map x ≫ inv (π V N) ≫ (L.map bc ≫ adj.counit.app A) ▷ N ≫ ν := by
  have h := hπ bc N
  rw [← cancel_epi (inv (π V N)), ← cancel_mono (inv (π (R.obj A) N))] at h
  simp only [IsIso.inv_hom_id_assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id] at h
  have hc := adj.counit.naturality ν
  simp only [Functor.comp_map, Functor.id_map] at hc
  rw [curriedTensor_map_app, hc, map_projectionTensorMap_comp_counit_assoc, ← reassoc_of% h,
    comp_whiskerRight, Category.assoc]

end CategoryTheory.Adjunction
