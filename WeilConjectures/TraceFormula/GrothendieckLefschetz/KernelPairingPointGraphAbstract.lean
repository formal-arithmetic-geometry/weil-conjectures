/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Abstract coherences for the Künneth–Verdier pairing of a pulled back kernel

Abstract statements, in braided monoidal categories with monoidal functors between them, used to
compute the Künneth–Verdier pairing with a kernel pulled back from the point
(`WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairingPointGraph`).
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.MonoidalCategory

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]

/-- In a symmetric monoidal category, moving `W` past `X₁` and pairing it with `X₂` is moving
`X₁` to the end and pairing `W` with `X₂`. -/
lemma associator_inv_braiding_whiskerRight_comp_eq
    (hs : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _) {W X₁ X₂ ω : C} (g : W ⊗ X₂ ⟶ ω) :
    (α_ W X₁ X₂).inv ≫ (β_ W X₁).hom ▷ X₂ ≫ (α_ X₁ W X₂).hom ≫ X₁ ◁ g ≫ (β_ X₁ ω).hom =
      W ◁ (β_ X₁ X₂).hom ≫ (α_ W X₂ X₁).inv ≫ g ▷ X₁ := by
  rw [BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_tensor_right_hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, hs, id_whiskerRight, Category.id_comp, Iso.inv_hom_id_assoc]

/-- The twisted zigzag composite `X ⟶ X ⊗ (X ⊗ B) ⟶ X ⊗ 𝟙 ⟶ X`, written by moving the input to the
end. -/
lemma zigzag_eq_braiding (hs : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _) {X B : C}
    (k : 𝟙_ C ⟶ X ⊗ B) (e : X ⊗ B ⟶ 𝟙_ C) :
    (ρ_ X).inv ≫ X ◁ k ≫ (α_ X X B).inv ≫ (β_ X X).hom ▷ B ≫ (α_ X X B).hom ≫ X ◁ e ≫
        (ρ_ X).hom =
      (ρ_ X).inv ≫ X ◁ (k ≫ (β_ X B).hom) ≫ (α_ X B X).inv ≫ e ▷ X ≫ (λ_ X).hom := by
  have h := associator_inv_braiding_whiskerRight_comp_eq hs (W := X) (X₁ := X) (X₂ := B) e
  have hρ : (ρ_ X).hom = (β_ X (𝟙_ C)).hom ≫ (λ_ X).hom := by simp
  conv_lhs => rw [hρ]
  rw [reassoc_of% h, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]

end CategoryTheory.MonoidalCategory

namespace CategoryTheory.Functor.Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]

/-- The image of the twisted zigzag composite under a monoidal functor, written with the
structure maps of the functor. -/
lemma map_zigzag (hs : ∀ X Y : C, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _) (G : C ⥤ D) [G.Monoidal]
    {X B : C} (k : 𝟙_ C ⟶ X ⊗ B) (e : X ⊗ B ⟶ 𝟙_ C) :
    G.map ((ρ_ X).inv ≫ X ◁ k ≫ (α_ X X B).inv ≫ (β_ X X).hom ▷ B ≫ (α_ X X B).hom ≫
        X ◁ e ≫ (ρ_ X).hom) =
      (ρ_ (G.obj X)).inv ≫
        G.obj X ◁ (ε G ≫ G.map (k ≫ (β_ X B).hom) ≫ δ G B X) ≫
        (α_ (G.obj X) (G.obj B) (G.obj X)).inv ≫ (μ G X B ≫ G.map e ≫ η G) ▷ G.obj X ≫
        (λ_ (G.obj X)).hom := by
  rw [zigzag_eq_braiding hs]
  simp only [Functor.map_comp, map_rightUnitor_inv, map_whiskerLeft, map_associator_inv,
    map_whiskerRight, map_leftUnitor, Category.assoc, MonoidalCategory.whiskerLeft_comp,
    comp_whiskerRight, μ_δ_assoc]

end CategoryTheory.Functor.Monoidal

namespace CategoryTheory.Functor.Monoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]

/-- The comonoidal form of the compatibility of a monoidal functor with the braidings. -/
@[reassoc]
lemma δ_braiding_of_μ (G : C ⥤ D) [G.Monoidal]
    (hG : ∀ X Y : C, μ G X Y ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X)
    (X Y : C) : δ G X Y ≫ (β_ (G.obj X) (G.obj Y)).hom = G.map (β_ X Y).hom ≫ δ G Y X := by
  rw [← cancel_epi (μ G X Y), μ_δ_assoc, reassoc_of% (hG X Y), μ_δ, Category.comp_id]

end CategoryTheory.Functor.Monoidal

namespace CategoryTheory.MonoidalCategory

open Functor.Monoidal

variable {CP : Type u₁} [Category.{v₁} CP] [MonoidalCategory CP] [BraidedCategory CP]
  {CX : Type u₂} [Category.{v₂} CX] [MonoidalCategory CX] [BraidedCategory CX]
  {CS : Type u₃} [Category.{v₃} CS] [MonoidalCategory CS] [BraidedCategory CS]

/-- **The pairing with a kernel pulled back from the base**, abstractly. Let `F : CP ⥤ CX` (a lower
shriek `Rp₁_!`) have a projection formula `π` along the monoidal `F₁` (`Lp₁^*`), let `F₂` (`Lp₂^*`)
and `G` (`La^*`) be monoidal, `bc : G H ≅ F F₂` a base change isomorphism compatible with the
projection formulas `π` and `πa` (of `H = Ra_!`) through `sq : F₁ G ≅ F₂ G`. Then pairing
`F₂ K` with the kernel `u ≫ F₁ G k` through `ev` and transposing along `F` is `G` of the twisted
zigzag composite of `k` and `evs = πa ≫ H ev ≫ ε₀`, read through `bc`. -/
theorem map_pairing_kernel_comp_eq
    (hsP : ∀ X Y : CP, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _)
    (hsS : ∀ X Y : CS, (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 _)
    (F : CP ⥤ CX) (F₁ F₂ : CX ⥤ CP) [F₁.Monoidal] [F₂.Monoidal] (G : CS ⥤ CX) [G.Monoidal]
    (H : CX ⥤ CS)
    (hF₁ : ∀ X Y : CX, μ F₁ X Y ≫ F₁.map (β_ X Y).hom = (β_ (F₁.obj X) (F₁.obj Y)).hom ≫ μ F₁ Y X)
    (hG : ∀ X Y : CS, μ G X Y ≫ G.map (β_ X Y).hom = (β_ (G.obj X) (G.obj Y)).hom ≫ μ G Y X)
    (π : ∀ (A : CP) (N : CX), F.obj A ⊗ N ≅ F.obj (A ⊗ F₁.obj N))
    (hπl : ∀ {A A' : CP} (f : A ⟶ A') (N : CX),
      F.map f ▷ N ≫ (π A' N).hom = (π A N).hom ≫ F.map (f ▷ F₁.obj N))
    (hπr : ∀ (A : CP) {N N' : CX} (g : N ⟶ N'),
      F.obj A ◁ g ≫ (π A N').hom = (π A N).hom ≫ F.map (A ◁ F₁.map g))
    (hπa : ∀ (A : CP) (N N' : CX), (π A N).hom ▷ N' ≫ (π (A ⊗ F₁.obj N) N').hom ≫
        F.map (α_ A _ _).hom = (α_ _ N N').hom ≫ (π A (N ⊗ N')).hom ≫ F.map (A ◁ δ F₁ N N'))
    (hπu : ∀ A : CP, (π A (𝟙_ CX)).hom ≫ F.map (A ◁ η F₁ ≫ (ρ_ A).hom) = (ρ_ (F.obj A)).hom)
    (πa : ∀ (Z : CX) (B : CS), H.obj Z ⊗ B ≅ H.obj (Z ⊗ G.obj B))
    (bc : ∀ Z : CX, G.obj (H.obj Z) ≅ F.obj (F₂.obj Z))
    (hbc : ∀ {Z Z' : CX} (f : Z ⟶ Z'),
      G.map (H.map f) ≫ (bc Z').hom = (bc Z).hom ≫ F.map (F₂.map f))
    (sq : ∀ B : CS, F₁.obj (G.obj B) ≅ F₂.obj (G.obj B))
    (hT3 : ∀ (Z : CX) (B : CS), G.map (πa Z B).hom ≫ (bc _).hom ≫ F.map (δ F₂ Z (G.obj B)) ≫
        F.map (F₂.obj Z ◁ (sq B).inv) =
      δ G (H.obj Z) B ≫ (bc Z).hom ▷ G.obj B ≫ (π (F₂.obj Z) (G.obj B)).hom)
    {K ω : CX} {B : CS} {U₀ : CP} (k : 𝟙_ CS ⟶ H.obj K ⊗ B) (ev : K ⊗ G.obj B ⟶ ω)
    (ε₀ : H.obj ω ⟶ 𝟙_ CS) (u : U₀ ⟶ 𝟙_ CP) :
    F.map (F₂.obj K ◁ (u ≫ ε F₁ ≫ F₁.map (ε G ≫ G.map k ≫ δ G _ _) ≫ δ F₁ _ _ ≫
          F₁.obj (G.obj (H.obj K)) ◁ (sq B).hom) ≫
        (α_ _ _ _).inv ≫ (β_ (F₂.obj K) (F₁.obj (G.obj (H.obj K)))).hom ▷ F₂.obj (G.obj B) ≫
        (α_ _ _ _).hom ≫ F₁.obj (G.obj (H.obj K)) ◁ μ F₂ K (G.obj B) ≫
        F₁.obj (G.obj (H.obj K)) ◁ F₂.map ev) ≫
      F.map (β_ (F₁.obj (G.obj (H.obj K))) (F₂.obj ω)).hom ≫
      (π (F₂.obj ω) (G.obj (H.obj K))).inv ≫
      ((bc ω).inv ≫ G.map ε₀ ≫ η G) ▷ G.obj (H.obj K) ≫ (λ_ _).hom =
    F.map (F₂.obj K ◁ u ≫ (ρ_ _).hom) ≫ (bc K).inv ≫
      G.map ((ρ_ _).inv ≫ H.obj K ◁ k ≫ (α_ _ _ _).inv ≫ (β_ _ _).hom ▷ B ≫ (α_ _ _ _).hom ≫
        H.obj K ◁ ((πa K B).hom ≫ H.map ev ≫ ε₀) ≫ (ρ_ _).hom) := by

  -- the pairing, moving `F₁ G H K` to the end
  have s1 : (α_ (F₂.obj K) (F₁.obj (G.obj (H.obj K))) (F₂.obj (G.obj B))).inv ≫
      (β_ (F₂.obj K) (F₁.obj (G.obj (H.obj K)))).hom ▷ F₂.obj (G.obj B) ≫ (α_ _ _ _).hom ≫
      F₁.obj (G.obj (H.obj K)) ◁ μ F₂ K (G.obj B) ≫ F₁.obj (G.obj (H.obj K)) ◁ F₂.map ev ≫
      (β_ (F₁.obj (G.obj (H.obj K))) (F₂.obj ω)).hom =
      F₂.obj K ◁ (β_ (F₁.obj (G.obj (H.obj K))) (F₂.obj (G.obj B))).hom ≫ (α_ _ _ _).inv ≫
        (μ F₂ K (G.obj B) ≫ F₂.map ev) ▷ F₁.obj (G.obj (H.obj K)) := by
    rw [← associator_inv_braiding_whiskerRight_comp_eq hsP, MonoidalCategory.whiskerLeft_comp]
    simp only [Category.assoc]
  -- the kernel followed by the braiding
  have s2 : (u ≫ ε F₁ ≫ F₁.map (ε G ≫ G.map k ≫ δ G _ _) ≫ δ F₁ _ _ ≫
      F₁.obj (G.obj (H.obj K)) ◁ (sq B).hom) ≫
      (β_ (F₁.obj (G.obj (H.obj K))) (F₂.obj (G.obj B))).hom =
      u ≫ ε F₁ ≫ F₁.map (ε G ≫ G.map (k ≫ (β_ _ _).hom) ≫ δ G B (H.obj K)) ≫
        δ F₁ (G.obj B) (G.obj (H.obj K)) ≫ (sq B).hom ▷ F₁.obj (G.obj (H.obj K)) := by
    simp only [Category.assoc, BraidedCategory.braiding_naturality_right,
      Functor.Monoidal.δ_braiding_of_μ_assoc F₁ hF₁, ← F₁.map_comp_assoc,
      Functor.Monoidal.δ_braiding_of_μ G hG, G.map_comp]
  -- the projection formula, its associativity and naturality
  have s4 : ∀ {A A' : CP} (f : A ⟶ A') (N : CX),
      F.map (f ▷ F₁.obj N) ≫ (π A' N).inv = (π A N).inv ≫ F.map f ▷ N := by
    intro A A' f N
    rw [Iso.comp_inv_eq, Category.assoc, hπl, Iso.inv_hom_id_assoc]
  have s5 : ∀ (A : CP) (N N' : CX), F.map (A ◁ δ F₁ N N') ≫ F.map (α_ A _ _).inv ≫
      (π (A ⊗ F₁.obj N) N').inv = (π A (N ⊗ N')).inv ≫ (α_ _ N N').inv ≫ (π A N).hom ▷ N' := by
    intro A N N'
    have h := hπa A N N'
    rw [← cancel_epi (π A (N ⊗ N')).hom, Iso.hom_inv_id_assoc, ← cancel_epi (α_ _ N N').hom,
      ← reassoc_of% h]
    simp only [Category.assoc, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
      Iso.hom_inv_id_assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.comp_id]
  have s6 : ∀ (A : CP) {N N' : CX} (g : N ⟶ N'),
      F.map (A ◁ F₁.map g) ≫ (π A N').inv = (π A N).inv ≫ F.obj A ◁ g := by
    intro A N N' g
    rw [Iso.comp_inv_eq, Category.assoc, hπr, Iso.inv_hom_id_assoc]
  -- base change and the projection formulas
  have s7 : F.map (F₂.obj K ◁ (sq B).hom) ≫ F.map (μ F₂ K (G.obj B)) ≫ (bc _).inv =
      (π (F₂.obj K) (G.obj B)).inv ≫ (bc K).inv ▷ G.obj B ≫ μ G (H.obj K) B ≫
        G.map (πa K B).hom := by
    have h7 : G.map (πa K B).hom = δ G (H.obj K) B ≫ (bc K).hom ▷ G.obj B ≫
        (π (F₂.obj K) (G.obj B)).hom ≫ F.map (F₂.obj K ◁ (sq B).hom) ≫
        F.map (μ F₂ K (G.obj B)) ≫ (bc _).inv := by
      rw [← reassoc_of% (hT3 K B)]
      simp only [Category.assoc, ← F.map_comp_assoc, ← F.map_comp,
        ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp, δ_μ, F.map_id,
        Iso.hom_inv_id, Category.comp_id]
    rw [h7]
    simp only [μ_δ_assoc, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
      Category.id_comp, Iso.inv_hom_id_assoc]
  have s8 : F.map (F₂.map ev) ≫ (bc ω).inv = (bc _).inv ≫ G.map (H.map ev) := by
    rw [Iso.comp_inv_eq, Category.assoc, hbc, Iso.inv_hom_id_assoc]
  have s9 : F.map (F₂.obj K ◁ ε F₁) ≫ (π (F₂.obj K) (𝟙_ CX)).inv =
      F.map (ρ_ (F₂.obj K)).hom ≫ (ρ_ (F.obj (F₂.obj K))).inv := by
    have h : (π (F₂.obj K) (𝟙_ CX)).hom =
        (ρ_ (F.obj (F₂.obj K))).hom ≫ F.map ((ρ_ (F₂.obj K)).inv ≫ F₂.obj K ◁ ε F₁) := by
      rw [← hπu (F₂.obj K), Category.assoc, ← F.map_comp]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, ← MonoidalCategory.whiskerLeft_comp,
        η_ε, MonoidalCategory.whiskerLeft_id, F.map_id, Category.comp_id]
    rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc, ← F.map_comp,
      Iso.hom_inv_id_assoc]
  -- the bracket
  have hb : (π (F₂.obj K) (G.obj B)).hom ≫ F.map (F₂.obj K ◁ (sq B).hom ≫ μ F₂ K (G.obj B) ≫
      F₂.map ev) ≫ (bc ω).inv ≫ G.map ε₀ ≫ η G =
      (bc K).inv ▷ G.obj B ≫ μ G (H.obj K) B ≫ G.map ((πa K B).hom ≫ H.map ev ≫ ε₀) ≫ η G := by
    simp only [F.map_comp, G.map_comp, Category.assoc]
    rw [reassoc_of% s8, reassoc_of% s7, Iso.hom_inv_id_assoc]
  rw [Functor.Monoidal.map_zigzag hsS G, rightUnitor_inv_naturality_assoc (bc K).inv,
    ← whisker_exchange_assoc (bc K).inv, associator_inv_naturality_left_assoc (bc K).inv,
    ← comp_whiskerRight_assoc ((bc K).inv ▷ G.obj B)]
  rw [← F.map_comp_assoc]
  simp only [Category.assoc]
  rw [s1, ← MonoidalCategory.whiskerLeft_comp_assoc, s2]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight]
  simp only [F.map_comp, Category.assoc]
  rw [reassoc_of% s4, reassoc_of% (s5 (F₂.obj K) (G.obj B) (G.obj (H.obj K))),
    reassoc_of% (s6 (F₂.obj K) (ε G ≫ G.map (k ≫ (β_ _ _).hom) ≫ δ G B (H.obj K))),
    reassoc_of% s9, ← comp_whiskerRight_assoc _ _ (G.obj (H.obj K)),
    ← comp_whiskerRight_assoc _ _ (G.obj (H.obj K))]
  simp only [Category.assoc]
  rw [hb]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]

end CategoryTheory.MonoidalCategory
