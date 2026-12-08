/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPairingPointGraphAbstract

/-!
# The Künneth–Verdier pairing of a pulled back kernel, abstractly

The abstract form of `pairingTranspose` of a kernel pulled back from the point and followed by
counits (`CategoryTheory.MonoidalCategory.homEquiv_symm_pairing_kernel_eq`), deduced from
`CategoryTheory.MonoidalCategory.map_pairing_kernel_comp_eq`.
-/

@[expose] public section

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.MonoidalCategory

variable {CP : Type u₁} [Category.{v₁} CP] [MonoidalCategory CP] [BraidedCategory CP]
  {CX : Type u₂} [Category.{v₂} CX] [MonoidalCategory CX] [BraidedCategory CX]
  {CS : Type u₃} [Category.{v₃} CS] [MonoidalCategory CS] [BraidedCategory CS]

/-- Moving `f₁ ⊗ g` past the reassociated braiding of `W` with the first factor: the map `f₁`
ends up at the very end. -/
@[reassoc]
lemma whiskerLeft_whiskerRight_braiding_eq {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
    [BraidedCategory C] (W : C) {P P' Q Q' : C} (f₁ : P ⟶ P') (g : Q ⟶ Q') :
    W ◁ f₁ ▷ Q ≫ W ◁ P' ◁ g ≫ (α_ W P' Q').inv ≫ (β_ W P').hom ▷ Q' ≫ (α_ P' W Q').hom =
      (α_ W P Q).inv ≫ (β_ W P).hom ▷ Q ≫ (α_ P W Q).hom ≫ P ◁ W ◁ g ≫ f₁ ▷ (W ⊗ Q') := by
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc (β_ W P').hom g,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    ← whisker_exchange_assoc (f₁ ▷ W) g, associator_naturality_left,
    associator_naturality_right_assoc]

/-- **The transposed pairing with a kernel pulled back from the base**, abstractly: for an
adjunction `F ⊣ R` and maps `FstInv M : F₁ M ⊗ F₂ ω ⟶ R M` whose transposes are computed by the
projection formula and the base change `bc` (`hR4`), the transposed pairing of `F₂ K` with the
kernel `u ≫ F₁ G k` followed by `F₁ e₁ ⊗ F₂ e₂` is `G` of the twisted zigzag composite of `k`,
read through `bc`, followed by `e₁`. -/
theorem homEquiv_symm_pairing_kernel_eq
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
    {ω : CX} (ε₀ : H.obj ω ⟶ 𝟙_ CS) (R : CX ⥤ CP) (adj : F ⊣ R)
    (FstInv : ∀ M : CX, F₁.obj M ⊗ F₂.obj ω ⟶ R.obj M)
    (hR4 : ∀ M : CX, (adj.homEquiv _ _).symm (FstInv M) =
      F.map (β_ (F₁.obj M) (F₂.obj ω)).hom ≫ (π (F₂.obj ω) M).inv ≫
        ((bc ω).inv ≫ G.map ε₀ ≫ η G) ▷ M ≫ (λ_ M).hom)
    {K DK : CX} {B : CS} {U₀ : CP} (k : 𝟙_ CS ⟶ H.obj K ⊗ B) (u : U₀ ⟶ 𝟙_ CP)
    (e₁ : G.obj (H.obj K) ⟶ K) (e₂ : G.obj B ⟶ DK) (evK : K ⊗ DK ⟶ ω) :
    (adj.homEquiv _ _).symm (F₂.obj K ◁ (u ≫ ε F₁ ≫ F₁.map (ε G ≫ G.map k ≫ δ G _ _) ≫
          δ F₁ _ _ ≫ F₁.obj (G.obj (H.obj K)) ◁ (sq B).hom ≫ F₁.map e₁ ▷ F₂.obj (G.obj B) ≫
          F₁.obj K ◁ F₂.map e₂) ≫
        ((α_ _ _ _).inv ≫ (β_ (F₂.obj K) (F₁.obj K)).hom ▷ F₂.obj DK ≫ (α_ _ _ _).hom ≫
          F₁.obj K ◁ μ F₂ K DK ≫ F₁.obj K ◁ F₂.map evK ≫ FstInv K)) =
    F.map (F₂.obj K ◁ u ≫ (ρ_ _).hom) ≫ (bc K).inv ≫
      G.map ((ρ_ _).inv ≫ H.obj K ◁ k ≫ (α_ _ _ _).inv ≫ (β_ _ _).hom ▷ B ≫ (α_ _ _ _).hom ≫
        H.obj K ◁ ((πa K B).hom ≫ H.map (K ◁ e₂ ≫ evK) ≫ ε₀) ≫ (ρ_ _).hom) ≫ e₁ := by
  have key : F₂.obj K ◁ (u ≫ ε F₁ ≫ F₁.map (ε G ≫ G.map k ≫ δ G _ _) ≫
          δ F₁ _ _ ≫ F₁.obj (G.obj (H.obj K)) ◁ (sq B).hom ≫ F₁.map e₁ ▷ F₂.obj (G.obj B) ≫
          F₁.obj K ◁ F₂.map e₂) ≫
        ((α_ _ _ _).inv ≫ (β_ (F₂.obj K) (F₁.obj K)).hom ▷ F₂.obj DK ≫ (α_ _ _ _).hom ≫
          F₁.obj K ◁ μ F₂ K DK ≫ F₁.obj K ◁ F₂.map evK ≫ FstInv K) =
      (F₂.obj K ◁ (u ≫ ε F₁ ≫ F₁.map (ε G ≫ G.map k ≫ δ G _ _) ≫ δ F₁ _ _ ≫
          F₁.obj (G.obj (H.obj K)) ◁ (sq B).hom) ≫
        (α_ _ _ _).inv ≫ (β_ (F₂.obj K) (F₁.obj (G.obj (H.obj K)))).hom ▷ F₂.obj (G.obj B) ≫
        (α_ _ _ _).hom ≫ F₁.obj (G.obj (H.obj K)) ◁ μ F₂ K (G.obj B) ≫
        F₁.obj (G.obj (H.obj K)) ◁ F₂.map (K ◁ e₂ ≫ evK)) ≫
        F₁.map e₁ ▷ F₂.obj ω ≫ FstInv K := by
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [whiskerLeft_whiskerRight_braiding_eq_assoc, ← whisker_exchange_assoc,
      ← whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc
        (F₁.obj (G.obj (H.obj K))) (F₂.obj K ◁ F₂.map e₂), μ_natural_right]
    simp only [F₂.map_comp, MonoidalCategory.whiskerLeft_comp, Category.assoc]
  have s6 : ∀ (A : CP) {N N' : CX} (g : N ⟶ N'),
      F.map (A ◁ F₁.map g) ≫ (π A N').inv = (π A N).inv ≫ F.obj A ◁ g := by
    intro A N N' g
    rw [Iso.comp_inv_eq, Category.assoc, hπr, Iso.inv_hom_id_assoc]
  rw [key, Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_naturality_left_symm,
    hR4, ← F.map_comp_assoc (F₁.map e₁ ▷ F₂.obj ω), BraidedCategory.braiding_naturality_left,
    F.map_comp_assoc (β_ _ _).hom, reassoc_of% (s6 (F₂.obj ω) e₁), whisker_exchange_assoc,
    leftUnitor_naturality]
  have hm := map_pairing_kernel_comp_eq hsP hsS F F₁ F₂ G H hF₁ hG π hπl hπr hπa hπu πa
    bc hbc sq hT3 k (K ◁ e₂ ≫ evK) ε₀ u
  exact (reassoc_of% hm) e₁

end CategoryTheory.MonoidalCategory
