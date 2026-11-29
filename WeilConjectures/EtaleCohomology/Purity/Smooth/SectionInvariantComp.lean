/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategorySymmetric
public import WeilConjectures.EtaleCohomology.Purity.Smooth.CanonicalPurityComposition
public import WeilConjectures.EtaleCohomology.Purity.Smooth.KummerProductBaseChange
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompositionCoherence

/-!
# Composition of section invariants

Let `g : Q ⟶ B` be smooth of relative dimension `e` with a closed section `t`, `f : P ⟶ Q`
smooth of relative dimension `d`, `x : B ⟶ P` a closed section of `f ≫ g`, and let
`j : P_t ⟶ P`, `f_t : P_t ⟶ B` be the base change of `f` along `t`, with induced section
`x' : B ⟶ P_t` (`x' ≫ j = x`). This file computes the section invariant isomorphism
`Lx^* ω_{f ≫ g} ≅ Lx^*(Λ(d + e)[2(d + e)])`
(`AlgebraicGeometry.Etale.leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso`) in terms of those
of `x'` and of `t`, assuming that the classes `Λ_B ⟶ Rx^! (-)` of the fundamental class and of
the composition isomorphism `Rx^! ω_{f ≫ g} ≅ Λ_B` factor as the class of `x'` followed by the
base change along `f` of the class of `t` (`AlgebraicGeometry.Etale.exceptionalBaseChangeClass`).

The computation is formal: a class `c : 𝟙 ⟶ S M` of a right adjoint `S` with tensor maps
`τ : S M ⊗ U N ⟶ S (M ⊗ N)` gives the class map `U N ⟶ S (M ⊗ N)`
(`CategoryTheory.classTensorMap`), and the section invariant isomorphism is characterized by
intertwining two class maps through the symmetry. For a composite `s = a ≫ b` and product
classes, the intertwiner of `s` is the tensor product of those of `a` and of `b`
(`CategoryTheory.classTensorMap_comp_braiding`).

## Main statements

- `CategoryTheory.classTensorMap_comp_braiding`: the abstract composition lemma.
- `AlgebraicGeometry.Etale.leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso_comp_hom`: the
  section invariant isomorphism of `x` through those of `x'` and `t`.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace CategoryTheory

section Single

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {U S : D ⥤ C} (τ : ∀ M N : D, S.obj M ⊗ U.obj N ⟶ S.obj (M ⊗ N))

/-- class map -/
noncomputable def classTensorMap {M : D} (c : 𝟙_ C ⟶ S.obj M) (N : D) :
    U.obj N ⟶ S.obj (M ⊗ N) :=
  (λ_ (U.obj N)).inv ≫ c ▷ U.obj N ≫ τ M N

@[reassoc]
lemma classTensorMap_naturality_right
    (hτ : ∀ (M : D) {N N' : D} (g : N ⟶ N'),
      S.obj M ◁ U.map g ≫ τ M N' = τ M N ≫ S.map (M ◁ g))
    {M : D} (c : 𝟙_ C ⟶ S.obj M) {N N' : D} (g : N ⟶ N') :
    U.map g ≫ classTensorMap τ c N' = classTensorMap τ c N ≫ S.map (M ◁ g) := by
  simp only [classTensorMap, Category.assoc, ← hτ]
  rw [← whisker_exchange_assoc, leftUnitor_inv_naturality_assoc]

lemma classTensorMap_comp_map
    (hτ : ∀ {M M' : D} (k : M ⟶ M') (N : D),
      S.map k ▷ U.obj N ≫ τ M' N = τ M N ≫ S.map (k ▷ N))
    {M M' : D} (c : 𝟙_ C ⟶ S.obj M) (k : M ⟶ M') (N : D) :
    classTensorMap τ (c ≫ S.map k) N = classTensorMap τ c N ≫ S.map (k ▷ N) := by
  simp only [classTensorMap, comp_whiskerRight, Category.assoc, hτ]

@[reassoc]
lemma classTensorMap_tensor (μ : ∀ N N' : D, U.obj N ⊗ U.obj N' ⟶ U.obj (N ⊗ N'))
    (hτ : ∀ M N N' : D, τ M N ▷ U.obj N' ≫ τ (M ⊗ N) N' ≫ S.map (α_ M N N').hom =
      (α_ _ _ _).hom ≫ S.obj M ◁ μ N N' ≫ τ M (N ⊗ N'))
    {M : D} (c : 𝟙_ C ⟶ S.obj M) (N N' : D) :
    classTensorMap τ c N ▷ U.obj N' ≫ τ (M ⊗ N) N' ≫ S.map (α_ M N N').hom =
      μ N N' ≫ classTensorMap τ c (N ⊗ N') := by
  simp only [classTensorMap, comp_whiskerRight, Category.assoc, hτ]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc,
    leftUnitor_inv_naturality_assoc]
  rw [leftUnitor_inv_whiskerRight, Category.assoc, Iso.inv_hom_id_assoc]

lemma classTensorMap_tensor_swap [BraidedCategory D]
    (μ : ∀ N N' : D, U.obj N ⊗ U.obj N' ⟶ U.obj (N ⊗ N'))
    (hτl : ∀ {M M' : D} (k : M ⟶ M') (N : D),
      S.map k ▷ U.obj N ≫ τ M' N = τ M N ≫ S.map (k ▷ N))
    (hτ : ∀ M N N' : D, τ M N ▷ U.obj N' ≫ τ (M ⊗ N) N' ≫ S.map (α_ M N N').hom =
      (α_ _ _ _).hom ≫ S.obj M ◁ μ N N' ≫ τ M (N ⊗ N'))
    {X Y : D} (c₁ : 𝟙_ C ⟶ S.obj Y) (c₂ : 𝟙_ C ⟶ S.obj X) (ψ : U.obj X ⟶ U.obj Y)
    (h : classTensorMap τ c₁ X ≫ S.map (β_ Y X).hom = ψ ≫ classTensorMap τ c₂ Y) (Z : D) :
    μ X Z ≫ classTensorMap τ c₁ (X ⊗ Z) ≫
        S.map ((α_ Y X Z).inv ≫ (β_ Y X).hom ▷ Z ≫ (α_ X Y Z).hom) =
      ψ ▷ U.obj Z ≫ μ Y Z ≫ classTensorMap τ c₂ (Y ⊗ Z) := by
  rw [← classTensorMap_tensor_assoc τ μ hτ, ← classTensorMap_tensor τ μ hτ]
  simp only [Functor.map_comp]
  rw [← S.map_comp_assoc, Iso.hom_inv_id, S.map_id, Category.id_comp,
    ← reassoc_of% (hτl (β_ Y X).hom Z), ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc]

@[reassoc]
lemma classTensorMap_tensor' (μ : ∀ N N' : D, U.obj N ⊗ U.obj N' ⟶ U.obj (N ⊗ N'))
    (hτ : ∀ M N N' : D, τ M N ▷ U.obj N' ≫ τ (M ⊗ N) N' ≫ S.map (α_ M N N').hom =
      (α_ _ _ _).hom ≫ S.obj M ◁ μ N N' ≫ τ M (N ⊗ N'))
    {M : D} (c : 𝟙_ C ⟶ S.obj M) (N N' : D) :
    classTensorMap τ c N ▷ U.obj N' ≫ τ (M ⊗ N) N' =
      μ N N' ≫ classTensorMap τ c (N ⊗ N') ≫ S.map (α_ M N N').inv := by
  rw [← classTensorMap_tensor_assoc τ μ hτ, ← S.map_comp, Iso.hom_inv_id, S.map_id,
    Category.comp_id]

end Single

section Comp

variable {CB CW CV : Type*} [Category* CB] [Category* CW] [Category* CV]
  [MonoidalCategory CB] [MonoidalCategory CW] [MonoidalCategory CV]
  {aU aS : CW ⥤ CB} {bU bS : CV ⥤ CW} {sU sS : CV ⥤ CB}
  (τa : ∀ M N : CW, aS.obj M ⊗ aU.obj N ⟶ aS.obj (M ⊗ N))
  (τb : ∀ M N : CV, bS.obj M ⊗ bU.obj N ⟶ bS.obj (M ⊗ N))
  (τs : ∀ M N : CV, sS.obj M ⊗ sU.obj N ⟶ sS.obj (M ⊗ N))

@[reassoc]
lemma classTensorMap_comp (γ : ∀ N : CV, sU.obj N ⟶ aU.obj (bU.obj N))
    (ρ : ∀ M : CV, sS.obj M ⟶ aS.obj (bS.obj M))
    (hτa : ∀ {M M' : CW} (k : M ⟶ M') (N : CW),
      aS.map k ▷ aU.obj N ≫ τa M' N = τa M N ≫ aS.map (k ▷ N))
    (hcomp : ∀ M N : CV, τs M N ≫ ρ (M ⊗ N) =
      ρ M ▷ sU.obj N ≫ aS.obj (bS.obj M) ◁ γ N ≫ τa _ _ ≫ aS.map (τb M N))
    {M : CV} {M' : CW} (c : 𝟙_ CB ⟶ sS.obj M) (c' : 𝟙_ CB ⟶ aS.obj M') (k : M' ⟶ bS.obj M)
    (hc : c ≫ ρ M = c' ≫ aS.map k) (N : CV) :
    classTensorMap τs c N ≫ ρ (M ⊗ N) =
      γ N ≫ classTensorMap τa c' (bU.obj N) ≫ aS.map (k ▷ bU.obj N ≫ τb M N) := by
  simp only [classTensorMap, Category.assoc, hcomp]
  rw [← comp_whiskerRight_assoc, hc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc,
    comp_whiskerRight_assoc, reassoc_of% (hτa k _), aS.map_comp]

/-- `X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z)`. -/
def swapLeft {E : Type*} [Category* E] [MonoidalCategory E] [BraidedCategory E] (X Y Z : E) :
    X ⊗ (Y ⊗ Z) ⟶ Y ⊗ (X ⊗ Z) :=
  (α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom

lemma dm_naturality
    (μb : ∀ N N' : CV, bU.obj N ⊗ bU.obj N' ⟶ bU.obj (N ⊗ N'))
    (hτar : ∀ (M : CW) {N N' : CW} (g : N ⟶ N'),
      aS.obj M ◁ aU.map g ≫ τa M N' = τa M N ≫ aS.map (M ◁ g))
    (hτbr : ∀ (M : CV) {N N' : CV} (g : N ⟶ N'),
      bS.obj M ◁ bU.map g ≫ τb M N' = τb M N ≫ bS.map (M ◁ g))
    (hμbr : ∀ (X : CV) {Y Y' : CV} (g : Y ⟶ Y'),
      bU.obj X ◁ bU.map g ≫ μb X Y' = μb X Y ≫ bU.map (X ◁ g))
    {A C : CV} (c' : 𝟙_ CB ⟶ aS.obj (bU.obj A)) (d : 𝟙_ CW ⟶ bS.obj C) {N N' : CV}
    (g : N ⟶ N') :
    aU.map (bU.map g) ≫ classTensorMap τa c' (bU.obj N') ≫
        aS.map (μb A N' ≫ classTensorMap τb d (A ⊗ N')) =
      classTensorMap τa c' (bU.obj N) ≫
        aS.map (μb A N ≫ classTensorMap τb d (A ⊗ N) ≫ bS.map (C ◁ A ◁ g)) := by
  rw [classTensorMap_naturality_right_assoc τa hτar, ← aS.map_comp, reassoc_of% (hμbr A g),
    classTensorMap_naturality_right τb hτbr]

lemma μ_comp_map_swapLeft [BraidedCategory CW] [BraidedCategory CV]
    (μb : ∀ N N' : CV, bU.obj N ⊗ bU.obj N' ⟶ bU.obj (N ⊗ N')) [∀ N N', IsIso (μb N N')]
    (hμbl : ∀ {X X' : CV} (g : X ⟶ X') (Y : CV),
      bU.map g ▷ bU.obj Y ≫ μb X' Y = μb X Y ≫ bU.map (g ▷ Y))
    (hμba : ∀ X Y Z : CV, μb X Y ▷ bU.obj Z ≫ μb (X ⊗ Y) Z ≫ bU.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ bU.obj X ◁ μb Y Z ≫ μb X (Y ⊗ Z))
    (hμbβ : ∀ X Y : CV, μb X Y ≫ bU.map (β_ X Y).hom = (β_ _ _).hom ≫ μb Y X) (A X R : CV) :
    μb A (X ⊗ R) ≫ bU.map (swapLeft A X R) =
      bU.obj A ◁ inv (μb X R) ≫ swapLeft _ _ _ ≫ bU.obj X ◁ μb A R ≫ μb X (A ⊗ R) := by
  rw [← cancel_epi ((α_ _ _ _).hom ≫ bU.obj A ◁ μb X R)]
  simp only [Category.assoc]
  rw [← reassoc_of% (hμba A X R)]
  simp only [swapLeft, Functor.map_comp]
  rw [← bU.map_comp_assoc, Iso.hom_inv_id, bU.map_id, Category.id_comp,
    ← reassoc_of% (hμbl (β_ A X).hom R), ← comp_whiskerRight_assoc, hμbβ,
    comp_whiskerRight_assoc, hμba X A R]
  simp

/-- Swap-a. -/
lemma dm_swap_left [BraidedCategory CW] [BraidedCategory CV]
    (μa : ∀ N N' : CW, aU.obj N ⊗ aU.obj N' ⟶ aU.obj (N ⊗ N')) [∀ N N', IsIso (μa N N')]
    (μb : ∀ N N' : CV, bU.obj N ⊗ bU.obj N' ⟶ bU.obj (N ⊗ N')) [∀ N N', IsIso (μb N N')]
    (hτal : ∀ {M M' : CW} (k : M ⟶ M') (N : CW),
      aS.map k ▷ aU.obj N ≫ τa M' N = τa M N ≫ aS.map (k ▷ N))
    (hτar : ∀ (M : CW) {N N' : CW} (g : N ⟶ N'),
      aS.obj M ◁ aU.map g ≫ τa M N' = τa M N ≫ aS.map (M ◁ g))
    (hτaa : ∀ M N N' : CW, τa M N ▷ aU.obj N' ≫ τa (M ⊗ N) N' ≫ aS.map (α_ M N N').hom =
      (α_ _ _ _).hom ≫ aS.obj M ◁ μa N N' ≫ τa M (N ⊗ N'))
    (hτbr : ∀ (M : CV) {N N' : CV} (g : N ⟶ N'),
      bS.obj M ◁ bU.map g ≫ τb M N' = τb M N ≫ bS.map (M ◁ g))
    (hμbl : ∀ {X X' : CV} (g : X ⟶ X') (Y : CV),
      bU.map g ▷ bU.obj Y ≫ μb X' Y = μb X Y ≫ bU.map (g ▷ Y))
    (hμba : ∀ X Y Z : CV, μb X Y ▷ bU.obj Z ≫ μb (X ⊗ Y) Z ≫ bU.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ bU.obj X ◁ μb Y Z ≫ μb X (Y ⊗ Z))
    (hμbβ : ∀ X Y : CV, μb X Y ≫ bU.map (β_ X Y).hom = (β_ _ _).hom ≫ μb Y X)
    {X Y R C : CV} (c₁ : 𝟙_ CB ⟶ aS.obj (bU.obj Y)) (c₂ : 𝟙_ CB ⟶ aS.obj (bU.obj X))
    (d : 𝟙_ CW ⟶ bS.obj C) (ψ : aU.obj (bU.obj X) ⟶ aU.obj (bU.obj Y))
    (h : classTensorMap τa c₁ (bU.obj X) ≫ aS.map (β_ _ _).hom =
      ψ ≫ classTensorMap τa c₂ (bU.obj Y)) :
    classTensorMap τa c₁ (bU.obj (X ⊗ R)) ≫ aS.map (μb Y (X ⊗ R) ≫
        classTensorMap τb d (Y ⊗ (X ⊗ R)) ≫ bS.map (C ◁ swapLeft Y X R)) =
      aU.map (inv (μb X R)) ≫ inv (μa _ _) ≫ ψ ▷ _ ≫ μa _ _ ≫ aU.map (μb Y R) ≫
        classTensorMap τa c₂ (bU.obj (Y ⊗ R)) ≫
          aS.map (μb X (Y ⊗ R) ≫ classTensorMap τb d (X ⊗ (Y ⊗ R))) := by
  rw [← classTensorMap_naturality_right τb hτbr,
    reassoc_of% (μ_comp_map_swapLeft μb hμbl hμba hμbβ Y X R)]
  simp only [aS.map_comp]
  rw [← classTensorMap_naturality_right_assoc τa hτar]
  have hs := classTensorMap_tensor_swap τa μa hτal hτaa c₁ c₂ ψ h (bU.obj R)
  rw [← swapLeft] at hs
  congr 1
  rw [← cancel_epi (μa _ _), IsIso.hom_inv_id_assoc, reassoc_of% hs,
    ← classTensorMap_naturality_right_assoc τa hτar]

lemma swapLeft_whiskerRight_swapLeft {E : Type*} [Category* E] [MonoidalCategory E]
    [SymmetricCategory E] {X Y : E} (ψ : X ⟶ Y) (A R : E) :
    swapLeft A X R ≫ ψ ▷ (A ⊗ R) ≫ swapLeft Y A R = A ◁ ψ ▷ R := by
  simp only [swapLeft, whiskerRight_tensor, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc,
    ← BraidedCategory.braiding_naturality_right, Category.assoc, SymmetricCategory.symmetry,
    Category.comp_id]
  simp

lemma μ_swapLeft_whisker [SymmetricCategory CW] [BraidedCategory CV]
    (μb : ∀ N N' : CV, bU.obj N ⊗ bU.obj N' ⟶ bU.obj (N ⊗ N')) [∀ N N', IsIso (μb N N')]
    (hμbl : ∀ {X X' : CV} (g : X ⟶ X') (Y : CV),
      bU.map g ▷ bU.obj Y ≫ μb X' Y = μb X Y ≫ bU.map (g ▷ Y))
    (hμba : ∀ X Y Z : CV, μb X Y ▷ bU.obj Z ≫ μb (X ⊗ Y) Z ≫ bU.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ bU.obj X ◁ μb Y Z ≫ μb X (Y ⊗ Z))
    (hμbβ : ∀ X Y : CV, μb X Y ≫ bU.map (β_ X Y).hom = (β_ _ _).hom ≫ μb Y X)
    {A X Y R : CV} (ψ : bU.obj X ⟶ bU.obj Y) :
    μb A (X ⊗ R) ≫ bU.map (swapLeft A X R) ≫ inv (μb X (A ⊗ R)) ≫ ψ ▷ bU.obj (A ⊗ R) ≫
        μb Y (A ⊗ R) ≫ bU.map (swapLeft Y A R) =
      bU.obj A ◁ (inv (μb X R) ≫ ψ ▷ bU.obj R ≫ μb Y R) ≫ μb A (Y ⊗ R) := by
  rw [reassoc_of% (μ_comp_map_swapLeft μb hμbl hμba hμbβ A X R),
    μ_comp_map_swapLeft μb hμbl hμba hμbβ Y A R]
  simp only [IsIso.hom_inv_id_assoc]
  rw [← whisker_exchange_assoc, ← whiskerLeft_comp_assoc, IsIso.hom_inv_id, whiskerLeft_id,
    Category.id_comp, reassoc_of% (swapLeft_whiskerRight_swapLeft ψ (bU.obj A) (bU.obj R))]
  simp only [whiskerLeft_comp, Category.assoc]

/-- Swap-b. -/
lemma dm_swap_right [SymmetricCategory CW] [SymmetricCategory CV]
    (μb : ∀ N N' : CV, bU.obj N ⊗ bU.obj N' ⟶ bU.obj (N ⊗ N')) [∀ N N', IsIso (μb N N')]
    (hτar : ∀ (M : CW) {N N' : CW} (g : N ⟶ N'),
      aS.obj M ◁ aU.map g ≫ τa M N' = τa M N ≫ aS.map (M ◁ g))
    (hτbl : ∀ {M M' : CV} (k : M ⟶ M') (N : CV),
      bS.map k ▷ bU.obj N ≫ τb M' N = τb M N ≫ bS.map (k ▷ N))
    (hτbr : ∀ (M : CV) {N N' : CV} (g : N ⟶ N'),
      bS.obj M ◁ bU.map g ≫ τb M N' = τb M N ≫ bS.map (M ◁ g))
    (hτba : ∀ M N N' : CV, τb M N ▷ bU.obj N' ≫ τb (M ⊗ N) N' ≫ bS.map (α_ M N N').hom =
      (α_ _ _ _).hom ≫ bS.obj M ◁ μb N N' ≫ τb M (N ⊗ N'))
    (hμbl : ∀ {X X' : CV} (g : X ⟶ X') (Y : CV),
      bU.map g ▷ bU.obj Y ≫ μb X' Y = μb X Y ≫ bU.map (g ▷ Y))
    (hμba : ∀ X Y Z : CV, μb X Y ▷ bU.obj Z ≫ μb (X ⊗ Y) Z ≫ bU.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ bU.obj X ◁ μb Y Z ≫ μb X (Y ⊗ Z))
    (hμbβ : ∀ X Y : CV, μb X Y ≫ bU.map (β_ X Y).hom = (β_ _ _).hom ≫ μb Y X)
    {A X Y R : CV} (c : 𝟙_ CB ⟶ aS.obj (bU.obj A)) (d₁ : 𝟙_ CW ⟶ bS.obj Y)
    (d₂ : 𝟙_ CW ⟶ bS.obj X) (ψ : bU.obj X ⟶ bU.obj Y)
    (h : classTensorMap τb d₁ X ≫ bS.map (β_ Y X).hom = ψ ≫ classTensorMap τb d₂ Y) :
    classTensorMap τa c (bU.obj (X ⊗ R)) ≫ aS.map (μb A (X ⊗ R) ≫
        classTensorMap τb d₁ (A ⊗ (X ⊗ R)) ≫
          bS.map (Y ◁ swapLeft A X R ≫ swapLeft Y X (A ⊗ R) ≫ X ◁ swapLeft Y A R)) =
      aU.map (inv (μb X R) ≫ ψ ▷ bU.obj R ≫ μb Y R) ≫ classTensorMap τa c (bU.obj (Y ⊗ R)) ≫
        aS.map (μb A (Y ⊗ R) ≫ classTensorMap τb d₂ (A ⊗ (Y ⊗ R))) := by
  have hs := classTensorMap_tensor_swap τb μb hτbl hτba d₁ d₂ ψ h (A ⊗ R)
  rw [← swapLeft, ← cancel_epi (inv (μb X (A ⊗ R))), IsIso.inv_hom_id_assoc] at hs
  simp only [bS.map_comp]
  rw [← classTensorMap_naturality_right_assoc τb hτbr d₁ (swapLeft A X R), reassoc_of% hs,
    ← classTensorMap_naturality_right τb hτbr d₂ (swapLeft Y A R)]
  rw [reassoc_of% (μ_swapLeft_whisker μb hμbl hμba hμbβ ψ), aS.map_comp,
    ← classTensorMap_naturality_right_assoc τa hτar]

lemma psi_identity [SymmetricCategory CB] [BraidedCategory CW] [BraidedCategory CV]
    (μa : ∀ N N' : CW, aU.obj N ⊗ aU.obj N' ⟶ aU.obj (N ⊗ N')) [∀ N N', IsIso (μa N N')]
    (μb : ∀ N N' : CV, bU.obj N ⊗ bU.obj N' ⟶ bU.obj (N ⊗ N')) [∀ N N', IsIso (μb N N')]
    (hμal : ∀ {X X' : CW} (g : X ⟶ X') (Y : CW),
      aU.map g ▷ aU.obj Y ≫ μa X' Y = μa X Y ≫ aU.map (g ▷ Y))
    (hμaβ : ∀ X Y : CW, μa X Y ≫ aU.map (β_ X Y).hom = (β_ _ _).hom ≫ μa Y X)
    (hμbβ : ∀ X Y : CV, μb X Y ≫ bU.map (β_ X Y).hom = (β_ _ _).hom ≫ μb Y X)
    {Aω Cω AT CT : CV} (ψa : aU.obj (bU.obj Aω) ⟶ aU.obj (bU.obj AT))
    (ψb : bU.obj Cω ⟶ bU.obj CT) :
    aU.map (bU.map (β_ Cω Aω).hom) ≫ (aU.map (inv (μb Aω Cω)) ≫ inv (μa _ _) ≫ ψa ▷ _ ≫
        μa _ _ ≫ aU.map (μb AT Cω)) ≫ aU.map (bU.map (β_ AT Cω).hom) ≫
        aU.map (inv (μb Cω AT) ≫ ψb ▷ bU.obj AT ≫ μb CT AT) =
      aU.map (inv (μb Cω Aω)) ≫ inv (μa _ _) ≫ (aU.map ψb ⊗ₘ ψa) ≫ μa _ _ ≫
        aU.map (μb CT AT) := by
  have e₁ : bU.map (β_ Cω Aω).hom ≫ inv (μb Aω Cω) = inv (μb Cω Aω) ≫ (β_ _ _).hom := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← hμbβ, IsIso.inv_hom_id_assoc]
  have e₂ : μb AT Cω ≫ bU.map (β_ AT Cω).hom ≫ inv (μb Cω AT) = (β_ _ _).hom := by
    rw [reassoc_of% (hμbβ AT Cω), IsIso.hom_inv_id, Category.comp_id]
  have e₃ : aU.map (β_ (bU.obj Cω) (bU.obj Aω)).hom ≫ inv (μa (bU.obj Aω) (bU.obj Cω)) =
      inv (μa _ _) ≫ (β_ _ _).hom := by
    rw [IsIso.comp_inv_eq, Category.assoc, ← hμaβ, IsIso.inv_hom_id_assoc]
  simp only [Functor.map_comp, Category.assoc]
  rw [← aU.map_comp_assoc, e₁, aU.map_comp_assoc, reassoc_of% e₃]
  rw [← aU.map_comp_assoc (μb AT Cω), ← aU.map_comp_assoc (μb AT Cω ≫ _), Category.assoc, e₂,
    reassoc_of% (hμaβ (bU.obj AT) (bU.obj Cω)), ← reassoc_of% (hμal ψb (bU.obj AT))]
  congr 2
  rw [← BraidedCategory.braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc,
    MonoidalCategory.tensorHom_def', Category.assoc]

section Perm

variable {E : Type*} [Category* E] [MonoidalCategory E] [SymmetricCategory E]


lemma perm_aux₁ (X Y Z : E) :
    X ◁ (β_ Y Z).hom ≫ swapLeft X Z Y ≫ Z ◁ (β_ X Y).hom ≫ swapLeft Z Y X =
      (β_ X (Y ⊗ Z)).hom ≫ (α_ Y Z X).hom := by
  simp only [swapLeft]
  have h := BraidedCategory.yang_baxter X Y Z
  simp only [← Category.assoc] at h ⊢
  rw [← h]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    SymmetricCategory.symmetry, id_whiskerRight, Category.id_comp]
  rw [BraidedCategory.braiding_tensor_right_hom]
  simp

lemma perm_aux₂ (X Y Z R : E) :
    swapLeft X Y (Z ⊗ R) ≫ Y ◁ swapLeft X Z R ≫ (α_ Y Z (X ⊗ R)).inv =
      X ◁ (α_ Y Z R).inv ≫ (α_ X (Y ⊗ Z) R).inv ≫ (β_ X (Y ⊗ Z)).hom ▷ R ≫
        (α_ (Y ⊗ Z) X R).hom := by
  simp only [swapLeft, BraidedCategory.braiding_tensor_right_hom]
  monoidal

lemma perm_identity (Cω Aω CT AT : E) :
    (α_ CT AT (Cω ⊗ Aω)).inv ≫ (β_ (CT ⊗ AT) (Cω ⊗ Aω)).hom =
      (CT ◁ AT ◁ (β_ Cω Aω).hom ≫ CT ◁ swapLeft AT Aω Cω ≫ CT ◁ Aω ◁ (β_ AT Cω).hom ≫
        CT ◁ swapLeft Aω Cω AT ≫ swapLeft CT Cω (Aω ⊗ AT) ≫ Cω ◁ swapLeft CT Aω AT) ≫
        (α_ Cω Aω (CT ⊗ AT)).inv := by
  simp only [← whiskerLeft_comp_assoc, Category.assoc]
  rw [perm_aux₂, perm_aux₁, BraidedCategory.braiding_tensor_left_hom]
  simp

end Perm

theorem classTensorMap_comp_braiding [SymmetricCategory CB] [SymmetricCategory CW]
    [SymmetricCategory CV]
    (μa : ∀ N N' : CW, aU.obj N ⊗ aU.obj N' ⟶ aU.obj (N ⊗ N')) [∀ N N', IsIso (μa N N')]
    (μb : ∀ N N' : CV, bU.obj N ⊗ bU.obj N' ⟶ bU.obj (N ⊗ N')) [∀ N N', IsIso (μb N N')]
    (γ : ∀ N : CV, sU.obj N ≅ aU.obj (bU.obj N)) (ρ : ∀ M : CV, sS.obj M ≅ aS.obj (bS.obj M))
    (hτal : ∀ {M M' : CW} (k : M ⟶ M') (N : CW),
      aS.map k ▷ aU.obj N ≫ τa M' N = τa M N ≫ aS.map (k ▷ N))
    (hτar : ∀ (M : CW) {N N' : CW} (g : N ⟶ N'),
      aS.obj M ◁ aU.map g ≫ τa M N' = τa M N ≫ aS.map (M ◁ g))
    (hτaa : ∀ M N N' : CW, τa M N ▷ aU.obj N' ≫ τa (M ⊗ N) N' ≫ aS.map (α_ M N N').hom =
      (α_ _ _ _).hom ≫ aS.obj M ◁ μa N N' ≫ τa M (N ⊗ N'))
    (hτbl : ∀ {M M' : CV} (k : M ⟶ M') (N : CV),
      bS.map k ▷ bU.obj N ≫ τb M' N = τb M N ≫ bS.map (k ▷ N))
    (hτbr : ∀ (M : CV) {N N' : CV} (g : N ⟶ N'),
      bS.obj M ◁ bU.map g ≫ τb M N' = τb M N ≫ bS.map (M ◁ g))
    (hτba : ∀ M N N' : CV, τb M N ▷ bU.obj N' ≫ τb (M ⊗ N) N' ≫ bS.map (α_ M N N').hom =
      (α_ _ _ _).hom ≫ bS.obj M ◁ μb N N' ≫ τb M (N ⊗ N'))
    (hcomp : ∀ M N : CV, τs M N ≫ (ρ (M ⊗ N)).hom =
      (ρ M).hom ▷ sU.obj N ≫ aS.obj (bS.obj M) ◁ (γ N).hom ≫ τa _ _ ≫ aS.map (τb M N))
    (hρ : ∀ {M M' : CV} (k : M ⟶ M'), sS.map k ≫ (ρ M').hom = (ρ M).hom ≫ aS.map (bS.map k))
    (hμal : ∀ {X X' : CW} (g : X ⟶ X') (Y : CW),
      aU.map g ▷ aU.obj Y ≫ μa X' Y = μa X Y ≫ aU.map (g ▷ Y))
    (hμaβ : ∀ X Y : CW, μa X Y ≫ aU.map (β_ X Y).hom = (β_ _ _).hom ≫ μa Y X)
    (hμbl : ∀ {X X' : CV} (g : X ⟶ X') (Y : CV),
      bU.map g ▷ bU.obj Y ≫ μb X' Y = μb X Y ≫ bU.map (g ▷ Y))
    (hμbr : ∀ (X : CV) {Y Y' : CV} (g : Y ⟶ Y'),
      bU.obj X ◁ bU.map g ≫ μb X Y' = μb X Y ≫ bU.map (X ◁ g))
    (hμba : ∀ X Y Z : CV, μb X Y ▷ bU.obj Z ≫ μb (X ⊗ Y) Z ≫ bU.map (α_ X Y Z).hom =
      (α_ _ _ _).hom ≫ bU.obj X ◁ μb Y Z ≫ μb X (Y ⊗ Z))
    (hμbβ : ∀ X Y : CV, μb X Y ≫ bU.map (β_ X Y).hom = (β_ _ _).hom ≫ μb Y X)
    {Aω Cω AT CT : CV} (c'ω : 𝟙_ CB ⟶ aS.obj (bU.obj Aω)) (c'T : 𝟙_ CB ⟶ aS.obj (bU.obj AT))
    (dω : 𝟙_ CW ⟶ bS.obj Cω) (dT : 𝟙_ CW ⟶ bS.obj CT)
    (cω : 𝟙_ CB ⟶ sS.obj (Cω ⊗ Aω)) (cT : 𝟙_ CB ⟶ sS.obj (CT ⊗ AT))
    (hcω : cω ≫ (ρ _).hom = c'ω ≫ aS.map (classTensorMap τb dω Aω))
    (hcT : cT ≫ (ρ _).hom = c'T ≫ aS.map (classTensorMap τb dT AT))
    (ψa : aU.obj (bU.obj Aω) ⟶ aU.obj (bU.obj AT)) (ψb : bU.obj Cω ⟶ bU.obj CT)
    (hEa : classTensorMap τa c'T (bU.obj Aω) ≫ aS.map (β_ _ _).hom =
      ψa ≫ classTensorMap τa c'ω (bU.obj AT))
    (hEb : classTensorMap τb dT Cω ≫ bS.map (β_ _ _).hom = ψb ≫ classTensorMap τb dω CT) :
    classTensorMap τs cT (Cω ⊗ Aω) ≫ sS.map (β_ (CT ⊗ AT) (Cω ⊗ Aω)).hom =
      ((γ _).hom ≫ aU.map (inv (μb Cω Aω)) ≫ inv (μa _ _) ≫ (aU.map ψb ⊗ₘ ψa) ≫ μa _ _ ≫
        aU.map (μb CT AT) ≫ (γ _).inv) ≫ classTensorMap τs cω (CT ⊗ AT) := by
  rw [← cancel_mono (ρ _).hom, Category.assoc, hρ,
    classTensorMap_comp_assoc τa τb τs (fun N ↦ (γ N).hom) (fun M ↦ (ρ M).hom) hτal hcomp cT c'T _
      hcT, Category.assoc, Category.assoc,
    classTensorMap_comp τa τb τs (fun N ↦ (γ N).hom) (fun M ↦ (ρ M).hom) hτal hcomp cω c'ω _ hcω,
    Category.assoc]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [classTensorMap_tensor' τb μb hτba, classTensorMap_tensor' τb μb hτba]
  congr 1
  have hQ := perm_identity Cω Aω CT AT
  have h1 := dm_naturality τa τb μb hτar hτbr hμbr c'T dT (β_ Cω Aω).hom
  have h2 := dm_swap_left τa τb μa μb hτal hτar hτaa hτbr hμbl hμba hμbβ (X := Aω) (Y := AT)
    (R := Cω) (C := CT) c'T c'ω dT ψa hEa
  have h3 := dm_naturality τa τb μb hτar hτbr hμbr c'ω dT (β_ AT Cω).hom
  have h4 := dm_swap_right τa τb μb hτar hτbl hτbr hτba hμbl hμba hμbβ (A := Aω) (X := Cω)
    (Y := CT) (R := AT) c'ω dT dω ψb hEb
  have h5 := psi_identity μa μb hμal hμaβ hμbβ ψa ψb
  have e : aS.map (μb AT (Cω ⊗ Aω) ≫ classTensorMap τb dT (AT ⊗ (Cω ⊗ Aω)) ≫
      bS.map (α_ CT AT (Cω ⊗ Aω)).inv) ≫ aS.map (bS.map (β_ (CT ⊗ AT) (Cω ⊗ Aω)).hom) =
      aS.map (μb AT (Cω ⊗ Aω) ≫ classTensorMap τb dT (AT ⊗ (Cω ⊗ Aω)) ≫
        bS.map (CT ◁ AT ◁ (β_ Cω Aω).hom ≫ CT ◁ swapLeft AT Aω Cω ≫ CT ◁ Aω ◁ (β_ AT Cω).hom ≫
        CT ◁ swapLeft Aω Cω AT ≫ swapLeft CT Cω (Aω ⊗ AT) ≫ Cω ◁ swapLeft CT Aω AT)) ≫
        aS.map (bS.map (α_ Cω Aω (CT ⊗ AT)).inv) := by
    simp only [← Functor.map_comp, Category.assoc, hQ]
  rw [e]
  simp only [Functor.map_comp, Category.assoc] at h1 h2 h3 h4 h5 ⊢
  rw [← reassoc_of% h1, reassoc_of% h2, ← reassoc_of% h3, reassoc_of% h4, reassoc_of% h5]

end Comp

section Transport

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory D] {U S : D ⥤ C} (τ : ∀ M N : D, S.obj M ⊗ U.obj N ⟶ S.obj (M ⊗ N))

lemma classTensorMap_braiding_transport
    (hτl : ∀ {M M' : D} (k : M ⟶ M') (N : D),
      S.map k ▷ U.obj N ≫ τ M' N = τ M N ≫ S.map (k ▷ N))
    (hτr : ∀ (M : D) {N N' : D} (g : N ⟶ N'),
      S.obj M ◁ U.map g ≫ τ M N' = τ M N ≫ S.map (M ◁ g))
    {X Y X' Y' : D} (c₁ : 𝟙_ C ⟶ S.obj Y) (c₂ : 𝟙_ C ⟶ S.obj X) (ψ : U.obj X ⟶ U.obj Y)
    (h : classTensorMap τ c₁ X ≫ S.map (β_ Y X).hom = ψ ≫ classTensorMap τ c₂ Y)
    (u : X ≅ X') (v : Y ≅ Y') :
    classTensorMap τ (c₁ ≫ S.map v.hom) X' ≫ S.map (β_ Y' X').hom =
      (U.map u.inv ≫ ψ ≫ U.map v.hom) ≫ classTensorMap τ (c₂ ≫ S.map u.hom) Y' := by
  have h₁ := classTensorMap_naturality_right τ hτr c₁ u.hom
  rw [← cancel_epi (U.map u.hom), Category.assoc, ← U.map_comp_assoc, u.hom_inv_id, U.map_id,
    Category.id_comp,
    classTensorMap_comp_map τ hτl, classTensorMap_comp_map τ hτl]
  simp only [Category.assoc]
  rw [reassoc_of% h₁, ← S.map_comp, ← S.map_comp, whisker_exchange_assoc,
    BraidedCategory.braiding_naturality_right, BraidedCategory.braiding_naturality_left_assoc,
    S.map_comp, reassoc_of% h, S.map_comp, ← classTensorMap_naturality_right_assoc τ hτr]

/-- The relation of `CategoryTheory.classTensorMap_braiding_transport` holds for the composite
`U X ≅ 𝟙 ⊗ U X ⟶ S Y ⊗ U X ⟶ S (Y ⊗ X) ⟶ S (X ⊗ Y) ⟶ S X ⊗ U Y ≅ 𝟙 ⊗ U Y ≅ U Y` built from a class
`c₁ : 𝟙 ⟶ S Y` and an isomorphism `e : S X ≅ 𝟙`. -/
lemma classTensorMap_braiding_of_eq {X Y : D} (c₁ : 𝟙_ C ⟶ S.obj Y) (e : S.obj X ≅ 𝟙_ C)
    (φ : U.obj X ⟶ U.obj Y) [IsIso (τ X Y)]
    (hφ : φ = (λ_ _).inv ≫ c₁ ▷ _ ≫ τ Y X ≫ S.map (β_ Y X).hom ≫ inv (τ X Y) ≫ e.hom ▷ _ ≫
      (λ_ _).hom) :
    classTensorMap τ c₁ X ≫ S.map (β_ Y X).hom = φ ≫ classTensorMap τ e.inv Y := by
  subst hφ
  simp [classTensorMap]

end Transport

section BaseChange

variable {CB CQ CW CV : Type*} [Category* CB] [Category* CQ] [Category* CW] [Category* CV]
  [MonoidalCategory CB] [MonoidalCategory CQ] [MonoidalCategory CW] [MonoidalCategory CV]
  {tU tS : CQ ⥤ CB} {pU : CB ⥤ CW} {qU : CQ ⥤ CV} {bU bS : CV ⥤ CW}
  (τt : ∀ M N : CQ, tS.obj M ⊗ tU.obj N ⟶ tS.obj (M ⊗ N))
  (τb : ∀ M N : CV, bS.obj M ⊗ bU.obj N ⟶ bS.obj (M ⊗ N))
  (Ex : ∀ M : CQ, pU.obj (tS.obj M) ⟶ bS.obj (qU.obj M))
  (pδ : ∀ X Y : CB, pU.obj (X ⊗ Y) ⟶ pU.obj X ⊗ pU.obj Y)
  (qδ : ∀ X Y : CQ, qU.obj (X ⊗ Y) ⟶ qU.obj X ⊗ qU.obj Y)
  (κ : ∀ N : CQ, pU.obj (tU.obj N) ≅ bU.obj (qU.obj N)) (pε : 𝟙_ CW ⟶ pU.obj (𝟙_ CB))

lemma classTensorMap_baseChange
    (hbc : ∀ M N : CQ, pU.map (τt M N) ≫ Ex (M ⊗ N) ≫ bS.map (qδ M N) =
      pδ _ _ ≫ Ex M ▷ _ ≫ _ ◁ (κ N).hom ≫ τb (qU.obj M) (qU.obj N))
    (hpl : ∀ X : CB, pU.map (λ_ X).inv ≫ pδ (𝟙_ CB) X = (λ_ _).inv ≫ pε ▷ pU.obj X)
    (hpδ : ∀ {X X' : CB} (f : X ⟶ X') (Y : CB),
      pU.map (f ▷ Y) ≫ pδ X' Y = pδ X Y ≫ pU.map f ▷ pU.obj Y)
    {M : CQ} (c : 𝟙_ CB ⟶ tS.obj M) (N : CQ) :
    pU.map (classTensorMap τt c N) ≫ Ex (M ⊗ N) ≫ bS.map (qδ M N) =
      (κ N).hom ≫ classTensorMap τb (pε ≫ pU.map c ≫ Ex M) (qU.obj N) := by
  simp only [classTensorMap, Functor.map_comp, Category.assoc, hbc]
  rw [reassoc_of% (hpδ c (tU.obj N)), reassoc_of% (hpl (tU.obj N)),
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  simp only [comp_whiskerRight, Category.assoc]

lemma classTensorMap_braiding_baseChange [BraidedCategory CQ] [BraidedCategory CV]
    (hEx : ∀ {M M' : CQ} (k : M ⟶ M'), pU.map (tS.map k) ≫ Ex M' = Ex M ≫ bS.map (qU.map k))
    (hbc : ∀ M N : CQ, pU.map (τt M N) ≫ Ex (M ⊗ N) ≫ bS.map (qδ M N) =
      pδ _ _ ≫ Ex M ▷ _ ≫ _ ◁ (κ N).hom ≫ τb (qU.obj M) (qU.obj N))
    (hpl : ∀ X : CB, pU.map (λ_ X).inv ≫ pδ (𝟙_ CB) X = (λ_ _).inv ≫ pε ▷ pU.obj X)
    (hpδ : ∀ {X X' : CB} (f : X ⟶ X') (Y : CB),
      pU.map (f ▷ Y) ≫ pδ X' Y = pδ X Y ≫ pU.map f ▷ pU.obj Y)
    (hqβ : ∀ X Y : CQ, qU.map (β_ X Y).hom ≫ qδ Y X = qδ X Y ≫ (β_ _ _).hom)
    {X Y : CQ} (c₁ : 𝟙_ CB ⟶ tS.obj Y) (c₂ : 𝟙_ CB ⟶ tS.obj X) (ψ : tU.obj X ⟶ tU.obj Y)
    (h : classTensorMap τt c₁ X ≫ tS.map (β_ Y X).hom = ψ ≫ classTensorMap τt c₂ Y) :
    classTensorMap τb (pε ≫ pU.map c₁ ≫ Ex Y) (qU.obj X) ≫ bS.map (β_ _ _).hom =
      ((κ X).inv ≫ pU.map ψ ≫ (κ Y).hom) ≫
        classTensorMap τb (pε ≫ pU.map c₂ ≫ Ex X) (qU.obj Y) := by
  have h₁ := congrArg pU.map h
  rw [pU.map_comp, pU.map_comp] at h₁
  have h₂ := h₁ =≫ (Ex (X ⊗ Y) ≫ bS.map (qδ X Y))
  simp only [Category.assoc] at h₂
  rw [reassoc_of% (hEx (β_ Y X).hom), ← bS.map_comp, hqβ, bS.map_comp,
    reassoc_of% (classTensorMap_baseChange τt τb Ex pδ qδ κ pε hbc hpl hpδ c₁ X),
    classTensorMap_baseChange τt τb Ex pδ qδ κ pε hbc hpl hpδ c₂ Y] at h₂
  rw [← cancel_epi (κ X).hom]
  simpa using h₂

end BaseChange

end CategoryTheory

namespace AlgebraicGeometry.Etale

section TensorMapAssoc

variable {A : Type*} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A] [Etale.UpperStarPreservesFlat A]
  {FC : A → A → Type*} {CC : A → Type (u + 1)}
  [∀ (P Q : A), FunLike (FC P Q) (CC P) (CC Q)] [ConcreteCategory.{u + 1} A FC]
  [(CategoryTheory.forget A).ReflectsIsomorphisms]
  [PreservesFilteredColimitsOfSize.{u + 1, u + 1} (CategoryTheory.forget A)]
  [∀ Z : Scheme.{u}, Z.smallEtaleTopology.HasSheafCompose (CategoryTheory.forget A)]

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] Etale.sheafBraidedCategory

variable {X Y : Scheme.{u}} {f : X ⟶ Y} [HasCompactification f]
  [IsIso (projectionMap A f)]
  {G : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A) ⥤
    _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)} (adj : R(f)_![A] ⊣ G)

set_option maxHeartbeats 4000000 in
-- The kernel check of the associativity rewriting chain is long.
/-- **Associativity of the tensor map** `G M ⊗ᴸ Lf^* N ⟶ G(M ⊗ᴸ N)` of a right adjoint of `Rf_!`,
for an associative projection map
(`CategoryTheory.Adjunction.projectionTensorMap_assoc`). -/
lemma lowerShriekRightAdjointTensorMap_assoc (hassoc : ProjectionMapAssociativity A f)
    (M N N' : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
    lowerShriekRightAdjointTensorMap adj M N ▷ (L((f)^*[A])).obj N' ≫
        lowerShriekRightAdjointTensorMap adj (M ⊗ N) N' ≫ G.map (α_ M N N').hom =
      (α_ _ _ _).hom ≫ G.obj M ◁ inv (leftDerivedUpperStarTensorIso A f N N').hom ≫
        lowerShriekRightAdjointTensorMap adj M (N ⊗ N') :=
  @Adjunction.projectionTensorMap_assoc _ _ _ _ _ _ _ _ _ adj _
    (fun M N ↦ NatIso.isIso_app_of_isIso ((projectionMap A f).app M) N)
    (projectionMap_app_app_naturality_left f)
    (fun N N' ↦ (leftDerivedUpperStarTensorIso A f N N').hom) _ hassoc.assoc M N N'

end TensorMapAssoc

end AlgebraicGeometry.Etale

attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance] DerivedCategory.braidedCategory'

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

set_option hygiene false in
local notation "𝐃(" X ")" =>
  _root_.DerivedCategory (Sheaf (Scheme.smallEtaleTopology X) (ModuleCat.{u + 1} Λ))


section TensorMapEtale

variable {Λ} {V B : Scheme.{u}} (s : B ⟶ V) [HasCompactification s]

private lemma isIso_projectionMap_app_app :
    ∀ (M : 𝐃(B)) (N : 𝐃(V)), IsIso (((projectionMap (ModuleCat.{u + 1} Λ) s).app M).app N) :=
  fun _ _ ↦ inferInstance

private lemma tensorMap_naturality_left {M M' : 𝐃(V)} (k : M ⟶ M') (N : 𝐃(V)) :
    (R(s)^![Λ]).map k ▷ (L((s)^*[ModuleCat.{u + 1} Λ])).obj N ≫
        rightDerivedUpperShriekTensorMap s M' N =
      rightDerivedUpperShriekTensorMap s M N ≫ (R(s)^![Λ]).map (k ▷ N) :=
  @Adjunction.projectionTensorMap_naturality_left _ _ _ _ _ _ _ _ _
    (rightDerivedUpperShriekAdjunction Λ s) _ (isIso_projectionMap_app_app s)
    (projectionMap_app_app_naturality_left s) _ _ k N

private lemma tensorMap_naturality_right (M : 𝐃(V)) {N N' : 𝐃(V)} (g : N ⟶ N') :
    (R(s)^![Λ]).obj M ◁ (L((s)^*[ModuleCat.{u + 1} Λ])).map g ≫
        rightDerivedUpperShriekTensorMap s M N' =
      rightDerivedUpperShriekTensorMap s M N ≫ (R(s)^![Λ]).map (M ◁ g) :=
  @Adjunction.projectionTensorMap_naturality_right _ _ _ _ _ _ _ _ _
    (rightDerivedUpperShriekAdjunction Λ s) _ (isIso_projectionMap_app_app s)
    (projectionMap_app_app_naturality_right s) M _ _ g

private lemma tensorMap_assoc (M N N' : 𝐃(V)) :
    rightDerivedUpperShriekTensorMap s M N ▷ (L((s)^*[ModuleCat.{u + 1} Λ])).obj N' ≫
        rightDerivedUpperShriekTensorMap s (M ⊗ N) N' ≫ (R(s)^![Λ]).map (α_ M N N').hom =
      (α_ _ _ _).hom ≫ _ ◁ inv (leftDerivedUpperStarTensorIso _ s N N').hom ≫
        rightDerivedUpperShriekTensorMap s M (N ⊗ N') :=
  lowerShriekRightAdjointTensorMap_assoc _ (projectionMapAssociativity Λ s) M N N'

end TensorMapEtale

section Pullback

variable {Λ} {X Y : Scheme.{u}} (h : X ⟶ Y)

omit [Finite Λ] in
private lemma tensorIso_inv_naturality_left {K K' : 𝐃(Y)} (k : K ⟶ K') (M : 𝐃(Y)) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map k ▷ _ ≫ inv (leftDerivedUpperStarTensorIso _ h K' M).hom =
      inv (leftDerivedUpperStarTensorIso _ h K M).hom ≫
        (L((h)^*[ModuleCat.{u + 1} Λ])).map (k ▷ M) := by
  rw [IsIso.Iso.inv_hom, IsIso.Iso.inv_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (leftDerivedUpperStarTensorIso_hom_naturality_left h k M).symm

omit [Finite Λ] in
private lemma tensorIso_inv_naturality_right (K : 𝐃(Y)) {M M' : 𝐃(Y)} (k : M ⟶ M') :
    _ ◁ (L((h)^*[ModuleCat.{u + 1} Λ])).map k ≫ inv (leftDerivedUpperStarTensorIso _ h K M').hom =
      inv (leftDerivedUpperStarTensorIso _ h K M).hom ≫
        (L((h)^*[ModuleCat.{u + 1} Λ])).map (K ◁ k) := by
  rw [IsIso.Iso.inv_hom, IsIso.Iso.inv_hom, Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  exact (leftDerivedUpperStarTensorIso_hom_naturality_right h K k).symm

omit [Finite Λ] in
private lemma tensorIso_inv_assoc (K M N : 𝐃(Y)) :
    inv (leftDerivedUpperStarTensorIso _ h K M).hom ▷ _ ≫
        inv (leftDerivedUpperStarTensorIso _ h (K ⊗ M) N).hom ≫
        (L((h)^*[ModuleCat.{u + 1} Λ])).map (α_ K M N).hom =
      (α_ _ _ _).hom ≫ _ ◁ inv (leftDerivedUpperStarTensorIso _ h M N).hom ≫
        inv (leftDerivedUpperStarTensorIso _ h K (M ⊗ N)).hom := by
  let := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ) h
  have h₁ := Functor.OplaxMonoidal.associativity (L((h)^*[ModuleCat.{u + 1} Λ])) K M N
  have h₂ : ∀ K M : 𝐃(Y), Functor.OplaxMonoidal.δ (L((h)^*[ModuleCat.{u + 1} Λ])) K M =
      (leftDerivedUpperStarTensorIso _ h K M).hom := fun _ _ ↦ rfl
  simp only [h₂] at h₁
  rw [← cancel_epi ((leftDerivedUpperStarTensorIso _ h (K ⊗ M) N).hom ≫
    (leftDerivedUpperStarTensorIso _ h K M).hom ▷ _)]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, ← comp_whiskerRight_assoc,
    IsIso.hom_inv_id, id_whiskerRight, Category.id_comp]
  rw [← cancel_mono ((leftDerivedUpperStarTensorIso _ h K (M ⊗ N)).hom ≫
    _ ◁ (leftDerivedUpperStarTensorIso _ h M N).hom)]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc, ← whiskerLeft_comp, IsIso.inv_hom_id,
    whiskerLeft_id, Category.comp_id]
  rw [← h₁]

omit [Finite Λ] in
private lemma tensorIso_hom_leftUnitor_inv (X : 𝐃(Y)) :
    (L((h)^*[ModuleCat.{u + 1} Λ])).map (λ_ X).inv ≫
        (leftDerivedUpperStarTensorIso _ h (𝟙_ _) X).hom =
      (λ_ _).inv ≫ (leftDerivedUpperStarConstantComplexIso Λ h).inv ▷ _ := by
  let := leftDerivedUpperStarOplaxMonoidal (ModuleCat.{u + 1} Λ) h
  have := isIso_leftDerivedUpperStarOplaxMonoidal_η (ModuleCat.{u + 1} Λ) h
  have h₁ := Functor.OplaxMonoidal.left_unitality (L((h)^*[ModuleCat.{u + 1} Λ])) X
  have h₂ : Functor.OplaxMonoidal.η (L((h)^*[ModuleCat.{u + 1} Λ])) ≫
      (leftDerivedUpperStarConstantComplexIso Λ h).inv = 𝟙 _ :=
    (leftDerivedUpperStarConstantComplexIso Λ h).hom_inv_id
  rw [h₁]
  dsimp only [constantComplex] at h₂ ⊢
  simp only [Category.assoc, ← comp_whiskerRight, h₂, id_whiskerRight, Category.comp_id]
  rfl

omit [Finite Λ] in
private lemma tensorIso_inv_braiding (K M : 𝐃(Y)) :
    inv (leftDerivedUpperStarTensorIso _ h K M).hom ≫
        (L((h)^*[ModuleCat.{u + 1} Λ])).map (β_ K M).hom =
      (β_ _ _).hom ≫ inv (leftDerivedUpperStarTensorIso _ h M K).hom := by
  have h₁ := leftDerivedUpperStar_map_derivedTensorBraiding_comp_tensorComparison h K M
  rw [IsIso.eq_comp_inv, Category.assoc, IsIso.inv_comp_eq]
  exact h₁

end Pullback

section SectionInvariant

variable {Λ} {V B : Scheme.{u}} (s : B ⟶ V) [HasCompactification s]

private lemma leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso_hom_eq {ω T : 𝐃(V)}
    (hω : DerivedCategory.isInvertible Λ V ω) (hT : DerivedCategory.isInvertible Λ V T)
    (θ : (R(s)^![Λ]).obj T ≅ constantComplex Λ B)
    (ε : (R(s)^![Λ]).obj ω ≅ constantComplex Λ B)
    [IsIso (rightDerivedUpperShriekTensorMap s ω T)] :
    (leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso Λ s hω hT θ ε).hom =
      (λ_ _).inv ≫ θ.inv ▷ _ ≫ rightDerivedUpperShriekTensorMap s T ω ≫
          (R(s)^![Λ]).map (β_ T ω).hom ≫ inv (rightDerivedUpperShriekTensorMap s ω T) ≫
          ε.hom ▷ _ ≫ (λ_ _).hom :=
  rfl

/-- The section invariant isomorphism `Ls^* ω ≅ Ls^* T`
(`AlgebraicGeometry.Etale.leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso`) intertwines the
class maps of `θ⁻¹ : Λ_B ⟶ Rs^! T` and `ε⁻¹ : Λ_B ⟶ Rs^! ω`, through the symmetry. -/
lemma classTensorMap_leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso {ω T : 𝐃(V)}
    (hω : DerivedCategory.isInvertible Λ V ω) (hT : DerivedCategory.isInvertible Λ V T)
    (θ : (R(s)^![Λ]).obj T ≅ constantComplex Λ B)
    (ε : (R(s)^![Λ]).obj ω ≅ constantComplex Λ B) :
    classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap s M N) θ.inv ω ≫
        (R(s)^![Λ]).map (β_ T ω).hom =
      (leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso Λ s hω hT θ ε).hom ≫
        classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap s M N) ε.inv T := by
  have := isIso_lowerShriekRightAdjointTensorMap_of_isInvertible
    (rightDerivedUpperShriekAdjunction Λ s) ω ((isInvertible_iff_exists_derivedTensor _).2 hT)
  exact classTensorMap_braiding_of_eq _ θ.inv ε _
    (leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso_hom_eq s hω hT θ ε)

end SectionInvariant

section Composition

variable {Λ} {B W V : Scheme.{u}} (a : B ⟶ W) (b : W ⟶ V) (s : B ⟶ V) (w : a ≫ b = s)
  [HasCompactification a] [HasCompactification b] [HasCompactification s] [QuasiCompact s]

/-- The isomorphism `Rs^! ≅ Rb^! ⋙ Ra^!` for `s = a ≫ b`, induced by the composition isomorphism
`Rs_! ≅ Ra_! ⋙ Rb_!` (`AlgebraicGeometry.Etale.rightDerivedLowerShriekCompIsoOfEq`). -/
noncomputable def rightDerivedUpperShriekIsoCompOfEq : R(s)^![Λ] ≅ R(b)^![Λ] ⋙ R(a)^![Λ] :=
  Adjunction.rightAdjointUniq ((rightDerivedUpperShriekAdjunction Λ s).ofNatIsoLeft
    (rightDerivedLowerShriekCompIsoOfEq Λ a b s w))
    ((rightDerivedUpperShriekAdjunction Λ a).comp (rightDerivedUpperShriekAdjunction Λ b))

set_option maxRecDepth 4000 in
private lemma tensorMap_comp
    (he : Adjunction.ProjectionCompCompatible
      (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) a).app M).app N)
      (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) b).app M).app N)
      (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) s).app M).app N)
      (fun N ↦ (leftDerivedUpperStarComp _ a b s w.symm).hom.app N)
      (rightDerivedLowerShriekCompIsoOfEq Λ a b s w)) (M N : 𝐃(V)) :
    rightDerivedUpperShriekTensorMap s M N ≫
        (rightDerivedUpperShriekIsoCompOfEq a b s w).hom.app (M ⊗ N) =
      (rightDerivedUpperShriekIsoCompOfEq a b s w).hom.app M ▷ _ ≫
        _ ◁ (leftDerivedUpperStarComp _ a b s w.symm).hom.app N ≫
        rightDerivedUpperShriekTensorMap a _ _ ≫
        (R(a)^![Λ]).map (rightDerivedUpperShriekTensorMap b M N) :=
  lowerShriekRightAdjointTensorMap_comp w (rightDerivedUpperShriekAdjunction Λ a)
    (rightDerivedUpperShriekAdjunction Λ b) (rightDerivedUpperShriekAdjunction Λ s)
    (rightDerivedLowerShriekCompIsoOfEq Λ a b s w) he M N

end Composition

section Smooth

variable {X Y X' Y' : Scheme.{u}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
  (sq : IsPullback g' f' f g) (d : ℕ) [SmoothOfRelativeDimension d f] [HasCompactification f]
  [HasCompactification f'] [QuasiCompact f'] [QuasiSeparatedSpace Y] [HasInvertibleExponent Λ X]

/-- The base change map `Lg'^* ω_f ⟶ ω_{f'}` of the dualizing complexes
(`AlgebraicGeometry.Etale.dualizingComplexBaseChangeMap`) of a smooth `f`, as an isomorphism. -/
noncomputable def dualizingComplexBaseChangeIsoOfSmooth :
    (L((g')^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ f) ≅ dualizingComplex Λ f' :=
  have := isIso_rightDerivedUpperShriekBaseChangeMap_of_smoothOfRelativeDimension Λ f d sq
  have := (isIso_dualizingComplexBaseChangeMap_iff Λ sq).2 inferInstance
  asIso (dualizingComplexBaseChangeMap Λ sq)

end Smooth

section Main

variable [HasKummerClass Λ] [HasKummerClass.IsNormalized Λ]
  {B Q P Pt : Scheme.{u}} (d e : ℕ)
  (g : Q ⟶ B) [SmoothOfRelativeDimension e g] [HasCompactification g]
  (t : B ⟶ Q) [IsClosedImmersion t] (ht : t ≫ g = 𝟙 B)
  (f : P ⟶ Q) [SmoothOfRelativeDimension d f] [HasCompactification f] [QuasiCompact f]
  [HasCompactification (f ≫ g)] [SmoothOfRelativeDimension (d + e) (f ≫ g)]
  [QuasiCompact (f ≫ g)]
  (x : B ⟶ P) [IsClosedImmersion x] (hx : x ≫ f ≫ g = 𝟙 B)
  (j : Pt ⟶ P) (ft : Pt ⟶ B) (sq : IsPullback j ft f t) [IsClosedImmersion j]
  [SmoothOfRelativeDimension d ft] [HasCompactification ft] [QuasiCompact ft]
  (x' : B ⟶ Pt) [IsClosedImmersion x'] (hx' : x' ≫ ft = 𝟙 B) (hx'j : x' ≫ j = x)
  {k : Type u} [Field k] (aB : B ⟶ Spec (.of k)) [IsSeparated aB] [LocallyOfFiniteType aB]
  [HasInvertibleExponent Λ P] [HasInvertibleExponent Λ Pt] [HasInvertibleExponent Λ Q]
  [QuasiSeparatedSpace Q]

/-- The class `Λ_{P_t} ≅ Lf_t^* Λ_B ⟶ Lf_t^* Rt^! M ⟶ Rj^! Lf^* M` of the base change `j` of `t`
along `f` induced by a class `c : Λ_B ⟶ Rt^! M`, through the exceptional base change map
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekBaseChangeMap`). -/
noncomputable def exceptionalBaseChangeClass {M : 𝐃(Q)} (c : 𝟙_ 𝐃(B) ⟶ (R(t)^![Λ]).obj M) :
    𝟙_ 𝐃(Pt) ⟶ (R(j)^![Λ]).obj ((L((f)^*[ModuleCat.{u + 1} Λ])).obj M) :=
  (leftDerivedUpperStarConstantComplexIso Λ ft).inv ≫ (L((ft)^*[ModuleCat.{u + 1} Λ])).map c ≫
    (rightDerivedUpperShriekBaseChangeMap Λ sq.flip).app M

set_option hygiene false in
/-- `φ_{x'}` transported along `Lj^* ω_f ≅ ω_{f_t}` and `Lj^*(Λ(d)[2d]) ≅ Λ(d)[2d]`. -/
local notation "ψa" =>
  (L((x')^*[ModuleCat.{u + 1} Λ])).map (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).hom ≫
    (leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso Λ x'
      (isInvertible_dualizingComplex Λ (d := d) ft)
      ((isInvertible_tateObject Λ Pt d).shift (2 * (d : ℤ)))
      (rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB)
      (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ ft x' hx')).hom ≫
    (L((x')^*[ModuleCat.{u + 1} Λ])).map (leftDerivedUpperStarTateShiftIso Λ j d).inv

set_option hygiene false in
/-- `Lf_t^* φ_t` transported along `Lf_t^* Lt^* ≅ Lj^* Lf^*`. -/
local notation "ψb" =>
  ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.flip.toCommSq).symm.app
      (dualizingComplex Λ g)).inv ≫
    (L((ft)^*[ModuleCat.{u + 1} Λ])).map
      (leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso Λ t
        (isInvertible_dualizingComplex Λ (d := e) g)
        ((isInvertible_tateObject Λ Q e).shift (2 * (e : ℤ)))
        (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB)
        (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g t ht)).hom ≫
    ((derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.flip.toCommSq).symm.app
      ((tateObject Λ Q e)⟦2 * (e : ℤ)⟧)).hom

omit [QuasiCompact f] [QuasiCompact (f ≫ g)] in
theorem leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso_comp_hom
    (hproj : Adjunction.ProjectionCompCompatible
      (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) x').app M).app N)
      (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) j).app M).app N)
      (fun M N ↦ ((projectionMap (ModuleCat.{u + 1} Λ) x).app M).app N)
      (fun N ↦ (leftDerivedUpperStarComp _ x' j x hx'j.symm).hom.app N)
      (rightDerivedLowerShriekCompIsoOfEq Λ x' j x hx'j))
    (u : (L((f)^*[ModuleCat.{u + 1} Λ])).obj (dualizingComplex Λ g) ⊗ dualizingComplex Λ f ≅
      dualizingComplex Λ (f ≫ g))
    (v : (L((f)^*[ModuleCat.{u + 1} Λ])).obj ((tateObject Λ Q e)⟦2 * (e : ℤ)⟧) ⊗
        (tateObject Λ P d)⟦2 * (d : ℤ)⟧ ≅
      (tateObject Λ P ((d + e : ℕ) : ℤ))⟦2 * ((d + e : ℕ) : ℤ)⟧)
    (hcl : (rightDerivedUpperShriekTateObjectIsoOfSection Λ (d + e) (f ≫ g) x hx aB).inv =
      ((rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv ≫
        (R(x')^![Λ]).map (leftDerivedUpperStarTateShiftIso Λ j d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv)
          ((tateObject Λ P d)⟦2 * (d : ℤ)⟧)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫ (R(x)^![Λ]).map v.hom)
    (hε : (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx).inv =
      ((rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ ft x' hx').inv ≫
        (R(x')^![Λ]).map (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g t ht).inv)
          (dualizingComplex Λ f)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _) ≫ (R(x)^![Λ]).map u.hom) :
    (leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso Λ x
      (isInvertible_dualizingComplex Λ (d := d + e) (f ≫ g))
      ((isInvertible_tateObject Λ P (d + e : ℕ)).shift (2 * ((d + e : ℕ) : ℤ)))
      (rightDerivedUpperShriekTateObjectIsoOfSection Λ (d + e) (f ≫ g) x hx aB)
      (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx)).hom =
    (L((x)^*[ModuleCat.{u + 1} Λ])).map u.inv ≫
      (leftDerivedUpperStarComp _ x' j x hx'j.symm).hom.app _ ≫
      (L((x')^*[ModuleCat.{u + 1} Λ])).map
        (inv (inv (leftDerivedUpperStarTensorIso _ j _ _).hom)) ≫
      inv (inv (leftDerivedUpperStarTensorIso _ x' _ _).hom) ≫
      ((L((x')^*[ModuleCat.{u + 1} Λ])).map (ψb) ⊗ₘ (ψa)) ≫
      inv (leftDerivedUpperStarTensorIso _ x' _ _).hom ≫
      (L((x')^*[ModuleCat.{u + 1} Λ])).map (inv (leftDerivedUpperStarTensorIso _ j _ _).hom) ≫
      (leftDerivedUpperStarComp _ x' j x hx'j.symm).inv.app _ ≫
      (L((x)^*[ModuleCat.{u + 1} Λ])).map v.hom := by
  let symB := DerivedCategory.symmetricCategory' (Sheaf B.smallEtaleTopology (ModuleCat.{u + 1} Λ))
  let symPt := DerivedCategory.symmetricCategory'
    (Sheaf Pt.smallEtaleTopology (ModuleCat.{u + 1} Λ))
  let symP := DerivedCategory.symmetricCategory' (Sheaf P.smallEtaleTopology (ModuleCat.{u + 1} Λ))
  -- the relation for `x'`, transported to `Lj^* ω_f` and `Lj^*(Λ(d)[2d])`
  have Ea := classTensorMap_braiding_transport
    (fun M N ↦ rightDerivedUpperShriekTensorMap x' M N)
    (fun k N ↦ tensorMap_naturality_left x' k N) (fun M _ _ g ↦ tensorMap_naturality_right x' M g)
    _ _ _ (classTensorMap_leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso x'
      (isInvertible_dualizingComplex Λ (d := d) ft)
      ((isInvertible_tateObject Λ Pt d).shift (2 * (d : ℤ)))
      (rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB)
      (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ ft x' hx'))
    (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).symm
      (leftDerivedUpperStarTateShiftIso Λ j d).symm
  -- the relation for `t`, pulled back along `f_t`
  have Eb := classTensorMap_braiding_baseChange
    (fun M N ↦ rightDerivedUpperShriekTensorMap t M N)
    (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
    (fun M ↦ (rightDerivedUpperShriekBaseChangeMap Λ sq.flip).app M)
    (fun X Y ↦ (leftDerivedUpperStarTensorIso _ ft X Y).hom)
    (fun X Y ↦ (leftDerivedUpperStarTensorIso _ f X Y).hom)
    (fun N ↦ (derivedSquareUpperStarIso (ModuleCat.{u + 1} Λ) sq.flip.toCommSq).symm.app N)
    (leftDerivedUpperStarConstantComplexIso Λ ft).inv
    (fun k ↦ (rightDerivedUpperShriekBaseChangeMap Λ sq.flip).naturality k)
    (fun M N ↦ rightDerivedUpperShriekTensorMap_baseChange sq.flip M N)
    (fun X ↦ tensorIso_hom_leftUnitor_inv ft X)
    (fun k Y ↦ leftDerivedUpperStarTensorIso_hom_naturality_left ft k Y)
    (fun X Y ↦ leftDerivedUpperStar_map_derivedTensorBraiding_comp_tensorComparison f X Y)
    _ _ _ (classTensorMap_leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso t
      (isInvertible_dualizingComplex Λ (d := e) g)
      ((isInvertible_tateObject Λ Q e).shift (2 * (e : ℤ)))
      (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB)
      (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g t ht))
  have Es := classTensorMap_comp_braiding
    (fun M N ↦ rightDerivedUpperShriekTensorMap x' M N)
    (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
    (fun M N ↦ rightDerivedUpperShriekTensorMap x M N)
    (fun N N' ↦ inv (leftDerivedUpperStarTensorIso _ x' N N').hom)
    (fun N N' ↦ inv (leftDerivedUpperStarTensorIso _ j N N').hom)
    (fun N ↦ (leftDerivedUpperStarComp _ x' j x hx'j.symm).app N)
    (fun M ↦ (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).app M)
    (fun k N ↦ tensorMap_naturality_left x' k N) (fun M _ _ g ↦ tensorMap_naturality_right x' M g)
    (tensorMap_assoc x')
    (fun k N ↦ tensorMap_naturality_left j k N) (fun M _ _ g ↦ tensorMap_naturality_right j M g)
    (tensorMap_assoc j)
    (fun M N ↦ tensorMap_comp x' j x hx'j hproj M N)
    (fun k ↦ (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).hom.naturality k)
    (fun k Y ↦ tensorIso_inv_naturality_left x' k Y) (tensorIso_inv_braiding x')
    (fun k Y ↦ tensorIso_inv_naturality_left j k Y)
      (fun X _ _ k ↦ tensorIso_inv_naturality_right j X k)
    (tensorIso_inv_assoc j) (tensorIso_inv_braiding j)
    _ _ _ _
    ((rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ ft x' hx').inv ≫
        (R(x')^![Λ]).map (dualizingComplexBaseChangeIsoOfSmooth Λ sq d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ g t ht).inv)
          (dualizingComplex Λ f)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _)
    ((rightDerivedUpperShriekTateObjectIsoOfSection Λ d ft x' hx' aB).inv ≫
        (R(x')^![Λ]).map (leftDerivedUpperStarTateShiftIso Λ j d).inv ≫
        (R(x')^![Λ]).map (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap j M N)
          (exceptionalBaseChangeClass Λ t f j ft sq
            (rightDerivedUpperShriekTateObjectIsoOfSection Λ e g t ht aB).inv)
          ((tateObject Λ P d)⟦2 * (d : ℤ)⟧)) ≫
        (rightDerivedUpperShriekIsoCompOfEq x' j x hx'j).inv.app _)
    (by
      dsimp only [constantComplex]
      simp only [Category.assoc, Iso.app_hom, Iso.inv_hom_id_app]
      erw [Category.comp_id]
      rfl)
    (by
      dsimp only [constantComplex]
      simp only [Category.assoc, Iso.app_hom, Iso.inv_hom_id_app]
      erw [Category.comp_id]
      rfl)
    _ _ Ea Eb
  have Ef := classTensorMap_braiding_transport (fun M N ↦ rightDerivedUpperShriekTensorMap x M N)
    (fun k N ↦ tensorMap_naturality_left x k N) (fun M _ _ g ↦ tensorMap_naturality_right x M g)
    _ _ _ Es u v
  have Ex := classTensorMap_leftDerivedUpperStarIsoOfRightDerivedUpperShriekIso x
    (isInvertible_dualizingComplex Λ (d := d + e) (f ≫ g))
    ((isInvertible_tateObject Λ P (d + e : ℕ)).shift (2 * ((d + e : ℕ) : ℤ)))
    (rightDerivedUpperShriekTateObjectIsoOfSection Λ (d + e) (f ≫ g) x hx aB)
    (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx)
  have : IsIso (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap x M N)
      (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx).inv
      ((tateObject Λ P ((d + e : ℕ) : ℤ))⟦2 * ((d + e : ℕ) : ℤ)⟧)) := by
    have := isIso_lowerShriekRightAdjointTensorMap_of_isInvertible
      (rightDerivedUpperShriekAdjunction Λ x) (dualizingComplex Λ (f ≫ g))
      ((isInvertible_iff_exists_derivedTensor _).2
        ((isInvertible_tateObject Λ P (d + e : ℕ)).shift (2 * ((d + e : ℕ) : ℤ))))
    unfold classTensorMap
    exact IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' (whiskerRightIso
      (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx).symm
        ((L((x)^*[ModuleCat.{u + 1} Λ])).obj
          ((tateObject Λ P ((d + e : ℕ) : ℤ))⟦2 * ((d + e : ℕ) : ℤ)⟧))).isIso_hom this)
  have key := (cancel_mono (classTensorMap (fun M N ↦ rightDerivedUpperShriekTensorMap x M N)
      (rightDerivedUpperShriekDualizingComplexIsoOfCompEqId Λ (f ≫ g) x hx).inv
      ((tateObject Λ P ((d + e : ℕ) : ℤ))⟦2 * ((d + e : ℕ) : ℤ)⟧))).1
    (Ex.symm.trans (by rw [hcl, hε]; exact Ef))
  simp only [Category.assoc] at key
  exact key

end Main

end AlgebraicGeometry.Etale
