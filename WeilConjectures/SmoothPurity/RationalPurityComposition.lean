/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.IntegralPurityComposition
public import WeilConjectures.SmoothPurity.RationalPurityBaseChange
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.ShriekCompositionExtendScalars
import WeilConjectures.Tactic.ExactModProofs

/-!
# Composition of the purity isomorphisms with coefficients in `E`

For `f : X ⟶ Y` and `g : Y ⟶ Z` smooth of pure relative dimensions `d` and `e`, this file shows
that the purity isomorphism `γ_{f ≫ g, E}` with coefficients in `E` is the composite of
`f^* γ_g(K) (d)[2d]` and `γ_f(g^! K)`, as soon as the integral orientation of `f ≫ g` is the
tensor product of those of `f` and `g` through an identification `τ` of the integral Tate twists
(`ProEtale.CondensedRing.ContinuousMapRingObj.smoothPurityIso_hom_app_comp_of_smoothOrientation`).
The twists are then identified through the transport of `τ` along the extension of scalars `T`
(`ContinuousMapRingObj.extendScalarsTateTwistCompMap`).

## Implementation details

Every object of `Dᵇc(Z)⟦E̲⟧` is of the form `T P`, `T` being a localization functor. At `T P`,
the statement is the extension of scalars of the integral one
(`PadicIntegersRingObj.smoothPurityIso_hom_app_comp_of_smoothOrientation`), read through the
coefficient comparisons, which are compatible with the composition isomorphisms
(`boundedConstructibleUpperShriekComp_extendScalars`,
`boundedConstructibleUpperStarExtendScalarsIso_hom_app_comp`) and with the tensor structures
(`map_μ_comp_boundedConstructibleUpperStarExtendScalarsIso_hom_app`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

attribute [local instance] PadicIntegersRingObj.boundedConstructibleBraiding

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The condensed ring `𝒪̲_E`. -/
local macro "𝐎" : term =>
  `(Profinite.padicIntegersRingObj $(Lean.mkIdent `ℓ) $(Lean.mkIdent `E).val)

/-- The condensed ring `E̲`. -/
local macro "𝐄" : term => `(Profinite.continuousMapRingObj $(Lean.mkIdent `E).val)

variable {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom]

/-- **(Pull) for `𝒪_E ⟶ E` is compatible with the lax tensor structures**: the comparison
`T(f^* -) ≅ f^*(T -)` intertwines `T(μ_{f^*})` with `μ_{f^*}`, through the tensor structures of
the extension of scalars `T`. -/
lemma map_μ_comp_boundedConstructibleUpperStarExtendScalarsIso_hom_app (f : X ⟶ Y)
    (K M : Dᵇc(Y.left)⟦𝐎⟧) :
    (boundedConstructibleExtendScalars X.left ℓ E).map
        (μ (boundedConstructibleUpperStar 𝐎 ℓ f) K M) ≫
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app (K ⊗ M) ≫
      (boundedConstructibleUpperStar 𝐄 ℓ f).map
        (δ (boundedConstructibleExtendScalars Y.left ℓ E) K M) =
    δ (boundedConstructibleExtendScalars X.left ℓ E) _ _ ≫
      ((boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app K ⊗ₘ
        (boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app M) ≫
      μ (boundedConstructibleUpperStar 𝐄 ℓ f) _ _ := by
  rw [← cancel_mono (δ (boundedConstructibleUpperStar 𝐄 ℓ f) _ _), Category.assoc,
    Category.assoc, Category.assoc, Category.assoc, Functor.Monoidal.μ_δ]
  erw [Category.comp_id]
  rw [boundedConstructibleUpperStarExtendScalarsIso_hom_app_tensor_δ, ← Functor.map_comp_assoc,
    Functor.Monoidal.μ_δ, CategoryTheory.Functor.map_id, Category.id_comp]

/-- Rearranging whiskerings and an associator. -/
private lemma comp_whiskerRight_whiskerLeft_associator_inv {C : Type*} [Category* C]
    [MonoidalCategory C] {A A' A'' V W W' U : C} (x : A ⟶ A') (y : A' ⟶ A'')
    (s : V ⟶ W ⊗ U) (u : W ⟶ W') :
    (x ≫ y) ▷ V ≫ A'' ◁ (s ≫ u ▷ U) ≫ (α_ _ _ _).inv =
      x ▷ V ≫ A' ◁ s ≫ (α_ _ _ _).inv ≫ (y ⊗ₘ u) ▷ U := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle, MonoidalCategory.tensorHom_def]
  rw [← associator_inv_naturality_left_assoc, whisker_exchange_assoc]

/-- Rearranging whiskerings and an associator, with a composite in the first factor. -/
private lemma comp_comp_whiskerRight_whiskerLeft_associator_inv {C : Type*} [Category* C]
    [MonoidalCategory C] {A A' A'' A''' V V' W W' U M : C} (x : A ⟶ A') (y₁ : A' ⟶ A'')
    (y₂ : A'' ⟶ A''') (s₁ : V ⟶ V') (s₂ : V' ⟶ W ⊗ U) (u : W ⟶ W') (m : A''' ⊗ W' ⟶ M) :
    (x ≫ y₁ ≫ y₂) ▷ V ≫ A''' ◁ (s₁ ≫ s₂ ≫ u ▷ U) ≫ (α_ _ _ _).inv ≫ m ▷ U =
      x ▷ V ≫ A' ◁ s₁ ≫ A' ◁ s₂ ≫ (α_ _ _ _).inv ≫ (y₁ ⊗ₘ u) ▷ U ≫ (y₂ ▷ W') ▷ U ≫
        m ▷ U := by
  have h := comp_whiskerRight_whiskerLeft_associator_inv x (y₁ ≫ y₂) (s₁ ≫ s₂) u
  have h' : (y₁ ≫ y₂) ⊗ₘ u = (y₁ ⊗ₘ u) ≫ y₂ ▷ W' := by
    rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, comp_whiskerRight,
      Category.assoc, Category.assoc, whisker_exchange]
  rw [Category.assoc s₁, h', comp_whiskerRight (y₁ ⊗ₘ u), whiskerLeft_comp A' s₁ s₂] at h
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% h]

namespace ContinuousMapRingObj

variable [NeZero (ℓ : k)]

/-- The transport `T(τ) : E_X(d + e)[2(d + e)] ⟶ f^* E_Y(e)[2e] ⊗ E_X(d)[2d]`, along the extension
of scalars `T` from `𝒪_E` to `E`, of a morphism
`τ : 𝒪_{E,X}(d + e)[2(d + e)] ⟶ f^* 𝒪_{E,Y}(e)[2e] ⊗ 𝒪_{E,X}(d)[2d]`, read through the tensor
structure of `T` and the comparison `T(f^* -) ≅ f^*(T -)`. -/
noncomputable def extendScalarsTateTwistCompMap (f : X ⟶ Y) (d e : ℕ)
    (τ : PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X (d + e) (2 * (d + e : ℕ)) ⟶
      (boundedConstructibleUpperStar 𝐎 ℓ f).obj
          (PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E Y e (2 * e)) ⊗
        PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X d (2 * d)) :
    boundedConstructibleTateTwist ℓ E X (d + e) (2 * (d + e : ℕ)) ⟶
      (boundedConstructibleUpperStar 𝐄 ℓ f).obj (boundedConstructibleTateTwist ℓ E Y e (2 * e)) ⊗
        boundedConstructibleTateTwist ℓ E X d (2 * d) :=
  (boundedConstructibleExtendScalars X.left ℓ E).map τ ≫
    δ (boundedConstructibleExtendScalars X.left ℓ E) _ _ ≫
    ((boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app _ ▷ _)

/-- The identifications of the sources in the composition of purity isomorphisms with
coefficients in `𝒪_E` and in `E` correspond under the extension of scalars `T`. -/
lemma map_twistedUpperStarComp (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
    (τ : PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X (d + e) (2 * (d + e : ℕ)) ⟶
      (boundedConstructibleUpperStar 𝐎 ℓ f).obj
          (PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E Y e (2 * e)) ⊗
        PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X d (2 * d))
    (P : Dᵇc(Z.left)⟦𝐎⟧) :
    (boundedConstructibleExtendScalars X.left ℓ E).map
        ((boundedConstructibleUpperStarComp 𝐎 ℓ f g).hom.app P ▷ _ ≫
          (boundedConstructibleUpperStar 𝐎 ℓ f).obj ((boundedConstructibleUpperStar 𝐎 ℓ g).obj P) ◁
            τ ≫ (α_ _ _ _).inv ≫
          μ (boundedConstructibleUpperStar 𝐎 ℓ f) _ _ ▷ _) ≫
      (twistedUpperStarExtendScalarsIso ℓ E f d).hom.app _ ≫
      (boundedConstructibleUpperStar 𝐄 ℓ f).map
        ((twistedUpperStarExtendScalarsIso ℓ E g e).hom.app P) ▷ _ =
    (twistedUpperStarExtendScalarsIso ℓ E (f ≫ g) (d + e)).hom.app P ≫
      (boundedConstructibleUpperStarComp 𝐄 ℓ f g).hom.app _ ▷ _ ≫
      (boundedConstructibleUpperStar 𝐄 ℓ f).obj
          ((boundedConstructibleUpperStar 𝐄 ℓ g).obj
            ((boundedConstructibleExtendScalars Z.left ℓ E).obj P)) ◁
        extendScalarsTateTwistCompMap ℓ E f d e τ ≫ (α_ _ _ _).inv ≫
      μ (boundedConstructibleUpperStar 𝐄 ℓ f) _ _ ▷ _ := by
  rw [twistedUpperStarExtendScalarsIso_hom_app, twistedUpperStarExtendScalarsIso_hom_app,
    twistedUpperStarExtendScalarsIso_hom_app]
  have hU := boundedConstructibleUpperStarExtendScalarsIso_hom_app_comp ℓ E f g P
  have hμ := congrArg (· ▷ boundedConstructibleTateTwist ℓ E X d (2 * d))
    (map_μ_comp_boundedConstructibleUpperStarExtendScalarsIso_hom_app ℓ E f
      ((boundedConstructibleUpperStar 𝐎 ℓ g).obj P)
      (PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E Y e (2 * e)))
  have hn := congrArg (· ▷ boundedConstructibleTateTwist ℓ E X d (2 * d))
    (μ_natural_left (boundedConstructibleUpperStar 𝐄 ℓ f)
      ((boundedConstructibleUpperStarExtendScalarsIso ℓ E g).hom.app P)
      (boundedConstructibleTateTwist ℓ E Y e (2 * e)))
  dsimp only [PadicIntegersRingObj.twistedUpperStar, twistedUpperStar, Functor.comp_obj,
    boundedConstructibleTateTwist,
    Functor.flip_obj_obj, curriedTensor_obj_obj, Functor.comp_map] at hμ hn ⊢
  simp only [comp_whiskerRight] at hμ hn
  unfold extendScalarsTateTwistCompMap
  dsimp only [boundedConstructibleTateTwist]
  simp only [Category.assoc]
  rw [← comp_whiskerRight_assoc
    ((boundedConstructibleUpperStarExtendScalarsIso ℓ E (f ≫ g)).hom.app P), hU]
  conv_lhs => simp only [Functor.map_comp, Category.assoc, comp_whiskerRight]
  have hc := δ_natural_left (boundedConstructibleExtendScalars X.left ℓ E)
    ((boundedConstructibleUpperStarComp 𝐎 ℓ f g).hom.app P)
    (PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X (d + e) (2 * (d + e : ℕ)))
  dsimp only [Functor.comp_obj] at hc
  rw [← δ_natural_left_assoc (boundedConstructibleExtendScalars X.left ℓ E)
      (μ (boundedConstructibleUpperStar 𝐎 ℓ f) _ _), reassoc_of% hμ,
    ← Functor.OplaxMonoidal.associativity_inv_assoc,
    ← δ_natural_right_assoc (boundedConstructibleExtendScalars X.left ℓ E) _ τ,
    ← reassoc_of% hc, ← hn]
  refine congrArg (_ ≫ ·) ?_
  exact (comp_comp_whiskerRight_whiskerLeft_associator_inv
    (C := Dᵇc(X.left)⟦𝐄⟧) _ _ _ _ _ _ _).symm

/-- Composition of the purity isomorphisms with coefficients in `E` at an extension of scalars
`T P`. -/
lemma smoothPurityIso_hom_app_comp_extendScalars_obj (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension e g.left]
    [SmoothOfRelativeDimension (d + e) (f ≫ g).left]
    (τ : PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X (d + e) (2 * (d + e : ℕ)) ⟶
      (boundedConstructibleUpperStar 𝐎 ℓ f).obj
          (PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E Y e (2 * e)) ⊗
        PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X d (2 * d))
    (hτ : PadicIntegersRingObj.smoothOrientation ℓ E (f ≫ g) (d + e) = τ ≫ (β_ _ _).hom ≫
      (PadicIntegersRingObj.smoothOrientation ℓ E f d ⊗ₘ
        (boundedConstructibleUpperStar 𝐎 ℓ f).map
          (PadicIntegersRingObj.smoothOrientation ℓ E g e)) ≫
      PadicIntegersRingObj.upperShriekTensorMap ℓ E f
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
      (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).inv.app (𝟙_ _))
    (P : Dᵇc(Z.left)⟦𝐎⟧) :
    (smoothPurityIso ℓ E (f ≫ g) (d + e)).hom.app
        ((boundedConstructibleExtendScalars Z.left ℓ E).obj P) ≫
        (boundedConstructibleUpperShriekComp ℓ E f g).hom.app
          ((boundedConstructibleExtendScalars Z.left ℓ E).obj P) =
      (boundedConstructibleUpperStarComp 𝐄 ℓ f g).hom.app
          ((boundedConstructibleExtendScalars Z.left ℓ E).obj P) ▷ _ ≫
        (boundedConstructibleUpperStar 𝐄 ℓ f).obj ((boundedConstructibleUpperStar 𝐄 ℓ g).obj
          ((boundedConstructibleExtendScalars Z.left ℓ E).obj P)) ◁
          extendScalarsTateTwistCompMap ℓ E f d e τ ≫ (α_ _ _ _).inv ≫
        μ (boundedConstructibleUpperStar 𝐄 ℓ f) _ _ ▷ _ ≫
        (boundedConstructibleUpperStar 𝐄 ℓ f).map ((smoothPurityIso ℓ E g e).hom.app
          ((boundedConstructibleExtendScalars Z.left ℓ E).obj P)) ▷ _ ≫
        (smoothPurityIso ℓ E f d).hom.app ((boundedConstructibleUpperShriek ℓ E g).obj
          ((boundedConstructibleExtendScalars Z.left ℓ E).obj P)) := by
  have hΓ := map_smoothPurityIso_hom_app ℓ E (f ≫ g) (d + e) P
  have hΓf := map_smoothPurityIso_hom_app ℓ E f d
    ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj P)
  have hΓg := map_smoothPurityIso_hom_app ℓ E g e P
  have hc := boundedConstructibleUpperShriekComp_extendScalars ℓ E f g P
  have hO := PadicIntegersRingObj.smoothPurityIso_hom_app_comp_of_smoothOrientation ℓ E f g d e
    τ hτ P
  have h₁ := map_twistedUpperStarComp ℓ E f g d e τ P
  unfold boundedConstructibleUpperShriekExtendScalarsIso at hΓ hΓf hΓg
  simp only [asIso_hom] at hΓ hΓf hΓg
  refine (cancel_epi ((twistedUpperStarExtendScalarsIso ℓ E (f ≫ g) (d + e)).hom.app P)).1 ?_
  rw [← reassoc_of% hΓ, ← hc, ← Functor.map_comp_assoc, hO]
  have hnat := (smoothPurityIso ℓ E f d).hom.naturality
    ((boundedConstructibleUpperShriekExtendScalars ℓ E g).app P)
  have hUn := (boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.naturality
    ((PadicIntegersRingObj.smoothPurityIso ℓ E g e).hom.app P)
  simp only [Functor.comp_map] at hUn
  have key := congrArg (· ▷ boundedConstructibleTateTwist ℓ E X d (2 * d))
    (show (boundedConstructibleExtendScalars X.left ℓ E).map
        ((boundedConstructibleUpperStar 𝐎 ℓ f).map
          ((PadicIntegersRingObj.smoothPurityIso ℓ E g e).hom.app P)) ≫
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app _ ≫
      (boundedConstructibleUpperStar 𝐄 ℓ f).map
        ((boundedConstructibleUpperShriekExtendScalars ℓ E g).app P) =
      (boundedConstructibleUpperStarExtendScalarsIso ℓ E f).hom.app _ ≫
      (boundedConstructibleUpperStar 𝐄 ℓ f).map
        ((twistedUpperStarExtendScalarsIso ℓ E g e).hom.app P) ≫
      (boundedConstructibleUpperStar 𝐄 ℓ f).map ((smoothPurityIso ℓ E g e).hom.app
          ((boundedConstructibleExtendScalars Z.left ℓ E).obj P)) by
      rw [reassoc_of% hUn, ← Functor.map_comp, hΓg, Functor.map_comp])
  simp only [comp_whiskerRight] at key
  dsimp only [PadicIntegersRingObj.twistedUpperStar, twistedUpperStar, Functor.comp_obj,
    Functor.flip_obj_obj, curriedTensor_obj_obj, boundedConstructibleTateTwist] at hΓf h₁ hnat key ⊢
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hΓf, ← hnat, twistedUpperStarExtendScalarsIso_hom_app ℓ E (f := f) d
    ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj P), ← reassoc_of% h₁]
  simp only [Functor.map_comp, Category.assoc]
  rw [twistedUpperStarExtendScalarsIso_hom_app ℓ E (f := f) d]
  rw [← δ_natural_left_assoc (boundedConstructibleExtendScalars X.left ℓ E)
    ((boundedConstructibleUpperStar 𝐎 ℓ f).map
      ((PadicIntegersRingObj.smoothPurityIso ℓ E g e).hom.app P))]
  dsimp only [twistedUpperStar, Functor.comp_map, Functor.flip_obj_map, curriedTensor_map_app]
  dsimp only [Functor.comp_obj, boundedConstructibleTateTwist] at key ⊢
  rw [reassoc_of% key]
  simp only [Category.assoc]
  rfl

/-- **Composition of the purity isomorphisms with coefficients in `E`, given the composition of
the integral orientations.** Let `f : X ⟶ Y` and `g : Y ⟶ Z` be smooth of pure relative
dimensions `d` and `e`, and let `τ : 𝒪_{E,X}(d + e)[2(d + e)] ⟶ f^* 𝒪_{E,Y}(e)[2e] ⊗ 𝒪_{E,X}(d)[2d]`
be as in `PadicIntegersRingObj.smoothPurityIso_hom_app_comp_of_smoothOrientation`. Then, through
the composition isomorphism `Rf^! Rg^! ≅ R(f ≫ g)^!` with coefficients in `E`, `γ_{f ≫ g}(K)` is
the composite of the identification of the sources given by `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`, the
transport `T(τ)` of `τ` (`extendScalarsTateTwistCompMap`) and the tensor structure of `Lf^*`, of
`Lf^*(γ_g(K))(d)[2d]` and of `γ_f(Rg^! K)`. -/
theorem smoothPurityIso_hom_app_comp_of_smoothOrientation (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension e g.left]
    [SmoothOfRelativeDimension (d + e) (f ≫ g).left]
    (τ : PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X (d + e) (2 * (d + e : ℕ)) ⟶
      (boundedConstructibleUpperStar 𝐎 ℓ f).obj
          (PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E Y e (2 * e)) ⊗
        PadicIntegersRingObj.boundedConstructibleTateTwist ℓ E X d (2 * d))
    (hτ : PadicIntegersRingObj.smoothOrientation ℓ E (f ≫ g) (d + e) = τ ≫ (β_ _ _).hom ≫
      (PadicIntegersRingObj.smoothOrientation ℓ E f d ⊗ₘ
        (boundedConstructibleUpperStar 𝐎 ℓ f).map
          (PadicIntegersRingObj.smoothOrientation ℓ E g e)) ≫
      PadicIntegersRingObj.upperShriekTensorMap ℓ E f
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
      (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).inv.app (𝟙_ _))
    (K : Dᵇc(Z.left)⟦𝐄⟧) :
    (smoothPurityIso ℓ E (f ≫ g) (d + e)).hom.app K ≫
        (boundedConstructibleUpperShriekComp ℓ E f g).hom.app K =
      (boundedConstructibleUpperStarComp 𝐄 ℓ f g).hom.app K ▷ _ ≫
        (boundedConstructibleUpperStar 𝐄 ℓ f).obj ((boundedConstructibleUpperStar 𝐄 ℓ g).obj K) ◁
          extendScalarsTateTwistCompMap ℓ E f d e τ ≫ (α_ _ _ _).inv ≫
        μ (boundedConstructibleUpperStar 𝐄 ℓ f) _ _ ▷ _ ≫
        (boundedConstructibleUpperStar 𝐄 ℓ f).map ((smoothPurityIso ℓ E g e).hom.app K) ▷ _ ≫
        (smoothPurityIso ℓ E f d).hom.app ((boundedConstructibleUpperShriek ℓ E g).obj K) := by
  have := noetherianSpace_left_of_over Z
  let R : twistedUpperStar ℓ E (f ≫ g) (d + e) ⟶
      boundedConstructibleUpperShriek ℓ E g ⋙ boundedConstructibleUpperShriek ℓ E f :=
    { app K := (boundedConstructibleUpperStarComp 𝐄 ℓ f g).hom.app K ▷ _ ≫
        (boundedConstructibleUpperStar 𝐄 ℓ f).obj ((boundedConstructibleUpperStar 𝐄 ℓ g).obj K) ◁
          extendScalarsTateTwistCompMap ℓ E f d e τ ≫ (α_ _ _ _).inv ≫
        μ (boundedConstructibleUpperStar 𝐄 ℓ f) _ _ ▷ _ ≫
        (boundedConstructibleUpperStar 𝐄 ℓ f).map ((smoothPurityIso ℓ E g e).hom.app K) ▷ _ ≫
        (smoothPurityIso ℓ E f d).hom.app ((boundedConstructibleUpperShriek ℓ E g).obj K)
      naturality K K' φ := by
        have hU := (boundedConstructibleUpperStarComp 𝐄 ℓ f g).hom.naturality φ
        have hg := (smoothPurityIso ℓ E g e).hom.naturality φ
        have hf := (smoothPurityIso ℓ E f d).hom.naturality
          ((boundedConstructibleUpperShriek ℓ E g).map φ)
        dsimp only [twistedUpperStar, Functor.comp_map, Functor.flip_obj_map, Functor.comp_obj,
          curriedTensor_map_app] at hU hg hf ⊢
        rw [← comp_whiskerRight_assoc, hU, comp_whiskerRight_assoc, ← whisker_exchange_assoc,
          associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, μ_natural_left,
          comp_whiskerRight_assoc, ← comp_whiskerRight_assoc
            ((boundedConstructibleUpperStar 𝐄 ℓ f).map
              ((boundedConstructibleUpperStar 𝐄 ℓ g).map φ ▷ _)),
          ← Functor.map_comp, hg, Functor.map_comp, comp_whiskerRight_assoc, hf]
        simp only [Category.assoc] }
  have h : (smoothPurityIso ℓ E (f ≫ g) (d + e)).hom ≫
      (boundedConstructibleUpperShriekComp ℓ E f g).hom = R :=
    Localization.natTrans_ext (boundedConstructibleExtendScalars Z.left ℓ E)
      (Rationalization.W (Submonoid.powers (ℓ : ℤ)) (Dᵇc(Z.left)⟦𝐎⟧))
      (fun P ↦ smoothPurityIso_hom_app_comp_extendScalars_obj ℓ E f g d e τ hτ P)
  exact congrArg (fun t ↦ t.app K) h

end ContinuousMapRingObj

end AlgebraicGeometry.ProEtale.CondensedRing
