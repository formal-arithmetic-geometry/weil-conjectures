/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.BraidedTwistComposition
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleMonoidalCompIntegral
public import WeilConjectures.SmoothPurity.IntegralPurityIso
public import WeilConjectures.SmoothPurity.IntegralUpperShriekTensorMapComp

/-!
# Composition of the integral purity isomorphisms

For `f : X ⟶ Y` and `g : Y ⟶ Z` smooth of pure relative dimensions `d` and `e`, this file shows
that the purity isomorphism `γ_{f ≫ g, 𝒪_E}` is the composite of `f^* γ_g(K) (d)[2d]` and
`γ_f(g^! K)`, as soon as the orientation of `f ≫ g` is the tensor product of those of `f` and `g`
through an identification `τ` of the Tate twists
(`PadicIntegersRingObj.smoothPurityIso_hom_app_comp_of_smoothOrientation`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

attribute [local instance] boundedConstructibleBraiding

-- see the implementation notes of `WeilConjectures.TraceFormula.KunnethVerdierOpen`
attribute [local instance 2000] MonoidalCategory.toMonoidalCategoryStruct

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)] (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The condensed ring `𝒪̲_E`. -/
local macro "𝐎" : term =>
  `(Profinite.padicIntegersRingObj $(Lean.mkIdent `ℓ) $(Lean.mkIdent `E).val)

variable {X Y Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom] [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom]
  [IsSeparated Z.hom]

omit [NeZero (ℓ : k)] in
/-- The pullback of bounded constructible `𝒪_E`-complexes is compatible with the Koszul
braidings, in terms of its tensor structure. -/
lemma μ_boundedConstructibleUpperStar_braiding (f : X ⟶ Y) (K M : Dᵇc(Y.left)⟦𝐎⟧) :
    μ (boundedConstructibleUpperStar 𝐎 ℓ f) K M ≫
        (boundedConstructibleUpperStar 𝐎 ℓ f).map (β_ K M).hom =
      (β_ ((boundedConstructibleUpperStar 𝐎 ℓ f).obj K)
          ((boundedConstructibleUpperStar 𝐎 ℓ f).obj M)).hom ≫
        μ (boundedConstructibleUpperStar 𝐎 ℓ f) M K := by
  rw [← cancel_mono (Functor.OplaxMonoidal.δ (boundedConstructibleUpperStar 𝐎 ℓ f) M K),
    Category.assoc, Category.assoc, boundedConstructibleUpperStar_map_braiding_hom_δ,
    Functor.Monoidal.μ_δ, Category.comp_id, Functor.Monoidal.μ_δ_assoc]

/-- **Composition of the integral purity isomorphisms, given the composition of the
orientations.** Let `f : X ⟶ Y` and `g : Y ⟶ Z` be smooth of pure relative dimensions `d` and
`e`, and let `τ : 𝒪_{E,X}(d + e)[2(d + e)] ⟶ f^* 𝒪_{E,Y}(e)[2e] ⊗ 𝒪_{E,X}(d)[2d]` be such that
the orientation of `f ≫ g` is `τ`, the symmetry, the tensor product of the orientation of `f` and
the pullback of that of `g`, the tensor map `θ_f(Rg^! 𝒪_E)` and the composition isomorphism.
Then, through the composition isomorphism `Rf^! Rg^! ≅ R(f ≫ g)^!`, `γ_{f ≫ g}(K)` is the
composite of the identification of the sources given by `L(f ≫ g)^* ≅ Lg^* ⋙ Lf^*`, `τ` and the
tensor structure of `Lf^*`, of `Lf^*(γ_g(K))(d)[2d]` and of `γ_f(Rg^! K)`. -/
theorem smoothPurityIso_hom_app_comp_of_smoothOrientation (f : X ⟶ Y) (g : Y ⟶ Z) (d e : ℕ)
    [SmoothOfRelativeDimension d f.left] [SmoothOfRelativeDimension e g.left]
    [SmoothOfRelativeDimension (d + e) (f ≫ g).left]
    (τ : boundedConstructibleTateTwist ℓ E X (d + e) (2 * (d + e : ℕ)) ⟶
      (boundedConstructibleUpperStar 𝐎 ℓ f).obj (boundedConstructibleTateTwist ℓ E Y e (2 * e)) ⊗
        boundedConstructibleTateTwist ℓ E X d (2 * d))
    (hτ : smoothOrientation ℓ E (f ≫ g) (d + e) = τ ≫ (β_ _ _).hom ≫
      (smoothOrientation ℓ E f d ⊗ₘ
        (boundedConstructibleUpperStar 𝐎 ℓ f).map (smoothOrientation ℓ E g e)) ≫
      upperShriekTensorMap ℓ E f ((boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)) ≫
      (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).inv.app (𝟙_ _))
    (K : Dᵇc(Z.left)⟦𝐎⟧) :
    (smoothPurityIso ℓ E (f ≫ g) (d + e)).hom.app K ≫
        (boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).hom.app K =
      (boundedConstructibleUpperStarComp 𝐎 ℓ f g).hom.app K ▷ _ ≫
        (boundedConstructibleUpperStar 𝐎 ℓ f).obj ((boundedConstructibleUpperStar 𝐎 ℓ g).obj K) ◁
          τ ≫ (α_ _ _ _).inv ≫
        μ (boundedConstructibleUpperStar 𝐎 ℓ f) _ _ ▷ _ ≫
        (boundedConstructibleUpperStar 𝐎 ℓ f).map ((smoothPurityIso ℓ E g e).hom.app K) ▷ _ ≫
        (smoothPurityIso ℓ E f d).hom.app ((boundedConstructibleUpperShriek ℓ E.val g).obj K) := by
  rw [smoothPurityIso_hom_app, smoothPurityIso_hom_app, smoothPurityIso_hom_app,
    upperShriekUnitTensorMap_eq, upperShriekUnitTensorMap_eq, upperShriekUnitTensorMap_eq]
  simp only [Category.assoc]
  exact BraidedCategory.twistedMap_comp _ (μ_boundedConstructibleUpperStar_braiding ℓ E f)
    ((boundedConstructibleUpperStarComp 𝐎 ℓ f g).hom.app K) τ (smoothOrientation ℓ E f d)
    (smoothOrientation ℓ E g e) (smoothOrientation ℓ E (f ≫ g) (d + e))
    (upperShriekTensorMap ℓ E f ((boundedConstructibleUpperShriek ℓ E.val g).obj (𝟙_ _)))
    (upperShriekTensorMap ℓ E f ((boundedConstructibleUpperShriek ℓ E.val g).obj K))
    (upperShriekTensorMap ℓ E g K) (upperShriekTensorMap ℓ E (f ≫ g) K)
    ((boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).hom.app K)
    ((boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).inv.app (𝟙_ _)) hτ
    (upperShriekTensorMap_comp ℓ E f g K)

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
