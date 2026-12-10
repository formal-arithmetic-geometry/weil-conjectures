/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapTraceTransport
public import WeilConjectures.Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineTraceRepresenting
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ProjectionFormula

/-!
# The trace of the projective line on pro-étale realizations

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a scheme `S` on which the exponent of the
finite coefficient ring `Λ` is invertible, and `T = Λ(1)[2]`. The comparison `Lν^*` from étale to
pro-étale sheaves carries the nondegenerate étale trace of `q`
(`AlgebraicGeometry.Etale.bijective_rightDerivedLowerStar_map_comp_projectiveLineTrace`) to a
pro-étale trace `τ : Rq_* Lν^* T ⟶ Lν^* Λ_S`: for an étale constructible complex `L` of finite Tor
dimension on `S`, there is a map `ε` whose composite with the pro-étale projection map at
`(Lν^* T, Lν^* L)` is `τ ⊗ᴸ Lν^* L`, and `γ ↦ Rq_* γ ≫ ε` is a bijection on morphisms out of
`Lν^* N` for every étale constructible complex `N` of finite Tor dimension on `P`
(`AlgebraicGeometry.ProEtale.exists_projectiveLineTrace_bijective`).

## Implementation details

This is `CategoryTheory.Adjunction.exists_rightAdjointProjectionMap_comp_eq_and_bijective` for the
square of `Lq^* ⊣ Rq_*` on the étale and pro-étale sites along `Lν^*`, whose base change maps are
invertible on bounded below complexes
(`AlgebraicGeometry.ProEtale.isIso_mateEquiv_leftDerivedComparisonUpperStarCompUpperStarIso_app`)
and on which `Lν^*` is fully faithful.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] [Etale.HasKummerClass Λ]
  [Etale.HasKummerClass.IsNormalized Λ] (S : Scheme.{u}) [HasInvertibleExponent Λ S]

/-- **The pro-étale trace of the projective line.** For an étale constructible complex `L` of
finite Tor dimension on `S`, the comparison of the étale trace `τ : Rq_* Lν^* T ⟶ Lν^* Λ_S`, with
`T = Λ(1)[2]`, has a trace counit `ε` at `Lν^* L`: its composite with the projection map is
`τ ⊗ᴸ Lν^* L`, and `γ ↦ Rq_* γ ≫ ε` is a bijection on morphisms `Lν^* N ⟶ Lν^* T ⊗ᴸ Lq^* Lν^* L`
for every étale constructible complex `N` of finite Tor dimension on `P`. -/
theorem exists_projectiveLineTrace_bijective
    (L : _root_.DerivedCategory (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (hL : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) S L) :
    ∃ (τ : (ProEtale.lowerStar (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).rightDerivedFunctor.obj
          ((comparisonUpperStar (ModuleCat.{u + 1} Λ) ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj
            ((Etale.tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)) ⟶
          (comparisonUpperStar (ModuleCat.{u + 1} Λ) S).leftDerivedFunctor.obj
            (Etale.constantComplex Λ S))
      (ε : (ProEtale.lowerStar (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).rightDerivedFunctor.obj
          (((ProEtale.derivedTensor (ModuleCat.{u + 1} Λ) ℙ(Option (ULift.{u} (Fin 1)); S)).obj
            ((comparisonUpperStar (ModuleCat.{u + 1} Λ)
              ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj
              ((Etale.tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧))).obj
            ((ProEtale.upperStar (ModuleCat.{u + 1} Λ)
              (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).leftDerivedFunctor.obj
              ((comparisonUpperStar (ModuleCat.{u + 1} Λ) S).leftDerivedFunctor.obj L))) ⟶
        ((ProEtale.derivedTensor (ModuleCat.{u + 1} Λ) S).obj
          ((comparisonUpperStar (ModuleCat.{u + 1} Λ) S).leftDerivedFunctor.obj
            (Etale.constantComplex Λ S))).obj
          ((comparisonUpperStar (ModuleCat.{u + 1} Λ) S).leftDerivedFunctor.obj L)),
      ((ProEtale.rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).app
          ((comparisonUpperStar (ModuleCat.{u + 1} Λ)
            ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj
            ((Etale.tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧))).app
          ((comparisonUpperStar (ModuleCat.{u + 1} Λ) S).leftDerivedFunctor.obj L) ≫ ε =
        ((ProEtale.derivedTensor (ModuleCat.{u + 1} Λ) S).map τ).app
          ((comparisonUpperStar (ModuleCat.{u + 1} Λ) S).leftDerivedFunctor.obj L) ∧
      ∀ N : _root_.DerivedCategory
          (Sheaf ℙ(Option (ULift.{u} (Fin 1)); S).smallEtaleTopology (ModuleCat.{u + 1} Λ)),
        Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ N →
        Function.Bijective fun γ : (comparisonUpperStar (ModuleCat.{u + 1} Λ)
            ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj N ⟶
            ((ProEtale.derivedTensor (ModuleCat.{u + 1} Λ) ℙ(Option (ULift.{u} (Fin 1)); S)).obj
              ((comparisonUpperStar (ModuleCat.{u + 1} Λ)
                ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj
                ((Etale.tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧))).obj
              ((ProEtale.upperStar (ModuleCat.{u + 1} Λ)
                (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).leftDerivedFunctor.obj
                ((comparisonUpperStar (ModuleCat.{u + 1} Λ) S).leftDerivedFunctor.obj L)) ↦
          (ProEtale.lowerStar (ModuleCat.{u + 1} Λ)
            (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).rightDerivedFunctor.map γ ≫ ε := by
  have : HasInvertibleExponent Λ ℙ(Option (ULift.{u} (Fin 1)); S) :=
    .of_hom (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
  have hT : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ)
      ℙ(Option (ULift.{u} (Fin 1)); S)
      ((Etale.tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧) :=
    Etale.DerivedCategory.boundedConstructibleFiniteTor.shift
      (Etale.boundedConstructibleFiniteTor_tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1) 2
  obtain ⟨⟨hTb, -⟩, -⟩ := hT
  obtain ⟨⟨hLb, -⟩, a, b, hLt⟩ := hL
  have hTL := Etale.plus_derivedTensor_leftDerivedUpperStar (A := ModuleCat.{u + 1} Λ)
    (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hTb hLt
  have := Etale.isIso_rightDerivedLowerStarProjectionMap_of_finite Λ
    (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
  have := isIso_mateEquiv_leftDerivedComparisonUpperStarCompUpperStarIso_app
    (ModuleCat.{u + 1} Λ) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) _ hTb.1
  have := isIso_mateEquiv_leftDerivedComparisonUpperStarCompUpperStarIso_app
    (ModuleCat.{u + 1} Λ) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) _ hTL
  obtain ⟨ε, hε, hbij⟩ := Adjunction.exists_rightAdjointProjectionMap_comp_eq_and_bijective
    (Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (ProEtale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (leftDerivedComparisonUpperStarCompUpperStarIso (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (comparisonCompatible_leftDerivedComparisonUpperStarCompUpperStarIso (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    ((Etale.tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
    (Etale.projectiveLineTrace Λ S) L
    ((inv (((Etale.rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).app
        ((Etale.tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)).app L) :) ≫
      ((Etale.derivedTensor (ModuleCat.{u + 1} Λ) S).map (Etale.projectiveLineTrace Λ S)).app L)
    (IsIso.hom_inv_id_assoc (((Etale.rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).app
        ((Etale.tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)).app L) _)
  refine ⟨_, ε, hε, fun N hN ↦ ?_⟩
  obtain ⟨⟨hNb, -⟩, -⟩ := hN
  have hI : _root_.DerivedCategory.TStructure.t.plus
      (((Etale.derivedTensor (ModuleCat.{u + 1} Λ) S).obj (Etale.constantComplex Λ S)).obj L) :=
    _root_.DerivedCategory.TStructure.t.plus.prop_of_iso (λ_ L).symm hLb.1
  have := isIso_derivedAdjunction_comparisonAdjunction_unit_app (ModuleCat.{u + 1} Λ) _ hTL
  have := isIso_derivedAdjunction_comparisonAdjunction_unit_app (ModuleCat.{u + 1} Λ) _ hI
  exact hbij N (isIso_mateEquiv_leftDerivedComparisonUpperStarCompUpperStarIso_app
      (ModuleCat.{u + 1} Λ) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) N hNb.1)
    ((comparisonAdjunction (ModuleCat.{u + 1} Λ) _).derivedAdjunction.map_bijective_of_isIso_unit_app N)
    ((comparisonAdjunction (ModuleCat.{u + 1} Λ) S).derivedAdjunction.map_bijective_of_isIso_unit_app _)
    (Etale.bijective_rightDerivedLowerStar_map_comp_projectiveLineTrace Λ S N L)

end AlgebraicGeometry.ProEtale
