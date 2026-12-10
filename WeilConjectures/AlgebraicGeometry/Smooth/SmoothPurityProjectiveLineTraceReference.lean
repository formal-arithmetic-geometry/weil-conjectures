/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapTraceTransport
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineTraceRepresenting
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerStarProjComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorCompatible
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerProjectiveLineLevelLine
public import WeilConjectures.Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# A reference trace of the projective line at level `n`

Let `q : P = ℙ¹_S ⟶ S` be the projective line. We transport the nondegenerate étale trace of `q`
(`AlgebraicGeometry.Etale.bijective_rightDerivedLowerStar_map_comp_projectiveLineTrace`) to the
pro-étale level `n` derived categories, along the comparison `Lν^*` from étale to pro-étale
sheaves and the level `n` equivalences.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]


-- Keep lifted coefficient instances on the commutative-ring projection, as in
-- `isIso_rightDerivedLowerStarProjectionMap_of_constructibleFiniteTor_ulift`.
attribute [local instance 2000] CommRing.toRing

variable (S : Scheme.{u})

open SpTowerProjection in
/-- The étale trace of the projective line, transported to level `n`: for an étale constructible
complex `L` of finite Tor dimension on `S`, there is a level `n` trace `τ` whose trace counit at
the comparison of `L` is a representing pair on the comparisons of étale constructible complexes
of finite Tor dimension on `P`. -/
theorem exists_levelTrace_bijective_comparison (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (n : ℕ)
    [Etale.HasKummerClass (ULift.{u + 1} (SpTowerShriek.R l E n))]
    [Etale.HasKummerClass.IsNormalized (ULift.{u + 1} (SpTowerShriek.R l E n))]
    [HasInvertibleExponent (ULift.{u + 1} (SpTowerShriek.R l E n)) S]
    (L : _root_.DerivedCategory
      (Sheaf S.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))))
    (hL : Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) S L) :
    ∃ (τ : (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).rightDerivedFunctor.obj
          ((levelEquivalence l E ℙ(Option (ULift.{u} (Fin 1)); S) n).functor.obj
            ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
              ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj
              ((Etale.tateObject (ULift.{u + 1} (SpTowerShriek.R l E n))
                ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧))) ⟶
          (levelEquivalence l E S n).functor.obj
            ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
              S).leftDerivedFunctor.obj
              (Etale.constantComplex (ULift.{u + 1} (SpTowerShriek.R l E n)) S)))
      (ε : (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).rightDerivedFunctor.obj
          (((Functor.curry.obj (levelTensor l E b ℙ(Option (ULift.{u} (Fin 1)); S) n)).obj
            ((levelEquivalence l E ℙ(Option (ULift.{u} (Fin 1)); S) n).functor.obj
              ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
                ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj
                ((Etale.tateObject (ULift.{u + 1} (SpTowerShriek.R l E n))
                  ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)))).obj
            ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
              (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).obj
              ((levelEquivalence l E S n).functor.obj
                ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
                  S).leftDerivedFunctor.obj L)))) ⟶
        ((Functor.curry.obj (levelTensor l E b S n)).obj
          ((levelEquivalence l E S n).functor.obj
            ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
              S).leftDerivedFunctor.obj
              (Etale.constantComplex (ULift.{u + 1} (SpTowerShriek.R l E n)) S)))).obj
          ((levelEquivalence l E S n).functor.obj
            ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
              S).leftDerivedFunctor.obj L))),
      (((levelAdjunction l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) n).rightAdjointProjectionMap
          (Functor.curriedComparison (levelTensorPullbackIso l E b
            (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n).hom)).app
          ((levelEquivalence l E ℙ(Option (ULift.{u} (Fin 1)); S) n).functor.obj
            ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
              ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj
              ((Etale.tateObject (ULift.{u + 1} (SpTowerShriek.R l E n))
                ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)))).app
          ((levelEquivalence l E S n).functor.obj
            ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
              S).leftDerivedFunctor.obj L)) ≫ ε =
        ((Functor.curry.obj (levelTensor l E b S n)).map τ).app
          ((levelEquivalence l E S n).functor.obj
            ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
              S).leftDerivedFunctor.obj L)) ∧
      ∀ N : _root_.DerivedCategory (Sheaf ℙ(Option (ULift.{u} (Fin 1)); S).smallEtaleTopology
          (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))),
        Etale.DerivedCategory.constructibleFiniteTor
          (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) _ N →
        Function.Bijective fun γ : (levelEquivalence l E ℙ(Option (ULift.{u} (Fin 1)); S) n).functor.obj
            ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
              ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj N) ⟶
            ((Functor.curry.obj (levelTensor l E b ℙ(Option (ULift.{u} (Fin 1)); S) n)).obj
              ((levelEquivalence l E ℙ(Option (ULift.{u} (Fin 1)); S) n).functor.obj
                ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
                  ℙ(Option (ULift.{u} (Fin 1)); S)).leftDerivedFunctor.obj
                  ((Etale.tateObject (ULift.{u + 1} (SpTowerShriek.R l E n))
                    ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)))).obj
              ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
                (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).obj
                ((levelEquivalence l E S n).functor.obj
                  ((comparisonUpperStar
                    (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
                    S).leftDerivedFunctor.obj L))) ↦
          (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).rightDerivedFunctor.map γ ≫ ε := by
  have h₂ := SpTowerProjection.levelTensorCompatible l E b
    (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n
  unfold SpTowerProjection.LevelTensorCompatible at h₂
  obtain ⟨α₂, mX, mY, H₂⟩ := h₂
  have : HasInvertibleExponent (ULift.{u + 1} (SpTowerShriek.R l E n))
      ℙ(Option (ULift.{u} (Fin 1)); S) :=
    .of_hom (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
  have hT : Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      ℙ(Option (ULift.{u} (Fin 1)); S)
      ((Etale.tateObject (ULift.{u + 1} (SpTowerShriek.R l E n))
        ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧) :=
    Etale.DerivedCategory.boundedConstructibleFiniteTor.shift
      (Etale.boundedConstructibleFiniteTor_tateObject (ULift.{u + 1} (SpTowerShriek.R l E n))
        ℙ(Option (ULift.{u} (Fin 1)); S) 1) 2
  obtain ⟨⟨hTb, -⟩, -⟩ := hT
  obtain ⟨⟨hLb, -⟩, a, b', hLt⟩ := hL
  have hTL := Etale.plus_derivedTensor_leftDerivedUpperStar
    (A := ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
    (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hTb hLt
  have := Etale.isIso_rightDerivedLowerStarProjectionMap_of_finite
    (ULift.{u + 1} (SpTowerShriek.R l E n)) (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
  have hβ₂ (K) := Adjunction.isIso_mateEquiv_app_of_isIso
    (ProEtale.derivedUpperStarLowerStarAdjunction
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (levelAdjunction l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) n) α₂
    (levelEquivalence l E S n).toAdjunction
    (levelEquivalence l E ℙ(Option (ULift.{u} (Fin 1)); S) n).toAdjunction K
  have key := Adjunction.exists_rightAdjointProjectionMap_comp_eq_and_bijective₂
    (Etale.derivedUpperStarLowerStarAdjunction
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (ProEtale.derivedUpperStarLowerStarAdjunction
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (leftDerivedComparisonUpperStarCompUpperStarIso
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    (levelAdjunction l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) n) α₂
    (comparisonCompatible_leftDerivedComparisonUpperStarCompUpperStarIso
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) H₂
    ((Etale.tateObject (ULift.{u + 1} (SpTowerShriek.R l E n))
      ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
    (Etale.projectiveLineTrace (ULift.{u + 1} (SpTowerShriek.R l E n)) S) L
    ((inv (((Etale.rightDerivedLowerStarProjectionMap
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).app
        ((Etale.tateObject (ULift.{u + 1} (SpTowerShriek.R l E n))
          ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)).app L) :) ≫
      ((Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) S).map
        (Etale.projectiveLineTrace (ULift.{u + 1} (SpTowerShriek.R l E n)) S)).app L)
    (IsIso.hom_inv_id_assoc (((Etale.rightDerivedLowerStarProjectionMap
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).app
        ((Etale.tateObject (ULift.{u + 1} (SpTowerShriek.R l E n))
          ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)).app L) _)
    (isIso_mateEquiv_leftDerivedComparisonUpperStarCompUpperStarIso_app
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) _ hTb.1)
    (isIso_mateEquiv_leftDerivedComparisonUpperStarCompUpperStarIso_app
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) _ hTL) (hβ₂ _) (hβ₂ _)
  obtain ⟨ε, hε, hbij⟩ := key
  have hI : _root_.DerivedCategory.TStructure.t.plus
      (((Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) S).obj
        (Etale.constantComplex (ULift.{u + 1} (SpTowerShriek.R l E n)) S)).obj L) :=
    _root_.DerivedCategory.TStructure.t.plus.prop_of_iso (MonoidalCategory.leftUnitor L).symm hLb.1
  have := isIso_derivedAdjunction_comparisonAdjunction_unit_app
    (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) _ hTL
  have := isIso_derivedAdjunction_comparisonAdjunction_unit_app
    (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))) _ hI
  refine ⟨_, ε, hε, fun N hN ↦ ?_⟩
  obtain ⟨⟨hNb, -⟩, -⟩ := hN
  exact hbij N (isIso_mateEquiv_leftDerivedComparisonUpperStarCompUpperStarIso_app
      (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) N hNb.1) (hβ₂ _)
    ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      _).derivedAdjunction.map_bijective_of_isIso_unit_app N)
    ((comparisonAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
      S).derivedAdjunction.map_bijective_of_isIso_unit_app _)
    ((levelEquivalence l E ℙ(Option (ULift.{u} (Fin 1)); S) n).fullyFaithfulFunctor.map_bijective
      _ _)
    ((levelEquivalence l E S n).fullyFaithfulFunctor.map_bijective _ _)
    (Etale.bijective_rightDerivedLowerStar_map_comp_projectiveLineTrace
      (ULift.{u + 1} (SpTowerShriek.R l E n)) S N L)

end AlgebraicGeometry.ProEtale.SpTowerCalculus
