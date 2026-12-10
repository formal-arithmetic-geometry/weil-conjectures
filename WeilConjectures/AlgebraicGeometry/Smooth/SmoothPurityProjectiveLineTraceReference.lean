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
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.P1.FiniteP1CoefficientCoordinateDefinitions
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteSingleUnitNormalization
public import WeilConjectures.AlgebraicGeometry.SpTowerP1.FiniteP1CoefficientExistence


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

/-- The comparison from étale sheaves to level `n` through pro-étale sheaves is the intrinsic
comparison `finiteCoefficientIntrinsicDerivedComparison`. -/
theorem nonempty_levelEquivalence_obj_leftDerived_iso (T : Scheme.{u}) (n : ℕ)
    (K : _root_.DerivedCategory
      (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n))))) :
    Nonempty ((SpTowerProjection.levelEquivalence l E T n).functor.obj
        ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
          T).leftDerivedFunctor.obj K) ≅
      (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).obj K) :=
  ⟨(SpTowerProjection.levelEquivalence l E T n).functor.mapIso
      ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
        T).leftDerivedFunctorIsoMapDerivedCategory.app K) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).app K⟩

/-- The comparison to level `n` of the étale constant complex `Λ_T`, `Λ = O_E/ℓ^{n+1}`, is level
`n` of the unit tower, on a scheme where `ℓ` is invertible. -/
theorem nonempty_levelEquivalence_constantComplex_iso (T : Scheme.{u}) (n : ℕ)
    (hT : IsUnit ((l ^ (n + 1) : ℕ) : Γ(T, ⊤))) :
    Nonempty ((SpTowerProjection.levelEquivalence l E T n).functor.obj
        ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
          T).leftDerivedFunctor.obj
          (Etale.constantComplex (ULift.{u + 1} (SpTowerShriek.R l E n)) T)) ≅
      (SpTowerShriek.Ev l E T n).obj (unit T (Arings l E T))) :=
  ⟨(SpTowerProjection.levelEquivalence l E T n).functor.mapIso
      ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
          T).leftDerivedFunctor.mapIso
        (Etale.ordinaryFiniteSingleUnitIso (ULift.{u + 1} (SpTowerShriek.R l E n)) T).symm ≪≫
      (comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} (SpTowerShriek.R l E n)))
          T).leftDerivedFunctorIsoMapDerivedCategory.app _) ≪≫
    (DiagonalTrace.finiteUnitCoordinate l E n T
      (SpTowerP1.finiteP1CoefficientCoordinates l E n T hT)).symm⟩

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
        Function.Bijective fun γ :
            (levelEquivalence l E ℙ(Option (ULift.{u} (Fin 1)); S) n).functor.obj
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

/-- **A nondegenerate level `n` trace of the projective line.** For a tower `B` on `S` whose level
`n` is constructible of finite Tor dimension, there is a level `n` trace
`t₀ : Rq_*(O(1)[2])_n ⟶ O_n` whose trace counit at `B_n`, the inverse of the finite proper
projection map followed by `t₀ ⊗ B_n` (up to an isomorphism `w`), is a representing pair on
constructible complexes of finite Tor dimension on `P = ℙ¹_S`. -/
theorem exists_levelTrace_bijective_projectiveLine (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (hS : IsUnit (l : Γ(S, ⊤)))
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (n : ℕ) (B : SpTowerShriek.D l E S)
    (hB : spFiniteConstructibleTor S (SpTowerShriek.R l E n) ((SpTowerShriek.Ev l E S n).obj B)) :
    ∃ (t₀ : (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).rightDerivedFunctor.obj
          ((SpTowerShriek.Ev l E ℙ(Option (ULift.{u} (Fin 1)); S) n).obj
            ((SpTowerShriek.openD l E b (o.openOp (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)))).obj
              ((line l E c)⟦(2 : ℤ)⟧))) ⟶
          (SpTowerShriek.Ev l E S n).obj (unit S (Arings l E S)))
        (W : proEtaleDerivedCategory S (SpTowerShriek.R l E n)) (w : _ ⟶ W) (_ : IsIso w)
        (r : _ ⟶ W),
        SpTowerProjection.finiteProperMap l E b
            (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n
            ((SpTowerShriek.openD l E b (o.openOp (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)))).obj
              ((line l E c)⟦(2 : ℤ)⟧)) B ≫ r =
          (SpTowerProjection.levelTensor l E b S n).map (Prod.mkHom t₀ (𝟙 _)) ≫ w ∧
        ∀ N' : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n),
          spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) N' →
          Function.Bijective fun γ : N' ⟶ _ ↦
            (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
              (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)).rightDerivedFunctor.map γ ≫ r := by
  let Λ := ULift.{u + 1, u} (SpTowerShriek.R l E n)
  let N := l ^ (n + 1)
  have hN : 0 < N := pow_pos (Fact.out : l.Prime).pos _
  have hΛ : (N : Λ) = 0 := SpTowerP1.levelAnnihilates l E n
  have hSN : IsUnit (N : Γ(S, ⊤)) := by simpa [N] using hS.pow (n + 1)
  have : HasInvertibleExponent Λ S := ⟨N, hN, hΛ, hSN⟩
  have : NeZero (ringChar Λ) := ⟨CharP.ringChar_ne_zero_of_finite Λ⟩
  let : Etale.HasKummerClass Λ := Etale.hasKummerClass Λ
  have : Etale.HasKummerClass.IsNormalized Λ := Etale.hasKummerClass_isNormalized Λ
  have : HasInvertibleExponent Λ ℙ(Option (ULift.{u} (Fin 1)); S) :=
    .of_hom (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
  obtain ⟨L, hL, ⟨eL⟩⟩ := exists_constructibleFiniteTor_iso S (SpTowerShriek.R l E n) hB
  have key := exists_levelTrace_bijective_comparison l E S b o n L hL
  obtain ⟨τ, ε, hε, hbij⟩ := key
  obtain ⟨eX⟩ := nonempty_finiteCoefficientIntrinsicDerivedComparison_tateObject_iso l E b o hP c n
  obtain ⟨cX⟩ := nonempty_levelEquivalence_obj_leftDerived_iso l E ℙ(Option (ULift.{u} (Fin 1)); S)
    n ((Etale.tateObject Λ ℙ(Option (ULift.{u} (Fin 1)); S) 1)⟦(2 : ℤ)⟧)
  obtain ⟨cL⟩ := nonempty_levelEquivalence_obj_leftDerived_iso l E S n L
  obtain ⟨eI⟩ := nonempty_levelEquivalence_constantComplex_iso l E S n hSN
  have key₂ := Adjunction.exists_rightAdjointProjectionMap_comp_eq_of_iso
    (SpTowerProjection.levelAdjunction l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) n)
    (φ := Functor.curriedComparison (SpTowerProjection.levelTensorPullbackIso l E b
      (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n).hom)
    (cX ≪≫ eX) (cL ≪≫ eL) eI τ ε hε
  obtain ⟨t, r, hr, hbij'⟩ := key₂
  refine ⟨t, _, 𝟙 _, inferInstance, r, ?_, fun N' hN' ↦ ?_⟩
  · rw [SpTowerProjection.finiteProperMap_eq_rightAdjointProjectionMap l E b
      (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n
      (SpTowerProjection.levelTensorPullbackIso l E b
        (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n)
      (SpTowerProjection.levelTensorPullbackIso_hom_app l E b
        (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n), Category.comp_id]
    exact hr
  · obtain ⟨M, hM, ⟨eM⟩⟩ :=
      exists_constructibleFiniteTor_iso ℙ(Option (ULift.{u} (Fin 1)); S) _ hN'
    obtain ⟨cM⟩ := nonempty_levelEquivalence_obj_leftDerived_iso l E
      ℙ(Option (ULift.{u} (Fin 1)); S) n M
    exact hbij' (eM.symm ≪≫ cM.symm) (hbij M hM)

end AlgebraicGeometry.ProEtale.SpTowerCalculus
