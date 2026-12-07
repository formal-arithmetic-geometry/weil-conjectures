/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSystemLeftBridge
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelOrdinary
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelAdjunctionRealization
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleCoordinatesNaturality
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelInverseRepresentative
public import WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicDerivedPullbackSquare

/-!
# The pro-étale level realization of sequence pullback as a natural transformation

For a morphism `g : T ⟶ S` and a derived pro-étale image `PD` of `g`, this file assembles the
level-`n` realization of sequence pullback through the pro-étale construction `PD` into a natural
transformation `derivedInverseLevelNat : pull g ⋙ eval_T ⟶ eval_S ⋙ D(g^*)`.

## Main definitions

* `coordinatesFixedIso`: the coordinate/evaluation comparison
  `integralExceptionalCoordinatesFixed`, as a natural isomorphism.
* `derivedInverseLevelFixedNat`, `derivedInverseLevelNat`: the realization of sequence pullback,
  on fixed and on intrinsic pro-étale sheaves.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization SheafOfModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The coordinate/evaluation comparison `integralExceptionalCoordinatesFixed`, as a natural
isomorphism. -/
def coordinatesFixedIso (W : Scheme.{u})
    (PW : ExceptionalProEvaluation W (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)) (n : ℕ) :
    integralExceptionalDerivedCoordinates l E W ⋙ PW.evaluation n ⋙
        (integralExceptionalProRealization l E W n).mapDerivedCategory ≅
      coefficientSequenceDerivedEvaluation l E W n ⋙
        (sfIntrinsicDerivedEquivalence W (Padic.coefficientExtensionRing l E (n + 1))).inverse :=
  NatIso.ofComponents (fun N ↦ integralExceptionalCoordinatesFixed l E W PW N n)
    (fun φ ↦ integralExceptionalCoordinatesFixed_naturality l E W PW φ n)

variable {T S : Scheme.{u}} (g : T ⟶ S)
  {P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) g}
  {PS : ExceptionalProEvaluation S (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PT : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  (PD : SheafOfModules.CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
    (J := ProEt.topology S) (K := ProEt.topology T) _ _ _ _ _ P PS PT)

/-- The fixed-sheaf part of the pro-étale level realization of sequence pullback. -/
def derivedInverseLevelFixedNat (n : ℕ) :
    pull l E g ⋙ coefficientSequenceDerivedEvaluation l E T n ⋙
        (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse ⟶
      coefficientSequenceDerivedEvaluation l E S n ⋙
        (sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse ⋙
        (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory :=
  Functor.whiskerLeft (pull l E g) (coordinatesFixedIso l E T PT n).inv ≫
    Functor.whiskerRight (derivedInverseBridge l E g PD).inv
      (PT.evaluation n ⋙ (integralExceptionalProRealization l E T n).mapDerivedCategory) ≫
    Functor.whiskerLeft (coordinates l E S).functor
      (Functor.whiskerRight (PD.inverseEvaluation n).hom
        (integralExceptionalProRealization l E T n).mapDerivedCategory) ≫
    Functor.whiskerLeft ((coordinates l E S).functor ⋙ PS.evaluation n)
      (integralExceptionalProLevelInverse l E g P n (PD.level n)).hom ≫
    Functor.whiskerRight (coordinatesFixedIso l E S PS n).hom
      (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory

/-- The pro-étale level realization of sequence pullback, as a natural transformation. -/
def derivedInverseLevelNat (n : ℕ) :
    pull l E g ⋙ coefficientSequenceDerivedEvaluation l E T n ⟶
      coefficientSequenceDerivedEvaluation l E S n ⋙ finiteDerivedPullback l E n g :=
  Functor.whiskerLeft (pull l E g ⋙ coefficientSequenceDerivedEvaluation l E T n)
      (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).counitIso.inv ≫
    Functor.whiskerRight (derivedInverseLevelFixedNat l E g PD n)
      (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor ≫
    Functor.whiskerLeft (coefficientSequenceDerivedEvaluation l E S n ⋙
        (sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse)
      (sfIntrinsicDerivedPullbackSquare (Padic.coefficientExtensionRing l E (n + 1)) g).hom ≫
    Functor.whiskerLeft (coefficientSequenceDerivedEvaluation l E S n)
      (Functor.whiskerRight
        (sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).counitIso.hom
        (finiteDerivedPullback l E n g))

end WeilConjectures.ExceptionalIntegralReconstruction
