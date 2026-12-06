/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSystemLeftBridge
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelAdjunctionRealization
public import WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicDerivedPullbackSquare

/-!
# Finite evaluation of sequence pullback through pro-étale realizations

For a morphism `g : T ⟶ S` and a derived pro-étale image `PD` of `g`, the level-`n` evaluation
of sequence pullback on `coordinates⁻¹ N` is identified with the finite pullback of the
evaluation of `coordinates⁻¹ N`, using only the pro-étale construction `PD`: the derived inverse
bridge `derivedInverseBridge`, the coordinate/evaluation comparisons
`integralExceptionalCoordinatesInvFixed`, the inverse-image evaluation of `PD`, the level
realization `integralExceptionalProLevelInverse` and the intrinsic pullback square.

## Main definitions

* `derivedInverseCoordinates`: sequence pullback of `coordinates⁻¹ N` is `coordinates⁻¹` of the
  pro-étale inverse image of `N`.
* `derivedInverseLevelFixed`, `derivedInverseLevelRealization`: the level-`n` evaluation of
  sequence pullback of `coordinates⁻¹ N` is the pullback of the evaluation of `coordinates⁻¹ N`,
  on fixed and on intrinsic pro-étale sheaves.

## Main statements

* `pullbackTensorDerivedEvaluation_hom_app_coordinatesInv`: the evaluation comparison of
  sequence pullback is `derivedInverseLevelRealization`.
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
  {T S : Scheme.{u}} (g : T ⟶ S)
  {P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) g}
  {PS : ExceptionalProEvaluation S (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  {PT : ExceptionalProEvaluation T (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E)}
  (PD : SheafOfModules.CoefficientSystemDerivedImage.{u + 1, u, u + 1, u, u + 1, u + 2}
    (J := ProEt.topology S) (K := ProEt.topology T) _ _ _ _ _ P PS PT)

/-- Sequence pullback of `coordinates⁻¹ N` is `coordinates⁻¹` of the pro-étale inverse image. -/
def derivedInverseCoordinates
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (pull l E g).obj ((coordinates l E S).inverse.obj N) ≅
      (coordinates l E T).inverse.obj (PD.system.inverse.obj N) :=
  (coordinates l E T).unitIso.app _ ≪≫
    (coordinates l E T).inverse.mapIso
      ((derivedInverseBridge l E g PD).symm.app ((coordinates l E S).inverse.obj N) ≪≫
        PD.system.inverse.mapIso ((coordinates l E S).counitIso.app N))

/-- The level-`n` evaluation of sequence pullback of `coordinates⁻¹ N`, on fixed pro-étale
sheaves, is the fixed pullback of the evaluation of `coordinates⁻¹ N`. -/
def derivedInverseLevelFixed (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
      ((coefficientSequenceDerivedEvaluation l E T n).obj
        ((pull l E g).obj ((coordinates l E S).inverse.obj N))) ≅
    (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.obj
      ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.obj
        ((coefficientSequenceDerivedEvaluation l E S n).obj
          ((coordinates l E S).inverse.obj N))) :=
  (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapIso
      ((coefficientSequenceDerivedEvaluation l E T n).mapIso
        (derivedInverseCoordinates l E g PD N)) ≪≫
    integralExceptionalCoordinatesInvFixed l E T PT (PD.system.inverse.obj N) n ≪≫
    (integralExceptionalProRealization l E T n).mapDerivedCategory.mapIso
      ((PD.inverseEvaluation n).app N) ≪≫
    (integralExceptionalProLevelInverse l E g P n (PD.level n)).app ((PS.evaluation n).obj N) ≪≫
    (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.mapIso
      (integralExceptionalCoordinatesInvFixed l E S PS N n).symm

/-- The level-`n` evaluation of sequence pullback of `coordinates⁻¹ N` is the finite pullback
of the evaluation of `coordinates⁻¹ N`: `derivedInverseLevelFixed`, transported to intrinsic
sheaves. -/
def derivedInverseLevelRealization (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (coefficientSequenceDerivedEvaluation l E T n).obj
        ((pull l E g).obj ((coordinates l E S).inverse.obj N)) ≅
      (finiteDerivedPullback l E n g).obj ((coefficientSequenceDerivedEvaluation l E S n).obj
        ((coordinates l E S).inverse.obj N)) :=
  let A := Padic.coefficientExtensionRing l E (n + 1)
  (sfIntrinsicDerivedEquivalence T A).counitIso.symm.app _ ≪≫
    (sfIntrinsicDerivedEquivalence T A).functor.mapIso (derivedInverseLevelFixed l E g PD n N) ≪≫
    (sfIntrinsicDerivedPullbackSquare A g).app _ ≪≫
    (finiteDerivedPullback l E n g).mapIso ((sfIntrinsicDerivedEquivalence S A).counitIso.app _)

/-- At level `n`, the evaluation comparison of sequence pullback is, on `coordinates⁻¹ N`, the
pro-étale identification `derivedInverseLevelRealization`. -/
theorem pullbackTensorDerivedEvaluation_hom_app_coordinatesInv (n : ℕ)
    (N : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology S)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))) :
    (pullbackTensorDerivedEvaluation l E g n).hom.app ((coordinates l E S).inverse.obj N) =
      (derivedInverseLevelRealization l E g PD n N).hom := by
  sorry

end WeilConjectures.ExceptionalIntegralReconstruction
