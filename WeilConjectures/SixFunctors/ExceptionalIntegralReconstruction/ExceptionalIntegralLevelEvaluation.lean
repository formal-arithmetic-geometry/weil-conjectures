/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralReconstructionInterfaces
public import WeilConjectures.SixFunctors.Exceptional.ExceptionalFiniteRestrictionAdjunction
public import WeilConjectures.AlgebraicGeometry.Sf.SfIntrinsicCompactSupport
import all WeilConjectures.SmoothPurity.Integral.IntegralExceptionalInverseImage
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralCoordinateOrigin
import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalProperOpenOriginProperties

/-!
# Finite evaluations of the exceptional system operations

At each positive coefficient exponent, the evaluations of the exceptional system operations on
normalized systems are the intrinsic finite compact-support and exceptional inverse-image
functors applied to the evaluated inputs.

## Implementation details

For the proper/open word, a normalized input has étale origin
(`exceptionalIntegralCoordinateOrigin`), so it is the site inverse image of its bounded-below
étale direct image. On such inputs the proper/open comparison `exceptionalSystemComparison` is an
isomorphism (`exceptionalProperOpenOriginProperties`), and `Systems.supportProjection` identifies
the evaluated étale compact support with the intrinsic one. For the exceptional operation,
`Systems.rightEvaluation` is followed by the site realizations and the realization
`integralExceptionalEtaleRightAdjoint` of the étale right adjoint of compact support; the
derived site direct image and the coordinate evaluation comparison
`integralExceptionalCoordinatesFixed` turn the input into the intrinsic one.

## References

* [Zheng, Propositions 2.23, 2.29, 3.16 and 5.24]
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

/-- At level `n`, the proper/open system word `s.left` evaluates on a normalized system to
the intrinsic finite compact-support functor `Rg_* j_!` of the evaluated system. -/
theorem Systems.nonempty_evaluation_left_iso (s : Systems l E c) (N : System l E X)
    (hN : normalized l E X N) (n : ℕ) :
    letI := Padic.finite_coefficientExtensionRing l E (n + 1) (by omega)
    Nonempty ((coefficientSequenceDerivedEvaluation l E Y n).obj ((s.left l E c).obj N) ≅
      (sfIntrinsicCompactSupport c (Padic.coefficientExtensionRing l E (n + 1))).obj
        ((coefficientSequenceDerivedEvaluation l E X n).obj N)) := by
  let := Padic.finite_coefficientExtensionRing l E (n + 1) (by omega)
  obtain ⟨-, -, hfinite, -⟩ := exceptionalStages l E
  let (k : ℕ) : Finite (integralExceptionalIntegers l E ⧸
      (Ideal.span ({integralExceptionalUniformizer l E} : Set _)) ^ (k + 1)) := hfinite k
  have hX := s.transport.val.siteX
  have hcomparison := (exceptionalProperOpenOriginProperties s.right s.siteX s.siteY s.siteZ hX
    s.transport.val.siteY s.transport.val.siteZ s.properOpen s.comparison).1
  let M := (coordinates l E X).functor.obj N
  have hM : s.siteX.origin M :=
    exceptionalIntegralCoordinateOrigin l E X s.ordinary.PX s.siteX N hN.2
  obtain ⟨a, ha⟩ := hM.1
  let K := s.siteX.image.system.direct.obj M
  have hK : K.IsGE a := hX.directBound a M ha
  have := hX.counit M hM
  have := hcomparison K ⟨a, hK⟩
  let ε := asIso (s.siteX.image.system.adjunction.counit.app M)
  let eLeft : (s.left l E c).obj N ≅ (coordinates l E Y).inverse.obj
      (s.siteY.image.system.inverse.obj (s.ordinary.functor.obj K)) :=
    (coordinates l E Y).inverse.mapIso ((exceptionalProSupport s.properOpen).mapIso ε.symm ≪≫
      (asIso ((exceptionalSystemComparison s.comparison).app K)).symm)
  let eInput : s.etaleInput l E c K ≅ N :=
    (coordinates l E X).inverse.mapIso ε ≪≫ (coordinates l E X).unitIso.symm.app N
  let F := SheafOfModules.coefficientEvaluation (J := X.smallEtaleTopology)
    (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n
  have := (SheafOfModules.coefficientEvaluation_exact (J := X.smallEtaleTopology)
    (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n).1
  have := (SheafOfModules.coefficientEvaluation_exact (J := X.smallEtaleTopology)
    (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E) n).2
  have := F.isGE_mapDerivedCategory_obj K a
  have hE : ((s.ordinary.PX.evaluation n).obj K).IsGE a :=
    DerivedCategory.TStructure.t.isGE_of_iso
      ((Localization.liftNatIso DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ)) _ _ _
        F.mapDerivedCategory
        (s.ordinary.PX.evaluationFactors n ≪≫ F.mapDerivedCategoryFactors.symm)).app K).symm a
  let T := integralExceptionalEtaleRealization l E X n
  let : T.asEquivalence.functor.Additive :=
    inferInstanceAs (integralExceptionalEtaleRealization l E X n).Additive
  have h : DerivedCategory.TStructure.t.plus
      (T.mapDerivedCategory.obj ((s.ordinary.PX.evaluation n).obj K)) :=
    ⟨a, T.asEquivalence.functor.isGE_mapDerivedCategory_obj _ a⟩
  exact ⟨(coefficientSequenceDerivedEvaluation l E Y n).mapIso eLeft ≪≫
    s.supportProjection l E c K n h ≪≫
    (sfAmbientCompactSupportCandidate _ c).mapIso
      ((coefficientSequenceDerivedEvaluation l E X n).mapIso eInput)⟩

/-- At level `n`, the transported exceptional operation `s.exceptional` evaluates on a system
to the intrinsic finite exceptional inverse image of the evaluated system. -/
theorem Systems.nonempty_evaluation_exceptional_iso (s : Systems l E c) (N : System l E Y)
    (n : ℕ) :
    Nonempty ((coefficientSequenceDerivedEvaluation l E X n).obj
        ((s.exceptional l E c).obj N) ≅
      (sfFiniteOperationsIntrinsicRight l { carrier := E } ⟨n + 1, Nat.succ_pos n⟩ c).obj
        ((coefficientSequenceDerivedEvaluation l E Y n).obj N)) := by
  let A := Padic.coefficientExtensionRing l E (n + 1)
  let : Finite A := Padic.finite_coefficientExtensionRing l E (n + 1) (by omega)
  let RX := sfIntrinsicDerivedEquivalence X A
  let QX := (integralExceptionalProRealization l E X n).mapDerivedCategory
  let νX :=
    (ProEtale.comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) X).mapDerivedCategory
  let ρY :=
    (ProEtale.comparisonLowerStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) Y).rightDerivedFunctor
  let : (Etale.rightDerivedLowerShriekOfCompactification
      (ModuleCat.{u + 1} (ULift.{u + 1} A)) c).IsLeftAdjoint :=
    Etale.isLeftAdjoint_rightDerivedLowerShriekOfCompactification _ c
  let H := (Etale.rightDerivedLowerShriekOfCompactification
    (ModuleCat.{u + 1} (ULift.{u + 1} A)) c).rightAdjoint
  let No := (s.siteY.proEvaluation.evaluation n).obj ((coordinates l E Y).functor.obj N)
  let B := (s.siteY.image.level n).direct.obj No
  let e₁ := (integralExceptionalCoordinatesFixed l E X s.siteX.proEvaluation
    ((s.exceptional l E c).obj N) n).symm
  let e₂ := QX.mapIso ((s.rightEvaluation l E c n).app N)
  let e₃ := (integralExceptionalSiteDerivedInverse l E X s.ordinary.PX
    (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).app ((s.right.levelRight n).obj B)
  let e₄ := νX.mapIso ((integralExceptionalEtaleRightAdjoint l E f c s.ordinary n s.right H
    (Adjunction.ofIsLeftAdjoint _)).app B)
  let e₅ := (integralExceptionalSiteDerivedRight l E Y s.ordinary.PY
    (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n).app No ≪≫
    ρY.mapIso (integralExceptionalCoordinatesFixed l E Y s.siteY.proEvaluation N n)
  let e : RX.inverse.obj ((coefficientSequenceDerivedEvaluation l E X n).obj
      ((s.exceptional l E c).obj N)) ≅
      RX.inverse.obj ((sfFiniteOperationsIntrinsicRight l { carrier := E }
        ⟨n + 1, Nat.succ_pos n⟩ c).obj ((coefficientSequenceDerivedEvaluation l E Y n).obj N)) :=
    e₁ ≪≫ e₂ ≪≫ e₃ ≪≫ e₄ ≪≫ νX.mapIso (H.mapIso e₅) ≪≫ RX.unitIso.app _
  exact ⟨RX.fullyFaithfulInverse.preimageIso e⟩

end WeilConjectures.ExceptionalIntegralReconstruction
