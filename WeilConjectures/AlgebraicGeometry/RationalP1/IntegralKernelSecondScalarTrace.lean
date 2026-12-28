/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralKernelTateSection
public import WeilConjectures.AlgebraicGeometry.RationalP1.IntegralKernelSecondPretrace
public import WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstTraceData
public import WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondPretraceData
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Coefficient.DiagonalCoefficientReference
public import WeilConjectures.AlgebraicGeometry.RationalP1.Scalar.RationalP1ScalarChernMaps
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTrace
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTraceShift
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTracePullSquare
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTraceEndpoint

/-! # Base change of the integral scalar trace along the second projection

For a diagonal family with a completed reference, the second integral trace of the diagonal
family is the pullback of the integral trace of `ℙ¹_Y → Y`, via the exchange along the
second projection of `ℙ¹_Y ×_Y ℙ¹_Y`.

## Implementation details

The argument is that of `first_scalar_trace` with the two projections interchanged: the
completed reference realizes the base change square for the `ℤ_ℓ` family, which is then
transported to `𝒪_E` coefficients by scalar extension.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option backward.defeqAttrib.useBackward true
set_option synthInstance.maxSize 4096
set_option maxSynthPendingDepth 10
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.RationalP1
open DiagonalCoefficients CondensedRing CondensedRing.IntegralRestriction
open scoped CategoryTheory.MonObj

attribute [local instance] _root_.instEssentiallySmallProfinite_weilConjectures
attribute [local implicit_reducible] ProEtale.sheafMonoidalCategory
  ProEtale.sheafBraidedCategory ProEtale.sheafSymmetricCategory
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.symmetricCategory_sheaf_of_essentiallySmall
  Sheaf.symmetricCategory Sheaf.braidedCategory
  Localization.Monoidal.instSymmetricCategoryLocalizedMonoidal SymmetricCategory.ofCurried
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
attribute [local instance 21000] CondensedRing.monoidal_upperStar
attribute [local instance 20000] AlgebraicGeometry.ProEtale.sheafBraidedCategory
  AlgebraicGeometry.ProEtale.sheafMonoidalCategory
attribute [local instance 20001] trace_sheaf_symmetric
attribute [local irreducible] Functor.leftDerivedFunctor Functor.rightDerivedFunctor
  Functor.mapDerivedCategory CondensedRing.upperStar CondensedRing.lowerStar
  CondensedRing.derivedUpperStarLowerStarAdjunction
  Mod.derivedExtendMapDerivedCategoryAdjunction Mod.monoidalCategory Mod.monoidalClosed
set_option allowUnsafeReducibility true in
attribute [local reducible] moduleObjectDerivedPullback moduleObjectDerivedPushforward
  derivedUpper derivedLower derivedScalars internalScalarExtension Mod.regular
  internalMonoidal internalTensorBundle nativeTensorBundle
attribute [local irreducible] square
attribute [local irreducible] condensedAmbientPullbackComparison
attribute [local instance] trace_pull_shift trace_push_shift trace_scalar_shift
attribute [local irreducible] derivedPullIso derivedPushHom
attribute [local irreducible] linePullIso adicComparison lineComparison shiftedLineComparison

private theorem squareExchange_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u}) :
    derivedExchange Λ (ProjectiveLine Y ↘ Y) (secondProjection Y)
        (firstProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition.symm =
      condensedAmbientExchange Λ (square Y) := by
  have hc :
      (CondensedRing.leftDerivedUpperStarComp Λ (secondProjection Y)
          (ProjectiveLine Y ↘ Y)).symm ≪≫
        Functor.leftDerivedFunctorNatIso _
          (CondensedRing.upperStarCongr Λ
            (show secondProjection Y ≫ (ProjectiveLine Y ↘ Y) =
                firstProjection Y ≫ (ProjectiveLine Y ↘ Y) from pullback.condition.symm)) ≪≫
        CondensedRing.leftDerivedUpperStarComp Λ (firstProjection Y)
          (ProjectiveLine Y ↘ Y) =
        condensedAmbientPullbackComparison Λ (square Y) := by
    rw [leftDerivedFunctorNatIso_upperStarCongr]
    unfold condensedAmbientPullbackComparison square
    rfl
  have hh := congrArg
    (fun t :
      moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
          moduleObjectDerivedPullback Λ (secondProjection Y) ⟶
        moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y) ⋙
          moduleObjectDerivedPullback Λ (firstProjection Y) ↦
      (mateEquiv (CondensedRing.derivedUpperStarLowerStarAdjunction Λ
          (ProjectiveLine Y ↘ Y))
        (CondensedRing.derivedUpperStarLowerStarAdjunction Λ (secondProjection Y))
        (TwoSquare.mk _ _ _ _ t))) (congrArg Iso.hom hc)
  unfold derivedExchange condensedAmbientExchange
  rw [Adjunction.exchangeRight_eq_mateEquiv]
  coefficient_finish hh

private def SecondNativeTraceSquare
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    (e : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
          (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ⟶
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) : Prop :=
  (condensedAmbientExchange Λ (square Y)).app _ ≫
      (moduleObjectDerivedPushforward Λ (secondProjection Y)).map e ≫
        (eqToIso d.p₂_canonical).inv.app _ ≫ d.trace₂ =
    (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map
      ((eqToIso d.q_canonical).inv.app _ ≫ d.traceq) ≫ (scalarUnitPullIso Λ Y).hom

-- Paste normalized squares while keeping the coefficient category instances folded.
private theorem secondNativeTraceSquare_scalar
    {Λ Λ' : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}}
    [MonObj Λ] [IsCommMonObj Λ] [MonObj Λ'] [IsCommMonObj Λ']
    (a : Λ ⟶ Λ') [IsMonHom a]
    [∀ S : Scheme.{u}, PreservesFiniteLimits (Mod.extendScalars (coefficientMap a S))]
    (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (L' : ∀ X : Scheme.{u}, Modules Λ' X)
    (m : ∀ X : Scheme.{u}, (L X).X ⟶ (L' X).X)
    (d : Diagram Λ Y L) (d' : Diagram Λ' Y L')
    (s : ScalarCompatibility a Y L L' m d d')
    {r : (upperStar Ab.{u + 1} (firstProjection Y)).obj
      (L (ProjectiveLine Y)).X ⟶ (L (diagonalSurface Y)).X}
    {r' : (upperStar Ab.{u + 1} (firstProjection Y)).obj
      (L' (ProjectiveLine Y)).X ⟶ (L' (diagonalSurface Y)).X}
    (e : PullEndpoint Λ (firstProjection Y) (L (ProjectiveLine Y))
      (L (diagonalSurface Y)) r)
    (e' : PullEndpoint Λ' (firstProjection Y) (L' (ProjectiveLine Y))
      (L' (diagonalSurface Y)) r')
    (hr : (upperStar Ab.{u + 1} (firstProjection Y)).map (m (ProjectiveLine Y)) ≫ r' =
      r ≫ m (diagonalSurface Y))
    (h : SecondNativeTraceSquare Λ Y L d (nativePullEndpointShift e)) :
    SecondNativeTraceSquare Λ' Y L' d' (nativePullEndpointShift e') := by
  let V := ((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
    (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧
  let b := (derivedPushHom a (ProjectiveLine Y ↘ Y)).app V ≫
    (moduleObjectDerivedPushforward Λ' (ProjectiveLine Y ↘ Y)).map (s.lineP.shift a)
  have hb : IsIso b := by
    have hp := normalized_push a (ProjectiveLine Y ↘ Y) d.Rq d'.Rq
      d.q_canonical d'.q_canonical d.q_unit d'.q_unit s.q.square V
    have : IsIso ((s.q.square.mate a).app V) := s.q.comparison_iso
    have : IsIso ((derivedPushHom a (ProjectiveLine Y ↘ Y)).app V) := by
      apply IsIso.of_isIso_fac_left hp
    dsimp only [b]
    unfold Endpoint.shift
    infer_instance
  have hq := nativeTrace_scalar a (ProjectiveLine Y ↘ Y)
    (s.units Y) s.lineP d.Rq d'.Rq d.q_canonical d'.q_canonical
    d.q_unit d'.q_unit d.traceq d'.traceq s.q
  have hp := nativeTrace_scalar a (secondProjection Y)
    (s.units (ProjectiveLine Y)) s.lineW d.R₂ d'.R₂ d.p₂_canonical d'.p₂_canonical
    d.p₂_unit d'.p₂_unit d.trace₂ d'.trace₂ s.p₂
  have hu := unit_pull_scalar a Y (s.units Y)
    (s.units (ProjectiveLine Y))
  have he := endpoint_pull_square_shift a (firstProjection Y) s.lineP s.lineW e e' hr
  have hx := coefficient_exchange_line
    (condensedAmbientExchange Λ (square Y))
    (condensedAmbientExchange Λ' (square Y))
    (derivedPullIso a (ProjectiveLine Y ↘ Y))
    (derivedPullIso a (firstProjection Y)).hom
    (derivedPushHom a (ProjectiveLine Y ↘ Y)) (derivedPushHom a (secondProjection Y))
    (s.lineP.shift a) (nativePullEndpointShift e) (nativePullEndpointShift e') (s.lineW.shift a)
    (flat_coefficient_exchange a (square Y) V) he
  have hh := trace_square_transport
    (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
    (moduleObjectDerivedPullback Λ' (ProjectiveLine Y ↘ Y))
    (derivedScalars a Y) (derivedScalars a (ProjectiveLine Y))
    (derivedPullIso a (ProjectiveLine Y ↘ Y))
    (s.units Y).iso.hom b (s.units (ProjectiveLine Y)).iso.hom
    ((derivedPushHom a (secondProjection Y)).app _ ≫
      (moduleObjectDerivedPushforward Λ' (secondProjection Y)).map (s.lineW.shift a))
    (scalarUnitPullIso Λ Y).hom (scalarUnitPullIso Λ' Y).hom
    _ _ _ _ _ _
    (by simpa only [b, Category.assoc] using hq)
    (by simpa only [Category.assoc] using hp) hu hx
    (by
      have h₀ := h
      dsimp only [SecondNativeTraceSquare] at h₀
      simp only [Category.assoc] at h₀ ⊢
      coefficient_finish h₀)
  unfold SecondNativeTraceSquare
  simp only [Category.assoc] at hh ⊢
  coefficient_finish hh

-- Compose equalities of the two boundaries without dependent rewriting of the square.
private theorem secondNativeTraceSquare_of_pullback
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    {r : (upperStar Ab.{u + 1} (firstProjection Y)).obj
      (L (ProjectiveLine Y)).X ⟶ (L (diagonalSurface Y)).X}
    (e : PullEndpoint Λ (firstProjection Y) (L (ProjectiveLine Y))
      (L (diagonalSurface Y)) r)
    (h : TracePullback Λ (ProjectiveLine Y ↘ Y) (secondProjection Y)
      (firstProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition.symm
      d.Rq d.R₂ d.q_canonical d.p₂_canonical e
      (nativeUnitPullEndpoint Λ (ProjectiveLine Y ↘ Y)) d.traceq d.trace₂) :
    SecondNativeTraceSquare Λ Y L d (nativePullEndpointShift e) := by
  have hh := nativeTrace_pullback Λ (ProjectiveLine Y ↘ Y) (secondProjection Y)
    (firstProjection Y) (ProjectiveLine Y ↘ Y) pullback.condition.symm
    d.Rq d.R₂ d.q_canonical d.p₂_canonical e
    (nativeUnitPullEndpoint Λ (ProjectiveLine Y ↘ Y)) d.traceq d.trace₂ h
  have hu := unitPullEndpoint_eq Λ Y
    (nativeUnitPullEndpoint Λ (ProjectiveLine Y ↘ Y))
  unfold SecondNativeTraceSquare
  rw [← squareExchange_eq]
  have h' := hh.trans (congrArg
    (fun t ↦ (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map
      ((eqToIso d.q_canonical).inv.app _ ≫ d.traceq) ≫ t) hu)
  coefficient_finish h'

private def SecondTraceTarget
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    (e : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
          (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ⟶
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) : Prop :=
  (secondPretraceExchangeMap Λ Y
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≫
      (moduleObjectDerivedPushforward Λ (secondProjection Y)).map e) ≫
    (secondDiagramPushIso Λ Y L d).inv.app
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ≫ d.trace₂ =
  (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map (trace Λ Y L d) ≫
    (scalarUnitPullIso Λ Y).hom

private theorem secondTraceTarget_of_square
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    (e : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
          (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ⟶
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (h : SecondNativeTraceSquare Λ Y L d e) : SecondTraceTarget Λ Y L d e := by
  have hX : secondPretraceExchangeMap Λ Y
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) =
      (condensedAmbientExchange Λ (square Y)).app _ := by
    unfold secondPretraceExchangeMap
    rfl
  have hD : (secondDiagramPushIso Λ Y L d).inv.app
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) = (eqToIso d.p₂_canonical).inv.app _ := by
    unfold secondDiagramPushIso
    rfl
  unfold SecondTraceTarget trace
  rw [hX, hD]
  simp only [Category.assoc]
  unfold SecondNativeTraceSquare at h
  dsimp only [Functor.comp_obj] at h ⊢
  coefficient_finish h

private theorem integralPullEndpoint_shift (l : ℕ) [Fact l.Prime]
    (E : PadicAlgCl.FiniteIntermediateField l) {X S : Scheme.{u}} (f : X ⟶ S)
    [∀ x : X, Invertible (l : X.residueField x)]
    [∀ x : S, Invertible (l : S.residueField x)] :
    nativePullEndpointShift (integralPullEndpoint l E f) =
      (integralShiftedTwistPullIso l E f).hom := by
  have h := endpointShift_iso_formula (integralPullEndpoint l E f)
  unfold integralShiftedTwistPullIso integralLinePullIso
  exact h

/-- For a family with a completed reference, the exchange along the second projection carries
the second integral trace of the diagonal family to the pullback of the integral trace of
`ℙ¹_Y → Y`. -/
theorem integralKernel_second_scalar_trace
    (l : ℕ) [Fact l.Prime] (E : PadicAlgCl.FiniteIntermediateField l)
    (Y : Scheme.{u})
    [∀ x : ProjectiveLine Y, Invertible (l : (ProjectiveLine Y).residueField x)]
    [∀ x : diagonalSurface Y, Invertible (l : (diagonalSurface Y).residueField x)]
    [IsNoetherian Y] [IsNoetherian (ProjectiveLine Y)] [IsNoetherian (diagonalSurface Y)]
    [DiagonalTraceLocalizations l Y]
    [DiagonalTraceLocalizations l (ProjectiveLine Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y)
    (family : Family l Y) (reference : Reference l Y δ family)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hP : IsUnit (l : Γ(ProjectiveLine Y, ⊤))) :
    integralKernelSecondTraceExchange (Profinite.padicIntegersRingObj l E.val) Y
        (spIntegralTwist (ProjectiveLine Y) l E) (spIntegralTwist (diagonalSurface Y) l E)
        (integralShiftedTwistPullIso l E (firstProjection Y)) ≫
      (secondDiagramPushIso (Profinite.padicIntegersRingObj l E.val) Y
        (fun X ↦ spIntegralTwist X l E) (family.integral E)).inv.app
        (((DerivedCategory.singleFunctor (Modules
          (Profinite.padicIntegersRingObj l E.val) (diagonalSurface Y)) 0).obj
            (spIntegralTwist (diagonalSurface Y) l E)) ⟦(2 : ℤ)⟧) ≫
      (family.integral E).trace₂ =
    (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj l E.val)
      (ProjectiveLine Y ↘ Y)).map
        (trace (Profinite.padicIntegersRingObj l E.val) Y
          (fun X ↦ spIntegralTwist X l E) (family.integral E)) ≫
      (scalarUnitPullIso (Profinite.padicIntegersRingObj l E.val) Y).hom := by
  obtain ⟨line₀⟩ := zlPullEndpoint_nonempty l (firstProjection Y)
  let c₀ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l])
      (ProjectiveLine Y ↘ Y) :=
    nativeUnitPullEndpoint _ _
  have hz := tracePullback_of_realized l
    (ProjectiveLine Y ↘ Y) (secondProjection Y) (firstProjection Y)
    (ProjectiveLine Y ↘ Y)
    (by simpa only [firstProjection, secondProjection] using
      (IsPullback.of_hasPullback (ProjectiveLine Y ↘ Y) (ProjectiveLine Y ↘ Y)))
    hY hP reference.eP reference.eY reference.eW reference.eP reference.tq reference.t₂
    family.zl.Rq family.zl.R₂ family.zl.q_canonical family.zl.p₂_canonical
    family.zl.q_unit family.zl.p₂_unit reference.q_square reference.p₂_square line₀ c₀
    _ _ reference.q_trace reference.p₂_trace
  have hzl := secondNativeTraceSquare_of_pullback _ Y (zlLine l) family.zl line₀ hz
  have hi :
      SecondNativeTraceSquare (Profinite.padicIntegersRingObj.{u} l E.val) Y
        (fun X ↦ spIntegralTwist X l E) (family.integral E)
        (nativePullEndpointShift (integralPullEndpoint l E (firstProjection Y))) := by
    have : ∀ S : Scheme.{u}, PreservesFiniteLimits
        (Mod.extendScalars (coefficientMap (integralMap l E) S)) :=
      (integralScalarComparison_isIso l E (ProjectiveLine Y ↘ Y)).choose
    apply secondNativeTraceSquare_scalar (integralMap l E) Y _ _ _ _ _
      (family.toIntegral E) line₀ (integralPullEndpoint l E (firstProjection Y)) _ hzl
    exact (adicComparison l (firstProjection Y)).integral_inclusion
      (bottomField l) E (by
        change (⊥ : IntermediateField ℚ_[l] (PadicAlgCl l)) ≤ E.val
        exact bot_le)
  have hi' : SecondNativeTraceSquare (Profinite.padicIntegersRingObj l E.val) Y
      (fun X ↦ spIntegralTwist X l E) (family.integral E)
      (integralShiftedTwistPullIso l E (firstProjection Y)).hom := by
    rw [← integralPullEndpoint_shift]
    exact hi
  have ht := secondTraceTarget_of_square _ Y _ _ _ hi'
  unfold SecondTraceTarget at ht
  unfold integralKernelSecondTraceExchange
  exact ht

end AlgebraicGeometry.ProEtale.RationalP1
