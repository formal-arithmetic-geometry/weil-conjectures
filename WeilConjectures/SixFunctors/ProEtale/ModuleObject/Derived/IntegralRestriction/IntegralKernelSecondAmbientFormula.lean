/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralKernelUnitCounit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralNormalizedFamily
public import WeilConjectures.AlgebraicGeometry.RationalP1.IntegralKernelSecondAmbient
import WeilConjectures.AlgebraicGeometry.RationalP1.IntegralKernelSecondScalarTrace
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralKernelTateSection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralRestriction.IntegralKernelTateSelfBraiding

/-! # Ambient integral second contraction

For the integral diagonal coefficient family with a completed reference, the normalized unit at
`q^*K ⊗ 𝒪_E(1)[2]` followed by the twisted pullback of the normalized counit at `K` is
tensoring with `support₂ ≫ R₂ δ ≫ trace₂`.

## Implementation details

This specializes `integralKernel_second_ambient_contraction` to `𝒪_E` coefficients. Its inputs
are the diagonal restriction of the shifted integral Tate comparisons, the triviality of the
self-braiding of `𝒪_E(1)[2]` and the integral second scalar trace; the invertibility of the
scalar exchange is a hypothesis.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.CondensedRing.IntegralRestriction
open DiagonalCoefficients RationalP1
variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The ambient integral second contraction formula for the fixed diagonal family: for
components `η` and `ε` with the literal ambient unit and counit normalizations, the normalized
unit at `q^*K ⊗ 𝒪_E(1)[2]` followed by the twisted pullback of the counit at `K` is
tensoring with `support₂ ≫ R₂ δ ≫ trace₂` between unitors. -/
theorem integralKernel_second_ambient_formula
    (k : Type u) [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))]
    [IsSeparated (Y ↘ Spec (.of k))]
    [∀ x : ProjectiveLine Y, Invertible (ℓ : (ProjectiveLine Y).residueField x)]
    [∀ x : diagonalSurface Y, Invertible (ℓ : (diagonalSurface Y).residueField x)]
    (family : Family ℓ Y) (href : IntegralFamilyReference ℓ Y family)
    (hx : IsIso (integralKernelSecondTraceExchange (Profinite.padicIntegersRingObj ℓ E.val) Y
      (spIntegralTwist (ProjectiveLine Y) ℓ E) (spIntegralTwist (diagonalSurface Y) ℓ E)
      (integralShiftedTwistPullIso ℓ E (firstProjection Y))))
    (K : DerivedCategory (Modules (Profinite.padicIntegersRingObj ℓ E.val) Y))
    (η : ((twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
        (spIntegralTwist (ProjectiveLine Y) ℓ E)).obj
        ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveLine Y ↘ Y)).obj K)) ⟶
      (twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
        (spIntegralTwist (ProjectiveLine Y) ℓ E)).obj
        ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveLine Y ↘ Y)).obj
          ((moduleObjectDerivedPushforward (Profinite.padicIntegersRingObj ℓ E.val)
            (ProjectiveLine Y ↘ Y)).obj
            ((twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
              (spIntegralTwist (ProjectiveLine Y) ℓ E)).obj
              ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
                (ProjectiveLine Y ↘ Y)).obj K)))))
    (ε : (moduleObjectDerivedPushforward (Profinite.padicIntegersRingObj ℓ E.val)
        (ProjectiveLine Y ↘ Y)).obj
      ((twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
        (spIntegralTwist (ProjectiveLine Y) ℓ E)).obj
        ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveLine Y ↘ Y)).obj K)) ⟶ K)
    (hη : UnitComponentNormalized (Profinite.padicIntegersRingObj ℓ E.val) Y
      (fun X ↦ spIntegralTwist X ℓ E) (family.integral E)
      (by simpa only [traceTate] using
        (integralShiftedLinePullIso ℓ E (secondProjection Y)))
      ((twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
        (spIntegralTwist (ProjectiveLine Y) ℓ E)).obj
        ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveLine Y ↘ Y)).obj K)) η)
    (hε : CounitComponentNormalized (Profinite.padicIntegersRingObj ℓ E.val) Y
      (fun X ↦ spIntegralTwist X ℓ E) (family.integral E) K ε) :
    η ≫ (twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
        (spIntegralTwist (ProjectiveLine Y) ℓ E)).map
      ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
        (ProjectiveLine Y ↘ Y)).map ε) =
      (ρ_ ((twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
        (spIntegralTwist (ProjectiveLine Y) ℓ E)).obj
        ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveLine Y ↘ Y)).obj K))).inv ≫
        (((twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
          (spIntegralTwist (ProjectiveLine Y) ℓ E)).obj
          ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
            (ProjectiveLine Y ↘ Y)).obj K)) ◁
          ((singleUnitIso (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)).inv ≫
            (family.integral E).support₂.hom ≫
            (family.integral E).R₂.R.map (family.integral E).delta ≫
            (family.integral E).trace₂ ≫
            (singleUnitIso (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)).hom)) ≫
        (ρ_ ((twist (Profinite.padicIntegersRingObj ℓ E.val) (ProjectiveLine Y)
          (spIntegralTwist (ProjectiveLine Y) ℓ E)).obj
          ((moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
            (ProjectiveLine Y ↘ Y)).obj K))).hom := by
  obtain ⟨hY, aY, aP, aW, δ, ⟨reference⟩⟩ := href
  let := aY
  let := aP
  let := aW
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ Spec (.of k))
  have : IsNoetherian (ProjectiveLine Y) :=
    isNoetherian_of_locallyOfFiniteType (ProjectiveLine Y ↘ Y)
  have : IsProper (firstProjection Y) := by unfold firstProjection; infer_instance
  have : IsNoetherian (diagonalSurface Y) :=
    isNoetherian_of_locallyOfFiniteType (firstProjection Y)
  have hP : IsUnit (ℓ : Γ(ProjectiveLine Y, ⊤)) := by
    simpa only [map_natCast] using hY.map (ProjectiveLine Y ↘ Y).appTop.hom
  have h₁ := integralShiftedTwistPullIso_section ℓ E Y (firstProjection Y)
    (by unfold firstProjection; exact pullback.diagonal_fst _)
  have h₂ : (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
        (diagonalImmersion Y)).map
        (by simpa only [traceTate] using
          (integralShiftedLinePullIso ℓ E (secondProjection Y)) :
          (moduleObjectDerivedPullback (Profinite.padicIntegersRingObj ℓ E.val)
            (secondProjection Y)).obj
            (((DerivedCategory.singleFunctor (Modules (Profinite.padicIntegersRingObj ℓ E.val)
              (ProjectiveLine Y)) 0).obj (spIntegralTwist (ProjectiveLine Y) ℓ E)) ⟦(2 : ℤ)⟧) ≅
            ((DerivedCategory.singleFunctor (Modules (Profinite.padicIntegersRingObj ℓ E.val)
              (diagonalSurface Y)) 0).obj (spIntegralTwist (diagonalSurface Y) ℓ E))
                ⟦(2 : ℤ)⟧).hom ≫
        (integralShiftedTwistPullIso ℓ E (diagonalImmersion Y)).hom =
      (pullSectionIso (Profinite.padicIntegersRingObj ℓ E.val) Y (secondProjection Y)
        (by unfold secondProjection; exact pullback.diagonal_snd _)).hom.app
        (((DerivedCategory.singleFunctor (Modules (Profinite.padicIntegersRingObj ℓ E.val)
          (ProjectiveLine Y)) 0).obj (spIntegralTwist (ProjectiveLine Y) ℓ E)) ⟦(2 : ℤ)⟧) := by
    rw [integralShiftedLinePullIso_cast]
    exact integralShiftedTwistPullIso_section ℓ E Y (secondProjection Y) _
  exact integralKernel_second_ambient_contraction (Profinite.padicIntegersRingObj ℓ E.val) Y
    (fun X ↦ spIntegralTwist X ℓ E) (family.integral E)
    (integralShiftedTwistPullIso ℓ E (firstProjection Y)) _
    (integralShiftedTwistPullIso ℓ E (diagonalImmersion Y)) h₁ h₂
    (integral_shifted_tate_self_braiding ℓ E (diagonalSurface Y))
    hx
    (integralKernel_second_scalar_trace ℓ E Y δ family reference hY hP) K η ε hη hε

end AlgebraicGeometry.ProEtale.CondensedRing.IntegralRestriction
