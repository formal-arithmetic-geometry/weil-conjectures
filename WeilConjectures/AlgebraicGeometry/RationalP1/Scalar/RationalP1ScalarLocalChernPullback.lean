/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalP1.Scalar.RationalP1ScalarChernLocalFactorization
import WeilConjectures.AlgebraicGeometry.RationalP1.Scalar.RationalP1ScalarLocalChernPullbackChain
import all WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstScalarTraceEndpoint
import all WeilConjectures.AlgebraicGeometry.RationalP1.Scalar.RationalP1ScalarChernLocalFactorization
import WeilConjectures.Tactic.ExactByKernel

/-! # Pullback of the local scalar Chern classes

## Implementation details

The equation is `pull_equation_chain` applied to `zl_local_chern_pullback`. Its endpoints
are passed as opaque hypotheses, and the result is converted to the stated form by
identifying the unit endpoints, the ambient comparison and the rational line endpoint one
at a time; rewriting directly inside the full equation is very slow.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.RationalP1
open DiagonalCoefficients CondensedRing

/-- Replace the comparison and the unit maps in a pullback equation by equal maps. -/
private theorem pull_equation_parts {C D : Type*} [Category C] [Category D] (F G : C ⥤ D)
    {B P X : C} {W L : D} {a a' : G.obj B ⟶ F.obj B} {u u' : B ⟶ P} {x : P ⟶ X}
    {ℓ : F.obj X ⟶ L} {v v' : G.obj P ⟶ W} {y : W ⟶ L}
    (h : a ≫ F.map (u ≫ x) ≫ ℓ = G.map u ≫ v ≫ y) (ha : a = a') (hu : u = u')
    (hv : v = v') : a' ≫ F.map (u' ≫ x) ≫ ℓ = G.map u' ≫ v' ≫ y := by
  subst ha hu hv
  exact h

/-- The composite of the derived pullback compositors is the ambient comparison. -/
private theorem pullTheta_eq (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u}) :
    (CondensedRing.leftDerivedUpperStarComp Λ (secondProjection Y)
        (ProjectiveLine Y ↘ Y)).symm ≪≫
      Functor.leftDerivedFunctorNatIso _ (CondensedRing.upperStarCongr Λ
        (pullback.condition.symm : secondProjection Y ≫ (ProjectiveLine Y ↘ Y) =
          firstProjection Y ≫ (ProjectiveLine Y ↘ Y))) ≪≫
      CondensedRing.leftDerivedUpperStarComp Λ (firstProjection Y)
        (ProjectiveLine Y ↘ Y) =
      ambientPullbackComparison Λ (square Y) := by
  rw [leftDerivedFunctorNatIso_upperStarCongr]
  unfold ambientPullbackComparison condensedAmbientPullbackComparison
    moduleObjectDerivedPullback
  rfl

/-- Pulling the local section class along p1 gives the section class of p2.
This is an equation of local classes on the product; it has no direct images,
exchange mate, completed Chern adjuncts, traces, or splitting maps. -/
theorem scalar_local_chern_pullback
    (l : ℕ) [Fact l.Prime] (E : PadicAlgCl.FiniteIntermediateField l)
    (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] (hpl : p ≠ l)
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))]
    [IsNoetherian Y] [IsNoetherian (ProjectiveLine Y)] [IsNoetherian (diagonalSurface Y)]
    [DiagonalTraceLocalizations l Y]
    [DiagonalTraceLocalizations l (ProjectiveLine Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y)
    (family : Family l Y) (r : Reference l Y δ family)
    (z : DiagonalTrace.completedUnit l (ProjectiveLine Y) ⟶
      (DiagonalTrace.completedLine l (ProjectiveLine Y)) ⟦(2 : ℤ)⟧)
    (hz : CompletedLocalChernNormalized l r.tq.toPresentation z)
    (w : DiagonalTrace.completedUnit l (diagonalSurface Y) ⟶
      (DiagonalTrace.completedLine l (diagonalSurface Y)) ⟦(2 : ℤ)⟧)
    (hw : CompletedLocalChernNormalized l r.t₂.toPresentation w) :
    let Λ := (coefficient l (some E)).X
    (ambientPullbackComparison Λ (square Y)).hom.app (unit Λ Y) ≫
        (moduleObjectDerivedPullback Λ (firstProjection Y)).map
          ((scalarUnitPullIso Λ Y).hom ≫ scalarQLocalChern l E Y r z) ≫
        (firstLineComparisonForTrace l (some E) k p hpl Y).hom =
      (moduleObjectDerivedPullback Λ (secondProjection Y)).map
          (scalarUnitPullIso Λ Y).hom ≫
        (scalarP2UnitIso Λ Y).hom ≫ scalarP2LocalChern l E Y r w := by
  dsimp only
  let : ∀ x : ProjectiveLine Y, Invertible (l : (ProjectiveLine Y).residueField x) :=
    fun x ↦ (residueIsUnit l k p hpl _
      ((ProjectiveLine Y ↘ Y) ≫ (Y ↘ Spec (.of k))) x).invertible
  let : ∀ x : diagonalSurface Y, Invertible (l : (diagonalSurface Y).residueField x) :=
    fun x ↦ (residueIsUnit l k p hpl _
      (firstProjection Y ≫ (ProjectiveLine Y ↘ Y) ≫ (Y ↘ Spec (.of k))) x).invertible
  have hY : IsUnit (l : Γ(Y, ⊤)) := by
    have hl : IsUnit (l : k) :=
      (CharP.isUnit_natCast_iff (Fact.out : p.Prime)).2
        (fun h ↦ hpl ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
          (Fact.out : l.Prime)).1 h))
    simpa only [map_natCast] using
      hl.map ((Y ↘ Spec (.of k)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  obtain ⟨line₀⟩ := zlPullEndpoint_nonempty l (firstProjection Y)
  have cq : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l])
      (ProjectiveLine Y ↘ Y) := nativeUnitPullEndpoint _ _
  have c₁ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l])
      (firstProjection Y) := nativeUnitPullEndpoint _ _
  have c₂ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} ℤ_[l])
      (secondProjection Y) := nativeUnitPullEndpoint _ _
  have dq : UnitPullEndpoint (Profinite.padicIntegersRingObj.{u} l E.val)
      (ProjectiveLine Y ↘ Y) := nativeUnitPullEndpoint _ _
  have d₁ : UnitPullEndpoint (Profinite.padicIntegersRingObj.{u} l E.val)
      (firstProjection Y) := nativeUnitPullEndpoint _ _
  have d₂ : UnitPullEndpoint (Profinite.padicIntegersRingObj.{u} l E.val)
      (secondProjection Y) := nativeUnitPullEndpoint _ _
  have eq : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} E.val) (ProjectiveLine Y ↘ Y) :=
    nativeUnitPullEndpoint _ _
  have e₁ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} E.val) (firstProjection Y) :=
    nativeUnitPullEndpoint _ _
  have e₂ : UnitPullEndpoint (Profinite.continuousMapRingObj.{u} E.val) (secondProjection Y) :=
    nativeUnitPullEndpoint _ _
  have h₀ := zl_local_chern_pullback l Y r hY z hz w hw cq c₂ line₀
  have h₂ := pull_equation_chain l E Y family line₀ cq c₁ c₂ dq d₁ d₂ eq e₁ e₂
    (nativeRationalEndpoint l E (firstProjection Y)) _ _ h₀
  have hq := unitPullEndpoint_eq _ Y eq
  have h2 := native_p2_endpoint _ Y e₂
  have ha := congrArg (fun t ↦ t.hom.app (unit (Profinite.continuousMapRingObj.{u} E.val) Y))
    (pullTheta_eq (Profinite.continuousMapRingObj.{u} E.val) Y)
  have h₃ := pull_equation_parts
    (derivedUpper (Profinite.continuousMapRingObj.{u} E.val) (firstProjection Y))
    (derivedUpper (Profinite.continuousMapRingObj.{u} E.val) (secondProjection Y))
    (x := extendLocalChern (padicIntegersRingObjToContinuousMapRingObj l E) (ProjectiveLine Y)
      ((family.toRational E).units (ProjectiveLine Y)) (family.toRational E).lineP
      (extendLocalChern (integralMap l E) (ProjectiveLine Y)
        ((family.toIntegral E).units (ProjectiveLine Y)) (family.toIntegral E).lineP
        (realizeLocalChern l (ProjectiveLine Y) r.eP z)))
    (ℓ := (nativeRationalEndpoint l E (firstProjection Y)).shift)
    (y := extendLocalChern (padicIntegersRingObjToContinuousMapRingObj l E) (diagonalSurface Y)
      ((family.toRational E).units (diagonalSurface Y)) (family.toRational E).lineW
      (extendLocalChern (integralMap l E) (diagonalSurface Y)
        ((family.toIntegral E).units (diagonalSurface Y)) (family.toIntegral E).lineW
        (realizeLocalChern l (diagonalSurface Y) r.eW w)))
    -- `h₂` agrees with the pattern only up to instance proofs, which the elaborator unifier
    -- would spend about a minute matching; the kernel checks it at once.
    (by exact_by_kernel h₂) ha hq h2
  have hs := rationalPullEndpoint_shift l E (firstProjection Y)
  unfold firstLineComparisonForTrace scalarQLocalChern scalarP2LocalChern
  rw [← hs]
  coefficient_finish h₃


end AlgebraicGeometry.ProEtale.RationalP1
