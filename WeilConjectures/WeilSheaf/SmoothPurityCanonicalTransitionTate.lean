/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwistDerivedPullback
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransition
import WeilConjectures.Tactic.TransportExact

/-!
# The Tate twist step of the compatibility of the canonical orientations

The Tate twist step `EtaleReductionTateTwistCompatible` of
`CanonicalIntegralOrientationCompatible` (see
`canonicalIntegralOrientationCompatible_of_etaleReduction`) compares, through the reductions
`ι_m` of the integral Tate twist, the change of level `β` with the Tate shift datum `τ` of the
reduction `𝒪_E ⧸ ℓⁿ⁺¹ → 𝒪_E ⧸ ℓⁿ`. On every scheme, `τ` is the identification
`Ψ(Λ_X(d)[2d]) ≅ Λ'_X(d)[2d]` (`Etale.integersModPowReductionTateShiftData_iso`), so the step
reduces to its unshifted form `EtaleReductionTateTwistObjectCompatible`
(`etaleReductionTateTwistCompatible_of_objectCompatible`): the reduction of `ℤ_ℓ(1)` from level
`ℓⁿ⁺¹` to level `ℓⁿ` is the `ℓ`-th power map `μ_{ℓⁿ⁺¹} ⟶ μ_{ℓⁿ}`.
-/

@[expose] public section

universe u

open CategoryTheory Category Limits MonoidalCategory

open scoped CategoryTheory.Obj

attribute [local instance] AlgebraicGeometry.Etale.derivedExtendScalarsCommShift

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  (E : PadicAlgCl.FiniteIntermediateField ℓ) (d : ℕ)

/-- The Tate shift datum of the reduction `𝒪_E ⧸ ℓⁿ⁺¹ → 𝒪_E ⧸ ℓⁿ` is the identification
`Ψ(Λ_X(d)[2d]) ≅ Λ'_X(d)[2d]` (`Etale.derivedExtendScalarsTateShiftIso`). -/
theorem _root_.AlgebraicGeometry.Etale.integersModPowReductionTateShiftData_iso (n : ℕ)
    (X : Scheme.{u})
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X] :
    (Etale.integersModPowReductionTateShiftData ℓ E.val n).iso X d =
      Etale.derivedExtendScalarsTateShiftIso _ _ X d :=
  Etale.reductionTateShiftData_iso _ _ X d

/-- Bookkeeping for `etaleReductionTateTwistCompatible_of_objectCompatible`. -/
private lemma tateTwistCompatible_aux {C : Type*} [Category C] {S : C ⥤ C} {A₀ A₁ B₀ B₁ Q R : C}
    {f : A₀ ⟶ B₀} {τ : B₀ ⟶ S.obj R} {cA : A₀ ⟶ S.obj A₁} {cB : B₀ ⟶ S.obj B₁} {D : B₁ ⟶ R}
    {g : A₁ ⟶ B₁} {β : A₁ ⟶ Q} {ι : Q ⟶ R} (hτ : τ = cB ≫ S.map D)
    (hn : f ≫ cB = cA ≫ S.map g) (h : g ≫ D = β ≫ ι) :
    f ≫ τ = cA ≫ S.map β ≫ S.map ι := by
  rw [hτ, reassoc_of% hn, ← S.map_comp, h, S.map_comp]

/-- **The reductions of the integral Tate twist are compatible with the change of level, before
shifting**: through the reductions `ι_m : ρ_m(red_m 𝒪_{E,X}(d)) ≅ Λ_{m,X}(d)`
(`etaleReductionIntegralTateTwistIso`), the change of level `β` of `𝒪_{E,X}(d)`
(`etaleReductionExtendScalarsIsoApp`) is the identification `Ψ(Λ_{n+1,X}(d)) ≅ Λ_{n,X}(d)`
(`Etale.derivedExtendScalarsTateObjectIso`) induced by the `ℓ`-th power map
`μ_{ℓⁿ⁺¹} ⟶ μ_{ℓⁿ}`. -/
def EtaleReductionTateTwistObjectCompatible (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ) : Prop :=
  haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  haveI : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
      (etaleReductionIntegralTateTwistIso ℓ E.val (n + 1) X d).hom ≫
    (Etale.derivedExtendScalarsTateObjectIso
      (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left d).hom =
  (etaleReductionExtendScalarsIsoApp ℓ E.val n X
      (integralTateTwistBoundedConstructible ℓ E.val X.hom d)).hom ≫
    (etaleReductionIntegralTateTwistIso ℓ E.val n X d).hom

/-- The compatibility of the reductions of the integral Tate twist with the change of level
(`EtaleReductionTateTwistCompatible`) follows from its unshifted form
(`EtaleReductionTateTwistObjectCompatible`). -/
theorem etaleReductionTateTwistCompatible_of_objectCompatible (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (n : ℕ)
    (h : EtaleReductionTateTwistObjectCompatible ℓ E d X n) :
    EtaleReductionTateTwistCompatible ℓ E d X n := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  -- The rings are given in the spelling of `hτ`: unifying `integersModPowCoeff` with the
  -- inferred `ULift (integersModPow _ _ _)` costs minutes of instance unfolding.
  have hn := ((Etale.derivedExtendScalars (Λ := integersModPowCoeff.{u} ℓ E.val (n + 1))
    (Λ' := integersModPowCoeff.{u} ℓ E.val n)
    (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
    (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).commShiftIso
    (2 * d : ℤ)).hom.naturality (etaleReductionIntegralTateTwistIso ℓ E.val (n + 1) X d).hom
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  have hτ := congrArg Iso.hom (Etale.integersModPowReductionTateShiftData_iso ℓ E d n X.left)
  simp only [Etale.derivedExtendScalarsTateShiftIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom] at hτ
  have key := tateTwistCompatible_aux hτ hn h
  unfold EtaleReductionTateTwistCompatible
  transport_exact key

end AlgebraicGeometry.ProEtale.CondensedRing
