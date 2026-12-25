/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTensorShift
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionCounit
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionTate
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionTateSheafOne
import WeilConjectures.Tactic.ExactModProofs

/-!
# The canonical finite orientations are compatible with the change of level

Let `f : X ⟶ Y` be smooth of pure relative dimension `d` between separated `k`-schemes of finite
type and `Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ` the étale change of level. This file assembles the
compatibility of the canonical finite orientations with the reduction transitions
(`ProEtale.CondensedRing.CanonicalIntegralOrientationCompatible`) from its étale inputs:

* the reductions of the integral Tate twist are compatible with `Ψ`
  (`ProEtale.CondensedRing.etaleReductionTateTwistCompatible`);
* the étale orientations `ω_f ≅ Λ_X(d)[2d]` are compatible with `Ψ`
  (`ProEtale.CondensedRing.etaleDualizingComplexTwistShiftCompatible`): `Ψ` preserves the
  Kummer boundaries
  (`Etale.reductionSupportedCoefficientChange_reductionTateShiftData_preservesKummerBoundaries`),
  the composition isomorphisms `RΔ^! ω_{p₁} ≅ Λ_X` correspond
  (`ProEtale.CondensedRing.map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp`) and
  `Ψ` preserves the section invariant construction at the diagonal
  (`Etale.preservesSectionInvariantIso_reductionSupportedCoefficientChange`).

Consequently the canonical finite orientations lift to an integral smooth orientation
(`ProEtale.CondensedRing.exists_isIntegralSmoothOrientation`), and there is an invertible canonical
rational orientation (`ProEtale.CondensedRing.exists_isIso_isCanonicalSmoothOrientation`).
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.ProEtale.CondensedRing

open CategoryTheory Limits Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (E : PadicAlgCl.FiniteIntermediateField ℓ) (f : X ⟶ Y) (d : ℕ)
  [SmoothOfRelativeDimension d f.left]

omit [SmoothOfRelativeDimension d f.left] in
/-- **The reductions of the integral Tate twist are compatible with the change of level.** -/
theorem etaleReductionTateTwistCompatible (n : ℕ) :
    EtaleReductionTateTwistCompatible ℓ E d X n :=
  etaleReductionTateTwistCompatible_of_objectCompatible ℓ E d X n
    (etaleReductionTateTwistObjectCompatible ℓ E d X n)

omit [NeZero (ℓ : k)] in
/-- **The étale orientations are compatible with the change of level** `𝒪_E ⧸ ℓⁿ⁺¹ ⟶ 𝒪_E ⧸ ℓⁿ`:
`Ψ` with the Tate shift datum of the reduction preserves the Kummer boundaries and the section
invariant construction, and the composition isomorphisms of the diagonal correspond. -/
theorem etaleDualizingComplexTwistShiftCompatible (n : ℕ) :
    EtaleDualizingComplexTwistShiftCompatible ℓ E f d n := by
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left :=
    HasInvertibleExponent.of_hom X.hom
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1))
      (pullback f.left f.left) :=
    HasInvertibleExponent.of_hom (pullback.fst f.left f.left ≫ X.hom)
  have : HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left) :=
    HasInvertibleExponent.of_hom (pullback.fst f.left f.left ≫ X.hom)
  refine etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries ℓ E f d n
    (Etale.reductionSupportedCoefficientChange_reductionTateShiftData_preservesKummerBoundaries _ _)
    ?_ ?_
  -- The inputs differ from the hypotheses only in the proofs of `IsSeparated f.left` inside the
  -- instances `IsClosedImmersion (pullback.diagonal f.left)`; plain `exact` would make the
  -- unifier compare them by unfolding the derived categories (minutes).
  · exact_mod_proofs
      map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp ℓ E f d n
  · exact_mod_proofs
      @Etale.preservesSectionInvariantIso_reductionSupportedCoefficientChange _ _ _ _ _ _ _ _ _ _
        _ _ (Etale.integersModPowReductionTateShiftData ℓ E.val n) _ _ (pullback.diagonal f.left) _

/-- **The canonical finite orientations are compatible with the change of level**
(`CanonicalIntegralOrientationCompatible`): the reductions of the integral Tate twist and the étale
orientations are compatible with the change of level. -/
theorem canonicalIntegralOrientationCompatible :
    CanonicalIntegralOrientationCompatible ℓ E f d :=
  canonicalIntegralOrientationCompatible_of_etaleReduction ℓ E f d
    (fun n ↦ etaleReductionTateTwistCompatible ℓ E d (n + 1))
    (fun n ↦ etaleDualizingComplexTwistShiftCompatible ℓ E f d (n + 1))

/-- **The canonical finite orientations lift to an integral smooth orientation**
`𝒪_{E,X}(d)[2d] ⟶ Rf^! 𝒪_{E,Y}`. -/
theorem exists_isIntegralSmoothOrientation : ∃ φ, IsIntegralSmoothOrientation ℓ E f d φ :=
  exists_isIntegralSmoothOrientation_of_compatible ℓ E f d
    (canonicalIntegralOrientationCompatible ℓ E f d)

/-- **There is an invertible canonical rational smooth orientation**
`ℚ̄_{ℓ,X}(d)[2d] ≅ Rf^! ℚ̄_{ℓ,Y}`. -/
theorem exists_isIso_isCanonicalSmoothOrientation :
    ∃ φ, IsIso φ ∧ IsCanonicalSmoothOrientation ℓ f d φ :=
  exists_isIso_isCanonicalSmoothOrientation_of_compatible ℓ f d
    (canonicalIntegralOrientationCompatible ℓ _ f d)

end AlgebraicGeometry.ProEtale.CondensedRing
