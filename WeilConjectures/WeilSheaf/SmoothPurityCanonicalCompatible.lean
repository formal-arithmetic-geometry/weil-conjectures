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

/-!
# The canonical finite orientations are compatible with the change of level

Let `f : X ⟶ Y` be smooth of pure relative dimension `d` between separated `k`-schemes of finite
type and `Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺¹} 𝒪_E ⧸ ℓⁿ` the étale change of level. This file assembles the
compatibility of the canonical finite orientations with the reduction transitions
(`ProEtale.CondensedRing.CanonicalIntegralOrientationCompatible`) from its étale inputs:

* the reductions of the integral Tate twist are compatible with `Ψ`
  (`ProEtale.CondensedRing.etaleReductionTateTwistCompatible`);
* the étale orientations `ω_f ≅ Λ_X(d)[2d]` are compatible with `Ψ`
  (`ProEtale.CondensedRing.etaleDualizingComplexTwistShiftCompatible_of_tensorMap`): `Ψ` preserves
  the Kummer boundaries
  (`Etale.reductionSupportedCoefficientChange_reductionTateShiftData_preservesKummerBoundaries`),
  the composition isomorphisms `RΔ^! ω_{p₁} ≅ Λ_X` correspond
  (`ProEtale.CondensedRing.map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp`) and
  `Ψ` preserves the section invariant construction at the diagonal
  (`Etale.preservesSectionInvariantIso_reductionSupportedCoefficientChange_of_tensorMap`).

The only remaining input is that `Ψ` commutes with the tensor maps
`Ri^! M ⊗ᴸ Li^* N ⟶ Ri^!(M ⊗ᴸ N)` of closed immersions
(`Etale.DerivedExtendScalarsPreservesUpperShriekTensorMap`), the last field of the reduction as a
monoidal change of coefficients
(`ProEtale.CondensedRing.canonicalIntegralOrientationCompatible_of_tensorMap`).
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
/-- **The étale orientations are compatible with the change of level** `𝒪_E ⧸ ℓⁿ⁺¹ ⟶ 𝒪_E ⧸ ℓⁿ`,
as soon as `Ψ` commutes with the tensor maps of closed immersions: then `Ψ` with the Tate shift
datum of the reduction preserves the Kummer boundaries and the section invariant construction,
and the composition isomorphisms of the diagonal correspond. -/
theorem etaleDualizingComplexTwistShiftCompatible_of_tensorMap (n : ℕ)
    (hT : Etale.DerivedExtendScalarsPreservesUpperShriekTensorMap
      (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)) :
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
  exact etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries ℓ E f d n
    (Etale.reductionSupportedCoefficientChange_reductionTateShiftData_preservesKummerBoundaries _ _
      hT)
    (map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp ℓ E f d n)
    (Etale.preservesSectionInvariantIso_reductionSupportedCoefficientChange_of_tensorMap _ _ _ hT
      (pullback.diagonal f.left))

/-- **The canonical finite orientations are compatible with the change of level**
(`CanonicalIntegralOrientationCompatible`), as soon as the reductions
`Ψ = - ⊗ᴸ_{𝒪_E ⧸ ℓⁿ⁺²} 𝒪_E ⧸ ℓⁿ⁺¹` commute with the tensor maps
`Ri^! M ⊗ᴸ Li^* N ⟶ Ri^!(M ⊗ᴸ N)` of closed immersions. -/
theorem canonicalIntegralOrientationCompatible_of_tensorMap
    (hT : ∀ n : ℕ, Etale.DerivedExtendScalarsPreservesUpperShriekTensorMap
      (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val (n + 1))
      (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val (n + 1))) :
    CanonicalIntegralOrientationCompatible ℓ E f d :=
  canonicalIntegralOrientationCompatible_of_etaleReduction ℓ E f d
    (fun n ↦ etaleReductionTateTwistCompatible ℓ E d (n + 1))
    (fun n ↦ etaleDualizingComplexTwistShiftCompatible_of_tensorMap ℓ E f d (n + 1) (hT n))

end AlgebraicGeometry.ProEtale.CondensedRing
