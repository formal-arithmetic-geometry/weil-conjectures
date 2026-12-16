/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.EtaleReductionUpperShriekCounit
public import WeilConjectures.WeilSheaf.SmoothPurityCanonicalTransitionDiagonal
import WeilConjectures.Tactic.TransportExact

/-!
# The composition isomorphisms of the diagonal under the change of level

For a smooth morphism `f : X ⟶ Y` of separated `k`-schemes of finite type, with diagonal
`Δ : X ⟶ X ×_Y X` and first projection `p₁`, the composition isomorphisms
`RΔ^! ω_{p₁} ≅ Λ_X` with `𝒪_E ⧸ ℓⁿ⁺¹`- and `𝒪_E ⧸ ℓⁿ`-coefficients are compatible with the change
of level `Ψ`
(`ProEtale.CondensedRing.map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp`).
This is the hypothesis `hε` of
`ProEtale.CondensedRing.etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries`.

Both are reductions of the integral isomorphism `RΔ^! Rp₁^! 𝒪_E ≅ 𝒪_E`
(`ProEtale.CondensedRing.etaleReduction_map_upperShriekCounit_comp_etaleReductionUnitIso_hom`),
which discharges the hypothesis `hC` of its `_of_compatible` version.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (E : PadicAlgCl.FiniteIntermediateField ℓ) (f : X ⟶ Y) (d : ℕ)
  [SmoothOfRelativeDimension d f.left]

attribute [local instance] HasCompactification.of_over

/-- **The composition isomorphisms `RΔ^! ω_{p₁} ≅ Λ_X` of the diagonal are compatible with the
change of level** (the hypothesis `hε` of
`etaleDualizingComplexTwistShiftCompatible_of_preservesKummerBoundaries`): they are the
reductions of the integral isomorphism `RΔ^! Rp₁^! 𝒪_E ≅ 𝒪_E`
(`etaleReduction_map_upperShriekCounit_comp_etaleReductionUnitIso_hom`), which gives the
hypothesis `hC` of
`map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_compatible`. -/
theorem map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp (n : ℕ)
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) X.left]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback f.left f.left)]
    [HasInvertibleExponent (integersModPowCoeff.{u} ℓ E.val n) (pullback f.left f.left)] :
    (integersModPowDerivedExtendScalars ℓ E.val n X.left).map
          (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
            (integersModPowCoeff.{u} ℓ E.val (n + 1)) (pullback.fst f.left f.left)
            (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom ≫
        (Etale.derivedExtendScalarsConstantComplexIso
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) X.left).hom =
      ((Etale.derivedExtendScalarsUpperShriekMap
          (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
          (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n)
          (pullback.diagonal f.left)).app
          (Etale.dualizingComplex (integersModPowCoeff.{u} ℓ E.val (n + 1))
            (pullback.fst f.left f.left)) ≫
          (Etale.rightDerivedUpperShriek (integersModPowCoeff.{u} ℓ E.val n)
            (pullback.diagonal f.left)).map
            (Etale.derivedExtendScalarsDualizingComplexPullbackFstIso
              (PadicAlgCl.integersModPowULiftTransition_surjective.{u + 1} ℓ E.val n)
              (PadicAlgCl.ker_integersModPowULiftTransition.{u + 1} ℓ E.val n) f.left d
              (etaleReductionRelativeDualizingComplexExtendScalarsIso ℓ E f n)).hom) ≫
        (Etale.rightDerivedUpperShriekDualizingComplexIsoOfCompEqId
          (integersModPowCoeff.{u} ℓ E.val n) (pullback.fst f.left f.left)
          (pullback.diagonal f.left) (pullback.diagonal_fst f.left)).hom := by
  have : IsSeparated f.left :=
    have : IsSeparated (f.left ≫ Y.hom) := by rw [Over.w f]; infer_instance
    IsSeparated.of_comp f.left Y.hom
  have hs : fibreSquareDiagonal f ≫ fibreSquareFst f = 𝟙 X :=
    Over.OverMorphism.ext (pullback.diagonal_fst _)
  refine map_rightDerivedUpperShriekDualizingComplexIsoOfCompEqId_hom_comp_of_compatible ℓ E f d n
    ((conjugateIsoEquiv
      ((PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val
        (fibreSquareDiagonal f)).comp
        (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val (fibreSquareFst f)))
      (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val (𝟙 X))
      (boundedConstructibleLowerShriekCompIsoOfEq_padicIntegers ℓ E.val hs) ≪≫
      PadicIntegersRingObj.boundedConstructibleUpperShriekId ℓ E.val X).hom.app (𝟙_ _))
    (fun m ↦ ?_)
  have h := etaleReduction_map_upperShriekCounit_comp_etaleReductionUnitIso_hom ℓ E m
    (fibreSquareDiagonal f) (fibreSquareFst f) hs
  simp only [etaleReductionRelativeDualizingComplexIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom]
  transport_exact h

end AlgebraicGeometry.ProEtale.CondensedRing
