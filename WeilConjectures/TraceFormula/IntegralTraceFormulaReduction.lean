/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.IntegralCompactOperatorReduction
public import WeilConjectures.TraceFormula.PointReductionTrace

/-!

# Reduction of the integral traces modulo `ℓⁿ`

Let `E ⊆ ℚ̄_ℓ` be a finite extension of `ℚ_ℓ` with ring of integers `𝒪_E`, `K` a bounded
constructible `𝒪_E`-complex on `X` and `θ : LΦ^* K ⟶ K` an integral Frobenius correspondence
for a proper endomorphism `Φ`. Write `K_n` for the reduction of `K` modulo `ℓⁿ`, read on the
small étale site (`ProEtale.CondensedRing.etaleReduction`), and `θ̄_n : LΦ^* K_n ⟶ K_n` for the
reduction of `θ` (`ProEtale.CondensedRing.PadicIntegersRingObj.etaleReductionFrobenius`). This
file proves that the traces of the operators of `θ` reduce modulo `ℓⁿ` to the traces of the
operators of `θ̄_n` with coefficients `𝒪_E ⧸ ℓⁿ`
(`ProEtale.CondensedRing.PadicIntegersRingObj.trace_reduction`): both for the operator
`T_{c_m}(θ_m)` on `RΓ_c(X, K)` and for the stalk maps `θ_{m,x}` at the fixed points of `Φ_m`.

## Implementation details

The integral traces are endomorphisms of the unit of `Dᵇc(Spec k)⟦𝒪_E⟧`, that is scalars of
`𝒪_E` (`ProEtale.CondensedRing.PadicIntegersRingObj.surjective_integersUnitEndRingHom`); the
traces with coefficients `𝒪_E ⧸ ℓⁿ` are endomorphisms of the unit of `D(𝒪_E ⧸ ℓⁿ)`, that is
scalars of `𝒪_E ⧸ ℓⁿ`. The reduction is taken modulo `ℓⁿ`, as for
`ProEtale.CondensedRing.etaleReduction`, rather than modulo `π_E^n`; the two families of ideals
are cofinal.

Both traces are transported along the reduction on the point
(`ProEtale.CondensedRing.PadicIntegersRingObj.trace_eq_algebraMap_of_pointReduction`): for the
global operator through
`ProEtale.CondensedRing.PadicIntegersRingObj.exists_pointReduction_map_frobeniusCompactOperator`,
and for the stalk maps through
`ProEtale.CondensedRing.PadicIntegersRingObj.pointReduction_map_graphStalkMap`.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

attribute [local instance] boundedConstructibleBraiding DerivedCategory.braidedCategory'

/-- The global part of `trace_reduction`. -/
private lemma trace_reduction_global [IsSepClosed k] {Φ : X ⟶ X} [IsProper Φ.left]
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ Φ).obj K ⟶ K)
    (m : ℕ) [HasRightDual ((boundedConstructibleLowerShriek ℓ E.val (toPoint X)).obj K)]
    [HasRightDual ((Etale.compactlySupportedGlobalSections
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) X.hom).obj
        ((etaleReduction ℓ E.val n X).obj K))] :
    ∃ a : integers ℓ E.val,
      trace (frobeniusCompactOperator ℓ E.val θ m) = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace (Etale.frobeniusCompactOperator (integersModPowCoeff.{u} ℓ E.val n) Φ.left (Over.w Φ)
        (etaleReductionFrobenius ℓ E n θ) m) =
        (algebraMap (integersModPowCoeff.{u} ℓ E.val n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom := by
  obtain ⟨e, he⟩ := exists_pointReduction_map_frobeniusCompactOperator ℓ E n K θ m
  exact exists_trace_eq_and_trace_eq_of_pointReduction ℓ E n _ _ e he

/-- The local part of `trace_reduction`. -/
private lemma trace_reduction_stalk [IsSepClosed k] {Φ : X ⟶ X}
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ Φ).obj K ⟶ K)
    (m : ℕ) (x : FixedPoint Φ m)
    [HasRightDual ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ
        x.val).obj
      K)]
    [HasRightDual
      ((Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
        (point k).left).obj
          ((L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
              x.val.left)).obj
            ((etaleReduction ℓ E.val n X).obj K)))] :
    ∃ a : integers ℓ E.val,
      trace (graphStalkMap K (frobeniusIterate Φ m) (frobeniusCoefficientIterate θ m) x.val
        x.property) = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace (Etale.frobeniusStalkMap (x := x.val.left) (h := ProEtale.iterateHom Φ.left m)
        (by rw [ProEtale.iterateHom, ← frobeniusIterate_left, ← Over.comp_left, x.property])
        (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m)) =
        (algebraMap (integersModPowCoeff.{u} ℓ E.val n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom := by
  exact exists_trace_eq_and_trace_eq_of_pointReduction ℓ E n _ _
    ((Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
      (point k).left).mapIso ((etaleReductionUpperStarIso ℓ E.val n x.val).app K))
    (pointReduction_map_graphStalkMap ℓ E n θ m x)

/-- **The integral traces reduce to the traces modulo `ℓⁿ`**: for a proper endomorphism `Φ`,
an integral Frobenius correspondence `θ : LΦ^* K ⟶ K` and `m, n ∈ ℕ`, the trace of the operator
`T_{c_m}(θ_m)` on `RΓ_c(X, K)` is a scalar `a ∈ 𝒪_E` whose reduction modulo `ℓⁿ` is the trace of
the operator `T_{c_m}((θ̄_n)_m)` on `RΓ_c(X, K_n)`, and the trace of each stalk map `θ_{m,x}` at a
rational point `x` fixed by `Φ_m` is a scalar whose reduction is the trace of `(θ̄_n)_{m,x}`. -/
theorem trace_reduction [IsSepClosed k] {Φ : X ⟶ X} [IsProper Φ.left]
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧)
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ Φ).obj K ⟶ K)
    (m : ℕ) [HasRightDual ((boundedConstructibleLowerShriek ℓ E.val (toPoint X)).obj K)]
    [∀ x : RationalPoint X,
      HasRightDual
        ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.val) ℓ x).obj K)]
    [HasRightDual ((Etale.compactlySupportedGlobalSections
      (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) X.hom).obj
        ((etaleReduction ℓ E.val n X).obj K))]
    [∀ x : RationalPoint X, HasRightDual
      ((Etale.rightDerivedGlobalSections (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n))
        (point k).left).obj
          ((L(Etale.upperStar (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)) x.left)).obj
            ((etaleReduction ℓ E.val n X).obj K)))] :
    (∃ a : integers ℓ E.val,
      trace (frobeniusCompactOperator ℓ E.val θ m) = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace (Etale.frobeniusCompactOperator (integersModPowCoeff.{u} ℓ E.val n) Φ.left (Over.w Φ)
        (etaleReductionFrobenius ℓ E n θ) m) =
        (algebraMap (integersModPowCoeff.{u} ℓ E.val n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom) ∧
    ∀ x : FixedPoint Φ m, ∃ a : integers ℓ E.val,
      trace (graphStalkMap K (frobeniusIterate Φ m) (frobeniusCoefficientIterate θ m) x.val
        x.property) = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace (Etale.frobeniusStalkMap (x := x.val.left) (h := ProEtale.iterateHom Φ.left m)
        (by rw [ProEtale.iterateHom, ← frobeniusIterate_left, ← Over.comp_left, x.property])
        (Etale.weilDatumIterate (etaleReductionFrobenius ℓ E n θ) m)) =
        (algebraMap (integersModPowCoeff.{u} ℓ E.val n)
          (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.val n)))))
          (integersModPowCoeffMk ℓ E n a)).asHom := by
  exact ⟨trace_reduction_global ℓ E n K θ m, fun x ↦ trace_reduction_stalk ℓ E n K θ m x⟩

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
