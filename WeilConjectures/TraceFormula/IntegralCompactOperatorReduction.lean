/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.IntegralReductionIterate

/-!

# The reduction modulo `ℓⁿ` of the integral global operator

For a proper endomorphism `Φ` of `X` and an integral Frobenius correspondence
`θ : LΦ^* K ⟶ K`, the reduction modulo `ℓⁿ` of the operator `T_{c_m}(θ_m)` on `RΓ_c(X, K)` is the
operator `T_{c_m}((θ̄_n)_m)` on `RΓ_c(X, K_n)`, through an isomorphism
`RΓ(s, RΓ_c(X, K)_{𝒪_E ⧸ ℓⁿ}) ≅ RΓ_c(X, K_n)`
(`ProEtale.CondensedRing.PadicIntegersRingObj.exists_pointReduction_map_frobeniusCompactOperator`).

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

/-- **The reduction of the global operator**: the reduction modulo `ℓⁿ` of the operator
`T_{c_m}(θ_m)` on `RΓ_c(X, K)` is the operator `T_{c_m}((θ̄_n)_m)` on `RΓ_c(X, K_n)`, through an
isomorphism `RΓ(s, RΓ_c(X, K)_{𝒪_E ⧸ ℓⁿ}) ≅ RΓ_c(X, K_n)`. -/
theorem exists_pointReduction_map_frobeniusCompactOperator {Φ : X ⟶ X} [IsProper Φ.left]
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧)
    (θ : (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E.1) ℓ Φ).obj K ⟶ K)
    (m : ℕ) :
    ∃ e : (pointReduction ℓ k E n).obj ((boundedConstructibleLowerShriek ℓ E.1 (toPoint X)).obj K) ≅
        (Etale.compactlySupportedGlobalSections
          (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)) X.hom).obj
            ((etaleReduction ℓ E.1 n X).obj K),
      (pointReduction ℓ k E n).map (frobeniusCompactOperator ℓ E.1 θ m) ≫ e.hom =
        e.hom ≫ Etale.frobeniusCompactOperator (integersModPowCoeff.{u} ℓ E.1 n) Φ.left (Over.w Φ)
          (etaleReductionFrobenius ℓ E n θ) m := by
  sorry

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
