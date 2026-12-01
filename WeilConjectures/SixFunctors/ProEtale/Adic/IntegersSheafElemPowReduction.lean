/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.NumberTheory.Padics.IntegersModElemPow
public import WeilConjectures.SixFunctors.ProEtale.Adic.ContinuousMapReduction

/-!
# The sheaf `𝒪_{E,X}` modulo the powers of a uniformiser

Let `E` be a finite extension of `ℚ_ℓ` inside `ℚ̄_ℓ` with ring of integers `𝒪_E`, let `c ∈ 𝒪_E` be
nonzero with `‖c‖ < 1` (for instance a uniformiser `ϖ`), and let `X` be a scheme. The abelian sheaf
`𝒪_{E,X} = C(-, 𝒪_E)` on `X_proét` satisfies:

- `AlgebraicGeometry.ProEtale.shortExact_padicIntegersElemPowReductionShortComplex`: the sequence
  `0 ⟶ 𝒪_{E,X} --cⁿ--> 𝒪_{E,X} ⟶ C(-, 𝒪_E ⧸ cⁿ) ⟶ 0` is short exact;
- `AlgebraicGeometry.ProEtale.isLimitPadicIntegersElemPowSheafCone`: `𝒪_{E,X}` is the limit of
  the tower `n ↦ C(-, 𝒪_E ⧸ cⁿ)`.

This generalises `WeilConjectures.SixFunctors.ProEtale.Adic.IntegersSheafReduction`, which is the
case `c = ℓ`.
-/

@[expose] public section

universe u

open CategoryTheory Limits PadicAlgCl

namespace AlgebraicGeometry.ProEtale

variable (X : Scheme.{u}) (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl l)]
  {c : integers l E}

/-- **Reduction of `𝒪_{E,X}` modulo `cⁿ`**: for `c ∈ 𝒪_E` nonzero, the sequence
`0 ⟶ 𝒪_{E,X} --cⁿ--> 𝒪_{E,X} ⟶ C(-, 𝒪_E ⧸ cⁿ) ⟶ 0` of abelian sheaves on `X_proét` is short
exact. -/
theorem shortExact_padicIntegersElemPowReductionShortComplex (hc : c ≠ 0) (n : ℕ) :
    letI := normedFieldOfAlgebra l E
    (continuousMapReductionShortComplex X (c ^ n) (integersModElemPowMk l E c n)
      (continuous_integersModElemPowMk l E hc n)
      (integersModElemPowMk_pow l E c n)).ShortExact :=
  letI := normedFieldOfAlgebra l E
  shortExact_continuousMapReductionShortComplex X _ _ _ _ (integersModElemPowMk_surjective l E c n)
    (exists_pow_mul_eq l E c n) (isEmbedding_pow_mul l E hc n)

variable [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)] [FiniteDimensional ℚ_[l] E]

/-- **`𝒪_{E,X} = lim_n 𝒪_{E,X} / cⁿ`**: for a finite extension `E` of `ℚ_ℓ` and `c ∈ 𝒪_E`
nonzero with `‖c‖ < 1`, the abelian sheaf `𝒪_{E,X} = C(-, 𝒪_E)` is the limit of the tower of
sheaves `C(-, 𝒪_E ⧸ cⁿ)`. -/
noncomputable def isLimitPadicIntegersElemPowSheafCone (hc : c ≠ 0)
    (hc1 : ‖algebraMap E (PadicAlgCl l) (c : E)‖ < 1) :
    letI := normedFieldOfAlgebra l E
    IsLimit (continuousMapAbSheafCone X (integersModElemPowTransition l E c)
      (fun _ ↦ continuous_of_discreteTopology) (integersModElemPowMk l E c)
      (continuous_integersModElemPowMk l E hc) (integersModElemPowTransition_comp l E c)) :=
  letI := normedFieldOfAlgebra l E
  isLimitContinuousMapAbSheafCone X _ _ _ _ _
    (fun _ _ h ↦ integersModElemPowMk_injective l E hc hc1 h)
    (exists_integersModElemPowMk_eq l E hc hc1) (isInducing_integersModElemPowMk l E hc hc1)

end AlgebraicGeometry.ProEtale
