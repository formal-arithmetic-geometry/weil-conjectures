/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.NumberTheory.Padics.IntegersModElemPow
public import WeilConjectures.NumberTheory.Padics.IntegersShrinkModPow

/-!
# The reductions of `𝒪_E` modulo the powers of a uniformiser

Let `E` be a finite extension of `ℚ_ℓ` inside `ℚ̄_ℓ` and `ϖ` a uniformiser of `𝒪_E`. The rings
`𝒪_E ⧸ ϖⁿ` are finite (`PadicAlgCl.finite_integersModElemPow`) and killed by `ℓⁿ`
(`PadicAlgCl.nsmul_integersModElemPow_eq_zero`).
-/

@[expose] public section

namespace PadicAlgCl

variable (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl l)]
  {ϖ : integers l E}

/-- The reduction `𝒪_E ⧸ ϖⁿ` modulo a power of a uniformiser is killed by `ℓⁿ`. -/
lemma nsmul_integersModElemPow_eq_zero
    (hϖ : IsLocalRing.maximalIdeal (integers l E) = Ideal.span {ϖ}) (n : ℕ)
    (x : integersModElemPow l E ϖ n) : (l ^ n) • x = 0 := by
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.1 (hϖ ▸ natCast_mem_maximalIdeal_integers l E)
  rw [nsmul_eq_mul, Nat.cast_pow]
  change ((l : integersModElemPow l E ϖ n)) ^ n * x = 0
  rw [← map_natCast (integersModElemPowMk l E ϖ n), ← map_pow, ← hd, mul_pow,
    show integersModElemPowMk l E ϖ n (d ^ n * ϖ ^ n) = 0 from
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)),
    zero_mul]

variable [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)] [FiniteDimensional ℚ_[l] E]

/-- The reduction `𝒪_E ⧸ ϖⁿ` modulo a power of a uniformiser is finite. -/
lemma finite_integersModElemPow
    (hϖ : IsLocalRing.maximalIdeal (integers l E) = Ideal.span {ϖ}) (n : ℕ) :
    Finite (integersModElemPow l E ϖ n) := by
  change Finite (integers l E ⧸ Ideal.span {ϖ ^ n})
  rw [← Ideal.span_singleton_pow, ← hϖ]
  infer_instance

end PadicAlgCl
