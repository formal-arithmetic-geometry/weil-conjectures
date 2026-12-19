/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.SmoothPurityTowerShriekData

/-! # The characteristic of the tower coefficient rings

The coefficient ring `SpTowerShriek.R l E n = 𝒪_E ⧸ (ℓ)^(n+1)` has characteristic `ℓ^(n+1)`.
The key input is that `ℓ⁻¹ ∉ 𝒪_E`, since `|ℓ|_E = ℓ⁻¹ < 1`.
-/

@[expose] public section

universe u

namespace Padic

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The absolute value of `ℓ` in a finite extension `E / ℚ_ℓ` is `ℓ⁻¹`. -/
theorem coefficientExtensionAbsoluteValue_natCast_self :
    coefficientExtensionAbsoluteValue l E (l : E) = (l : ℝ)⁻¹ := by
  rw [coefficientExtensionAbsoluteValue_apply, ← map_natCast (algebraMap ℚ_[l] E),
    spectralNorm_extends]
  exact norm_p

/-- `ℓⁿ` does not lie in `ℓ^(n+1) 𝒪_E`. -/
theorem natCast_pow_notMem_span_pow (n : ℕ) :
    (l : coefficientExtensionIntegers l E) ^ n ∉
      Ideal.span ({(l : coefficientExtensionIntegers l E)} :
        Set (coefficientExtensionIntegers l E)) ^ (n + 1) := by
  intro h
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton'] at h
  obtain ⟨y, hy⟩ := h
  have hl : (l : E) ≠ 0 := by
    rw [← map_natCast (algebraMap ℚ_[l] E)]
    exact (map_ne_zero _).mpr (Nat.cast_ne_zero.mpr (Fact.out : l.Prime).ne_zero)
  have hy' : (y : E) * l = 1 := by
    have := congrArg (fun x : coefficientExtensionIntegers l E ↦ (x : E)) hy
    simp only [Subring.coe_mul, Subring.coe_pow, Subring.coe_natCast, pow_succ] at this
    exact mul_right_cancel₀ (pow_ne_zero n hl) (by linear_combination this)
  have hval := congrArg (coefficientExtensionAbsoluteValue l E) hy'
  rw [map_mul, map_one, coefficientExtensionAbsoluteValue_natCast_self] at hval
  have hy1 : coefficientExtensionAbsoluteValue l E (y : E) ≤ 1 := y.property
  have hl1 : (1 : ℝ) < l := Nat.one_lt_cast.mpr (Fact.out : l.Prime).one_lt
  have hl0 : (0 : ℝ) < l := zero_lt_one.trans hl1
  rw [mul_inv_eq_one₀ hl0.ne'] at hval
  linarith

end Padic

namespace AlgebraicGeometry.ProEtale.SpTowerShriek

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The tower coefficient ring `𝒪_E ⧸ (ℓ)^(n+1)` has characteristic `ℓ^(n+1)`. -/
theorem ringChar_R (n : ℕ) : ringChar (R l E n) = l ^ (n + 1) := by
  have hl : l.Prime := Fact.out
  have hann : ((l ^ (n + 1) : ℕ) : R l E n) = 0 := by
    simpa only [map_pow, map_natCast, Nat.cast_pow] using Ideal.Quotient.eq_zero_iff_mem.mpr
      (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self
        (l : Padic.coefficientExtensionIntegers l E)) (n + 1))
  obtain ⟨k, hk, hkeq⟩ := (Nat.dvd_prime_pow hl).mp (ringChar.dvd hann)
  rw [hkeq]
  refine congrArg (l ^ ·) (le_antisymm hk (not_lt.mp fun hlt ↦ ?_))
  have h0 : ((l ^ n : ℕ) : R l E n) = 0 := by
    rw [ringChar.spec, hkeq]
    exact pow_dvd_pow l (Nat.lt_succ_iff.mp hlt)
  exact Padic.natCast_pow_notMem_span_pow l E n
    (by simpa using Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using h0))

instance charP_R (n : ℕ) : CharP (R l E n) (l ^ (n + 1)) :=
  ringChar.eq_iff.mp (ringChar_R l E n)

/-- The universe-lifted tower coefficient ring has characteristic `ℓ^(n+1)`. -/
theorem ringChar_uLift_R (n : ℕ) : ringChar (ULift.{u + 1} (R l E n)) = l ^ (n + 1) :=
  ringChar.eq_iff.mpr inferInstance

end AlgebraicGeometry.ProEtale.SpTowerShriek
