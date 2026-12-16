/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Data.Nat.Squarefree

/-!
# A Bézout relation between the prime power factors of a natural number

For `1 < n`, there are integers `c p`, indexed by the prime factors `p` of `n`, with
`∑ c p = 1` and `n ∣ c p * p ^ a_p`, where `a_p` is the multiplicity of `p` in `n`
(`Nat.exists_sum_primeFactors_eq_one`).
-/

@[expose] public section

/-- If `1 < n`, there are integers `c p`, indexed by the prime factors `p` of `n`, summing to `1`
and such that `n` divides `c p * p ^ a_p`, where `a_p` is the multiplicity of `p` in `n`: one
can take `c p = μ_p n / p ^ a_p` for a Bézout relation `∑ μ_p n / p ^ a_p = 1`. -/
theorem Nat.exists_sum_primeFactors_eq_one {n : ℕ} (hn : 1 < n) :
    ∃ c : ℕ → ℤ, ∑ p ∈ n.primeFactors, c p = 1 ∧
      ∀ p ∈ n.primeFactors, (n : ℤ) ∣ c p * p ^ n.factorization p := by
  classical
  obtain ⟨μ, hμ⟩ := (exists_sum_eq_one_iff_pairwise_coprime (Nat.nonempty_primeFactors.2 hn)
    (s := fun p : ℕ ↦ (p : ℤ) ^ n.factorization p)).2 fun p q hpq ↦
      Nat.isCoprime_iff_coprime.2 (((Nat.coprime_primes (Nat.prime_of_mem_primeFactors p.property)
        (Nat.prime_of_mem_primeFactors q.property)).2 fun h ↦ hpq (Subtype.ext h)).pow _ _)
  have hprod : ∏ q ∈ n.primeFactors, (q : ℤ) ^ n.factorization q = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization (by omega)).symm
  refine ⟨fun p ↦ μ p * ∏ q ∈ n.primeFactors \ {p}, (q : ℤ) ^ n.factorization q, hμ,
    fun p hp ↦ ⟨μ p, ?_⟩⟩
  rw [mul_assoc, Finset.sdiff_singleton_eq_erase, Finset.prod_erase_mul _ _ hp, hprod, mul_comm]
