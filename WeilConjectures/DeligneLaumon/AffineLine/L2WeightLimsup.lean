/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.DeligneLaumon.AffineLine.FourierWeight

/-!
# The `L²`-weight as an upper exponential growth rate

The `L²`-weight `ν(K)` of a Weil complex (`AlgebraicGeometry.WeilComplex.l2Weight`) is defined as
the supremum of the exponents `β` for which `limsup_m S_m(K) / q^{m(β + 1)} > 0`, where `S_m(K)`
are the sums of squared traces (`AlgebraicGeometry.WeilComplex.traceEnergy`). Here it is shown to
be the upper exponential growth rate of the sums of squared traces, shifted by the dimension:

`ν(K) = limsup_{n → ∞} (log_q S_n(K)) / n - 1`, with `log_q 0 = -∞`.

## Main statements

- `AlgebraicGeometry.WeilComplex.l2Weight_eq_limsup_logb_sub_one`: the formula for Weil
  complexes.
- `AlgebraicGeometry.WeilSheaf.l2Weight_eq_limsup_logb_sub_one`: the formula for Weil sheaves.
-/

@[expose] public section

universe u

open Filter Topology

namespace AlgebraicGeometry

variable {q : ℝ} {b : ℕ → ℝ}

/-- For a nonnegative sequence `b` and `q > 1`, the supremum of the exponents `β` with
`limsup_m b_m / q^{m(β + 1)} > 0` is `limsup_n (log_q b_n) / n - 1`, with `log_q 0 = -∞`. -/
private lemma iSup_limsup_pos_eq_limsup_logb_sub_one (hq : 1 < q) (hb : ∀ n, 0 ≤ b n) :
    ⨆ (β : ℝ) (_ : 0 < limsup (fun m : ℕ ↦ ENNReal.ofReal
      (b m / q ^ ((m : ℝ) * (β + 1)))) atTop), (β : EReal) =
      limsup (fun n : ℕ ↦ if b n = 0 then (⊥ : EReal) else
        ((Real.logb q (b n) / n : ℝ) : EReal)) atTop - 1 := by
  set a : ℕ → EReal := fun n ↦ if b n = 0 then ⊥ else ((Real.logb q (b n) / n : ℝ) : EReal)
  have hq0 : 0 < q := by linarith
  refine le_antisymm (iSup₂_le fun β hβ ↦ ?_) ?_
  · -- a positive `limsup` at `β` forces `β + 1 ≤ limsup a`
    rw [EReal.le_sub_iff_add_le (.inl (by exact_mod_cast EReal.coe_ne_bot 1))
      (.inl (by exact_mod_cast EReal.coe_ne_top 1))]
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨γ, hγL, hγβ⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    have hγβ' : γ < β + 1 := by exact_mod_cast hγβ
    have hc : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((q ^ (γ - (β + 1))) ^ n)) atTop (𝓝 0) := by
      have := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg hq (by linarith : γ - (β + 1) < 0))
      simpa using ENNReal.tendsto_ofReal this
    refine hβ.ne' (le_antisymm ?_ zero_le)
    calc limsup (fun m : ℕ ↦ ENNReal.ofReal (b m / q ^ ((m : ℝ) * (β + 1)))) atTop
        ≤ limsup (fun n : ℕ ↦ ENNReal.ofReal ((q ^ (γ - (β + 1))) ^ n)) atTop := by
          refine limsup_le_limsup (((eventually_lt_of_limsup_lt hγL).and
            (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ ENNReal.ofReal_le_ofReal ?_)
          have hpow : (q ^ (γ - (β + 1))) ^ n * q ^ ((n : ℝ) * (β + 1)) =
              q ^ ((n : ℝ) * γ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le, ← Real.rpow_add hq0]
            congr 1
            ring
          rw [div_le_iff₀ (by positivity), hpow]
          by_cases h0 : b n = 0
          · rw [h0]
            positivity
          · have hn' : (Real.logb q (b n) / n : ℝ) < γ := by
              simpa [a, h0] using hn
            have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
            rw [div_lt_iff₀ hnpos, Real.logb_lt_iff_lt_rpow hq
              (lt_of_le_of_ne (hb n) (Ne.symm h0))] at hn'
            rw [mul_comm]
            exact hn'.le
      _ = 0 := hc.limsup_eq
  · -- every `β` with `β + 1 < limsup a` has a positive `limsup`
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨β, hSβ, hβL⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    rw [EReal.lt_sub_iff_add_lt (.inl (by exact_mod_cast EReal.coe_ne_bot 1))
      (.inl (by exact_mod_cast EReal.coe_ne_top 1))] at hβL
    have hβL' : (((β + 1 : ℝ)) : EReal) < limsup a atTop := by exact_mod_cast hβL
    have hpos : 0 < limsup (fun m : ℕ ↦ ENNReal.ofReal
        (b m / q ^ ((m : ℝ) * (β + 1)))) atTop := by
      refine zero_lt_one.trans_le (le_limsup_of_frequently_le
        (((frequently_lt_of_lt_limsup (by isBoundedDefault) hβL').and_eventually
          (eventually_ge_atTop 1)).mono fun n ⟨hn, hn1⟩ ↦ ?_))
      have h0 : b n ≠ 0 := fun h0 ↦ by simp [a, h0] at hn
      have hn' : β + 1 < Real.logb q (b n) / n := by
        have := hn
        simp only [a, h0, ↓reduceIte] at this
        exact_mod_cast this
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn1
      rw [lt_div_iff₀ hnpos, Real.lt_logb_iff_rpow_lt hq (lt_of_le_of_ne (hb n) (Ne.symm h0)),
        mul_comm] at hn'
      rw [ENNReal.one_le_ofReal, one_le_div (by positivity)]
      exact hn'.le
    exact hSβ.not_ge (le_iSup₂_of_le (f := fun (γ : ℝ) (_ : 0 < limsup (fun m : ℕ ↦
      ENNReal.ofReal (b m / q ^ ((m : ℝ) * (γ + 1)))) atTop) ↦ (γ : EReal)) β hpos le_rfl)

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]

/-- *Growth of squared traces.* The `L²`-weight of a Weil complex `K` is
`ν(K) = limsup_{n → ∞} (log_q S_n(K)) / n - 1`, where `S_n(K) = ∑_{x ∈ X₀(k_n)} |ι t_{K,n}(x)|²`
and `log_q 0 = -∞`.

This is `definition-growth-squared-traces--3`, in the form stated there. -/
theorem WeilComplex.l2Weight_eq_limsup_logb_sub_one (ι : PadicAlgCl l →+* ℂ)
    (K : WeilComplex k₀ l X) :
    K.l2Weight ι = limsup (fun n : ℕ ↦ if K.traceEnergy ι n = 0 then (⊥ : EReal) else
      ((Real.logb (Nat.card k₀) (K.traceEnergy ι n) / n : ℝ) : EReal)) atTop - 1 :=
  iSup_limsup_pos_eq_limsup_logb_sub_one (by exact_mod_cast Finite.one_lt_card)
    (K.traceEnergy_nonneg ι)

/-- *Growth of squared traces.* The `L²`-weight of a Weil sheaf `F` is
`ν(F) = limsup_{n → ∞} (log_q S_n(F)) / n - 1`, where `S_n(F) = ∑_{x ∈ X₀(k_n)} |ι t_{F,n}(x)|²`
and `log_q 0 = -∞`.

This is `definition-growth-squared-traces--3` for a sheaf, in the form stated there. -/
theorem WeilSheaf.l2Weight_eq_limsup_logb_sub_one (ι : PadicAlgCl l →+* ℂ)
    (F : WeilSheaf k₀ l X) :
    F.l2Weight ι = limsup (fun n : ℕ ↦ if F.traceEnergy ι n = 0 then (⊥ : EReal) else
      ((Real.logb (Nat.card k₀) (F.traceEnergy ι n) / n : ℝ) : EReal)) atTop - 1 :=
  iSup_limsup_pos_eq_limsup_logb_sub_one (by exact_mod_cast Finite.one_lt_card)
    (F.traceEnergy_nonneg ι)

end AlgebraicGeometry
