/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.NumberTheory.Padics.IntegersModPow

/-!
# The reductions `𝒪_E ⧸ cⁿ` of the ring of integers of a subfield of `ℚ̄_ℓ`

Let `E` be a subfield of `ℚ̄_ℓ = PadicAlgCl ℓ` with ring of integers
`𝒪_E = PadicAlgCl.integers ℓ E`, topologised as a subspace of `E` with the norm restricted from
`ℚ̄_ℓ` (`PadicAlgCl.normedFieldOfAlgebra`), and let `c ∈ 𝒪_E` be nonzero with `‖c‖ < 1`, for
instance a uniformiser `ϖ`. This file sets up the discrete rings
`PadicAlgCl.integersModElemPow ℓ E c n = 𝒪_E ⧸ cⁿ` with their reduction and transition maps, and
proves that `𝒪_E` is the limit of the tower `n ↦ 𝒪_E ⧸ cⁿ` as a topological ring:

- `PadicAlgCl.continuous_integersModElemPowMk`: the reductions are continuous;
- `PadicAlgCl.isEmbedding_pow_mul`: multiplication by `cⁿ` is an embedding;
- `PadicAlgCl.integersModElemPowMk_injective`, `PadicAlgCl.exists_integersModElemPowMk_eq` and
  `PadicAlgCl.isInducing_integersModElemPowMk`: `𝒪_E → lim 𝒪_E ⧸ cⁿ` is bijective, the
  surjectivity using completeness for `E` finite over `ℚ_ℓ`, and `𝒪_E` carries the induced
  topology.

This generalises `WeilConjectures.NumberTheory.Padics.IntegersModPow`, which is the case `c = ℓ`.
-/

@[expose] public section

open Topology

namespace PadicAlgCl
variable (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl l)]
  (c : integers l E)

/-- The reduction `𝒪_E ⧸ cⁿ` of the ring of integers of a subfield `E ⊆ ℚ̄_ℓ` modulo the powers
of an element `c`, with the discrete topology. -/
def integersModElemPow (n : ℕ) : Type :=
  integers l E ⧸ Ideal.span {c ^ n}

noncomputable instance (n : ℕ) : CommRing (integersModElemPow l E c n) :=
  Ideal.Quotient.commRing _

instance (n : ℕ) : TopologicalSpace (integersModElemPow l E c n) := ⊥

instance (n : ℕ) : DiscreteTopology (integersModElemPow l E c n) := ⟨rfl⟩

instance (n : ℕ) : IsTopologicalRing (integersModElemPow l E c n) :=
  DiscreteTopology.topologicalRing

/-- The reduction map `𝒪_E → 𝒪_E ⧸ cⁿ`. -/
noncomputable def integersModElemPowMk (n : ℕ) : integers l E →+* integersModElemPow l E c n :=
  Ideal.Quotient.mk _

/-- The transition map `𝒪_E ⧸ cⁿ⁺¹ → 𝒪_E ⧸ cⁿ`. -/
noncomputable def integersModElemPowTransition (n : ℕ) :
    integersModElemPow l E c (n + 1) →+* integersModElemPow l E c n :=
  Ideal.Quotient.factor (Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ n.le_succ))

/-- The transition maps are compatible with the reductions. -/
lemma integersModElemPowTransition_comp (n : ℕ) :
    (integersModElemPowTransition l E c n).comp (integersModElemPowMk l E c (n + 1)) =
      integersModElemPowMk l E c n :=
  RingHom.ext fun _ ↦ rfl

/-- The reductions `𝒪_E → 𝒪_E ⧸ cⁿ` are surjective. -/
lemma integersModElemPowMk_surjective (n : ℕ) :
    Function.Surjective (integersModElemPowMk l E c n) :=
  Ideal.Quotient.mk_surjective

/-- The transition maps `𝒪_E ⧸ cⁿ⁺¹ → 𝒪_E ⧸ cⁿ` are surjective. -/
lemma integersModElemPowTransition_surjective (n : ℕ) :
    Function.Surjective (integersModElemPowTransition l E c n) :=
  Ideal.Quotient.factor_surjective _

/-- The element `cⁿ` vanishes in `𝒪_E ⧸ cⁿ`. -/
lemma integersModElemPowMk_pow (n : ℕ) : integersModElemPowMk l E c n (c ^ n) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)

variable {c}

/-- A nonzero element of `𝒪_E` has positive norm. -/
lemma norm_algebraMap_integers_pos (hc : c ≠ 0) :
    0 < ‖algebraMap E (PadicAlgCl l) (c : E)‖ := by
  refine norm_pos_iff.2 fun h ↦ hc (Subtype.ext ?_)
  rw [map_eq_zero_iff _ (algebraMap E (PadicAlgCl l)).injective] at h
  exact h

/-- An element of `𝒪_E` vanishes in `𝒪_E ⧸ cⁿ` if and only if its norm is at most `‖c‖ⁿ`. -/
lemma integersModElemPowMk_eq_zero_iff (hc : c ≠ 0) (n : ℕ) (x : integers l E) :
    integersModElemPowMk l E c n x = 0 ↔
      ‖algebraMap E (PadicAlgCl l) (x : E)‖ ≤ ‖algebraMap E (PadicAlgCl l) (c : E)‖ ^ n := by
  have hr := norm_algebraMap_integers_pos l E hc
  refine Ideal.Quotient.eq_zero_iff_mem.trans (Ideal.mem_span_singleton'.trans ?_)
  constructor
  · rintro ⟨a, rfl⟩
    have ha : ‖algebraMap E (PadicAlgCl l) (a : E)‖ ≤ 1 := a.property
    have he : ((a * c ^ n : integers l E) : E) = (a : E) * (c : E) ^ n := by
      simp
    rw [he, map_mul, norm_mul, map_pow, norm_pow]
    exact mul_le_of_le_one_left (pow_nonneg hr.le n) ha
  · intro hx
    have hc0 : (c : E) ≠ 0 := fun h ↦ hc (Subtype.ext h)
    refine ⟨⟨(x : E) / (c : E) ^ n, ?_⟩, Subtype.ext ?_⟩
    · change ‖algebraMap E (PadicAlgCl l) ((x : E) / (c : E) ^ n)‖₊ ≤ 1
      rw [← NNReal.coe_le_coe, coe_nnNorm, map_div₀, norm_div, map_pow, norm_pow,
        NNReal.coe_one]
      exact div_le_one_of_le₀ hx (pow_nonneg hr.le n)
    · push_cast
      exact div_mul_cancel₀ _ (pow_ne_zero n hc0)

/-- Two elements of `𝒪_E` agree in `𝒪_E ⧸ cⁿ` if and only if their distance is at most
`‖c‖ⁿ`. -/
lemma integersModElemPowMk_eq_iff (hc : c ≠ 0) (n : ℕ) (x y : integers l E) :
    integersModElemPowMk l E c n x = integersModElemPowMk l E c n y ↔
      ‖algebraMap E (PadicAlgCl l) ((x : E) - y)‖ ≤ ‖algebraMap E (PadicAlgCl l) (c : E)‖ ^ n := by
  rw [← sub_eq_zero, ← map_sub, integersModElemPowMk_eq_zero_iff l E hc]
  rfl

/-- For `‖c‖ < 1`, an element vanishing in `𝒪_E ⧸ cᵐ` vanishes in `𝒪_E ⧸ cⁿ` for `n ≤ m`. -/
lemma integersModElemPowMk_eq_zero_of_le (hc : c ≠ 0)
    (hc1 : ‖algebraMap E (PadicAlgCl l) (c : E)‖ < 1) {m n : ℕ} (hnm : n ≤ m) {x : integers l E}
    (hx : integersModElemPowMk l E c m x = 0) : integersModElemPowMk l E c n x = 0 := by
  rw [integersModElemPowMk_eq_zero_iff l E hc] at hx ⊢
  exact hx.trans (pow_le_pow_of_le_one (norm_algebraMap_integers_pos l E hc).le hc1.le hnm)

/-- The reduction maps `𝒪_E → 𝒪_E ⧸ cⁿ` are continuous: their fibres are closed balls, which are
open in the ultrametric space `𝒪_E`. -/
lemma continuous_integersModElemPowMk (hc : c ≠ 0) (n : ℕ) :
    letI := normedFieldOfAlgebra l E
    Continuous (integersModElemPowMk l E c n) := by
  let := normedFieldOfAlgebra l E
  have := isUltrametricDist_ofAlgebra l E
  refine continuous_discrete_rng.2 fun q ↦ ?_
  obtain ⟨x, rfl⟩ := integersModElemPowMk_surjective l E c n q
  have : integersModElemPowMk l E c n ⁻¹' {integersModElemPowMk l E c n x} =
      Subtype.val ⁻¹' Metric.closedBall (x : E) (‖algebraMap E (PadicAlgCl l) (c : E)‖ ^ n) := by
    ext y
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Metric.mem_closedBall, dist_eq_norm]
    exact integersModElemPowMk_eq_iff l E hc n y x
  rw [this]
  exact (IsUltrametricDist.isOpen_closedBall _
    (pow_ne_zero _ (norm_algebraMap_integers_pos l E hc).ne')).preimage continuous_subtypeVal

/-- Multiplication by `cⁿ` on `𝒪_E` is an embedding, being the restriction of a homeomorphism
of `E`. -/
lemma isEmbedding_pow_mul (hc : c ≠ 0) (n : ℕ) :
    letI := normedFieldOfAlgebra l E
    IsEmbedding (fun x : integers l E ↦ c ^ n * x) := by
  let := normedFieldOfAlgebra l E
  have hc' : (c : E) ^ n ≠ 0 := pow_ne_zero n fun h ↦ hc (Subtype.ext h)
  refine (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_
  have : Subtype.val ∘ (fun x : integers l E ↦ c ^ n * x) =
      Homeomorph.mulLeft₀ ((c : E) ^ n) hc' ∘ Subtype.val :=
    funext fun x ↦ by simp
  rw [this]
  exact (Homeomorph.mulLeft₀ _ hc').isEmbedding.comp IsEmbedding.subtypeVal

variable (c) in
/-- An element vanishing in `𝒪_E ⧸ cⁿ` is divisible by `cⁿ`. -/
lemma exists_pow_mul_eq (n : ℕ) (x : integers l E) (hx : integersModElemPowMk l E c n x = 0) :
    ∃ y, c ^ n * y = x := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 hx)
  exact ⟨a, (mul_comm _ _).trans ha⟩

/-- The reductions `𝒪_E → 𝒪_E ⧸ cⁿ` are jointly injective: an element divisible by every power
of `c` has norm `0`. -/
lemma integersModElemPowMk_injective (hc : c ≠ 0)
    (hc1 : ‖algebraMap E (PadicAlgCl l) (c : E)‖ < 1) {x y : integers l E}
    (h : ∀ n, integersModElemPowMk l E c n x = integersModElemPowMk l E c n y) : x = y := by
  have h0 : ‖algebraMap E (PadicAlgCl l) ((x : E) - y)‖ ≤ 0 :=
    ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hc1)
      fun n ↦ (integersModElemPowMk_eq_iff l E hc n x y).1 (h n)
  have := norm_le_zero_iff.1 h0
  rw [map_eq_zero_iff _ (algebraMap E (PadicAlgCl l)).injective, sub_eq_zero] at this
  exact Subtype.ext this

/-- The topology of `𝒪_E` is induced by the reductions `𝒪_E → 𝒪_E ⧸ cⁿ`: the fibres of the
`n`-th reduction are the closed balls of radius `‖c‖ⁿ`. -/
lemma isInducing_integersModElemPowMk (hc : c ≠ 0)
    (hc1 : ‖algebraMap E (PadicAlgCl l) (c : E)‖ < 1) :
    letI := normedFieldOfAlgebra l E
    IsInducing (fun x n ↦ integersModElemPowMk l E c n x :
      integers l E → ∀ n, integersModElemPow l E c n) := by
  let := normedFieldOfAlgebra l E
  have hcont : Continuous (fun x n ↦ integersModElemPowMk l E c n x :
      integers l E → ∀ n, integersModElemPow l E c n) :=
    continuous_pi fun n ↦ continuous_integersModElemPowMk l E hc n
  refine isInducing_iff_nhds.2 fun x ↦ le_antisymm (hcont.tendsto x).le_comap fun s hs ↦ ?_
  obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hs
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hc1
  refine Filter.mem_comap.2 ⟨{g | g n = integersModElemPowMk l E c n x},
    ((isOpen_discrete {integersModElemPowMk l E c n x}).preimage (continuous_apply n)).mem_nhds
      rfl, fun y hy ↦ hεs ?_⟩
  rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
  exact ((integersModElemPowMk_eq_iff l E hc n y x).1 hy).trans_lt hn

variable [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)] [FiniteDimensional ℚ_[l] E]

/-- `𝒪_E` is the limit of the `𝒪_E ⧸ cⁿ`: a compatible family of residues is the reduction of
the limit of a sequence of lifts, which is Cauchy, `𝒪_E` being complete for a finite extension
`E` of `ℚ_ℓ`. -/
lemma exists_integersModElemPowMk_eq (hc : c ≠ 0)
    (hc1 : ‖algebraMap E (PadicAlgCl l) (c : E)‖ < 1) (q : ∀ n, integersModElemPow l E c n)
    (hq : ∀ n, integersModElemPowTransition l E c n (q (n + 1)) = q n) :
    ∃ x, ∀ n, integersModElemPowMk l E c n x = q n := by
  let := normedFieldOfAlgebra l E
  have := completeSpace_ofAlgebra l E
  set r := ‖algebraMap E (PadicAlgCl l) (c : E)‖
  have hcl : IsClosed (integers l E : Set E) := by
    have : (integers l E : Set E) = Metric.closedBall 0 1 := by
      ext x
      simp only [SetLike.mem_coe, Metric.mem_closedBall, dist_zero_right]
      exact NNReal.coe_le_coe.symm
    rw [this]
    exact Metric.isClosed_closedBall
  choose x hx using fun n ↦ integersModElemPowMk_surjective l E c n (q n)
  -- the lifts are compatible modulo `cⁿ`
  have hstep (n : ℕ) : integersModElemPowMk l E c n (x (n + 1) - x n) = 0 := by
    rw [map_sub, sub_eq_zero, hx, ← hq, ← hx (n + 1), ← RingHom.comp_apply,
      integersModElemPowTransition_comp]
  have hle (n k : ℕ) : integersModElemPowMk l E c n (x (n + k) - x n) = 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := integersModElemPowMk_eq_zero_of_le l E hc hc1 (n.le_add_right k) (hstep (n + k))
      rw [← add_assoc, show x (n + k + 1) - x n = (x (n + k + 1) - x (n + k)) + (x (n + k) - x n)
        by abel, map_add, this, ih, add_zero]
  have hdist (n m : ℕ) (hnm : n ≤ m) : dist (x m) (x n) ≤ r ^ n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
    rw [Subtype.dist_eq, dist_eq_norm]
    exact (integersModElemPowMk_eq_iff l E hc n _ _).1
      (sub_eq_zero.1 ((map_sub _ _ _).symm.trans (hle n k)))
  have hcauchy : CauchySeq (fun n ↦ (x n : E)) :=
    cauchySeq_of_le_geometric r 1 hc1 fun n ↦ by
      rw [one_mul, dist_comm, ← Subtype.dist_eq]
      exact hdist n (n + 1) n.le_succ
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hzO : z ∈ integers l E :=
    hcl.mem_of_tendsto hz (Filter.Eventually.of_forall fun n ↦ (x n).property)
  refine ⟨⟨z, hzO⟩, fun n ↦ ?_⟩
  have hzn : dist z (x n : E) ≤ r ^ n :=
    Metric.isClosed_closedBall.mem_of_tendsto hz (Filter.eventually_atTop.2 ⟨n, fun m hm ↦ by
      rw [Metric.mem_closedBall, ← Subtype.dist_eq]
      exact hdist n m hm⟩)
  rw [← hx n, integersModElemPowMk_eq_iff l E hc]
  rwa [dist_eq_norm] at hzn

end PadicAlgCl
