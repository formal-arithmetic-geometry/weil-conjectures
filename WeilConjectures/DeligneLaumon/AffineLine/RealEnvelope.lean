/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Retract
public import WeilConjectures.DeligneLaumon.AffineLine.TraceEnergy

/-!
# Twisting to weight zero and adding the dual

For a nonzero lisse Weil sheaf `F` punctually `ι`-pure of weight `w` there is a unit `b` with
`|ι b| = q^{-w/2}`, and the normalized real envelope `E = F⁰ ⊕ (F⁰)^∨` of the constant twist
`F⁰ = F ⊗ 𝓑_b` is `ι`-real, punctually pure of weight `0`, contains `F⁰` as a direct summand,
and has trace function `ι t_E = 2 Re ι t_{F⁰}`.

## Main declarations

- `AlgebraicGeometry.WeilSheaf.retractRealEnvelope`: `F⁰` is a retract of `E`.
- `AlgebraicGeometry.WeilSheaf.map_traceFunction_realEnvelope`: `ι t_E = 2 Re ι t_{F⁰}`.
- `AlgebraicGeometry.WeilSheaf.exists_realEnvelope`: the combined statement.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

namespace WeilSheaf

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
variable {X : Scheme.{u}} [X.Over (Spec (CommRingCat.of k₀))]

/-- The constant twist `F ⊗ 𝓑_b` is a direct summand of the envelope `(F ⊗ 𝓑_b) ⊕ (F ⊗ 𝓑_b)^∨`,
via the inclusion of and the projection onto the first summand. -/
noncomputable def retractRealEnvelope (F : WeilSheaf k₀ l X) (hF : F.IsLisse)
    (b : (PadicAlgCl l)ˣ) : Retract (F.constantTwist b) (F.realEnvelope hF b) where
  i := Limits.biprod.inl
  r := Limits.biprod.fst
  retract := Limits.biprod.inl_fst

/-- For `F` lisse and punctually `ι`-pure of weight `w`, and `|ι b| = q^{-w/2}`, the trace
function of the envelope is twice the real part of that of `F ⊗ 𝓑_b`. -/
theorem map_traceFunction_realEnvelope {ι : PadicAlgCl l →+* ℂ} {F : WeilSheaf k₀ l X}
    (hF : F.IsLisse) {w : ℝ} (h : F.IsPunctuallyPureOfWeight ι w) {b : (PadicAlgCl l)ˣ}
    (hb : ‖ι b‖ = (Nat.card k₀ : ℝ) ^ (-w / 2)) (n : ℕ)
    (y : (X ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ n)) :
    ι ((F.realEnvelope hF b).traceFunction n y) =
      ((2 * (ι ((F.constantTwist b).traceFunction n y)).re : ℝ) : ℂ) := by
  rw [realEnvelope, traceFunction_biprod, map_add,
    map_traceFunction_dual _ (h.constantTwist_zero hb), Complex.add_conj]

/-- Let `F` be a nonzero lisse Weil sheaf, punctually `ι`-pure of weight `w`, on a `k₀`-scheme
locally of finite type. There is a unit `b` with `|ι b| = q^{-w/2}`, and for any such `b` the
envelope `E = F⁰ ⊕ (F⁰)^∨` of `F⁰ = F ⊗ 𝓑_b` is `ι`-real and punctually pure of weight `0`,
contains `F⁰` as a direct summand, and satisfies `ι t_{E,n}(y) = 2 Re ι t_{F⁰,n}(y)`. -/
theorem exists_realEnvelope (ι : PadicAlgCl l →+* ℂ)
    [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))] {F : WeilSheaf k₀ l X}
    (hF0 : ¬ Limits.IsZero F) (hF : F.IsLisse) {w : ℝ} (h : F.IsPunctuallyPureOfWeight ι w) :
    ∃ b : (PadicAlgCl l)ˣ, ‖ι b‖ = (Nat.card k₀ : ℝ) ^ (-w / 2) ∧
      (F.realEnvelope hF b).IsReal ι ∧
      (F.realEnvelope hF b).IsPunctuallyPureOfWeight ι 0 ∧
      Nonempty (Retract (F.constantTwist b) (F.realEnvelope hF b)) ∧
      ∀ (n : ℕ)
        (y : (X ↘ Spec (CommRingCat.of k₀)).fieldPoints (FiniteField.galoisExtension k₀ n)),
        ι ((F.realEnvelope hF b).traceFunction n y) =
          ((2 * (ι ((F.constantTwist b).traceFunction n y)).re : ℝ) : ℂ) := by
  obtain ⟨b, hb⟩ := F.exists_norm_eq_of_isPunctuallyPureOfWeight ι hF0 h
  exact ⟨b, hb, isReal_realEnvelope hF h hb, h.realEnvelope hF hb,
    ⟨F.retractRealEnvelope hF b⟩, map_traceFunction_realEnvelope hF h hb⟩

end WeilSheaf

end AlgebraicGeometry
