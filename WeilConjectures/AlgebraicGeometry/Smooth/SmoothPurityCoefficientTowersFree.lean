/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityCoefficientTowers
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.ZMod.LocalRing
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Algebra.Module.ZMod
public import Mathlib.LinearAlgebra.Dimension.Free

/-!
# The coefficient quotients are free over `ℤ/ℓ^{n+1}`

Let `O_E` be the ring of integers of a finite extension `E` of `ℚ_ℓ`. The quotient
`O_E/ℓ^{n+1}` is `ℤ/ℓ^{n+1} ⊗_ℤ O_E`, which is flat over the local ring `ℤ/ℓ^{n+1}` since `O_E`
is torsion free. If it is finite, it is therefore free of finite rank over `ℤ/ℓ^{n+1}`, along any
ring map `ℤ/ℓ^{n+1} ⟶ O_E/ℓ^{n+1}`.

## Main statements

* `AlgebraicGeometry.ProEtale.exists_bijective_sum_spEllIdeal_quotient`: there is a finite family
  `b` in `O_E/ℓ^{n+1}` such that `a ↦ ∑ i, a i • b i` is bijective.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

/-- The ideal `(ℓ^{n+1})` of `ℤ` acting on `O_E` gives the `(n+1)`-st power of the ideal `ℓ O_E`,
viewed as a `ℤ`-submodule. -/
theorem ideal_span_smul_top_eq_spEllIdeal_pow (n : ℕ) :
    (Ideal.span {((l ^ (n + 1) : ℕ) : ℤ)} : Ideal ℤ) •
        (⊤ : Submodule ℤ (Padic.coefficientExtensionIntegers l E)) =
      (spEllIdeal l E ^ (n + 1)).restrictScalars ℤ := by
  rw [Submodule.ideal_span_singleton_smul, spEllIdeal, Ideal.span_singleton_pow]
  ext x
  simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_top, true_and,
    Submodule.restrictScalars_mem, Ideal.mem_span_singleton']
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp [mul_comm]⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp [mul_comm]⟩

/-- The coefficient quotient `O_E/ℓ^{n+1}` is the base change `ℤ/ℓ^{n+1} ⊗_ℤ O_E`. -/
def spEllIdealQuotientAddEquivTensor (n : ℕ) :
    (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) ≃+
      ZMod (l ^ (n + 1)) ⊗[ℤ] Padic.coefficientExtensionIntegers l E :=
  ((Submodule.Quotient.restrictScalarsEquiv ℤ (spEllIdeal l E ^ (n + 1))).symm.trans
    ((Submodule.quotEquivOfEq _ _ (ideal_span_smul_top_eq_spEllIdeal_pow l E n)).symm.trans
      ((TensorProduct.quotTensorEquivQuotSMul _ _).symm.trans
        (TensorProduct.congr (Int.quotientSpanNatEquivZMod (l ^ (n + 1))).toIntLinearEquiv
          (LinearEquiv.refl _ _))))).toAddEquiv

/-- A finite coefficient quotient `O_E/ℓ^{n+1}` is free of finite rank over `ℤ/ℓ^{n+1}`, along
any ring map: there is a finite family `b` such that `a ↦ ∑ i, φ (a i) * b i` is bijective. -/
theorem exists_bijective_sum_spEllIdeal_quotient (n : ℕ)
    [Finite (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1))]
    (φ : ZMod (l ^ (n + 1)) →+*
      Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) :
    ∃ (d : ℕ) (b : Fin d → Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)),
      Function.Bijective fun a : Fin d → ZMod (l ^ (n + 1)) ↦ ∑ i, φ (a i) * b i := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap (Padic l) E).injective
  let := φ.toModule
  let e := spEllIdealQuotientAddEquivTensor l E n
  let e' : (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) ≃ₗ[
      ZMod (l ^ (n + 1))] ZMod (l ^ (n + 1)) ⊗[ℤ] Padic.coefficientExtensionIntegers l E :=
    { e.toAddMonoidHom.toZModLinearMap (l ^ (n + 1)) with
      invFun := e.symm
      left_inv := e.left_inv
      right_inv := e.right_inv }
  have : Module.Flat (ZMod (l ^ (n + 1)))
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) :=
    Module.Flat.of_linearEquiv e'
  have : Module.Finite (ZMod (l ^ (n + 1)))
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) :=
    Module.Finite.of_finite
  have : Module.Free (ZMod (l ^ (n + 1)))
      (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) :=
    Module.free_of_flat_of_isLocalRing
  let b := Module.finBasis (ZMod (l ^ (n + 1)))
    (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1))
  refine ⟨_, b, ?_⟩
  have h : (fun a : Fin _ → ZMod (l ^ (n + 1)) ↦ ∑ i, φ (a i) * b i) = b.equivFun.symm := by
    funext a
    simp only [Module.Basis.equivFun_symm_apply]
    rfl
  rw [h]
  exact b.equivFun.symm.bijective

end AlgebraicGeometry.ProEtale
