import WeilConjectures.AlgebraicGeometry.SpTowerShriek.SmoothPurityTowerShriekData
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.ZMod.LocalRing
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Dimension.Free

open AlgebraicGeometry ProEtale
open scoped TensorProduct

variable (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [Algebra (Padic l) E]
  [FiniteDimensional (Padic l) E]

theorem test_ideal (n : ℕ) :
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

/-- The quotient as a base change. -/
noncomputable def quotientEquivTensor (n : ℕ) :
    (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) ≃+
      ZMod (l ^ (n + 1)) ⊗[ℤ] Padic.coefficientExtensionIntegers l E :=
  ((Submodule.Quotient.restrictScalarsEquiv ℤ (spEllIdeal l E ^ (n + 1))).symm.trans
    ((Submodule.quotEquivOfEq _ _ (test_ideal l E n)).symm.trans
      ((TensorProduct.quotTensorEquivQuotSMul _ _).symm.trans
        (TensorProduct.congr (Int.quotientSpanNatEquivZMod (l ^ (n + 1))).toIntLinearEquiv
          (LinearEquiv.refl _ _))))).toAddEquiv

theorem exists_bijective (n : ℕ)
    [Finite (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1))]
    (φ : ZMod (l ^ (n + 1)) →+* Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) :
    ∃ (d : ℕ) (b : Fin d → Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)),
      Function.Bijective fun a : Fin d → ZMod (l ^ (n + 1)) ↦ ∑ i, φ (a i) * b i := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap (Padic l) E).injective
  letI := φ.toModule
  let e := quotientEquivTensor l E n
  let e' : (Padic.coefficientExtensionIntegers l E ⧸ spEllIdeal l E ^ (n + 1)) ≃ₗ[ZMod (l ^ (n + 1))]
      ZMod (l ^ (n + 1)) ⊗[ℤ] Padic.coefficientExtensionIntegers l E :=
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
