/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Field.ULift
public import WeilConjectures.NumberTheory.Padics.CoefficientExtensionFinite
public import WeilConjectures.NumberTheory.Padics.Extension
public import WeilConjectures.CategoryTheory.RingObjects.EllAdic
import all WeilConjectures.AlgebraicGeometry.Integral.IntegralCoefficientExtComparison
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Comparing finite quotients of the two integer-ring presentations
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u

namespace AlgebraicGeometry.ProEtale.CondensedRing

-- Comparing the chosen DVR presentations requires unfolding the spectral norm data.
/-- The embedded uniformizer quotient agrees with the finite coefficient ring
used by the ordinary etale comparison, independently of the uniformizer generator. -/
theorem condensedVerdier_quotient_ringEquiv
    (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)
    (π : PadicAlgCl.integers ℓ E.val)
    (hπ : Ideal.span {π} = IsLocalRing.maximalIdeal (PadicAlgCl.integers ℓ E.val))
    (n : ℕ) :
    Nonempty ((PadicAlgCl.integers ℓ E.val ⧸ (Ideal.span {π}) ^ n) ≃+*
      Padic.coefficientExtensionRing ℓ (ULift.{u} E.val) n) := by
  have : FiniteDimensional ℚ_[ℓ] (ULift.{u} E.val) :=
    (ULift.moduleEquiv (R := ℚ_[ℓ]) (M := E.val)).symm.finiteDimensional
  let S := Padic.coefficientExtensionIntegers ℓ (ULift.{u} E.val)
  let g := integerLiftEquiv ℓ E
  have hdata := (Padic.coefficientExtensionIntegers_dvr ℓ (ULift.{u} E.val)).choose_spec
  have : IsLocalRing S := hdata.2.2.2.1
  have hmax : Padic.coefficientExtensionMaximalIdeal ℓ (ULift.{u} E.val) =
      IsLocalRing.maximalIdeal S := IsLocalRing.eq_maximalIdeal hdata.2.2.2.2.1
  have hgen : Ideal.span {Padic.coefficientExtensionUniformizer ℓ (ULift.{u} E.val)} =
      Padic.coefficientExtensionMaximalIdeal ℓ (ULift.{u} E.val) :=
    hdata.2.2.2.2.2.2.2.2.2.2.2.2.2.1.choose_spec
  have hmap : Padic.coefficientExtensionIdeal ℓ (ULift.{u} E.val) n =
      ((Ideal.span {π}) ^ n).map g := by
    change Ideal.span {Padic.coefficientExtensionUniformizer ℓ (ULift.{u} E.val)} ^ n = _
    rw [Ideal.map_pow, hπ, IsLocalRing.map_ringEquiv_maximalIdeal, hgen, hmax]
  exact ⟨Ideal.quotientEquiv _ _ g hmap⟩

end AlgebraicGeometry.ProEtale.CondensedRing
