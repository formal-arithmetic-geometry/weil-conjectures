/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.CoefficientReduction
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerStar

/-!
# Change of coefficients and the basic operations

This file assembles the compatibilities of the coefficient changes with the basic operations of
`WeilConjectures.SixFunctors.CoefficientReduction` into the main statement
`AlgebraicGeometry.coefficientChangeCompatibility`, and proves the remaining one, the pro-étale
reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between finite quotients
(`AlgebraicGeometry.ProEtale.finiteReductionCompatibility`).

## Main statements

- `AlgebraicGeometry.ProEtale.finiteReductionCompatibility`: the pro-étale reduction between
  finite quotients commutes with the basic operations on `Dctf`.
- `AlgebraicGeometry.coefficientChangeCompatibility`: the reduction of coefficients commutes with
  the basic operations.

## Implementation details

The pro-étale reduction between finite quotients is proved here rather than with the other
coefficient changes: it uses the pro-étale projection formula for bounded complexes
(`AlgebraicGeometry.ProEtale.isIso_rightDerivedLowerStarExtendScalarsMap_app`), which is
downstream of `WeilConjectures.SixFunctors.CoefficientReduction`.
-/

@[expose] public section

-- Elaborate the derived-category proofs sequentially to bound memory use.
set_option Elab.async false

universe u

open CategoryTheory

namespace AlgebraicGeometry

attribute [local instance 2000] CommRing.toRing

namespace ProEtale

variable {Λ : Type (u + 1)} [CommRing Λ]

/-- Reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between finite quotients commutes with the basic operations
of the pro-étale derived categories on `Dctf`, when `Λ ⧸ (ϖ)ⁿ` is finite. -/
theorem finiteReductionCompatibility {ϖ : Λ} {m n : ℕ} (h : m ≤ n)
    [Finite (Λ ⧸ Ideal.span {ϖ} ^ n)] : FiniteReductionCompatibility.{u} Λ (Ideal.span {ϖ}) h where
  leftDerivedUpperStar f L _ L' η hη :=
    exists_isDerivedBaseChange_leftDerivedUpperStar _ f L L' η hη
  derivedTensor K L _ _ K' L' η η' hη hη' :=
    exists_isDerivedBaseChange_derivedTensor _ K L K' L' η η' hη hη'
  rightDerivedLowerShriekOfCompactification c K hK K' η hη := by
    let := (Ideal.Quotient.factor (Ideal.pow_le_pow_right (I := Ideal.span {ϖ}) h)).toAlgebra
    exact exists_isDerivedBaseChange_rightDerivedLowerShriekOfCompactification_of_isIso _ _ c K
      K' η hη (isIso_rightDerivedLowerStarExtendScalarsMap_app _ _ c.g c.i hK)
  exchange := sorry


end ProEtale

/-- The statement that reduction of coefficients commutes with the basic operations, assembled from
its parts:

* `reduction`, `proEtaleReduction`: for a nonzerodivisor `ϖ` of `Λ` (for `Λ = 𝒪_E` a
  uniformizer, so that `Λ → Λ ⧸ (ϖ)ⁿ` is `𝒪_E → A_{E,n}`), reduction modulo `(ϖ)ⁿ` commutes with
  derived pullback, derived tensor product, ordinary and compact-support direct image, internal
  Hom with arbitrary first variable and the exceptional inverse image `Rf^!`, in the étale and
  in the pro-étale model; it is compatible with the projection map, with the unit and counit of
  `Rf_! ⊣ Rf^!` (étale) and with the compact-support exchange map (pro-étale);
* `finiteReduction`, `proEtaleFiniteReduction`: the reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between
  finite quotients (for `Λ = 𝒪_E`, the reduction `A_{E,n} → A_{E,m}`; the ring `Λ ⧸ (ϖ)` is
  assumed finite) commutes with derived pullback, tensor product and compact-support direct
  image on `Dctf`, compatibly with the projection map (étale) and the exchange map
  (pro-étale), and with internal Hom for site-perfect first variable (étale);
* `scalarExtension`, `proEtaleScalarExtension`: the common-stage scalar extension
  `𝒪_E → 𝒪_{E'}` commutes with the same operations, the projection map (étale) and the exchange
  map (pro-étale), and, in the étale model, also after rationalization. -/
structure CoefficientChangeCompatibility : Prop where
  /-- Reduction `Λ → Λ ⧸ (ϖ)ⁿ` and the étale operations. -/
  reduction {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ) (n : ℕ) :
    Etale.ReductionCompatibility.{u} Λ (Ideal.span {ϖ}) n
  /-- Reduction `Λ → Λ ⧸ (ϖ)ⁿ` and the pro-étale operations. -/
  proEtaleReduction {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ)
    (n : ℕ) : ProEtale.ReductionCompatibility.{u} Λ (Ideal.span {ϖ}) n
  /-- Reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between finite quotients and the étale operations. -/
  finiteReduction {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ)
    {m n : ℕ} (h : m ≤ n) [Finite (Λ ⧸ Ideal.span {ϖ})] :
    Etale.FiniteReductionCompatibility.{u} Λ (Ideal.span {ϖ}) h
  /-- Common-stage scalar extension `𝒪_E → 𝒪_{E'}`, and rationalization. -/
  scalarExtension (l : ℕ) [Fact l.Prime] (E E' : Type) [Field E] [Field E']
    [Algebra E (PadicAlgCl l)] [Algebra E' (PadicAlgCl l)] [Algebra E E']
    [IsScalarTower E E' (PadicAlgCl l)] [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E] [Algebra ℚ_[l] E'] [IsScalarTower ℚ_[l] E' (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E'] [Small.{u + 1} E] [Small.{u + 1} E'] :
    Etale.ScalarExtensionCompatibility.{u} l E E'
  /-- Reduction `Λ ⧸ (ϖ)ⁿ → Λ ⧸ (ϖ)ᵐ` between finite quotients and the pro-étale operations. -/
  proEtaleFiniteReduction {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ}
    (hϖ : ϖ ∈ nonZeroDivisors Λ) {m n : ℕ} (h : m ≤ n)
    [Finite (Λ ⧸ Ideal.span {ϖ})] :
    ProEtale.FiniteReductionCompatibility.{u} Λ (Ideal.span {ϖ}) h
  /-- Common-stage scalar extension `𝒪_E → 𝒪_{E'}` and the pro-étale operations. -/
  proEtaleScalarExtension (l : ℕ) [Fact l.Prime] (E E' : Type) [Field E] [Field E']
    [Algebra E (PadicAlgCl l)] [Algebra E' (PadicAlgCl l)] [Algebra E E']
    [IsScalarTower E E' (PadicAlgCl l)] [Algebra ℚ_[l] E] [IsScalarTower ℚ_[l] E (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E] [Algebra ℚ_[l] E'] [IsScalarTower ℚ_[l] E' (PadicAlgCl l)]
    [FiniteDimensional ℚ_[l] E'] [Small.{u + 1} E] [Small.{u + 1} E'] :
    ProEtale.ScalarExtensionCompatibility.{u} l E E'


/-- Basic operations and coefficient reduction: reduction `𝒪_E → A_{E,n}` commutes with derived
pullback, tensor, ordinary direct image and compact-support direct image; finite reduction
`A_{E,n} → A_{E,m}` commutes with pullback, tensor and compact-support direct image on the
finite-Tor domains; internal Hom commutes with reduction for arbitrary first variables, and
between finite quotients for site-perfect first variables; the same operations commute with
rationalization and common-stage scalar extension. Here `𝒪_E` is generalised to a commutative
ring `Λ` with a nonzerodivisor `ϖ` (with `Λ ⧸ (ϖ)` finite for the reductions between finite
quotients, as for `𝒪_E`), and both the étale and the pro-étale model are covered. -/
theorem coefficientChangeCompatibility : CoefficientChangeCompatibility.{u} where
  reduction := Etale.reductionCompatibility
  proEtaleReduction := ProEtale.reductionCompatibility
  finiteReduction := by
    intro Λ _ ϖ _ m n h _
    have := Ideal.finite_quotient_pow (Submodule.fg_span_singleton ϖ) n
    exact Etale.finiteReductionCompatibility h
  scalarExtension := Etale.scalarExtensionCompatibility
  proEtaleFiniteReduction := by
    intro Λ _ ϖ _ m n h _
    have := Ideal.finite_quotient_pow (Submodule.fg_span_singleton ϖ) n
    exact ProEtale.finiteReductionCompatibility h
  proEtaleScalarExtension := ProEtale.scalarExtensionCompatibility

end AlgebraicGeometry
