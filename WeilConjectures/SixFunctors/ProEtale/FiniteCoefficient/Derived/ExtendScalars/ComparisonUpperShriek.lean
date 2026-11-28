/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeUpperShriek
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.ComparisonLowerStar
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.Hom

/-!
# Reduction modulo a power of a nonzerodivisor commutes with the pro-étale `Rf^!`

Let `Λ` be a commutative ring, `ϖ` a nonzerodivisor of `Λ` and `n : ℕ`. For a morphism of
schemes `f : X ⟶ Y` with a compactification, the exceptional inverse image of pro-étale
sheaves `ν_X^* ∘ Rf^! ∘ Rν_{Y,*}` (the étale `Rf^!`, read through the comparison functors)
commutes with the reduction `Λ ⟶ Λ ⧸ (ϖ)ⁿ`: if `Ln` is a derived base change of `L`, then the
exceptional inverse image of `Ln` is a derived base change of the exceptional inverse image of
`L`.

Writing `Ψ = - ⊗ᴸ_Λ Λ ⧸ (ϖ)ⁿ` for derived extension of scalars, this follows from the three
commutations `Ψ ∘ ν^* ≅ ν^* ∘ Ψ`
(`AlgebraicGeometry.ProEtale.leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso`),
`Ψ ∘ Rf^! ≅ Rf^! ∘ Ψ` for the étale `Rf^!`
(`AlgebraicGeometry.Etale.nonempty_iso_rightDerivedUpperShriek_extendScalars_quotient_span_pow`)
and `Ψ ∘ Rν_* ≅ Rν_* ∘ Ψ`
(`ProEtale.isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_quotient_span_pow`).

## Main results

- `AlgebraicGeometry.ProEtale.exists_isDerivedBaseChange_rightDerivedUpperShriek_quotient_span_pow`:
  the pro-étale exceptional inverse image commutes with reduction modulo `(ϖ)ⁿ`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

/-- **The pro-étale exceptional inverse image commutes with reduction modulo `(ϖ)ⁿ`.** For a
nonzerodivisor `ϖ` of a commutative ring `Λ`, `n : ℕ` and `f : X ⟶ Y` with a compactification,
if `η : L ⟶ Res Ln` exhibits `Ln` as the derived base change `L ⊗ᴸ_Λ Λ ⧸ (ϖ)ⁿ`, then the
exceptional inverse image `ν_X^* Rf^! Rν_{Y,*} Ln` is a derived base change of
`ν_X^* Rf^! Rν_{Y,*} L`. -/
theorem exists_isDerivedBaseChange_rightDerivedUpperShriek_quotient_span_pow
    {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ) (n : ℕ)
    {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f]
    [(Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} Λ) f).IsLeftAdjoint]
    [(Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (Λ ⧸ Ideal.span {ϖ} ^ n)) f).IsLeftAdjoint]
    (L : _root_.DerivedCategory (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} Λ)))
    (Ln : _root_.DerivedCategory
      (Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} (Λ ⧸ Ideal.span {ϖ} ^ n))))
    (η : L ⟶ (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology Y)
      (Ideal.Quotient.mk (Ideal.span {ϖ} ^ n))).obj Ln)
    (hη : Sheaf.IsDerivedBaseChange η) :
    ∃ θ : (R(ν_*(Y)[ModuleCat.{u + 1} Λ]) ⋙
          (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} Λ) f).rightAdjoint ⋙
          D(ν^*(X)[ModuleCat.{u + 1} Λ])).obj L ⟶
      (Sheaf.derivedRestrictScalars (Scheme.ProEt.topology X)
        (Ideal.Quotient.mk (Ideal.span {ϖ} ^ n))).obj
        ((R(ν_*(Y)[ModuleCat.{u + 1} (Λ ⧸ Ideal.span {ϖ} ^ n)]) ⋙
          (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (Λ ⧸ Ideal.span {ϖ} ^ n))
            f).rightAdjoint ⋙
          D(ν^*(X)[ModuleCat.{u + 1} (Λ ⧸ Ideal.span {ϖ} ^ n)])).obj Ln),
      Sheaf.IsDerivedBaseChange θ := by
  obtain ⟨e⟩ := nonempty_iso_leftDerivedSheafExtendScalars_of_isDerivedBaseChange _ _ _ hη
  obtain ⟨i⟩ := Etale.nonempty_iso_rightDerivedUpperShriek_extendScalars_quotient_span_pow hϖ n f
    ((R(ν_*(Y)[ModuleCat.{u + 1} Λ])).obj L)
  have := isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_quotient_span_pow Y hϖ n L
  exact ⟨_, (isDerivedBaseChange_leftDerivedSheafExtendScalarsAdjunction_unit _ _ _ _).comp_map_iso
    (((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso _ _ X).app _).symm ≪≫
      (D(ν^*(X)[ModuleCat.{u + 1} (Λ ⧸ Ideal.span {ϖ} ^ n)])).mapIso
        (i ≪≫ (Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} (Λ ⧸ Ideal.span {ϖ} ^ n))
          f).rightAdjoint.mapIso
          (asIso ((rightDerivedComparisonLowerStarExtendScalarsMap _ _ Y).app L) ≪≫
            (R(ν_*(Y)[ModuleCat.{u + 1} (Λ ⧸ Ideal.span {ϖ} ^ n)])).mapIso e)))⟩

end AlgebraicGeometry.ProEtale
