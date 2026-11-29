/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.MateTransport
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapDualizable
public import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeLowerStarDualizable
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsHom
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonDualizable
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.ComparisonUpperStar

/-!
# Derived extension of scalars along a dualizable algebra commutes with `Rν_*`

Let `R` be a commutative ring and `S` an `R`-algebra. The base change map
`Ψ (Rν_* M) ⟶ Rν_* (Ψ M)` of derived scalar extension `Ψ = - ⊗ᴸ_R S` along the derived
comparison restriction `Rν_* : D(X_proét) ⥤ D(X_ét)` is the mate of the commutation of `Ψ` with
the comparison pullback `ν^*`. Restricted back to `R`, it is the projection map
`Rν_* M ⊗ᴸ S_X ⟶ Rν_* (M ⊗ᴸ ν^* S_X)` for the constant sheaf `S_X`. The projection map is an
isomorphism at every dualizable object, `ν^*` being monoidal; hence the base change map is an
isomorphism for every `M` as soon as the constant complex `S_X` is dualizable in `D(X_ét, R)`.
This applies to the reduction `Λ ⟶ Λ/ϖⁿ` modulo a power of a nonzerodivisor `ϖ` of an arbitrary
commutative ring `Λ`.

This is the counterpart for the comparison morphism of
`WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerStarDualizable`.

## Main results

- `AlgebraicGeometry.ProEtale.rightDerivedComparisonLowerStarExtendScalarsMap`: the base change
  map `Ψ (Rν_* M) ⟶ Rν_* (Ψ M)`.
- `ProEtale.isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_of_isDualizable`:
  the base change map is an isomorphism when the constant complex `S_X` is dualizable.
- `ProEtale.isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_quotient_span_pow`:
  the reduction `Λ ⟶ Λ/ϖⁿ` modulo a power of a nonzerodivisor commutes with `Rν_*`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- Use the monoidal structure of the derived tensor product of étale sheaves, see
-- `WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S] (X : Scheme.{u})

/-- The base change map `Ψ (Rν_* M) ⟶ Rν_* (Ψ M)` of derived scalar extension along the derived
comparison restriction: the mate of the commutation `ν^* ∘ Ψ ≅ Ψ ∘ ν^*`
(`AlgebraicGeometry.ProEtale.leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso`). -/
noncomputable def rightDerivedComparisonLowerStarExtendScalarsMap :
    R(ν_*(X)[ModuleCat.{u + 1} R]) ⋙ L(Etale.sheafExtendScalars (algebraMap R S) X) ⟶
      L(sheafExtendScalars (algebraMap R S) X) ⋙ R(ν_*(X)[ModuleCat.{u + 1} S]) :=
  mateEquiv (derivedComparisonAdjunction _ X) (derivedComparisonAdjunction _ X)
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom

/-- **Derived extension of scalars along a dualizable algebra commutes with `Rν_*`.** For an
`R`-algebra `S` such that the constant complex `S_X` of `R`-modules is dualizable in
`D(X_ét, R)`, the base change map `Ψ (Rν_* M) ⟶ Rν_* (Ψ M)` is an isomorphism for every
`M ∈ D(X_proét, R)`: restricted back to `R`, it is the projection map
`Rν_* M ⊗ᴸ S_X ⟶ Rν_* (M ⊗ᴸ ν^* S_X)`, an isomorphism at the dualizable object `S_X` as `ν^*`
is monoidal. -/
theorem isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_of_isDualizable
    (hS : IsDualizable (Etale.constantSingle (ModuleCat.{u + 1} R) X
      ((ModuleCat.restrictScalars.{u + 1} (algebraMap R S)).obj (𝟙_ (ModuleCat.{u + 1} S)))))
    (M : DerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} R))) :
    IsIso ((rightDerivedComparisonLowerStarExtendScalarsMap R S X).app M) := by
  let := mapDerivedCategoryComparisonUpperStarMonoidal (ModuleCat.{u + 1} R) X
  obtain ⟨_⟩ := DerivedCategory.nonempty_braidedCategory
    (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))
  have : IsIso ((((derivedComparisonAdjunction _ X).rightAdjointProjectionMap
      (ν^*(X)[ModuleCat.{u + 1} R]).mapDerivedCategoryTensorComparison).app M).app
        (Etale.derivedSingle (Etale.sheafRestrictScalarsUnit R S X))) :=
    (derivedComparisonAdjunction _ X).isIso_rightAdjointProjectionMap_app_app_of_isDualizable _
      (fun _ _ ↦ rfl) M (hS.of_iso (Etale.derivedSingleSheafRestrictScalarsUnitIso R S X).symm)
  have : IsIso ((mateEquiv (derivedComparisonAdjunction _ X) (derivedComparisonAdjunction _ X)
      (leftDerivedTensorRestrictScalarsUnitComparisonUpperStarMap R S X)).app M) :=
    Adjunction.isIso_mateEquiv_app_of_isIso_rightAdjointProjectionMap
      (derivedComparisonAdjunction _ X)
      (ν^*(X)[ModuleCat.{u + 1} R]).mapDerivedCategoryTensorComparison
      (comparisonUpperStarDerivedSingleMap (comparisonUpperStarSheafRestrictScalarsUnitMap R S X))
      (Etale.leftDerivedTensorRightIso _) (leftDerivedTensorRightIso _) _
      (leftDerivedTensorRightComparisonUpperStarMap_app_comp _) M
  exact Adjunction.isIso_mateEquiv_app_of_isIso_mateEquiv_app
    (derivedComparisonAdjunction _ X) (derivedComparisonAdjunction _ X)
    (Etale.leftDerivedEtaleSheafExtendScalarsAdjunction (algebraMap R S) X)
    (leftDerivedSheafExtendScalarsAdjunction R S X)
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X)
    (Etale.leftDerivedSheafExtendScalarsProjection R S X)
    (leftDerivedSheafExtendScalarsProjection R S X)
    (leftDerivedTensorRestrictScalarsUnitComparisonUpperStarMap R S X)
    (fun K ↦ Adjunction.map_comp_mateEquiv_app_comp_map_of_transpose _ _ _ _ _ _ K
      (leftDerivedSheafExtendScalarsProjection_transpose_comparison R S X K)) M

/-- **Reduction modulo a power of a nonzerodivisor commutes with `Rν_*`.** For a commutative
ring `Λ`, a nonzerodivisor `ϖ` of `Λ` and `n : ℕ`, the base change map
`(Rν_* M) ⊗ᴸ_Λ Λ/ϖⁿ ⟶ Rν_* (M ⊗ᴸ_Λ Λ/ϖⁿ)` is an isomorphism for every `M ∈ D(X_proét, Λ)`: the
constant complex `(Λ/ϖⁿ)_X` is dualizable in `D(X_ét, Λ)`
(`AlgebraicGeometry.Etale.isDualizable_constantSingle_restrictScalars_quotient_span_pow`). -/
theorem isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_quotient_span_pow
    {Λ : Type (u + 1)} [CommRing Λ] {ϖ : Λ} (hϖ : ϖ ∈ nonZeroDivisors Λ) (n : ℕ)
    (M : DerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))) :
    IsIso ((rightDerivedComparisonLowerStarExtendScalarsMap Λ (Λ ⧸ Ideal.span {ϖ} ^ n) X).app
      M) :=
  isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_of_isDualizable _ _ X
    (Etale.isDualizable_constantSingle_restrictScalars_quotient_span_pow X hϖ n) M

end AlgebraicGeometry.ProEtale
