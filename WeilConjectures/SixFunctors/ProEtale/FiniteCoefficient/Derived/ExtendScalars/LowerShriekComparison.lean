/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeUpperShriek
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.ComparisonLowerStar
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalars.LowerShriek
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.EtaleOriginHomology
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekComparison

/-!
# Derived scalar extension, `Rf_!` and the comparison with the étale site

Let `R ⟶ S` be a homomorphism of commutative rings and write `Ψ = - ⊗ᴸ_R S` for derived extension
of scalars, on the étale and on the pro-étale site. The pro-étale and étale base change maps
`b : Ψ (Rf_! K) ⟶ Rf_!(Ψ K)` correspond to each other through the comparison pullback `ν^*`: for
`M ∈ D⁺(X_ét, R)` with `Ψ M` bounded below, the square

```
Ψ (Rf_! ν^* M) ──b──▶ Rf_!(Ψ ν^* M) ≅ Rf_!(ν^* Ψ M)
      │≅                                   │≅
Ψ (ν^* Rf_! M) ≅ ν^* Ψ (Rf_! M) ──ν^* b──▶ ν^* Rf_!(Ψ M)
```

commutes (`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekExtendScalarsMap_app_comparison`),
where the vertical maps are the compact-support comparisons
(`AlgebraicGeometry.ProEtale.rightDerivedLowerShriekComparisonIso`) and the commutation
`Ψ ν^* ≅ ν^* Ψ`
(`AlgebraicGeometry.ProEtale.leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso`).

We also show that the base change map `Ψ (Rν_* K) ⟶ Rν_*(Ψ K)` is an isomorphism at objects
`K = ν^* G` with `G` and `Ψ G` bounded below
(`isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_mapDerivedCategory_obj`).

## Implementation details

The compatibility square is not proved yet. Along the chosen compactification `X ⟶[i] Z ⟶[g] Y`
it splits into a square for the extension by zero `i_!` and a square for the proper direct image
`Rg_*`. Both base change maps are mates of the commutations of `Ψ` with the derived pullbacks, and
the compact-support comparison of `Rg_*` is the base change morphism of bounded below right
derived functors induced by `ν^* g_* ⟶ g_* ν^*`. The missing input is the coherence of the three
commutations of `Lg^*`, `Ψ` and `ν^*` with each other, and its passage to the mates.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

-- Use the monoidal structure of the derived tensor product of étale sheaves, see
-- `WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsDerived`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (R S : Type (u + 1)) [CommRing R] [CommRing S] [Algebra R S]

section ComparisonLowerStar

variable {X : Scheme.{u}}

/-- If `ν^* G ⊗ᴸ_R S` is bounded below, so is `G ⊗ᴸ_R S`. -/
lemma plus_leftDerivedEtaleSheafExtendScalars_obj
    {G : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))}
    (hG : DerivedCategory.TStructure.t.plus
      ((L(sheafExtendScalars (algebraMap R S) X)).obj (D(ν^*(X)[ModuleCat.{u + 1} R]).obj G))) :
    DerivedCategory.TStructure.t.plus
      ((L(Etale.sheafExtendScalars (algebraMap R S) X)).obj G) := by
  obtain ⟨n, hn⟩ := DerivedCategory.TStructure.t.plus.prop_of_iso
    ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).app G).symm hG
  exact ⟨n, isGE_of_isGE_mapDerivedCategory_comparisonUpperStar hn⟩

/-- The base change map `Ψ (Rν_* K) ⟶ Rν_*(Ψ K)` is an isomorphism at `K = ν^* G` for `G` and
`Ψ G` bounded below. -/
theorem isIso_rightDerivedComparisonLowerStarExtendScalarsMap_app_mapDerivedCategory_obj
    {G : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R))}
    (hG : DerivedCategory.TStructure.t.plus G)
    (hΨG : DerivedCategory.TStructure.t.plus
      ((L(Etale.sheafExtendScalars (algebraMap R S) X)).obj G)) :
    IsIso ((rightDerivedComparisonLowerStarExtendScalarsMap R S X).app
      ((D(ν^*(X)[ModuleCat.{u + 1} R])).obj G)) := by
  have h := unit_mateEquiv (derivedComparisonAdjunction (ModuleCat.{u + 1} R) X)
    (derivedComparisonAdjunction (ModuleCat.{u + 1} S) X)
    (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).hom G
  have := isIso_derivedComparisonAdjunction_unit_app (ModuleCat.{u + 1} R) X G hG
  have := isIso_derivedComparisonAdjunction_unit_app (ModuleCat.{u + 1} S) X _ hΨG
  have : IsIso ((L(Etale.sheafExtendScalars (algebraMap R S) X)).map
      ((derivedComparisonAdjunction (ModuleCat.{u + 1} R) X).unit.app G) ≫
      (rightDerivedComparisonLowerStarExtendScalarsMap R S X).app
        ((D(ν^*(X)[ModuleCat.{u + 1} R])).obj G)) := by
    rw [rightDerivedComparisonLowerStarExtendScalarsMap, h]
    dsimp only [Functor.id_obj]
    infer_instance
  exact IsIso.of_isIso_comp_left
    ((L(Etale.sheafExtendScalars (algebraMap R S) X)).map
      ((derivedComparisonAdjunction (ModuleCat.{u + 1} R) X).unit.app G)) _

end ComparisonLowerStar

section LowerShriek

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [HasCompactification f]

/-- **The pro-étale and étale base change maps of `Ψ` along `Rf_!` agree.** For `M ∈ D⁺(X_ét, R)`
with `Ψ M` bounded below, the pro-étale base change map `Ψ (Rf_! ν^* M) ⟶ Rf_!(Ψ ν^* M)` is, through
the compact-support comparisons and the commutation `Ψ ν^* ≅ ν^* Ψ`, the comparison pullback of the
étale base change map `Ψ (Rf_! M) ⟶ Rf_!(Ψ M)`. -/
theorem rightDerivedLowerShriekExtendScalarsMap_app_comparison
    (M : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} R)))
    (hM : DerivedCategory.TStructure.t.plus
      ((L(Etale.sheafExtendScalars (algebraMap R S) X)).obj M.obj)) :
    (rightDerivedLowerShriekExtendScalarsMap R S f).app
        ((D(ν^*(X)[ModuleCat.{u + 1} R])).obj M.obj) ≫
      (R(f)_![ModuleCat.{u + 1} S]).map
        ((leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S X).inv.app M.obj) ≫
      (rightDerivedLowerShriekComparisonIso (ModuleCat.{u + 1} S) f).hom.app ⟨_, hM⟩ =
    (L(sheafExtendScalars (algebraMap R S) Y)).map
        ((rightDerivedLowerShriekComparisonIso (ModuleCat.{u + 1} R) f).hom.app M) ≫
      (leftDerivedEtaleSheafExtendScalarsComparisonUpperStarIso R S Y).inv.app
        ((Etale.rightDerivedLowerShriek (ModuleCat.{u + 1} R) f).obj M.obj) ≫
      (D(ν^*(Y)[ModuleCat.{u + 1} S])).map
        ((Etale.rightDerivedLowerShriekExtendScalarsMap R S f).app M.obj) := by
  sorry

end LowerShriek

end AlgebraicGeometry.ProEtale
