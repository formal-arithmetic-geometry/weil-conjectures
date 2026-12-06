/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.RegularQuotientReverseCounit
public import WeilConjectures.SmoothPurity.PurCompactSupport.FiniteProperComparisonIso

/-! # Derived direct image preserves the regular-quotient Koszul boundary

For a morphism `g : U ⟶ V`, derived direct image `Rg_*` carries the Koszul boundary
`Res (Ext K) ⟶ K[1]` of the regular quotient `A → A/π^(n+1)` at `K` to the Koszul boundary at
`Rg_* K`, through the proper coefficient comparison `Rg_* ⋙ Ext ⟶ Ext ⋙ Rg_*`, the
restriction/direct image isomorphism and the shift isomorphism of `Rg_*`
(`regularQuotientBoundary_directImage`).

## Implementation details

Both sides are natural in `K`, so it suffices to compare them on `K = Z[-1]` for a K-injective
complex `Z` with injective terms. There the boundary is computed by the short exact sequence
`0 ⟶ Coind Z[-1] ⟶ Z[-1] ⟶ Z[-1] ⟶ 0` of multiplication by `π^(n+1)`
(`Augmentation.boundary_app_Q_of_shortExact`), and `g_*` carries this sequence to the
corresponding sequence for `g_* Z`: `g_*` preserves injectives, commutes with multiplication by
`π^(n+1)` (`complexScalar_directImage`) and with restriction of scalars, and computes `Rg_*` on
K-injective complexes.

## References

* [Stacks, Tag 0A70], [Stacks, Tag 0A71], [Stacks, Tag 07A6]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralScalar
open ConstructibleExceptionalCoefficients

attribute [-instance] PrincipalKoszulStrictReplacement.siteSmall
  PrincipalKoszulStrictReplacement.abSheafify PrincipalKoszulStrictReplacement.abLocallyBijective
  integralCoefficientAbSheafify integralCoefficientAbLocallyBijective
  scalarReductionSourceDerived scalarReductionTargetDerived
  GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local instance] HasDerivedCategory.standard
attribute [local irreducible] HasDerivedCategory.standard

private local instance (T : Scheme.{u}) : EssentiallySmall.{u + 1} T.ProEt :=
  essentiallySmallSelf.{0, u, u + 1} _
private local instance (T : Scheme.{u}) :
    HasSheafify (Scheme.ProEt.topology T) AddCommGrpCat.{u + 1} :=
  integralCoefficientAbSheafify.{u, u} T
private local instance (T : Scheme.{u}) :
    (Scheme.ProEt.topology T).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  integralCoefficientAbLocallyBijective.{u, u} T
attribute [local instance] scalarReductionRestrictionLimits scalarReductionRestrictionColimits

variable (l : ℕ) [Fact l.Prime] (E : FieldStage.{u} l) (n : ℕ) {U V : Scheme.{u}} (g : U ⟶ V)

/-- Derived direct image carries the regular-quotient Koszul boundary at `K` to the Koszul
boundary at `Rg_* K`. -/
theorem regularQuotientBoundary_directImage
    (N : DerivedCategory (scalarReductionSource.{u, u} l E.carrier U)) :
    (regularQuotientBoundary l E n V).app
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).obj N) =
      (scalarReductionDerivedRestriction.{u, u} l E.carrier V n).map
          ((PurCompactSupport.properComparison
            (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g).app N) ≫
        (proEtaleRingRestrictionDerivedDirectImage g
          ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring U)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map U)
          ((PurCompactSupport.completed l E.carrier).pull g)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).pull g)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).square g)).hom.app
          _ ≫
        (proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).map
            ((regularQuotientBoundary l E n U).app N) ≫
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).commShiftIso (1 : ℤ)).hom.app N := by
  sorry

end WeilConjectures.ExceptionalIntegralScalar
