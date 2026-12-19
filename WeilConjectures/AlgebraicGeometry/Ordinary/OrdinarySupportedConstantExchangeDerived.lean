/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Ordinary.OrdinarySupportedConstantExchangeCached

/-!
# The abelian closed exchange on the constant sheaf is the derived proper exchange

Let `w : D' ⟶ D`, `i' : D' ⟶ T'`, `i : D ⟶ T`, `v : T' ⟶ T` be a pullback square with `i` a
closed immersion. The abelian base change map `v^* i_* Λ_D ⟶ i'_* Λ_{D'}` on the constant sheaf
(`AlgebraicGeometry.Etale.supportedConstantExchange`), placed in degree zero, is the derived
proper base change isomorphism `Lv^* R i_* ≅ R i'_* Lw^*` on the constant complex.

## Main statements

- `AlgebraicGeometry.Etale.properExchange_inv_app_comp_supportedConstantExchange`
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

/- The statement is elaborated with the instances cached in `DerivedCategoryModule`, as are the
ordinary finite derived functors, so that the kernel does not compare instances which differ
only inside proofs. -/
attribute [local instance 100000] DerivedCategoryModule.hasSheafify
  DerivedCategoryModule.isGrothendieckAbelian

/-- The abelian base change map on the constant sheaf of a closed immersion, placed in degree
zero, is the derived proper base change isomorphism on the constant complex, through the
single-degree comparisons of `R i_*`, `R i'_*` and `Lv^*`. -/
theorem properExchange_inv_app_comp_supportedConstantExchange (A : Type (u + 1)) [CommRing A]
    [Finite A] {D D' T T' : Scheme.{u}} {i : D ⟶ T} {i' : D' ⟶ T'} {v : T' ⟶ T} {w : D' ⟶ D}
    [IsClosedImmersion i] [IsClosedImmersion i'] (sq : IsPullback w i' i v) :
    (ordinaryFinitePushforward A i').map (ordinaryFiniteUnitPullback A w).inv ≫
        (SfP1Transport.properExchange A sq).inv.app (ordinaryFiniteUnit A D) ≫
        (ordinaryFinitePullback A v).map
          ((lowerStar (ModuleCat.{u + 1} A) i).singleFunctorCompRightDerivedFunctorIso.hom.app
            (ordinaryFiniteConstant A D)) ≫
        (ordinaryFiniteSinglePullbackIso A v).hom.app _ ≫
        (DerivedCategory.singleFunctor _ 0).map
          (supportedConstantExchange A i i' v w sq.toCommSq) =
      (lowerStar (ModuleCat.{u + 1} A) i').singleFunctorCompRightDerivedFunctorIso.hom.app
        (ordinaryFiniteConstant A D') :=
  properExchange_inv_app_comp_supportedConstantExchange_cached A sq

end AlgebraicGeometry.Etale
