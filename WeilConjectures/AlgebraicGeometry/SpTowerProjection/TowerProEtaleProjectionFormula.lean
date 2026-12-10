/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ProjectionFormula
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginFiniteTorComparison

/-!
# The pro-étale projection formula on realizations of étale constructible complexes

For a proper morphism `f` and a finite coefficient ring, the pro-étale projection map
`Rf_* M ⊗ᴸ L ⟶ Rf_*(M ⊗ᴸ Lf^* L)` is invertible at the pro-étale realizations of étale
constructible complexes of finite Tor dimension.

## Main statements

* `AlgebraicGeometry.ProEtale.isIso_rightDerivedLowerStarProjectionMap_of_constructibleFiniteTor`
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale

open Scheme

/-- **The pro-étale projection formula for a proper morphism at finite coefficients**, at the
pro-étale realizations of étale constructible complexes of finite Tor dimension. -/
theorem isIso_rightDerivedLowerStarProjectionMap_of_constructibleFiniteTor (Λ : Type (u + 1))
    [CommRing Λ] [Finite Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {K₀ : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    {L₀ : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (hK₀ : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K₀)
    (hL₀ : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y L₀) :
    IsIso (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} Λ) f).app
      ((comparisonUpperStar (ModuleCat.{u + 1} Λ) X).leftDerivedFunctor.obj K₀)).app
        ((comparisonUpperStar (ModuleCat.{u + 1} Λ) Y).leftDerivedFunctor.obj L₀)) := by
  obtain ⟨a, b, hLt⟩ := hL₀.2
  have hML := Etale.plus_derivedTensor_leftDerivedUpperStar (A := ModuleCat.{u + 1} Λ) f
    hK₀.1.1 hLt
  have := Etale.isIso_rightDerivedLowerStarProjectionMap_of_finite Λ f
  exact isIso_rightDerivedLowerStarProjectionMap_app_app_leftDerived _ f K₀ L₀ hK₀.1.1.1 hML


attribute [local instance 2000] CommRing.toRing in
/-- The pro-étale projection formula of
`isIso_rightDerivedLowerStarProjectionMap_of_constructibleFiniteTor` for the coefficients
`ULift Λ` of a finite ring `Λ : Type u`. -/
theorem isIso_rightDerivedLowerStarProjectionMap_of_constructibleFiniteTor_ulift (Λ : Type u)
    [CommRing Λ]
    [Finite Λ] {X Y : Scheme.{u}} (f : X ⟶ Y) [IsProper f]
    {K₀ : _root_.DerivedCategory
      (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} Λ)))}
    {L₀ : _root_.DerivedCategory
      (Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1} Λ)))}
    (hK₀ : Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1} Λ)) X K₀)
    (hL₀ : Etale.DerivedCategory.constructibleFiniteTor
      (ModuleCat.{u + 1} (ULift.{u + 1} Λ)) Y L₀) :
    IsIso (((rightDerivedLowerStarProjectionMap (ModuleCat.{u + 1} (ULift.{u + 1} Λ)) f).app
      ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} Λ)) X).leftDerivedFunctor.obj
        K₀)).app
        ((comparisonUpperStar (ModuleCat.{u + 1} (ULift.{u + 1} Λ)) Y).leftDerivedFunctor.obj
          L₀)) :=
  isIso_rightDerivedLowerStarProjectionMap_of_constructibleFiniteTor (ULift.{u + 1} Λ) f hK₀ hL₀

end AlgebraicGeometry.ProEtale
