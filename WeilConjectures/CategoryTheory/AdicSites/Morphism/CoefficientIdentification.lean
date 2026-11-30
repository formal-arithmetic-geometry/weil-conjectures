/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientMate
public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientReduction
public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import all WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison

/-!
# The finite projection map as a projection map in the coefficient variable

Source: Stacks Project, Tags 0B56 and 0944.

The projection map `(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` with coefficients `A` is the
mate, under `f^* ⊣ Rf_*`, of the canonical comparison between inverse image and derived
reduction. Let `J` be a K-injective complex and `N` a K-flat complex on `V` with a
quasi-isomorphism `N → A/I^(n+1)`. Derived reduction is computed by tensoring with `N` on
every complex, compatibly with inverse image, so the projection map at `J` is identified with
the projection map `Morphism.coefficientMate` of `N`.

## Main definitions

- `Morphism.finiteTensorProjection`: the projection map with the original coefficients `A`.

## Main statements

- `Morphism.finiteTensorProjection_isIso_of_coefficientMate`: if the coefficient-variable
  projection map is invertible at `N`, the projection map with coefficients `A` is invertible
  at `J`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory CategoryTheory.Limits TwoSquare

namespace CategoryTheory.AdicSites

/-- The projection map `(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` with coefficients `A`:
the mate, under the derived adjunction `f^* ⊣ Rf_*`, of the canonical isomorphism
`f^*(M ⊗ A/I^(n+1)) ≅ (f^* M) ⊗ A/I^(n+1)`. -/
def Morphism.finiteTensorProjection {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    TwoSquare (f.push A) (U.finiteReduction A I n ⋙ U.finiteRestriction A I n)
      (V.finiteReduction A I n ⋙ V.finiteRestriction A I n) (f.push A) :=
  mateEquiv (f.adj A) (f.adj A)
    (TwoSquare.mk _ _ _ _ (f.finitePullIso A I n).inv ≫ₕ
      TwoSquare.mk _ _ _ _ (f.finiteRestrictionPullIso A I n).hom)

/-- If the coefficient-variable projection map of a K-flat resolution `N` of `A/I^(n+1)` is
invertible, the projection map with coefficients `A` is invertible at a K-injective `J`. -/
theorem Morphism.finiteTensorProjection_isIso_of_coefficientMate {V U : Site.{u}}
    (f : Morphism V U) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)
    (J : CochainComplex (U.modules A) ℤ) [J.IsKInjective]
    (N : CochainComplex (V.modules A) ℤ) (hN : N.IsKFlatIndependentCoefficients)
    (hN' : CochainComplex.IsKFlatIndependentCoefficients
      (((f.modulePull A).mapHomologicalComplex (.up ℤ)).obj N))
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (V.quotientModule A I n))
    [QuasiIso a]
    (h : IsIso ((f.coefficientMate A J).app ((HomotopyCategory.quotient _ _).obj N))) :
    IsIso ((f.finiteTensorProjection A I n).app (DerivedCategory.Q.obj J)) := by
  sorry

end CategoryTheory.AdicSites
