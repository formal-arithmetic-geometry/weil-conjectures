/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparisonFinite
import all WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison

/-!
# The finite projection formula for perfect quotients

Source: Stacks Project, Tags 0B56 and 0944.

## Main definitions

- `Morphism.finiteTensorProjection`: the projection map
  `(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` with the original coefficients `A`, the mate
  of the canonical isomorphism between inverse image and derived tensor with `A/I^(n+1)`.

## Main statements

- `Morphism.finiteRestriction_map_finiteProjection`: after restriction of scalars to `A`, the
  finite projection map is the projection map `Morphism.finiteTensorProjection`.
- `Morphism.finiteTensorProjection_isIso`: when every quotient `A/I^(n+1)` is perfect, the
  projection map with coefficients `A` is an isomorphism.
- `Morphism.finiteProjection_isIso`: when every quotient `A/I^(n+1)` is perfect, the finite
  projection map `(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` is an isomorphism.

## Implementation details

Restriction of scalars along `A → A/I^(n+1)` is conservative, so `finiteProjection_isIso`
follows from the identification of the restricted finite projection map with the mate
`Morphism.finiteTensorProjection`, obtained by pasting the mates of the finite
reduction/inverse-image and finite restriction/inverse-image comparisons.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory CategoryTheory.Limits Opposite TwoSquare

namespace CategoryTheory.AdicSites
attribute [local irreducible] HasDerivedCategory.standard constantSheaf
  SheafOfModules.monoidalCategory SheafOfModules.symmetricCategory
  CochainComplex.IsAcyclicTensorKFlat CochainComplex.IsKFlatIndependentCoefficients

attribute [local irreducible] ConstantCompletion.quotientPresentation
  ConstantCompletion.strictLimit ConstantCompletion.derivedExtension ConstantCompletion.derivedPull
  ConstantCompletion.pull

/-- Derived restriction of scalars along `A → A/I^(n+1)` reflects isomorphisms. -/
instance Site.finiteRestriction_reflectsIsomorphisms (T : Site.{u}) (A : Type u)
    [CommRing A] (I : Ideal A) (n : ℕ) : (T.finiteRestriction A I n).ReflectsIsomorphisms :=
  siteDerivedRestrictScalars_reflectsIsomorphisms _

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

/-- After restriction of scalars to `A`, the finite projection map is the projection map with
coefficients `A`, up to the finite restriction/direct-image comparison. -/
theorem Morphism.finiteRestriction_map_finiteProjection {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) (K : U.derived A) :
    (V.finiteRestriction A I n).map (f.finiteProjection A I n K) ≫
        (f.finiteRestrictionPushIso A I n).inv.app ((U.finiteReduction A I n).obj K) =
      (f.finiteTensorProjection A I n).app K := by
  rw [Morphism.finiteTensorProjection, mateEquiv_vcomp,
    ← f.finiteRestrictionPushIso_inv_eq_mate A I n]
  simp [TwoSquare.vComp, Morphism.finiteProjection, Adjunction.homEquiv_unit, mateEquiv_apply]

/-- With perfect quotient coefficients, the projection map
`(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` with coefficients `A` is an isomorphism. -/
theorem Morphism.finiteTensorProjection_isIso {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (hperfect : PerfectQuotients A I) (n : ℕ)
    (K : U.derived A) : IsIso ((f.finiteTensorProjection A I n).app K) := by
  sorry

/-- With perfect quotient coefficients, the finite projection map
`(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` is an isomorphism.
Source: Stacks 0B56, 0944. -/
theorem Morphism.finiteProjection_isIso {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (hperfect : PerfectQuotients A I) (n : ℕ)
    (K : U.derived A) : IsIso (f.finiteProjection A I n K) := by
  have := f.finiteTensorProjection_isIso A I hperfect n K
  rw [← f.finiteRestriction_map_finiteProjection A I n K] at this
  have := IsIso.of_isIso_comp_right ((V.finiteRestriction A I n).map
    (f.finiteProjection A I n K)) ((f.finiteRestrictionPushIso A I n).inv.app _)
  exact isIso_of_reflects_iso _ (V.finiteRestriction A I n)

end CategoryTheory.AdicSites
