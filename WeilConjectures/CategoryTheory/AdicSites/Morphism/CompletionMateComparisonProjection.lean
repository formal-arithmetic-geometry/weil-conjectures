/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison

/-!
# The finite projection formula for perfect quotients

Source: Stacks Project, Tags 0B56 and 0944.

## Main statements

- `Morphism.finiteProjection_isIso`: when every quotient `A/I^(n+1)` is perfect, the finite
  projection map `(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` is an isomorphism.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.AdicSites
attribute [local irreducible] HasDerivedCategory.standard constantSheaf
  SheafOfModules.monoidalCategory SheafOfModules.symmetricCategory
  CochainComplex.IsAcyclicTensorKFlat CochainComplex.IsKFlatIndependentCoefficients

attribute [local irreducible] ConstantCompletion.quotientPresentation
  ConstantCompletion.strictLimit ConstantCompletion.derivedExtension ConstantCompletion.derivedPull
  ConstantCompletion.pull

/-- With perfect quotient coefficients, the finite projection map
`(Rf_* K) ⊗ A/I^(n+1) → Rf_*(K ⊗ A/I^(n+1))` is an isomorphism.
Source: Stacks 0B56, 0944. -/
theorem Morphism.finiteProjection_isIso {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] (I : Ideal A) (hperfect : PerfectQuotients A I) (n : ℕ)
    (K : U.derived A) : IsIso (f.finiteProjection A I n K) := by
  sorry

end CategoryTheory.AdicSites
