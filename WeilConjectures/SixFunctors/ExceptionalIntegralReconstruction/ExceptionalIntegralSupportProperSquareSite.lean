/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalDerivedSiteRealization
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportProperSquareCube
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalDerivedSiteRealization

/-!
# The representative square of the derived site inverse realization

The derived site inverse realization `integralExceptionalSiteDerivedInverse` is a representative
square for the ordinary site inverse realization `integralExceptionalSiteInverse`.

## Implementation details

The kernel check of this statement compares the selected isomorphism with the predicate of its
`ExistsUnique` statement, which is expensive; it is therefore isolated in this file.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry SheafOfModules
namespace WeilConjectures

attribute [local instance 5000] AlgebraicGeometry.strictEtaleSystemDerived
  AlgebraicGeometry.strictEtaleLevelDerived

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] (W : Scheme.{u})
  (P : StrictEtaleEvaluation W (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E))
  (B : IntegralExceptionalComparison l E W P)

/-- `integralExceptionalSiteDerivedInverse` is the representative square of
`integralExceptionalSiteInverse`. -/
theorem integralExceptionalSiteDerivedInverse_isRepresentativeSquare (n : ℕ) :
    ExceptionalIntegralReconstruction.IsRepresentativeSquare (B.derived.level n).inverseFactors
      (integralExceptionalProRealization l E W n).mapDerivedCategoryFactors
      (integralExceptionalEtaleRealization l E W n).mapDerivedCategoryFactors
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) W).mapDerivedCategoryFactors
      (integralExceptionalSiteInverse l E W P B n).hom
      (integralExceptionalSiteDerivedInverse l E W P B n).hom :=
  (integralExceptionalSiteDerivedInverse_existsUnique l E W P B n).choose_spec.1

end WeilConjectures
