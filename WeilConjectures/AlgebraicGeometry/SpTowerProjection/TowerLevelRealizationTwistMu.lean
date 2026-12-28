/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTwistComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationRepresentativesTensor
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleShiftTensorQ
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistNotation

/-!
# The comparison `μ` of the localization on realization representatives

On a pair of realization representatives `(X[0]⟦2⟧, P)`, the comparison
`μ : Q(X[0]⟦2⟧) ⊗ᴸ Q P ⟶ Q(X[0]⟦2⟧ ⊗ P)` (`DerivedCategory.singleShiftμ`) is the inverse of
`AlgebraicGeometry.ProEtale.realizationRepresentativesTensorIso`
(`AlgebraicGeometry.ProEtale.singleShiftμ_eq_realizationRepresentativesTensorIso_inv_app`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [-instance] ConstantScalarRestriction.fixedAbelian
  ConstantScalarRestriction.fixedPreadditive ConstantScalarRestriction.fixedZeroMorphisms
  ConstantScalarRestriction.fixedMonoidal ConstantScalarRestriction.fixedSymmetric
  ConstantScalarRestriction.fixedClosed ConstantScalarRestriction.fixedTensorAdditive
  ConstantScalarRestriction.fixedGrothendieck ConstantScalarRestriction.fixedSmallColimits
  ConstantScalarRestriction.fixedFlatResolutions

namespace AlgebraicGeometry.ProEtale

open Scheme

open scoped AlgebraicGeometry.ProEtale.RealizationTwist

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

attribute [local instance] DerivedCategory.braidedCategory'

/-- The comparison `μ` of the localization at `(X[0]⟦2⟧, P)` is the inverse of
`realizationRepresentativesTensorIso`. -/
theorem singleShiftμ_eq_realizationRepresentativesTensorIso_inv_app
    (X : Sheaf (ProEt.topology T) 𝐌) (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ)
    (hS : realizationRepresentatives T A (CochainComplex.singleShift X 2))
    (hP : realizationRepresentatives T A P) :
    DerivedCategory.singleShiftμ X P 2 =
      (realizationRepresentativesTensorIso T A).inv.app
        (⟨CochainComplex.singleShift X 2, hS⟩, ⟨P, hP⟩) := by
  exact rfl

end AlgebraicGeometry.ProEtale
