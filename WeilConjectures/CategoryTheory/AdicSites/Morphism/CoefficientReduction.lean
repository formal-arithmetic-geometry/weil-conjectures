/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CoefficientTensor
public import WeilConjectures.FromJoel.Algebra.Homology.BifunctorSingle

/-!
# Derived reduction by tensoring with a K-flat resolution

Source: Stacks Project, Tags 06YY and 0657.

Let `T` be a site and `N` a K-flat complex of `A`-module sheaves with a quasi-isomorphism
`N → A/I^(n+1)`. Tensoring with `N` preserves quasi-isomorphisms, so it descends to the
derived category, and the result is canonically isomorphic to the derived reduction
`K ↦ K ⊗^L_A A/I^(n+1)` given by derived scalar extension to `A/I^(n+1)` followed by
restriction of scalars. On K-flat complexes the isomorphism is the explicit composite of the
augmentation, the single-complex identification and `M ⊗ A/I^(n+1) ≅ res(change M)`.

## Main definitions

- `Site.moduleReduction`: scalar extension to `A/I^(n+1)` followed by restriction.
- `Site.tensorQuotientIso`: `M ⊗ A/I^(n+1) ≅ res(change M)`.
- `Site.coefficientReduction`: the derived functor of tensoring with `N`.
- `Site.coefficientReductionIso`: its identification with derived reduction.
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.AdicSites

variable (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ)

/-- Scalar extension of `A`-module sheaves to `A/I^(n+1)`, followed by restriction. -/
abbrev Site.moduleReduction : T.modules A ⥤ T.modules A :=
  ConstantCompletion.change (ConstantCompletion.quotient T.topology A I n) ⋙
    ConstantCompletion.res (ConstantCompletion.quotient T.topology A I n)

/-- The canonical isomorphism `M ⊗ A/I^(n+1) ≅ res(change M)`, sending `m ⊗ b` to `b(1 ⊗ m)`. -/
def Site.tensorQuotientIso :
    (T.tensor A).flip.obj (T.quotientModule A I n) ≅ T.moduleReduction A I n :=
  sorry

/-- On K-flat complexes, derived scalar extension to `A/I^(n+1)` is computed by scalar
extension. -/
def Site.extendComparisonIso (X : CochainComplex (T.modules A) ℤ)
    (hX : X.IsKFlatIndependentCoefficients) :
    (T.finiteReduction A I n).obj (DerivedCategory.Q.obj X) ≅
      DerivedCategory.Q.obj (((ConstantCompletion.change
        (ConstantCompletion.quotient T.topology A I n)).mapHomologicalComplex (.up ℤ)).obj X) :=
  haveI : IsIso ((ConstantCompletion.extendComparison
      (ConstantCompletion.quotient T.topology A I n)).app X) := by
    sorry
  asIso ((ConstantCompletion.extendComparison
    (ConstantCompletion.quotient T.topology A I n)).app X)

/-- The derived functor of tensoring with a K-flat complex `N`. -/
def Site.coefficientReduction (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients) : T.derived A ⥤ T.derived A :=
  sorry

/-- The derived functor of tensoring with `N` is computed on every complex by the total
tensor product with `N`. -/
def Site.coefficientReductionFactors (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients) :
    DerivedCategory.Q ⋙ T.coefficientReduction A N hN ≅
      (T.tensor A).map₂CochainComplex.flip.obj N ⋙ DerivedCategory.Q :=
  sorry

/-- Tensoring with a K-flat resolution `N` of `A/I^(n+1)` computes the derived reduction. -/
def Site.coefficientReductionIso (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n))
    [QuasiIso a] :
    T.coefficientReduction A N hN ≅ T.finiteReduction A I n ⋙ T.finiteRestriction A I n :=
  sorry

/-- On a K-flat complex `X`, the identification of `Site.coefficientReductionIso` is the
augmentation `X ⊗ N → X ⊗ A/I^(n+1)` followed by `X ⊗ A/I^(n+1) ≅ res(change X)` and the
computation of derived scalar extension on K-flat complexes. -/
theorem Site.coefficientReductionIso_hom_app (N : CochainComplex (T.modules A) ℤ)
    (hN : N.IsKFlatIndependentCoefficients)
    (a : N ⟶ (HomologicalComplex.single _ (.up ℤ) 0).obj (T.quotientModule A I n))
    [QuasiIso a] (X : CochainComplex (T.modules A) ℤ)
    (hX : X.IsKFlatIndependentCoefficients) :
    (T.coefficientReductionIso A I n N hN a).hom.app (DerivedCategory.Q.obj X) =
      (T.coefficientReductionFactors A N hN).hom.app X ≫
        DerivedCategory.Q.map (((T.tensor A).map₂CochainComplex.obj X).map a) ≫
        DerivedCategory.Q.map
          (CochainComplex.mapBifunctorSingle₂Iso (T.tensor A) _ X).hom ≫
        DerivedCategory.Q.map
          ((NatIso.mapHomologicalComplex (T.tensorQuotientIso A I n) (.up ℤ)).hom.app X) ≫
        (ConstantCompletion.resFactors (ConstantCompletion.quotient T.topology A I n)).hom.app
          (((ConstantCompletion.change (ConstantCompletion.quotient T.topology A I n)
            ).mapHomologicalComplex (.up ℤ)).obj X) ≫
        (T.finiteRestriction A I n).map (T.extendComparisonIso A I n X hX).inv := by
  sorry

end CategoryTheory.AdicSites
