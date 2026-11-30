/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.TensorShiftAssoc
public import WeilConjectures.EtaleCohomology.Purity.Smooth.Basic

/-!
# The twist reassociation and the additivity of twist-and-shifts

Write `U(m) = Λ_X(m)[2m]` for the twist-and-shift of the constant complex. The twist
reassociation `r_m(W) : W(m)[2m] ≅ W ⊗ U(m)` (`AlgebraicGeometry.Etale.twistShiftObjIso`) is
compatible with the additivity `(W(m)[2m])(n)[2n] ≅ W(m + n)[2(m + n)]`
(`AlgebraicGeometry.Etale.twistShiftTwistShiftIso`): the isomorphism
`(W(m)[2m])(n)[2n] ≅ W ⊗ U(m + n)` obtained from the additivity is the one obtained by pulling
`W` out one twist at a time, followed by `U(m) ⊗ U(n) ≅ U(m)(n)[2n] ≅ U(m + n)` on the second
factor.

The statement is deduced from a lemma about an arbitrary monoidal category `D` with a shift by
`ℤ` such that the tensor product commutes with the shifts in both variables, and the associator
commutes with the shifts in the second and third variables
(`CategoryTheory.MonoidalCategory.tensorShiftTensorShiftIso_hom_comp_tensorShiftLeftUnitorIso_hom`).

## Main statements

- `AlgebraicGeometry.Etale.twistShiftTwistShiftIso_hom_comp_twistShiftObjIso_hom`
-/

@[expose] public section

universe u

open CategoryTheory Category Limits MonoidalCategory

namespace AlgebraicGeometry.Etale

variable (Λ : Type (u + 1)) [CommRing Λ] [HasTateTwist Λ] (X : Scheme.{u})
  [HasInvertibleExponent Λ X]

/- The braidings on `ModuleCat Λ` and on étale sheaves are chosen as in the construction of
`AlgebraicGeometry.Etale.derivedTensor`, so that the monoidal structure found on the derived
category is syntactically the one of `derivedTensor`; otherwise the kernel has to unfold the
monoidal structure of the derived category to compare the two. -/
attribute [local instance 10000] SymmetricCategory.toBraidedCategory in
attribute [local instance 20000] Etale.sheafBraidedCategory in
/-- The twist reassociation `r_m(W) : W(m)[2m] ≅ W ⊗ Λ_X(m)[2m]` is compatible with the
additivity of twist-and-shifts: with `U(m) = Λ_X(m)[2m]`, the composite
`(W(m)[2m])(n)[2n] ≅ W(m + n)[2(m + n)] ≅ W ⊗ U(m + n)` is
```
(W(m)[2m])(n)[2n] ──r_m(W)(n)[2n]──▶ (W ⊗ U(m))(n)[2n] ──r_n──▶ (W ⊗ U(m)) ⊗ U(n)
  ──α──▶ W ⊗ (U(m) ⊗ U(n)) ──W ⊗ r_n(U(m))⁻¹──▶ W ⊗ U(m)(n)[2n] ──W ⊗ add──▶ W ⊗ U(m + n).
```
-/
theorem twistShiftTwistShiftIso_hom_comp_twistShiftObjIso_hom (m n : ℤ)
    (W : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (twistShiftTwistShiftIso Λ X m n W).hom ≫ (twistShiftObjIso Λ X (m + n) W).hom =
      (twistShift Λ X n).map (twistShiftObjIso Λ X m W).hom ≫
        (twistShiftObjIso Λ X n (((derivedTensor (ModuleCat.{u + 1} Λ) X).obj W).obj
          ((twistShift Λ X m).obj (constantComplex Λ X)))).hom ≫
        (derivedTensorAssociator _ X W _ _).hom ≫
        ((derivedTensor (ModuleCat.{u + 1} Λ) X).obj W).map
          ((twistShiftObjIso Λ X n ((twistShift Λ X m).obj (constantComplex Λ X))).inv ≫
            (twistShiftTwistShiftIso Λ X m n (constantComplex Λ X)).hom) :=
  tensorShiftTensorShiftIso_hom_comp_tensorShiftLeftUnitorIso_hom W (tateObject Λ X m)
    (tateObject Λ X n) _ (HasTateTwist.twistObjectAddIso X m n) (by ring)

end AlgebraicGeometry.Etale
