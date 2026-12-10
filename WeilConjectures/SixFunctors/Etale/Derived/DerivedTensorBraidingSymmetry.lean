/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.Braided
public import WeilConjectures.CategoryTheory.Monoidal.Instances.DerivedCategoryBraided
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.RelativeMap

/-!
# The symmetry of the derived tensor product as a braiding

For a finite ring `Λ` and a scheme `X`, the inverse of the symmetry
`AlgebraicGeometry.Etale.derivedTensorBraiding` of the derived tensor product on `D(X_ét, Λ)` is
the braiding `DerivedCategory.braidedCategory'` in the other order
(`AlgebraicGeometry.Etale.derivedTensorBraiding_inv_app_app`).

## Implementation details

The statement uses the braiding `DerivedCategory.braidedCategory'` found from the braiding of
`ModuleCat Λ`, as in the trace formula on the point, whereas
`AlgebraicGeometry.Etale.derivedTensorBraiding` is defined for a general symmetric coefficient
category. Checking that they agree is comparatively expensive for the kernel, so the lemma is
kept in a file of its own.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

namespace AlgebraicGeometry.Etale

attribute [local instance] _root_.DerivedCategory.braidedCategory'

attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  CategoryTheory.Sheaf.instHasColimitsOfShape CategoryTheory.Limits.hasExactColimitsOfShape_int
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable {Λ : Type (u + 1)} [CommRing Λ] (X : Scheme.{u})

/-- The inverse of the symmetry `K ⊗ᴸ M ≅ M ⊗ᴸ K` of the derived tensor product is the braiding
`β_ M K`. -/
lemma derivedTensorBraiding_inv_app_app
    (Y Z : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    ((derivedTensorBraiding (ModuleCat.{u + 1} Λ) X).inv.app Y).app Z = (β_ Z Y).hom :=
  Iso.inv_ext ((_root_.DerivedCategory.symmetricCategory _).symmetry Y Z)

end AlgebraicGeometry.Etale
