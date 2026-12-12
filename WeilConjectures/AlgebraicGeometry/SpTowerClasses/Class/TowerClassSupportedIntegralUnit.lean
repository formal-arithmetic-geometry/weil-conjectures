/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonal
public import WeilConjectures.AlgebraicGeometry.Cartier.CartierIntegralSourceUnit

/-! # The supported integral unit of the diagonal

The supported integral unit used for canonical tower classes is the pro-etale direct-image
map of the constant sheaf `ℤ` along the diagonal immersion.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.supportedIntegralUnit_eq`: the supported
  integral unit of the diagonal is the direct-image map of the constant sheaf `ℤ`.
-/

@[expose] public noncomputable section
set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

/-- The supported integral unit of the diagonal is the direct-image map of the constant
sheaf `ℤ` along the diagonal immersion. -/
theorem supportedIntegralUnit_eq (S : Scheme.{u}) :
    supportedIntegralUnit S =
      Scheme.proEtaleConstantDirectImageMap (diagonalImmersion S) AddCommGrpCat.{u + 1}
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) :=
  ProEtale.supportedIntegralUnit_comparison (diagonalImmersion S)

end AlgebraicGeometry.ProEtale.SpTowerClasses
