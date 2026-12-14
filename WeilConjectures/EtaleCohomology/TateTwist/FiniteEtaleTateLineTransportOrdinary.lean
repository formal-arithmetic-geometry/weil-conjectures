/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineTwistTransportOrdinary

/-!
# The pullback of the Tate object through the cached derived pullback

The identification `Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum, read through
`Λ(1) ≅ μₙ ⊗ Λ`, written with the cached derived pullback
`AlgebraicGeometry.Etale.ordinaryFinitePullback` and the cached single-degree comparison
`AlgebraicGeometry.Etale.ordinaryFiniteSinglePullbackIso`
(`AlgebraicGeometry.Etale.ordinaryFinitePullback_map_tateObjectOneIso_inv_comp`).

## Implementation notes

The statements of this file are elaborated with the instances recorded in
`AlgebraicGeometry.Etale.DerivedCategoryModule`, so that the single-degree embeddings they
mention agree with those of the cached constructions; this keeps the kernel checks small.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

-- Match the category-instance proofs captured in the recorded derived module category.
attribute [local instance 100000] DerivedCategoryModule.hasSheafify
  DerivedCategoryModule.isGrothendieckAbelian

variable (Λ : Type (u + 1)) [CommRing Λ] [NeZero (ringChar Λ)]

/-- The identification `Lf^* Λ_Y(1) ≅ Λ_X(1)` of the Tate twist datum, read through
`Λ(1) ≅ μₙ ⊗ Λ`, is the line comparison
`AlgebraicGeometry.Etale.finiteEtaleTateLineTwistTransport` placed in degree zero, written with
the cached derived pullback. -/
theorem ordinaryFinitePullback_map_tateObjectOneIso_inv_comp [Finite Λ]
    {X Y : Scheme.{u}} [HasInvertibleExponent Λ X] [HasInvertibleExponent Λ Y] (f : X ⟶ Y)
    (hY : IsUnit ((ringChar Λ : ℕ) : Γ(Y, ⊤))) :
    (ordinaryFinitePullback Λ f).map
        (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv ≫
      (leftDerivedUpperStarTateObjectIso f 1).hom =
    (ordinaryFiniteSinglePullbackIso Λ f).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((finiteEtaleTateLineTwistTransport Λ).line f hY).hom ≫
      (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).inv := by
  have := isIso_upperStarTateSheafToTateSheaf_of_isUnit Λ f hY
  exact leftDerivedUpperStar_map_tateObjectOneIso_inv_comp_ordinary Λ f

end AlgebraicGeometry.Etale
