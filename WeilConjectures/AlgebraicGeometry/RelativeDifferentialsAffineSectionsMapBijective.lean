/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.RelativeDifferentialsAffineSectionsMap
import WeilConjectures.AlgebraicGeometry.Modules.Differentials
import WeilConjectures.AlgebraicGeometry.RelativeDifferentialsAffineSectionsMapInjective
import WeilConjectures.AlgebraicGeometry.RelativeDifferentialsAffineSectionsMapSurjective

/-! # Bijectivity of the affine comparison map for relative differentials

## References

* [Stacks, Tag 01UT]
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- A linear map compatible with the universal derivation is the affine comparison
isomorphism. -/
theorem relativeDifferentials_affine_sections_map_bijective (f : X ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val)
    (e : CommRingCat.KaehlerDifferential (f.appLE V.val U.val hUV) →ₗ[Γ(X, U.val)]
      Γ(f.relativeDifferentials, U.val))
    (he : ∀ a : Γ(X, U.val), e (CommRingCat.KaehlerDifferential.d a) =
      f.relativeDifferentialsDerivation.d (X := op U.val) a) :
    Function.Bijective e := by
  exact ⟨relativeDifferentials_affine_sections_map_injective f U V hUV e he,
    relativeDifferentials_affine_sections_map_surjective f U V hUV e he⟩

end AlgebraicGeometry
