/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.Modules.Differentials
import WeilConjectures.AlgebraicGeometry.RelativeDifferentialsAffineSectionsMap
import WeilConjectures.AlgebraicGeometry.RelativeDifferentialsAffineSectionsMapBijective

/-!
# Differential sections on an affine chart

## References

* [Stacks, Tag 01UT]
* [Stacks, Tag 08S2]
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- On an affine chart, differential sections are the ring's Kähler differentials,
compatibly with the universal derivation. -/
theorem relativeDifferentials_affine_sections (f : X ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    ∃ e : CommRingCat.KaehlerDifferential (f.appLE V.val U.val hUV) ≃ₗ[Γ(X, U.val)]
        Γ(f.relativeDifferentials, U.val),
      ∀ a : Γ(X, U.val), e (CommRingCat.KaehlerDifferential.d a) =
        f.relativeDifferentialsDerivation.d (X := op U.val) a := by
  obtain ⟨e, he⟩ := relativeDifferentials_affine_sections_map f U V hUV
  exact ⟨LinearEquiv.ofBijective e
    (relativeDifferentials_affine_sections_map_bijective f U V hUV e he), he⟩

end AlgebraicGeometry
