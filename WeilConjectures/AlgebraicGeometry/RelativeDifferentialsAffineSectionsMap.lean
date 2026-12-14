/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.Modules.Differentials

/-! # The affine comparison map for relative differentials

## References

* [Stacks, Tag 01UT]
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

/-- The universal derivation gives a linear map from affine Kähler differentials to
sections of relative differentials. -/
theorem relativeDifferentials_affine_sections_map (f : X ⟶ S)
    (U : X.affineOpens) (V : S.affineOpens) (hUV : U.val ≤ f ⁻¹ᵁ V.val) :
    ∃ e : CommRingCat.KaehlerDifferential (f.appLE V.val U.val hUV) →ₗ[Γ(X, U.val)]
        Γ(f.relativeDifferentials, U.val),
      ∀ a : Γ(X, U.val), e (CommRingCat.KaehlerDifferential.d a) =
        f.relativeDifferentialsDerivation.d (X := op U.val) a := by
  let D : (f.relativeDifferentials.val.obj (op U.val)).Derivation
      (f.appLE V.val U.val hUV) :=
    ModuleCat.Derivation.mk
      (fun a ↦ f.relativeDifferentialsDerivation.d (X := op U.val) a)
      (fun a b ↦ map_add _ a b)
      (fun a b ↦ f.relativeDifferentialsDerivation.d_mul a b)
      (fun a ↦ by
        rw [Scheme.Hom.appLE_eq_pullbackPresheafToPresheaf_app]
        exact PresheafOfModulesOfCommRing.Derivation'.d_app _ _)
  exact ⟨D.desc.hom, fun a ↦ D.desc_d a⟩

end AlgebraicGeometry
