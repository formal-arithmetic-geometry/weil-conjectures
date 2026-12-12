/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.SelfTorAffineSection
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import WeilConjectures.AlgebraicGeometry.SelfTorAffineChartSections
import WeilConjectures.AlgebraicGeometry.LocallyQuasicoherentAffinePullbackSections

/-! # Affine sections of the chart model after tensor pullback

## References

* [Stacks, Tag 01I9]
* [Stacks, Tag 01I7]
* [Stacks, Tag 0096]
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory Opposite
open scoped TensorProduct
namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

/-- Tensor extension of an arbitrary affine module computes the chart model sections. -/
theorem exists_selfTor_affine_tensor_sections
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsAffineHom i]
    (U : Y.affineOpens) (M : ModuleCat.{u} (Γ(Y, U.val) : Type u)) :
    letI : Algebra Γ(Y, U.val) Γ(Z, i ⁻¹ᵁ U.val) := (i.app U.val).hom.toAlgebra
    let T := tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom ⋙
      Scheme.Modules.pushforward U.val.ι ⋙ Scheme.Modules.tensorPullback i
    ∃ e : (Γ(Z, i ⁻¹ᵁ U.val) ⊗[Γ(Y, U.val)] M) ≃ₗ[Γ(Z, i ⁻¹ᵁ U.val)]
        (T.obj M).val.obj (op (i ⁻¹ᵁ U.val)),
      ∀ (b : Γ(Z, i ⁻¹ᵁ U.val)) (m : M),
        e (b ⊗ₜ[Γ(Y, U.val)] m) = b • selfTorAffineSection i U M m := by
  classical
  dsimp only
  let : Algebra Γ(Y, U.val) Γ(Z, i ⁻¹ᵁ U.val) := (i.app U.val).hom.toAlgebra
  let L := (tilde.functor Γ(Y, U.val)).obj M
  let C := (Scheme.Modules.pushforward U.val.ι).obj
    ((Scheme.Modules.restrictFunctor U.property.isoSpec.hom).obj L)
  obtain ⟨e₀, hC, he₀⟩ := exists_selfTor_affine_chart_sections U M
  obtain ⟨e₁, he₁⟩ := exists_locallyQuasicoherent_affine_pullback_sections i U C hC
  let e := TensorProduct.AlgebraTensorModule.congr
    (LinearEquiv.refl Γ(Z, i ⁻¹ᵁ U.val) Γ(Z, i ⁻¹ᵁ U.val)) e₀
  refine ⟨e.trans e₁, ?_⟩
  intro b m
  change e₁ (b ⊗ₜ[Γ(Y, U.val)] e₀ m) = _
  rw [he₁, he₀]
  rfl

end AlgebraicGeometry
