/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.SelfTorAffineSection
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
import WeilConjectures.AlgebraicGeometry.SelfTorConormalExteriorTensor
import WeilConjectures.AlgebraicGeometry.SelfTorAffineTensorSections

/-! # The algebraic exterior of conormal sections and the affine model

## References

* [Stacks, Tag 01R3]
* [Stacks, Tag 01I6]
* [Stacks, Tag 0096]
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry

/-- Exterior powers of actual conormal sections identify with sections of the
pulled-back affine conormal exterior module. -/
theorem exists_selfTor_conormal_exterior_section_model
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (n : ℕ) (U : Y.affineOpens) :
    let N := (Scheme.Modules.tensorPullback i).obj i.ker.toModules
    let M := conormalExteriorModule (Γ(Y, U.val) : Type u) (i.ker.ideal U) n
    let T := tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom ⋙
      Scheme.Modules.pushforward U.val.ι ⋙ Scheme.Modules.tensorPullback i
    ∃ e : (⋀[Z.presheaf.obj (op (i ⁻¹ᵁ U.val))]^n
        (N.val.obj (op (i ⁻¹ᵁ U.val)))) ≃ₗ[Z.presheaf.obj (op (i ⁻¹ᵁ U.val))]
        (T.obj M).val.obj (op (i ⁻¹ᵁ U.val)),
      ∀ b : Fin n → i.ker.toModules.val.obj (op U.val),
        e (exteriorPower.ιMulti (Z.presheaf.obj (op (i ⁻¹ᵁ U.val))) n
          (fun j ↦ ((Classical.choose
            (Scheme.Modules.exists_tensorPullbackAdjunction i)).unit.app
              i.ker.toModules).val.app (op U.val) (b j))) =
          selfTorAffineSection i U M (selfTorIdealWedge i U n b) := by
  let : Algebra Γ(Y, U.val) Γ(Z, i ⁻¹ᵁ U.val) := (i.app U.val).hom.toAlgebra
  let M := conormalExteriorModule (Γ(Y, U.val) : Type u) (i.ker.ideal U) n
  obtain ⟨e₁, h₁⟩ := exists_selfTor_conormal_exterior_tensor i n U
  obtain ⟨e₂, h₂⟩ := exists_selfTor_affine_tensor_sections i U M
  refine ⟨e₁.trans e₂, ?_⟩
  intro b
  change e₂ (e₁ _) = _
  rw [h₁ b, h₂, one_smul]

end AlgebraicGeometry
