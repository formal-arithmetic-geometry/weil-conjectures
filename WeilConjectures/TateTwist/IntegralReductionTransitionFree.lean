/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsTransitionFree
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.DerivedComplete.LiftMorphisms
public import WeilConjectures.TateTwist.IntegralReduction

/-!
# The transition of the reductions of `𝒪_{E,X}(1)` on the roots of unity

Let `Λ_m = 𝒪_E ⧸ ℓᵐ` and `e_m : Λ_m ⊗ 𝒪_{E,X}(1) ≅ Λ_m ⊗ μ_{ℓᵐ}`
(`ProEtale.extendScalarsIntegralTateTwistOneIntegersModPowIso`). The transition
`Λ_{n+1} ⊗ 𝒪_{E,X}(1) ⟶ Λ_n ⊗ 𝒪_{E,X}(1)` of extensions of scalars, read through `e_{n+1}` and
`e_n`, sends `ζ ∈ μ_{ℓⁿ⁺¹}` to `1 ⊗ ζ^ℓ`
(`unit_app_comp_extendScalarsIntegralTateTwistOneIntegersModPowIso_inv_comp`):
the projections of the Tate module to `μ_{ℓᵐ}` are compatible with the power map `ζ ↦ ζ^ℓ`.
-/

@[expose] public section

universe u

open CategoryTheory Opposite

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] (n : ℕ) {k : Type u} [Field k]
  [NeZero (ℓ : k)] {X : Scheme.{u}}

/-- The projections of the Tate module to `μ_{ℓⁿ⁺¹}` and `μ_{ℓⁿ}` are compatible with the power
map `ζ ↦ ζ^ℓ`. -/
lemma limit_π_tateModuleSystem_succ_comp_tateModuleTransition (X : Scheme.{u}) :
    Limits.limit.π (tateModuleSystem X ℓ) (op (n + 1)) ≫ tateModuleTransition X ℓ n =
      Limits.limit.π (tateModuleSystem X ℓ) (op n) := by
  rw [← Limits.limit.w (tateModuleSystem X ℓ) (homOfLE (Nat.le_add_right n 1)).op]
  congr 1
  exact (Functor.ofOpSequence_map_homOfLE_succ _ n).symm

/-- **The transition of the reductions of `𝒪_{E,X}(1)` on the roots of unity**: the transition
`Λ_{n+1} ⊗ 𝒪_{E,X}(1) ⟶ Λ_n ⊗ 𝒪_{E,X}(1)`, read through the identifications with
`Λ_m ⊗ μ_{ℓᵐ}`, restricts along `μ_{ℓⁿ⁺¹} ⟶ Λ_{n+1} ⊗ μ_{ℓⁿ⁺¹}` to the power map
`μ_{ℓⁿ⁺¹} ⟶ μ_{ℓⁿ}` followed by `μ_{ℓⁿ} ⟶ Λ_n ⊗ μ_{ℓⁿ}`. -/
theorem unit_app_comp_extendScalarsIntegralTateTwistOneIntegersModPowIso_inv_comp
    (f : X ⟶ Spec (.of k)) :
    (Mod.freeForgetAdjunction (condensedRingObj (Profinite.integersModPowRingObj ℓ E (n + 1))
        X)).unit.app (rootsOfUnitySheaf X (ℓ ^ (n + 1))) ≫
      ((extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E (n + 1) f).inv ≫
        (Mod.extendScalarsTransition _ _ _
          (integersModPowReduction_comp_integersModPowTransition X ℓ E n)).app
          (integralTateTwistOne X ℓ E) ≫
        (Mod.comap (integersModPowTransition X ℓ E n)).map
          (extendScalarsIntegralTateTwistOneIntegersModPowIso ℓ E n f).hom).hom =
      (eqToHom (congrArg (rootsOfUnitySheaf X) (pow_succ' ℓ n)) ≫
        rootsOfUnitySheafPow X (ℓ ^ n) ℓ) ≫
        (Mod.freeForgetAdjunction (condensedRingObj (Profinite.integersModPowRingObj ℓ E n)
          X)).unit.app (rootsOfUnitySheaf X (ℓ ^ n)) := by
  refine Mod.unit_app_comp_inv_comp_extendScalarsTransition_app_comp_map_hom
    (coefficientMap (Profinite.padicIntRingObjToIntegersModPow ℓ E (n + 1)) X)
    (integersModPowTransition X ℓ E n)
    (coefficientMap (Profinite.padicIntRingObjToIntegersModPow ℓ E n) X)
    (integersModPowReduction_comp_integersModPowTransition X ℓ E n)
    (coefficientMap_comp_eq _ _ _ rfl X) (coefficientMap_comp_eq _ _ _ rfl X)
    (Limits.limit.π (tateModuleSystem X ℓ) (op (n + 1)))
    (Limits.limit.π (tateModuleSystem X ℓ) (op n))
    (eqToHom (congrArg (rootsOfUnitySheaf X) (pow_succ' ℓ n)) ≫
      rootsOfUnitySheafPow X (ℓ ^ n) ℓ)
    (limit_π_tateModuleSystem_succ_comp_tateModuleTransition ℓ n X) _ ?_ _ ?_
  · rfl
  · rfl

end AlgebraicGeometry.ProEtale.CondensedRing
