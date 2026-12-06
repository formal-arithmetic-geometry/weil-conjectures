/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.ReconstructionUniformTowerConstEvaluation
import all Mathlib.Algebra.Homology.Localization

/-!
# The base change comparison of the derived limit is invertible

## Main statements

- `uniformPullRlimComparison_projection`: the base change comparison `g^* Rlim ⟶ Rlim g^*` is
  compatible with the derived-limit projections.
- `uniformPullRlimComparison_isIso_of_preservesLimitsOfShape`: it is invertible when inverse
  image preserves limits of towers.

## Implementation details

A limit-preserving exact functor commutes with `Rlim` because countable products are exact
and injective towers have split epimorphic transitions.

## References

* Stacks Tags 099M, 099L, 09C7, 09C0
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct ChangeOfRings
namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} (g : Y ⟶ X)
  {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- The base change comparison is compatible with the derived-limit projections. -/
theorem uniformPullRlimComparison_projection
    (N : DerivedCategory (pbcTowers X (pbcAdicCompletion X d))) (n : ℕ) :
    (uniformPullRlimComparison g d).app N ≫
        uniformTowerProjection Y (uniformLocalRing g d) ((uniformTowerPull g d).obj N) n =
      (adicTowerPullback g (pbcAdicCompletion X d)).map
          (uniformTowerProjection X (pbcAdicCompletion X d) N n) ≫
        (uniformPullEvaluation g d n).inv.app N := by
  simp only [uniformPullRlimComparison, mateEquiv, Equiv.coe_fn_mk, NatTrans.comp_app,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, Category.id_comp, Category.assoc]
  erw [Category.id_comp, Category.id_comp, Category.id_comp]
  erw [uniformTowerProjection_naturality, uniformTowerProjection_naturality_assoc]
  rw [← Category.assoc]
  erw [unit_comp_uniformTowerProjection]
  erw [uniformPullConstIso_evaluation_assoc]
  dsimp only [uniformTowerProjection]
  rw [Functor.map_comp, Category.assoc]
  congr 1
  exact ((uniformPullEvaluation g d n).inv.naturality _).symm

/-- Countable products of module sheaves on the small pro-étale site are exact. -/
theorem pbcModules_hasExactLimitsOfShape_discrete_nat (T : Scheme.{u})
    (R : Sheaf (ProEt.topology T) CommRingCat.{u + 1}) :
    HasExactLimitsOfShape (Discrete ℕ) (pbcModules T R) := by
  let : HasSheafify (ProEt.topology T) AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbSheafify.{u, 0} T
  let : (ProEt.topology T).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    WeilConjectures.integralCoefficientAbLocallyBijective.{u, 0} T
  have : (lim (J := Discrete ℕ) (C := pbcModules T R)).PreservesEpimorphisms :=
    { preserves := by
        intro F G f hf
        have h := (ProEt.countableProducts_exact.{u, u, 0} T R).2.2 ℕ (fun n ↦ F.obj ⟨n⟩)
          (fun n ↦ G.obj ⟨n⟩) (fun n ↦ f.app ⟨n⟩) (fun n ↦ inferInstance)
        have he : lim.map f = (Pi.isoLimit _).inv ≫
            Limits.Pi.map (fun n ↦ f.app ⟨n⟩) ≫ (Pi.isoLimit _).hom := by
          apply limit.hom_ext
          intro ⟨n⟩
          simp
        rw [he]
        infer_instance }
  exact hasExactLimitsOfShape_of_preservesEpi (pbcModules T R) (Discrete ℕ)

/-- If inverse image preserves limits of towers, it commutes with derived limits. -/
theorem uniformPullRlimComparison_isIso_of_preservesLimitsOfShape
    [PreservesLimitsOfShape ℕᵒᵖ (proEtaleSheafInverseImage g AddCommGrpCat.{u + 1})]
    (N : DerivedCategory (pbcTowers X (pbcAdicCompletion X d))) :
    IsIso ((uniformPullRlimComparison g d).app N) := by
  have := proEtaleRingModulePullback_preservesLimitsOfShape g (pbcAdicCompletion X d)
    (uniformLocalRing g d) (Iso.refl _) ℕᵒᵖ
  have := pbcModules_hasExactLimitsOfShape_discrete_nat Y (uniformLocalRing g d)
  exact ExactProductsRoos.isIso_derivedBaseChange_constLimAdj_app
    (proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d) (Iso.refl _))
    (uniformPullConstStrictIso g d) (fun _ _ ↦ rfl) N

end AlgebraicGeometry.Scheme
