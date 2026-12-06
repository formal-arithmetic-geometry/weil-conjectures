/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.ReconstructionUniformTowerRlimComparison
import all Mathlib.Algebra.Homology.Localization

/-!
# Evaluation of the constant-tower comparison for inverse image

## Main statements

- `uniformPullConstIso_evaluation`: evaluating the commutation of derived constant towers
  with inverse image recovers the evaluation comparison.

## Implementation details

The identity is checked on localized complexes, where both sides are factorization
isomorphisms of exact functors.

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

/-- Evaluating the constant-tower comparison recovers the evaluation comparison. -/
@[reassoc]
theorem uniformPullConstIso_evaluation
    (K : DerivedCategory (pbcModules X (pbcAdicCompletion X d))) (n : ℕ) :
    (uniformConstantEvaluation Y (uniformLocalRing g d) n).inv.app
          ((adicTowerPullback g (pbcAdicCompletion X d)).obj K) ≫
        (pbcTowerEvaluation Y (uniformLocalRing g d) n).map
          ((uniformPullConstIso g d).hom.app K) =
      (adicTowerPullback g (pbcAdicCompletion X d)).map
          ((uniformConstantEvaluation X (pbcAdicCompletion X d) n).inv.app K) ≫
        (uniformPullEvaluation g d n).inv.app
          ((uniformConstantTower X (pbcAdicCompletion X d)).mapDerivedCategory.obj K) := by
  have key : Functor.whiskerRight (uniformPullConstIso g d).hom
        (pbcTowerEvaluation Y (uniformLocalRing g d) n) ≫
      Functor.whiskerLeft (uniformConstantTower X (pbcAdicCompletion X d)).mapDerivedCategory
        (uniformPullEvaluation g d n).hom ≫
      Functor.whiskerRight (uniformConstantEvaluation X (pbcAdicCompletion X d) n).hom
        (adicTowerPullback g (pbcAdicCompletion X d)) =
      Functor.whiskerLeft (adicTowerPullback g (pbcAdicCompletion X d))
        (uniformConstantEvaluation Y (uniformLocalRing g d) n).hom := by
    apply Localization.natTrans_ext DerivedCategory.Q
      (HomologicalComplex.quasiIso (pbcModules X (pbcAdicCompletion X d)) (.up ℤ))
    intro P
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    rw [← cancel_mono ((proEtaleRingModulePullback g (pbcAdicCompletion X d)
      (uniformLocalRing g d) (Iso.refl _)).mapDerivedCategoryFactors.hom.app P)]
    erw [← NatTrans.naturality]
    rw [uniformConstantEvaluation_hom_app_Q]
    erw [uniformConstantEvaluation_hom_app_Q]
    rw [Functor.map_comp]
    simp only [Category.assoc]
    erw [← (uniformPullEvaluation g d n).hom.naturality_assoc]
    erw [uniformPullEvaluation_hom_app_Q g d n
      (((uniformConstantTower X (pbcAdicCompletion X d)).mapHomologicalComplex (.up ℤ)).obj P)]
    simp only [Functor.comp_map, ← Functor.map_comp_assoc]
    rw [uniformPullConstIso_hom_app_Q]
    simp only [Functor.map_comp, Category.assoc]
    erw [Functor.mapDerivedCategoryFactors_hom_naturality]
    have ht : (((CategoryTheory.evaluation ℕᵒᵖ (pbcModules Y (uniformLocalRing g d))).obj
        (op n)).mapHomologicalComplex (.up ℤ)).map ((NatTrans.mapHomologicalComplex
          (uniformPullConstStrictIso g d).hom (.up ℤ)).app P) = 𝟙 _ := by
      ext
      simp [uniformPullConstStrictIso]
    rw [ht, CategoryTheory.Functor.map_id]
    erw [Category.comp_id]
    rfl
  have h := congrArg (fun τ ↦ τ.app K) key
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at h
  rw [← cancel_epi ((uniformConstantEvaluation Y (uniformLocalRing g d) n).hom.app _),
    Iso.hom_inv_id_app_assoc, ← h]
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

end AlgebraicGeometry.Scheme
