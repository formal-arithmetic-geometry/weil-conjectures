/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ProperBaseChange.ReconstructionUniformTowerBaseChange
import all Mathlib.Algebra.Homology.Localization

/-!
# The base change comparison of the derived limit of towers

## Main statements

- `uniformPullRlimComparison`: the base change comparison `g^* Rlim ⟶ Rlim g^*`.
- `uniformPullConstIso`: derived constant towers commute with exact inverse image.

## Implementation details

The base change comparison is the mate of the commutation of constant towers with inverse
image.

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

/-- Constant towers commute with exact inverse image of modules. -/
def uniformPullConstStrictIso :
    proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d) (Iso.refl _) ⋙
        uniformConstantTower Y (uniformLocalRing g d) ≅
      uniformConstantTower X (pbcAdicCompletion X d) ⋙ uniformModuleTowerPull g d :=
  NatIso.ofComponents
    (fun K ↦ (Functor.constComp ℕᵒᵖ K (proEtaleRingModulePullback g (pbcAdicCompletion X d)
      (uniformLocalRing g d) (Iso.refl _))).symm) (fun _ ↦ by
      ext : 2
      simp)

/-- Derived constant towers commute with exact inverse image. -/
def uniformPullConstIso :
    adicTowerPullback g (pbcAdicCompletion X d) ⋙
        (uniformConstantTower Y (uniformLocalRing g d)).mapDerivedCategory ≅
      (uniformConstantTower X (pbcAdicCompletion X d)).mapDerivedCategory ⋙
        uniformTowerPull g d :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryNatIso (uniformPullConstStrictIso g d) ≪≫
    (Functor.mapDerivedCategoryCompIso _ _).symm

/-- The constant-tower comparison for inverse image on a localized complex. -/
theorem uniformPullConstIso_hom_app_Q
    (P : CochainComplex (pbcModules X (pbcAdicCompletion X d)) ℤ) :
    (uniformPullConstIso g d).hom.app (DerivedCategory.Q.obj P) ≫
        (uniformTowerPull g d).map
          ((uniformConstantTower X (pbcAdicCompletion X d)).mapDerivedCategoryFactors.hom.app P) ≫
        (uniformModuleTowerPull g d).mapDerivedCategoryFactors.hom.app
          (((uniformConstantTower X (pbcAdicCompletion X d)).mapHomologicalComplex (.up ℤ)).obj P) =
      (uniformConstantTower Y (uniformLocalRing g d)).mapDerivedCategory.map
          ((proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
            (Iso.refl _)).mapDerivedCategoryFactors.hom.app P) ≫
        (uniformConstantTower Y (uniformLocalRing g d)).mapDerivedCategoryFactors.hom.app
          (((proEtaleRingModulePullback g (pbcAdicCompletion X d) (uniformLocalRing g d)
            (Iso.refl _)).mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex
          (uniformPullConstStrictIso g d).hom (.up ℤ)).app P) := by
  rw [← cancel_mono (DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
    (Iso.refl (uniformConstantTower X (pbcAdicCompletion X d) ⋙ uniformModuleTowerPull g d))
      (.up ℤ)).hom.app P))]
  simp only [uniformPullConstIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, Category.assoc]
  erw [Functor.mapDerivedCategoryCompIso_fac]
  erw [Functor.mapDerivedCategoryNatIso_fac]
  erw [Iso.inv_hom_id_app_assoc]
  simp only [← Functor.map_comp]
  congr 3

/-- The base change comparison `g^* Rlim ⟶ Rlim g^*`, mate of `uniformPullConstIso`. -/
def uniformPullRlimComparison :
    uniformTowerRlim X (pbcAdicCompletion X d) ⋙ adicTowerPullback g (pbcAdicCompletion X d) ⟶
      uniformTowerPull g d ⋙ uniformTowerRlim Y (uniformLocalRing g d) :=
  mateEquiv (uniformTowerAdjunction X (pbcAdicCompletion X d))
    (uniformTowerAdjunction Y (uniformLocalRing g d)) (uniformPullConstIso g d).hom

end AlgebraicGeometry.Scheme
