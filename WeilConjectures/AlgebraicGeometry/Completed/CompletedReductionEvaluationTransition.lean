/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.SmoothBaseChange.ActualCompletedReductionReconstruction
public import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedPullbackReflection
import all WeilConjectures.AlgebraicGeometry.SmoothBaseChange.ActualCompletedReductionReconstruction
import all WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedPullbackReflection

/-!
# Transitions of the completed reduction tower and completeness of its derived limit

The evaluation comparison of the completed reduction tower carries the derived tower
transitions to the canonical semilinear reduction transitions. The derived inverse limit of
the completed reduction tower of any object is quotient-tower complete.

## References

* Stacks Project, Tags 099M and 099N
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme

variable (T : Scheme.{u}) {A : Type (u + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- The evaluation comparison of the completed reduction tower carries each adjacent derived
tower transition to the restricted reduction transition. -/
theorem completedReductionEvaluation_transition (n : ℕ)
    (K : reductionDerivedCategory T (completedReductionCoefficient T d)) :
    (pbcTowerTransition T (pbcAdicCompletion T d) (n + 1) n (Nat.le_succ n)).app
        ((completedReductionTower T d).obj K) ≫ (completedReductionEvaluation T d n).app K =
      (completedReductionEvaluation T d (n + 1)).app K ≫
        (pbcDerivedRestrict (pbcAdicProjection T d (n + 1))).map
          (pbcReductionTransition (pbcAdicProjection T d (n + 1))
            (pbcAdicQuotient T d (n + 1) n (Nat.le_succ n)) (pbcAdicProjection T d n)
            (pbcAdicProjection_comp T d (n + 1) n (Nat.le_succ n)) K) ≫
        (pbcDerivedRestrictComp (pbcAdicProjection T d (n + 1))
          (pbcAdicQuotient T d (n + 1) n (Nat.le_succ n)) (pbcAdicProjection T d n)
          (pbcAdicProjection_comp T d (n + 1) n (Nat.le_succ n))).hom.app
            ((pbcDerivedExtend (pbcAdicProjection T d n)).obj K) :=
  congr_app (reconstructionStep_comparison T d n) K

/-- The derived inverse limit of the completed reduction tower of any object is
quotient-tower complete. -/
theorem AdicCoefficientDatum.towerComplete_completedRlim (K : d.derived T) :
    d.TowerComplete T
      ((completedRlim T (d.completedRing T)).obj ((completedReductionTower T d).obj K)) :=
  (quotient_reflection d T).1 K

end AlgebraicGeometry.Scheme
