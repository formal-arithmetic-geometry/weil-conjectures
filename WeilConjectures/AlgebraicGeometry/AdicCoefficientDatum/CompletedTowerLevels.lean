/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedProperBaseChange
public import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedDirectImageLimits

/-!
# The towers of the proper base change theorem for complete complexes

Let `f : X ⟶ Y` and `g : Y' ⟶ Y`, and let `X'` have morphisms `g' : X' ⟶ X` and `f' : X' ⟶ Y'`.
For `K` on `X` with reductions `K_n`, the canonical isomorphisms

* `ĝ^* Rf_* K ≅ Rlim_n g^* Rf_* K_n`
  (`AlgebraicGeometry.Scheme.AdicCoefficientDatum.completedPullPushIso`),
* `Rf'_* ĝ'^* K ≅ Rlim_n Rf'_* g'^* K_n`
  (`AlgebraicGeometry.Scheme.AdicCoefficientDatum.pushCompletedPullIso`)

take derived limits of towers of complexes over the completed coefficient ring. This file
identifies the levels of these towers: the `n`-th level of the first is `g^* Rf_* K_n` and that
of the second is `Rf'_* g'^* K_n`, computed with the finite coefficients `A ⧸ I ^ (n + 1)` and
then regarded over the completed coefficient ring.

## Main statements

- `AlgebraicGeometry.Scheme.AdicCoefficientDatum.completedPull_push_rlim`:
  `ĝ^* Rf_* K ≅ Rlim_n g^* Rf_* K_n`, with the levels of the tower.
- `AlgebraicGeometry.Scheme.AdicCoefficientDatum.push_completedPull_rlim`:
  `Rf'_* ĝ'^* K ≅ Rlim_n Rf'_* g'^* K_n`, with the levels of the tower.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe t

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {A : Type (t + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- Derived evaluation of towers at level `n` commutes with the pullback of towers. -/
def AdicCoefficientDatum.towerPullEvaluationIso {U V : Scheme.{t}} (g : U ⟶ V) (n : ℕ) :
    d.towerPull g ⋙
        reductionTowerDerivedEvaluation U (reductionModuleRing U (d.completedRing U)) n ≅
      reductionTowerDerivedEvaluation V (reductionModuleRing V (d.completedRing V)) n ⋙
        d.pull g :=
  Functor.mapDerivedCategoryCompIso (d.towerModulePull g)
      (reductionTowerEvaluation U (reductionModuleRing U (d.completedRing U)) n) ≪≫
    Functor.mapDerivedCategoryNatIso (NatIso.ofComponents (fun _ ↦ Iso.refl _)) ≪≫
    (Functor.mapDerivedCategoryCompIso
      (reductionTowerEvaluation V (reductionModuleRing V (d.completedRing V)) n)
      (proEtaleRingModulePullback g (d.completedRing V) (d.completedRing U)
        (d.integralRingIso g))).symm

/-- The evaluation of the pushed reduction tower at level `n` is invertible. -/
instance AdicCoefficientDatum.isIso_towerPushReductionEvaluation {U V : Scheme.{t}}
    (f : U ⟶ V) (K : d.derived U) (n : ℕ) : IsIso (d.towerPushReductionEvaluation f K n) := by
  unfold AdicCoefficientDatum.towerPushReductionEvaluation
  infer_instance

variable {X' X Y' Y : Scheme.{t}} {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The `n`-th level of the tower `(g^* Rf_* K_n)_n` is `g^* Rf_* K_n`, computed with finite
coefficients and regarded over the completed coefficient ring. -/
def AdicCoefficientDatum.pullPushLevelIso (K : d.derived X) (n : ℕ) :
    (reductionTowerDerivedEvaluation Y' (reductionModuleRing Y' (d.completedRing Y')) n).obj
        ((d.towerPull g).obj ((d.towerPush f).obj ((completedReductionTower X d).obj K))) ≅
      (reductionDerivedRestrict Y' (d.projection Y' n)).obj
        ((d.finitePull g n).obj ((d.finitePush f n).obj ((d.reduction X n).obj K))) :=
  (d.towerPullEvaluationIso g n).app _ ≪≫
    (d.pull g).mapIso (asIso (d.towerPushReductionEvaluation f K n)) ≪≫
    ((proEtaleRingRestrictionDerivedPullback g (d.completedRing Y) (d.finiteRing Y n)
      (d.completedRing Y') (d.finiteRing Y' n) (d.projection Y n) (d.projection Y' n)
      (d.integralRingIso g) (d.finiteRingIso g n) (d.projection_comm g n)).app _).symm

/-- The `n`-th level of the tower `(Rf'_* g'^* K_n)_n` is `Rf'_* g'^* K_n`, computed with finite
coefficients and regarded over the completed coefficient ring. -/
def AdicCoefficientDatum.pushPullLevelIso (K : d.derived X) (n : ℕ) :
    (reductionTowerDerivedEvaluation Y' (reductionModuleRing Y' (d.completedRing Y')) n).obj
        ((d.towerPush f').obj ((d.towerPull g').obj ((completedReductionTower X d).obj K))) ≅
      (reductionDerivedRestrict Y' (d.projection Y' n)).obj
        ((d.finitePush f' n).obj ((d.finitePull g' n).obj ((d.reduction X n).obj K))) :=
  (d.towerPushEvaluation f' n).app _ ≪≫
    (d.push f').mapIso
      ((reductionTowerDerivedEvaluation X' (reductionModuleRing X' (d.completedRing X')) n).mapIso
          ((d.reductionTowerPullbackIso g').app K) ≪≫
        (asIso (completedReductionEvaluation X' d n)).app ((d.pull g').obj K) ≪≫
        (reductionDerivedRestrict X' (d.projection X' n)).mapIso (d.delta (g' := g') K n)) ≪≫
    ((proEtaleRingRestrictionDerivedDirectImage f' (d.completedRing Y') (d.finiteRing Y' n)
      (d.completedRing X') (d.finiteRing X' n) (d.projection Y' n) (d.projection X' n)
      (d.integralRingIso f') (d.finiteRingIso f' n) (d.projection_comm f' n)).app _).symm

/-- **Completed pullback of a direct image as a derived limit.** For `K` on `X` with reductions
`K_n`, there is a canonical isomorphism `ĝ^* Rf_* K ≅ Rlim_n g^* Rf_* K_n`
(`AlgebraicGeometry.Scheme.AdicCoefficientDatum.completedPullPushIso`): the completed pullback
of `Rf_* K` is the derived limit of a tower whose `n`-th level is `g^* Rf_* K_n`. -/
theorem AdicCoefficientDatum.completedPull_push_rlim (K : d.derived X) :
    Nonempty ((d.completedPull g).obj ((d.push f).obj K) ≅
      (completedRlim Y' (d.completedRing Y')).obj
        ((d.towerPull g).obj ((d.towerPush f).obj ((completedReductionTower X d).obj K)))) ∧
    ∀ n : ℕ, Nonempty
      ((reductionTowerDerivedEvaluation Y' (reductionModuleRing Y' (d.completedRing Y')) n).obj
          ((d.towerPull g).obj ((d.towerPush f).obj ((completedReductionTower X d).obj K))) ≅
        (reductionDerivedRestrict Y' (d.projection Y' n)).obj
          ((d.finitePull g n).obj ((d.finitePush f n).obj ((d.reduction X n).obj K)))) :=
  ⟨⟨(completedRlim Y' (d.completedRing Y')).mapIso
    ((d.towerPull g).mapIso (asIso (d.towerProjection f K)))⟩, fun n ↦ ⟨d.pullPushLevelIso K n⟩⟩

/-- **Direct image of a completed pullback as a derived limit.** For `K` on `X` with reductions
`K_n`, there is a canonical isomorphism `Rf'_* ĝ'^* K ≅ Rlim_n Rf'_* g'^* K_n`: the direct image
of the completed pullback of `K` is the derived limit of a tower whose `n`-th level is
`Rf'_* g'^* K_n`. -/
theorem AdicCoefficientDatum.push_completedPull_rlim (K : d.derived X) :
    Nonempty ((d.push f').obj ((d.completedPull g').obj K) ≅
      (completedRlim Y' (d.completedRing Y')).obj
        ((d.towerPush f').obj ((d.towerPull g').obj ((completedReductionTower X d).obj K)))) ∧
    ∀ n : ℕ, Nonempty
      ((reductionTowerDerivedEvaluation Y' (reductionModuleRing Y' (d.completedRing Y')) n).obj
          ((d.towerPush f').obj ((d.towerPull g').obj ((completedReductionTower X d).obj K))) ≅
        (reductionDerivedRestrict Y' (d.projection Y' n)).obj
          ((d.finitePush f' n).obj ((d.finitePull g' n).obj ((d.reduction X n).obj K)))) :=
  ⟨⟨d.pushCompletedPullIso K⟩, fun n ↦ ⟨d.pushPullLevelIso K n⟩⟩

end AlgebraicGeometry.Scheme
