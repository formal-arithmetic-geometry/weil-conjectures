/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedOrdinaryBaseChange
public import WeilConjectures.AlgebraicGeometry.AdicCoefficientDatum.CompletedProperBaseChange
import WeilConjectures.AlgebraicGeometry.OrderedExchange.OrderedExchangeReconstructionEquations

/-!
# Ordinary base change for complete complexes

Let `f : X ⟶ Y` be proper, `g : Y' ⟶ Y` arbitrary and `X' = X ×_Y Y'` with projections
`f' : X' ⟶ Y'` and `g' : X' ⟶ X`, and let `K` on `X` be complete with reductions of bounded
below étale origin. The ordinary base change map `g^* Rf_* K ⟶ Rf'_* g'^* K`, the completed
base change isomorphism `ĝ^* Rf_* K ⟶ Rf'_* ĝ'^* K` and the completion maps form a commutative
square. Hence the ordinary base change map is an isomorphism as soon as `g^* Rf_* K` and
`g'^* K` are complete.

## Main results

- `AlgebraicGeometry.Scheme.AdicCoefficientDatum.isIso_ordinaryToCompleted`: the completion
  map `g^* M ⟶ ĝ^* M` is invertible when `g^* M` is complete.
- `AlgebraicGeometry.Scheme.AdicCoefficientDatum.completed_ordinary_baseChange`: the square
  commutes, and the ordinary base change map is invertible when `g^* Rf_* K` and `g'^* K` are
  complete.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe t

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {A : Type (t + 1)} [CommRing A] (d : AdicCoefficientDatum A)

/-- The completion map `g^* M ⟶ ĝ^* M` is an isomorphism when `g^* M` is complete. -/
theorem AdicCoefficientDatum.isIso_ordinaryToCompleted {U V : Scheme.{t}} (g : U ⟶ V)
    (M : d.derived V) (hM : d.TowerComplete U ((d.pull g).obj M)) :
    IsIso (d.ordinaryToCompleted g M) := by
  have : IsIso (d.completionUnit U ((d.pull g).obj M)) := hM
  have : IsIso (d.ordinaryToCompleted g M ≫
      (completedRlim U (d.completedRing U)).map ((d.reductionTowerPullbackIso g).hom.app M)) := by
    rw [OrderedExchange.ordinaryToCompleted_reconstruction]
    infer_instance
  exact IsIso.of_isIso_comp_right _
    ((completedRlim U (d.completedRing U)).map ((d.reductionTowerPullbackIso g).hom.app M))

variable {X' X Y' Y : Scheme.{t}} {g' : X' ⟶ X} {f' : X' ⟶ Y'}
  {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : ChosenCartesianSquare g' f' f g)

/-- **Completed and ordinary base change.** Let `f` be proper and `K` complete with reductions
`K_n` of bounded below étale origin. The square formed by the ordinary base change map
`g^* Rf_* K ⟶ Rf'_* g'^* K`, the completed base change isomorphism `ĝ^* Rf_* K ⟶ Rf'_* ĝ'^* K`
and the completion maps `g^* Rf_* K ⟶ ĝ^* Rf_* K` and `Rf'_* g'^* K ⟶ Rf'_* ĝ'^* K` commutes.
In particular, if `g^* Rf_* K` and `g'^* K` are complete, then the ordinary base change map is
an isomorphism. -/
theorem AdicCoefficientDatum.completed_ordinary_baseChange [IsProper f] (K : d.derived X)
    (hK : d.TowerComplete X K)
    (W : ∀ n : ℕ, FiniteEtaleOriginWitness X (A ⧸ d.ideal ^ (n + 1))
      ((d.reduction X n).obj K)) :
    d.ordinaryToCompleted g ((d.push f).obj K) ≫ d.completedBaseChangeMap sq K hK W =
        (d.integralExchange sq).app K ≫ (d.push f').map (d.ordinaryToCompleted g' K) ∧
      (d.TowerComplete Y' ((d.pull g).obj ((d.push f).obj K)) →
        d.TowerComplete X' ((d.pull g').obj K) → IsIso ((d.integralExchange sq).app K)) := by
  have hsq : d.ordinaryToCompleted g ((d.push f).obj K) ≫ d.completedBaseChangeMap sq K hK W =
      (d.integralExchange sq).app K ≫ (d.push f').map (d.ordinaryToCompleted g' K) :=
    d.ordinaryToCompleted_comp_completedExchange sq K
  refine ⟨hsq, fun h₁ h₂ ↦ ?_⟩
  have := d.isIso_ordinaryToCompleted g _ h₁
  have := d.isIso_ordinaryToCompleted g' K h₂
  have := (d.isIso_completedBaseChangeMap sq K hK W).2
  have : IsIso ((d.integralExchange sq).app K ≫ (d.push f').map (d.ordinaryToCompleted g' K)) := by
    rw [← hsq]
    infer_instance
  exact IsIso.of_isIso_comp_right _ ((d.push f').map (d.ordinaryToCompleted g' K))

end AlgebraicGeometry.Scheme
