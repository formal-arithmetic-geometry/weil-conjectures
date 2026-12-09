/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnit

/-!
# The trace counit of the projective line on towers

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a separated scheme `S` of finite type over a
field in which `ℓ` is invertible, and `G = q^*(-)(1)[2]` the twisted pullback of towers. We
reduce the existence of the trace counit `Rq_{*,•} (G K) ⟶ K` on bounded below towers, computed
level by level by adjunctions between level `n` compact support and the level `n` twisted
pullback, to the existence of a tower map whose levels are the counits of given level
adjunctions up to automorphisms of the level `n` twisted pullback.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_levelAutomorphism_projectiveLine`:
  the tower trace counit relative to given level adjunctions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_projectiveLine`: the trace
  counit.

## Implementation details

The level `n` adjunctions exist (`levelAdjunctionProjectiveLine`), and any two
adjunctions between the same functors differ by an automorphism of the right adjoint
(`CategoryTheory.Adjunction.rightAdjointUniq`, `CategoryTheory.Adjunction.ofNatIsoRight`). So the
trace counit only has to be the counit of the given level adjunctions up to such automorphisms.

Its construction is still open (`sorry`). The intended counit is the inverse of the projection
map `K ⊗ Rq_{*,•} O_E(1)[2] ⟶ Rq_{*,•} (q^* K ⊗ O_E(1)[2])` followed by the tower trace
`Rq_{*,•} O_E(1)[2] ⟶ O_E` (`DiagonalTrace.Model.trace`), as in the étale case
(`AlgebraicGeometry.Etale.projectiveLineCounit`). The missing inputs are:
* a `DiagonalTrace.Model` for `o.geometry (P ↘ S)`. Its line pullback and, given a tensor
  pullback, its positive pullback and invertible line projection are generic in the geometry,
  but the coefficient and tensor pullbacks (`SpTowerClasses.unit_successor_compatibility`,
  `SpTowerClasses.exists_tensorLevelCoordinates`) need that `generic.levelPushUnderlying` is
  the identity on sections, which `SpTowerShriek.Geometry` does not determine. Once a model
  exists, `b_q` is invertible for every `E`
  (`DiagonalTrace.diagonalTrace_finite_unit_cohomology`,
  `DiagonalTrace.diagonalTrace_finite_chern_cohomology`, using that `c` is normalized);
* the invertibility of the projection map on bounded below towers.
  `SpTowerProjection.isIso_projection_iff` reduces it to that of the finite projection maps
  `SpTowerProjection.finiteProperMap`, which are not yet compared with the pro-étale projection
  formula;
* the comparison of the level `n` map with the counit of `levelAdjunctionProjectiveLine`, the
  transport along `finiteTorComparison` of `AlgebraicGeometry.Etale.SfDiagonalKernel.counit`,
  whose trace is only known through its diagonal integrals.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

section ProjectiveLine

variable (S : Scheme.{u})

/-- The trace counit `ε : Rq_{*,•} (G K) ⟶ K` of the projective line on bounded below towers,
relative to given level `n` adjunctions `adj n` between compact support and the twisted pullback:
at every level `n` there is an automorphism `θ` of the level `n` twisted pullback such that the
level `n` of `ε_K` is the counit of `adj n` precomposed with `θ`, at every `K` whose evaluation
at level `n` is constructible of finite Tor dimension. -/
theorem exists_traceCounit_levelAutomorphism_projectiveLine (k : Type u) [Field k]
    [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c)
    (adj : ∀ n : ℕ, projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n) :
    ∃ ε : (boundedBelowTowers l E b q S).ι ⋙
        twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t ⋙
          F l E b o q (projectiveLineCompactification S) ⟶ (boundedBelowTowers l E b q S).ι,
      ∀ n : ℕ, ∃ θ : levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n ≅
            levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n,
        ∀ (K : spDerivedCoefficientTowers l E S (q.abelian S))
          (hK : boundedBelowTowers l E b q S K)
          (hKn : spFiniteConstructibleTor S (SpTowerShriek.R l E n)
            ((spDerivedCoefficientEvaluation l E S (q.abelian S) n).obj K)),
          (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map (ε.app ⟨K, hK⟩) =
            (compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).hom.app
                ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj K) ≫
              (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).map
                ((twistedPullbackEvaluationIso l E b o q
                  (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP t n).hom.app K) ≫
              ((projectiveLineLevelSupport l E S k b n).map (θ.hom.app ⟨_, hKn⟩)).hom ≫
              ((adj n).counit.app ⟨_, hKn⟩).hom := by
  sorry

/-- The trace counit `ε : Rq_{*,•} (G K) ⟶ K` of the projective line on bounded below towers:
at every level `n` whose evaluation of `K` is constructible of finite Tor dimension, the level
`n` of `ε_K` is the counit of an adjunction between level `n` compact support and the level `n`
twisted pullback. -/
theorem exists_traceCounit_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c) :
    ∃ ε : (boundedBelowTowers l E b q S).ι ⋙
        twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t ⋙
          F l E b o q (projectiveLineCompactification S) ⟶ (boundedBelowTowers l E b q S).ι,
      ∀ n : ℕ, ∃ adj : projectiveLineLevelSupport l E S k b n ⊣
          levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n,
        ∀ (K : spDerivedCoefficientTowers l E S (q.abelian S))
          (hK : boundedBelowTowers l E b q S K)
          (hKn : spFiniteConstructibleTor S (SpTowerShriek.R l E n)
            ((spDerivedCoefficientEvaluation l E S (q.abelian S) n).obj K)),
          (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map (ε.app ⟨K, hK⟩) =
            (compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).hom.app
                ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj K) ≫
              (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).map
                ((twistedPullbackEvaluationIso l E b o q
                  (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP t n).hom.app K) ≫
              (adj.counit.app ⟨_, hKn⟩).hom := by
  obtain ⟨ε, hε⟩ :=
    exists_traceCounit_levelAutomorphism_projectiveLine l E S k b o q hP c hc t
      fun n ↦ levelAdjunctionProjectiveLine l E S k b hP c n
  refine ⟨ε, fun n ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := hε n
  refine ⟨(levelAdjunctionProjectiveLine l E S k b hP c n).ofNatIsoRight θ.symm,
    fun K hK hKn ↦ ?_⟩
  rw [hθ K hK hKn]
  rfl

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
