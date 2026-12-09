/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnit
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineProjection
public import WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalTowerTraceModels
import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalTraceGeometricModelExistence
import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Trace.DiagonalTraceFiniteSplitting
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassTwistingExistence
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Normalized.NormalizedChernFiniteBoundary
import WeilConjectures.SixFunctors.ProjectiveLinePresentations

/-!
# The trace counit of the projective line on towers

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a separated scheme `S` of finite type over a
field in which `ℓ` is invertible, and `G = q^*(-)(1)[2]` the twisted pullback of towers. We
reduce the existence of the trace counit `Rq_{*,•} (G K) ⟶ K` on bounded below towers, computed
level by level by adjunctions between level `n` compact support and the level `n` twisted
pullback, to its construction from a projective-line model of the geometry of `q` and from the
tower projection formula.

## Main statements

* `SpTowerCalculus.exists_traceCounit_levelAutomorphism_projectiveLine_of_model`: the tower trace
  counit relative to given level adjunctions, given a model of the geometry of `q` with
  invertible `b_q` and the invertibility of the tower projection map.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_levelAutomorphism_projectiveLine`:
  the tower trace counit relative to given level adjunctions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_projectiveLine`: the trace
  counit.

## Implementation details

The level `n` adjunctions exist (`levelAdjunctionProjectiveLine`), and any two
adjunctions between the same functors differ by an automorphism of the right adjoint
(`CategoryTheory.Adjunction.rightAdjointUniq`, `CategoryTheory.Adjunction.ofNatIsoRight`). So the
trace counit only has to be the counit of the given level adjunctions up to such automorphisms.

The geometry `o.geometry (P ↘ S)` underlies a `DiagonalTrace.Model`
(`DiagonalTrace.exists_model_of_geometry`, with Chern data and a twisting on `S` from
`SpTowerClasses.exists_chern_twisting`), whose map `b_q : O_E ⊕ O_E(-1)[-2] ⟶ Rq_{*,•} O_E` is
invertible (`DiagonalTrace.isIso_bq`, since `c` is normalized). So the tower trace
`Rq_{*,•} O_E(1)[2] ⟶ O_E` (`DiagonalTrace.Model.trace`) exists, and the tower projection map
at `O_E(1)[2]` is invertible on bounded below towers (`isIso_projection_projectiveLine`).

The construction from these inputs is still open (`sorry`,
`exists_traceCounit_levelAutomorphism_projectiveLine_of_model`). The intended counit is, as in
the étale case (`AlgebraicGeometry.Etale.projectiveLineCounit`), the identification of
`G K = (q^* K)(1)[2]` with `O_E(1)[2] ⊗ q^* K`, the inverse of the projection map
`Rq_{*,•} O_E(1)[2] ⊗ K ⟶ Rq_{*,•} (O_E(1)[2] ⊗ q^* K)`, and the tower trace tensored with `K`.
The missing inputs are:
* the comparison of the Tate twist `Twisting.T`, the derived functor of the ordinary tensor
  product with the Tate line, with the derived tensor product `SpTowerShriek.tensor` by the Tate
  line, and the comparison of extension by zero along the identity of `P` with the identity;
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
relative to given level `n` adjunctions `adj n`, given a projective-line model `p` of the
geometry of `q` whose unit/Chern map `b_q` is invertible and the invertibility of the tower
projection map at the twisted Tate line `O_E(1)[2]` and every bounded below tower: at every
level `n` there is an automorphism `θ` of the level `n` twisted pullback such that the level `n`
of `ε_K` is the counit of `adj n` precomposed with `θ`. -/
theorem exists_traceCounit_levelAutomorphism_projectiveLine_of_model (k : Type u) [Field k]
    [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (t : Twisting l E c)
    (adj : ∀ n : ℕ, projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n)
    {cS : Chern l E S} {tS : Twisting l E cS}
    (p : DiagonalTrace.Model l E b S ℙ(Option (ULift.{u} (Fin 1)); S)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) cS c tS t)
    (hp : p.geometry = o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
    [IsIso (p.bq l E)]
    (hproj : ∀ (K : SpTowerShriek.D l E S) (m : ℤ), K.IsGE m →
      IsIso (SpTowerShriek.projection l E b o (projectiveLineCompactification S)
        ((line l E c)⟦(2 : ℤ)⟧) K)) :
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
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  have : IsNoetherian S := isNoetherian_of_locallyOfFiniteType (S ↘ Spec (.of k))
  have : IsNoetherian P := isNoetherian_of_locallyOfFiniteType (P ↘ S)
  have hS : IsUnit (l : Γ(S, ⊤)) := by
    simpa only [map_natCast] using (isUnit_iff_ne_zero.2 (NeZero.ne (l : k))).map
      ((S ↘ Spec (.of k)).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
  obtain ⟨cS, nS, -, ⟨tS⟩⟩ := exists_chern_twisting l E S hS
  obtain ⟨e, he⟩ := Etale.exists_projectiveLinePresentation S
  obtain ⟨p, -, hp⟩ := DiagonalTrace.exists_model_of_geometry l E (o.geometry (P ↘ S)) e he hS
    cS c nS hc tS t
  have := DiagonalTrace.isIso_bq l E p (finiteChernNormalization_of_normalized l E c hc) hS
  exact exists_traceCounit_levelAutomorphism_projectiveLine_of_model l E S k b o q hP c t adj p hp
    fun K m hK ↦ isIso_projection_projectiveLine l E S k b o c K m hK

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
