/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnit
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension
public import WeilConjectures.CategoryTheory.Adjunction.LeftAdjointCounitTransfer

/-!
# The trace counit of the projective line on towers

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a separated scheme `S` of finite type over a
field in which `ℓ` is invertible, and `G = q^*(-)(1)[2]` the twisted pullback of towers. We
reduce the existence of the trace counit `Rq_{*,•} (G K) ⟶ K` on levelwise constructible towers,
computed level by level by adjunctions between level `n` compact support and the level `n`
twisted pullback, to the existence of a tower map whose level `n` is a representing pair at the
towers `L_n M` extended from constructible complexes `M` of finite Tor dimension at level `n`.

## Main statements

* `SpTowerCalculus.exists_traceCounit_levelAutomorphism_projectiveLine_of_bijective`: a tower map
  whose levels at the towers `L_n M` are representing pairs is the trace counit relative to any
  given level adjunctions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_levelAutomorphism_projectiveLine`:
  the tower trace counit relative to given level adjunctions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_projectiveLine`: the trace
  counit.

## Implementation details

The level `n` adjunctions exist (`levelAdjunctionProjectiveLine`), and any two
adjunctions between the same functors differ by an automorphism of the right adjoint
(`CategoryTheory.Adjunction.rightAdjointUniq`, `CategoryTheory.Adjunction.ofNatIsoRight`). So the
trace counit only has to be the counit of the given level adjunctions up to such automorphisms.

This automorphism has to be natural on all constructible complexes of finite Tor dimension at
level `n`, not only on levels of towers. Level `n` evaluation has a left adjoint `L_n`
(`spDerivedCoefficientLevelAdjunction`) with invertible unit, which sends such complexes to
constructible towers (`spConstructibleTorTowers_levelExtension_obj`). Reading the tower map at
`L_n M` gives a natural transformation at level `n`, and naturality of the tower map along the
counit `L_n K_n ⟶ K` compares it with level `n` of the tower map at any `K`
(`CategoryTheory.ObjectProperty.exists_iso_counit_eq_of_bijective_leftAdjoint`). So it suffices
that level `n` of the tower map at every `L_n M` is a representing pair, a pointwise condition
that is invariant under arbitrary isomorphisms of source and target.

The tower map itself is still open (`sorry`). The intended map is the inverse of the projection
map `K ⊗ Rq_{*,•} O_E(1)[2] ⟶ Rq_{*,•} (q^* K ⊗ O_E(1)[2])` followed by the tower trace
`Rq_{*,•} O_E(1)[2] ⟶ O_E` (`DiagonalTrace.Model.trace`), as in the étale case
(`AlgebraicGeometry.Etale.projectiveLineCounit`). The tower trace is available: the geometry
`o.geometry (P ↘ S)` underlies a `DiagonalTrace.Model` (`DiagonalTrace.exists_model_of_geometry`,
with Chern data and a twisting on `S` from `SpTowerClasses.exists_chern_twisting` and a
presentation of `P` from `Etale.exists_projectiveLinePresentation`), whose map
`b_q : O_E ⊕ O_E(-1)[-2] ⟶ Rq_{*,•} O_E` is invertible (`DiagonalTrace.isIso_bq`, since `c` is
normalized). The domain consists of the levelwise constructible towers, which contain the
constructible towers and their compact supports along `q`, because the projection map is only
expected to be invertible there. The missing inputs are:
* the invertibility of the projection map `Rq_{*,•} O_E(1)[2] ⊗ K ⟶ Rq_{*,•} (O_E(1)[2] ⊗ q^* K)`
  on levelwise constructible towers. `SpTowerProjection.isIso_projection_iff` reduces it to that
  of the finite projection maps `SpTowerProjection.finiteProperMap`, which are not yet compared
  with the pro-étale projection map of `ProEtale.hasProjectionFormulaOfCompactification_of_
  constructibleFiniteTor`;
* the comparison of the Tate twist `Twisting.T`, the derived functor of the ordinary tensor
  product with the Tate line, with the derived tensor product `SpTowerShriek.tensor` by the Tate
  line (extension by zero along the identity of `P` is the identity by
  `SpTowerCalculus.openDIsoOfIso` and `SpTowerCalculus.pullIdIso`);
* the representing property at level `n`: level `n` of the tower trace is a nondegenerate trace,
  so that level `n` of the map at `L_n M` agrees, up to isomorphisms, with the counit of
  `levelAdjunctionProjectiveLine`, which is transported from the étale counit
  `AlgebraicGeometry.Etale.SfDiagonalKernel.counit` and thus needs the comparison of the étale and
  pro-étale projection maps.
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

/-- The trace counit `ε : Rq_{*,•} (G K) ⟶ K` of the projective line relative to given level `n`
adjunctions `adj n`, from a tower map `ε` on levelwise constructible towers whose level `n` at
every tower `L_n M` extended from a constructible complex `M` of finite Tor dimension at level `n`
is a representing pair: `β ↦ Rq_*(β) ≫ (ε_{L_n M})_n` is a bijection from `N ⟶ (G (L_n M))_n`
to `Rq_* N ⟶ (L_n M)_n` for every such complex `N` on `P`. -/
theorem exists_traceCounit_levelAutomorphism_projectiveLine_of_bijective (k : Type u) [Field k]
    [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (t : Twisting l E c)
    (adj : ∀ n : ℕ, projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n)
    (h : ∃ ε : (levelwiseConstructibleTowers l E b q S).ι ⋙
        twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t ⋙
          F l E b o q (projectiveLineCompactification S) ⟶
            (levelwiseConstructibleTowers l E b q S).ι,
      ∀ (n : ℕ) (M : proEtaleDerivedCategory S (SpTowerShriek.R l E n))
        (hM : spFiniteConstructibleTor S (SpTowerShriek.R l E n) M)
        (N : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n)),
        spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) N →
        Function.Bijective fun β : N ⟶ (spDerivedCoefficientEvaluation l E
            ℙ(Option (ULift.{u} (Fin 1)); S) (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).obj
              ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj
                ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M)) ↦
          (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).map β ≫
            (compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).inv.app
              ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj
                ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M)) ≫
            (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map (ε.app
              ⟨_, levelwiseConstructibleTowers_of_constructible l E b q
                (spConstructibleTorTowers_levelExtension_obj l E (q.abelian S) k n M hM)⟩)) :
    ∃ ε : (levelwiseConstructibleTowers l E b q S).ι ⋙
        twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t ⋙
          F l E b o q (projectiveLineCompactification S) ⟶
            (levelwiseConstructibleTowers l E b q S).ι,
      ∀ n : ℕ, ∃ θ : levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n ≅
            levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n,
        ∀ (K : spDerivedCoefficientTowers l E S (q.abelian S))
          (hK : levelwiseConstructibleTowers l E b q S K)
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
  obtain ⟨ε, hε⟩ := h
  refine ⟨ε, fun n ↦ ?_⟩
  have := spDerivedCoefficientEvaluation_isIso_unit l E S (q.abelian S)
    (spDerivedCoefficientLevelAdjunction l E S (q.abelian S) n)
  exact ObjectProperty.exists_iso_counit_eq_of_bijective_leftAdjoint ε
    (compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n)
    (twistedPullbackEvaluationIso l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP t n)
    _ _ (adj n) (spDerivedCoefficientLevelAdjunction l E S (q.abelian S) n)
    (fun M hM ↦ levelwiseConstructibleTowers_of_constructible l E b q
      (spConstructibleTorTowers_levelExtension_obj l E (q.abelian S) k n M hM)) (hε n)

/-- The trace counit `ε : Rq_{*,•} (G K) ⟶ K` of the projective line on levelwise constructible
towers, relative to given level `n` adjunctions `adj n` between compact support and the twisted
pullback: at every level `n` there is an automorphism `θ` of the level `n` twisted pullback such
that the level `n` of `ε_K` is the counit of `adj n` precomposed with `θ`, at every `K` whose
evaluation at level `n` is constructible of finite Tor dimension. -/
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
    ∃ ε : (levelwiseConstructibleTowers l E b q S).ι ⋙
        twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t ⋙
          F l E b o q (projectiveLineCompactification S) ⟶
            (levelwiseConstructibleTowers l E b q S).ι,
      ∀ n : ℕ, ∃ θ : levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n ≅
            levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n,
        ∀ (K : spDerivedCoefficientTowers l E S (q.abelian S))
          (hK : levelwiseConstructibleTowers l E b q S K)
          (hKn : spFiniteConstructibleTor S (SpTowerShriek.R l E n)
            ((spDerivedCoefficientEvaluation l E S (q.abelian S) n).obj K)),
          (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map (ε.app ⟨K, hK⟩) =
            (compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).hom.app
                ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj K) ≫
              (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).map
                ((twistedPullbackEvaluationIso l E b o q
                  (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP t n).hom.app K) ≫
              ((projectiveLineLevelSupport l E S k b n).map (θ.hom.app ⟨_, hKn⟩)).hom ≫
              ((adj n).counit.app ⟨_, hKn⟩).hom :=
  exists_traceCounit_levelAutomorphism_projectiveLine_of_bijective l E S k b o q hP c t adj sorry

/-- The trace counit `ε : Rq_{*,•} (G K) ⟶ K` of the projective line on levelwise constructible
towers: at every level `n` whose evaluation of `K` is constructible of finite Tor dimension, the
level `n` of `ε_K` is the counit of an adjunction between level `n` compact support and the level
`n` twisted pullback. -/
theorem exists_traceCounit_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c) :
    ∃ ε : (levelwiseConstructibleTowers l E b q S).ι ⋙
        twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t ⋙
          F l E b o q (projectiveLineCompactification S) ⟶
            (levelwiseConstructibleTowers l E b q S).ι,
      ∀ n : ℕ, ∃ adj : projectiveLineLevelSupport l E S k b n ⊣
          levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n,
        ∀ (K : spDerivedCoefficientTowers l E S (q.abelian S))
          (hK : levelwiseConstructibleTowers l E b q S K)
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
