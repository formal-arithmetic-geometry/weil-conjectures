/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwist
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOrigin
public import WeilConjectures.AlgebraicGeometry.Reduction.ReductionCtfProperAdjoint
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityOpenFiniteTor
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersPullback
public import WeilConjectures.Compactification.ProjectiveSpace
import WeilConjectures.SmoothPurity.Finite.FiniteLineTensorConditions

/-!
# Levels of the twisted pullback and of compact support for the projective line

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a separated scheme `S` of finite type over a
field in which `ℓ` is invertible, and `G = q^*(-)(1)[2]` the twisted pullback of towers
(`AlgebraicGeometry.ProEtale.SpTowerCalculus.twistedPullback`). We identify the level `n`
evaluations of `G` and of compact support `Rq_{*,•}` with the corresponding finite functors on
pro-étale complexes of `O_E/ℓ^{n+1}`-modules, restrict these to constructible complexes of finite
Tor dimension, and state the existence of the tower counit and unit of `Rq_{*,•} ⊣ G`, each
computed level by level by an adjunction of the finite functors.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistedPullback`: level `n` of `G`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistedPullbackEvaluationIso`: level `n`
  evaluation of `G` is level `n` of `G` applied to the level `n` evaluation.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.compactSupportEvaluationIso`: the same for
  compact support on towers.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.projectiveLineLevelSupport`,
  `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistedPullbackCtf`: the level `n` functors
  on constructible complexes of finite Tor dimension.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_projectiveLine`: the trace
  counit `Rq_{*,•} (G K) ⟶ K` on bounded below towers, which at every level is the counit of an
  adjunction of the finite functors.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_diagonalUnit_projectiveLine`: the unit
  `M ⟶ G (Rq_{*,•} M)` on constructible towers, which at every level is the unit of an
  adjunction of the finite functors.

## Implementation details

Both existence statements are still open (`sorry`). By
`CategoryTheory.Adjunction.isIso_map_comp_map_of_unit_of_counit` and
`CategoryTheory.Adjunction.isIso_map_map_comp_of_unit_of_counit` they give the unit and counit
of `exists_unit_counit_projectiveLine`, whose triangle composites are invertible at every level:
two adjunctions between the same functors differ by the canonical isomorphisms
`Adjunction.leftAdjointUniq` and `Adjunction.rightAdjointUniq`. So the two statements need not
use the same adjunction at level `n`.

The intended constructions follow the étale case
(`AlgebraicGeometry.Etale.exists_projectiveLineAdjunction`). Since the Kummer sequence is exact
in towers, the trace `Rq_{*,•} O_E(1)[2] ⟶ O_E` of `P` (`SpTowerClasses.Projective.trace`) and
the class of the diagonal of `P ×_S P` are single morphisms of towers.

* The counit is the inverse of the projection map
  `K ⊗ Rq_{*,•} O_E(1)[2] ⟶ Rq_{*,•} (q^* K ⊗ O_E(1)[2])` followed by the trace. It needs the
  projection formula for `q` on bounded below towers and a level `n` formula for the tower
  projection map (`SpTowerShriek.projection`) and for the tower trace. At level `n` it is the
  trace counit of the finite adjunction, the pro-étale form of
  `Etale.exists_projectiveLineAdjunction` on constructible complexes.
* The unit is the kernel unit of the diagonal class, as in
  `CategoryTheory.Adjunction.kernelAdjunction`. It needs the tower diagonal class
  (`SpTowerClasses.Diagonal`), base change for the square `P ×_S P ⟶ P`, and their level `n`
  formulas.

None of these tower ingredients exists yet for an arbitrary `(b, o)`. The tower trace
(`SpTowerClasses.Projective.trace`) needs `CoefficientPullback`, `LinePullback` and
`PositivePullback` data for `o.geometry (P ↘ S)`, but these are only constructed for the
specific geometries of `SpTowerClasses.exists_tensorGeometry`, whose proof uses that the level
direct image is the identity on sections (`exists_sectionGeometry`). `SpTowerShriek.Geometry`
does not record this, and it does not seem to follow from its fields: twisting both
`levelPushUnderlying` and `moduleUnderlying` by `-1` appears to respect all of them. The
invertibility of `b_q` is only proved through `DiagonalTrace.Model`. There is no projection
formula on towers over a general field (`Laws.projection_iso` is stated over finite fields),
no level `n` formula for `SpTowerShriek.projection`, and no comparison of the level `n` trace
and diagonal class with the étale ones of `Etale.exists_projectiveLineAdjunction`.

The functors on constructible complexes are built with `ObjectProperty.lift`: level `n` compact
support preserves them by `spFiniteConstructibleTor_reductionCompactSupport_of_isProper`, and the
level `n` twisted pullback since the level `n` Tate line is locally free of rank one.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- A functor on towers conjugated by the realization equivalences commutes with level `n`
evaluation as soon as the conjugated functor on strict systems does. -/
def realizationConjugateEvaluationIso (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    {X Y : Scheme.{u}} (n : ℕ) {Φ : SpTowerShriek.D l E Y ⥤ SpTowerShriek.D l E X}
    {φ : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory X (SpTowerShriek.R l E n)}
    (e : Φ ⋙ SpTowerShriek.Ev l E X n ≅ SpTowerShriek.Ev l E Y n ⋙ φ) :
    ((realization l E b Y (q.abelian Y)).functor ⋙ Φ ⋙
        (realization l E b X (q.abelian X)).inverse) ⋙
      spDerivedCoefficientEvaluation l E X (q.abelian X) n ≅
      spDerivedCoefficientEvaluation l E Y (q.abelian Y) n ⋙ φ :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (levelComparison l E b q X n).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (realization l E b X (q.abelian X)).counitIso _ ≪≫
        Functor.leftUnitor _) ≪≫ e) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (levelComparison l E b q Y n) φ

/-- Level `n` of the twisted pullback `f^*(-)(1)[2]`: derived pullback of complexes of
`O_E/ℓ^{n+1}`-modules on the pro-étale site, followed by the tensor product with the level `n`
Tate line of Chern data `c` on `X` and the shift by two. -/
def levelTwistedPullback {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : IsUnit (l : Γ(X, ⊤)))
    (c : Chern l E X) (n : ℕ) :
    proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory X (SpTowerShriek.R l E n) :=
  letI := (levelTwist_exact l E hX c n).1
  letI := (levelTwist_exact l E hX c n).2.1
  letI := (levelTwist_exact l E hX c n).2.2
  proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f ⋙
    (levelTwist l E c n).mapDerivedCategory ⋙ shiftFunctor _ (2 : ℤ)

/-- Level `n` evaluation of the Tate twist of towers is the tensor product with the level `n`
Tate line. -/
def towerTwistEvaluationIso (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    {T : Scheme.{u}} (hT : IsUnit (l : Γ(T, ⊤))) {c : Chern l E T} (t : Twisting l E c)
    (n : ℕ) :
    letI := (levelTwist_exact l E hT c n).1
    letI := (levelTwist_exact l E hT c n).2.1
    letI := (levelTwist_exact l E hT c n).2.2
    towerTwist l E b q t ⋙ spDerivedCoefficientEvaluation l E T (q.abelian T) n ≅
      spDerivedCoefficientEvaluation l E T (q.abelian T) n ⋙
        (levelTwist l E c n).mapDerivedCategory :=
  letI := (levelTwist_exact l E hT c n).1
  letI := (levelTwist_exact l E hT c n).2.1
  letI := (levelTwist_exact l E hT c n).2.2
  realizationConjugateEvaluationIso l E b q n
    (Functor.mapDerivedCategoryCompIso t.equivalence.functor (SpTowerShriek.ev l E T n) ≪≫
      Functor.mapDerivedCategoryNatIso (twistEvaluationIso l E t n) ≪≫
      (Functor.mapDerivedCategoryCompIso (SpTowerShriek.ev l E T n)
        (levelTwist l E c n)).symm)

/-- Level `n` evaluation of the pullback of towers is the derived pullback of the level `n`
evaluation. -/
def etalePullbackEvaluationNatIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    etalePullback l E b o q f ⋙ spDerivedCoefficientEvaluation l E X (q.abelian X) n ≅
      spDerivedCoefficientEvaluation l E Y (q.abelian Y) n ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f :=
  realizationConjugateEvaluationIso l E b q n ((o.geometry f).pullEvaluation n)

/-- Level `n` evaluation of the twisted pullback `f^*(-)(1)[2]` of towers is the level `n`
twisted pullback of the level `n` evaluation. -/
def twistedPullbackEvaluationIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hX : IsUnit (l : Γ(X, ⊤))) {c : Chern l E X} (t : Twisting l E c) (n : ℕ) :
    twistedPullback l E b o q f t ⋙ spDerivedCoefficientEvaluation l E X (q.abelian X) n ≅
      spDerivedCoefficientEvaluation l E Y (q.abelian Y) n ⋙ levelTwistedPullback l E f hX c n :=
  letI := (levelTwist_exact l E hX c n).1
  letI := (levelTwist_exact l E hX c n).2.1
  letI := (levelTwist_exact l E hX c n).2.2
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).commShiftIso (2 : ℤ)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (towerTwistEvaluationIso l E b q hX t n) _ ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (etalePullbackEvaluationNatIso l E b o q f n) _ ≪≫
    Functor.associator _ _ _

/-- Level `n` evaluation of compact support on towers is finite compact support of the level
`n` evaluation. -/
def compactSupportEvaluationIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (c : Compactification f) (n : ℕ) :
    F l E b o q c ⋙ spDerivedCoefficientEvaluation l E Y (q.abelian Y) n ≅
      spDerivedCoefficientEvaluation l E X (q.abelian X) n ⋙ SpTowerShriek.finiteF l E b c n :=
  realizationConjugateEvaluationIso l E b q n (SpTowerShriek.Fcomparison l E b o c n)

/-- If `ℓ` is invertible on `X`, the level `n` twisted pullback preserves constructible complexes
of finite Tor dimension. -/
theorem spFiniteConstructibleTor_levelTwistedPullback {X Y : Scheme.{u}} (f : X ⟶ Y)
    (hX : IsUnit (l : Γ(X, ⊤))) (c : Chern l E X) (n : ℕ)
    {K : proEtaleDerivedCategory Y (SpTowerShriek.R l E n)}
    (hK : spFiniteConstructibleTor Y (SpTowerShriek.R l E n) K) :
    spFiniteConstructibleTor X (SpTowerShriek.R l E n)
      ((levelTwistedPullback l E f hX c n).obj K) := by
  let := (levelTwist_exact l E hX c n).1
  let := (levelTwist_exact l E hX c n).2.1
  let := (levelTwist_exact l E hX c n).2.2
  have := lineModule_evaluation_isFiniteLocallyFreeOfRank_one l E hX c n
  exact spFiniteConstructibleTor_shift (spFiniteConstructibleTor_mapDerivedCategory
    (levelTwist l E c n) (WeilConjectures.finiteLineTensor_conditions X _ _).2.1
    (WeilConjectures.finiteLineTensor_conditions X _ _).2.2
    (spFiniteConstructibleTor_derivedPullback f hK)) 2

/-- The level `n` twisted pullback on constructible complexes of finite Tor dimension. -/
def levelTwistedPullbackCtf {X Y : Scheme.{u}} (f : X ⟶ Y) (hX : IsUnit (l : Γ(X, ⊤)))
    (c : Chern l E X) (n : ℕ) :
    spFiniteConstructibleTorCategory Y (SpTowerShriek.R l E n) ⥤
      spFiniteConstructibleTorCategory X (SpTowerShriek.R l E n) :=
  ObjectProperty.lift _ ((spFiniteConstructibleTor Y _).ι ⋙ levelTwistedPullback l E f hX c n)
    fun K ↦ spFiniteConstructibleTor_levelTwistedPullback l E f hX c n K.property

section ProjectiveLine

variable (S : Scheme.{u})

/-- The compactification `(𝟙, ℙ¹_S ⟶ S)` of the projective line over `S`. -/
abbrev projectiveLineCompactification :
    Compactification (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S) ≫ ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) :=
  ⟨ℙ(Option (ULift.{u} (Fin 1)); S), ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S, 𝟙 _, rfl,
    inferInstance, inferInstance⟩

/-- Level `n` compact support for the projective line over a separated scheme of finite type
over a field in which `ℓ` is invertible preserves constructible complexes of finite Tor
dimension. -/
theorem spFiniteConstructibleTor_finiteF_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))] (n : ℕ)
    {M : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n)}
    (hM : spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) M) :
    spFiniteConstructibleTor S (SpTowerShriek.R l E n)
      ((SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).obj M) := by
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  let : P.Over (Spec (.of k)) := ⟨P ↘ S ≫ S ↘ Spec (.of k)⟩
  have : (P ↘ S).IsOver (Spec (.of k)) := ⟨rfl⟩
  have : LocallyOfFiniteType (P ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (P ↘ S ≫ S ↘ Spec (.of k)))
  have : QuasiCompact (P ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (P ↘ S ≫ S ↘ Spec (.of k)))
  exact spFiniteConstructibleTor_reductionCompactSupport_of_isProper k _ (P ↘ S) hM

/-- Level `n` compact support for the projective line, on constructible complexes of finite
Tor dimension. -/
def projectiveLineLevelSupport (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))] (n : ℕ) :
    spFiniteConstructibleTorCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) ⥤
      spFiniteConstructibleTorCategory S (SpTowerShriek.R l E n) :=
  ObjectProperty.lift _ ((spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) _).ι ⋙
      SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n)
    fun M ↦ spFiniteConstructibleTor_finiteF_projectiveLine l E S k b n M.property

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
  sorry

/-- Level `n` compact support for the projective line is left adjoint to the level `n` twisted
pullback on constructible complexes of finite Tor dimension. -/
theorem nonempty_levelAdjunction_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E) (n : ℕ) :
    Nonempty (projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n) := by
  sorry

/-- The diagonal unit `η : M ⟶ G (Rq_{*,•} M)` of the projective line on constructible towers,
relative to given level `n` adjunctions `adj n` between compact support and the twisted
pullback: at every level `n` there is an automorphism `α` of level `n` compact support such
that the level `n` of `η_M` is the unit of `adj n` followed by `G_n α`. -/
theorem exists_diagonalUnit_levelAutomorphism_projectiveLine (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c)
    (adj : ∀ n : ℕ, projectiveLineLevelSupport l E S k b n ⊣
      levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n) :
    ∃ η : inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
        inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⋙
          F l E b o q (projectiveLineCompactification S) ⋙
            twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t,
      ∀ n : ℕ, ∃ α : projectiveLineLevelSupport l E S k b n ≅
          projectiveLineLevelSupport l E S k b n,
        ∀ (M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)))
          (hM : spConstructibleTorTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) M),
          (spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).map (η.app ⟨M, hM⟩) ≫
            (twistedPullbackEvaluationIso l E b o q
              (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP t n).hom.app
                ((F l E b o q (projectiveLineCompactification S)).obj M) ≫
            (levelTwistedPullback l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
              ((compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).hom.app
                M) =
          ((adj n).unit.app ⟨_, hM.1 n⟩).hom ≫
            ((levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
              (α.hom.app ⟨_, hM.1 n⟩)).hom := by
  sorry

/-- The diagonal unit `η : M ⟶ G (Rq_{*,•} M)` of the projective line on constructible towers:
at every level `n`, the level `n` of `η_M` is the unit of an adjunction between level `n`
compact support and the level `n` twisted pullback. -/
theorem exists_diagonalUnit_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(ℙ(Option (ULift.{u} (Fin 1)); S), ⊤)))
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c) :
    ∃ η : inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⟶
        inclusion l E b q ℙ(Option (ULift.{u} (Fin 1)); S) ⋙
          F l E b o q (projectiveLineCompactification S) ⋙
            twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t,
      ∀ n : ℕ, ∃ adj : projectiveLineLevelSupport l E S k b n ⊣
          levelTwistedPullbackCtf l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n,
        ∀ (M : spDerivedCoefficientTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)))
          (hM : spConstructibleTorTowers l E ℙ(Option (ULift.{u} (Fin 1)); S)
            (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) M),
          (spDerivedCoefficientEvaluation l E ℙ(Option (ULift.{u} (Fin 1)); S)
              (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).map (η.app ⟨M, hM⟩) ≫
            (twistedPullbackEvaluationIso l E b o q
              (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP t n).hom.app
                ((F l E b o q (projectiveLineCompactification S)).obj M) ≫
            (levelTwistedPullback l E (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) hP c n).map
              ((compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).hom.app
                M) =
          (adj.unit.app ⟨_, hM.1 n⟩).hom := by
  obtain ⟨η, hη⟩ := exists_diagonalUnit_levelAutomorphism_projectiveLine l E S k b o q hP c hc t
    fun n ↦ (nonempty_levelAdjunction_projectiveLine l E S k b hP c hc n).some
  refine ⟨η, fun n ↦ ?_⟩
  obtain ⟨α, hα⟩ := hη n
  refine ⟨(nonempty_levelAdjunction_projectiveLine l E S k b hP c hc n).some.ofNatIsoLeft α,
    fun M hM ↦ ?_⟩
  rw [hα M hM]
  rfl

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
