/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnit
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerLevelExtension
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistTensor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerProjectionNatTrans
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerProjectiveLineLevelLine
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalTraceGeometricModelExistence
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Trace.DiagonalTraceFiniteSplitting
public import WeilConjectures.CategoryTheory.Adjunction.LeftAdjointCounitTransfer
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassTwistingExistence
import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Normalized.NormalizedChernFiniteBoundary
import WeilConjectures.Mathlib.AlgebraicGeometry.Noetherian
import WeilConjectures.SixFunctors.ProjectiveLinePresentations

/-!
# The trace counit of the projective line on towers

Let `q : P = ℙ¹_S ⟶ S` be the projective line over a separated scheme `S` of finite type over a
field in which `ℓ` is invertible, and `G = q^*(-)(1)[2]` the twisted pullback of towers. We
construct the trace counit `Rq_{*,•} (G K) ⟶ K` on levelwise constructible towers as the composite
```
Rq_*(q^* K (1)[2]) ≅ Rq_*(O(1)[2] ⊗ q^* K) ≅ Rq_*(O(1)[2]) ⊗ K --Tr ⊗ 1--> O ⊗ K ≅ K
```
of the inverse of the projection map and the trace of the projective line, and show that it is
computed level by level by adjunctions between level `n` compact support and the level `n`
twisted pullback, assuming that its levels are representing pairs.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerTraceCounit`: the trace counit on strict
  systems, for a trace `Rq_*(O(1)[2]) ⟶ O`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.projectiveLineTraceCounit`: the trace counit on
  levelwise constructible towers.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_finiteProperMap_projectiveLine`: the level
  `n` projection formula for `q` and the Tate line.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isIso_projectiveLineProjection`: the projection
  map for `q` and the Tate line is invertible on levelwise constructible towers.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.bijective_projectiveLineTraceCounit`: for the trace
  of a projective-line model, the levels of the trace counit at the towers `L_n M` are
  representing pairs.
* `SpTowerCalculus.exists_traceCounit_levelAutomorphism_projectiveLine_of_bijective`: a tower map
  whose levels at the towers `L_n M` are representing pairs is the trace counit relative to any
  given level adjunctions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_levelAutomorphism_projectiveLine`:
  the tower trace counit relative to given level adjunctions.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_traceCounit_projectiveLine`: the trace
  counit.

## Implementation details

Morphisms of towers are not determined by their levels, and compatible families of level maps
need not come from a morphism of towers, so the trace counit is built as one natural
transformation from operations on towers, as in the étale case
(`AlgebraicGeometry.Etale.projectiveLineCounit`). The projection map is
`SpTowerProjection.projectionNatTrans`. It is invertible on levelwise constructible towers since
it is so level by level (`SpTowerProjection.isIso_properMap_of_finite`). The trace is
`DiagonalTrace.Model.trace` of a projective-line model on the geometry of `q`
(`DiagonalTrace.exists_model_of_geometry`, with Chern data and a twisting on `S` from
`SpTowerClasses.exists_chern_twisting` and a presentation of `P` from
`Etale.exists_projectiveLinePresentation`), whose map `b_q : O_E ⊕ O_E(-1)[-2] ⟶ Rq_{*,•} O_E`
is invertible (`DiagonalTrace.isIso_bq`). The twist is compared with the tensor product by the
Tate line by `twistShiftIsoTensor`.

The level `n` adjunctions exist (`levelAdjunctionProjectiveLine`), and any two adjunctions
between the same functors differ by an automorphism of the right adjoint
(`CategoryTheory.Adjunction.rightAdjointUniq`, `CategoryTheory.Adjunction.ofNatIsoRight`). This
automorphism has to be natural on all constructible complexes of finite Tor dimension at level
`n`, not only on levels of towers. Level `n` evaluation has a left adjoint `L_n`
(`spDerivedCoefficientLevelAdjunction`) with invertible unit, which sends such complexes to
constructible towers (`spConstructibleTorTowers_levelExtension_obj`). Reading the tower map at
`L_n M` gives a natural transformation at level `n`, and naturality of the tower map along the
counit `L_n K_n ⟶ K` compares it with level `n` of the tower map at any `K`
(`CategoryTheory.ObjectProperty.exists_iso_counit_eq_of_bijective_leftAdjoint`). So it suffices
that level `n` of the tower map at every `L_n M` is a representing pair
(`bijective_projectiveLineTraceCounit`).

Still open (`sorry`):
* in `isIso_finiteProperMap_projectiveLine`, the level `n` projection formula is proved for proper
  maps (`isIso_finiteProperMap_projectiveLine_of_levelTensorCompatible`) once the level `n` tensor
  product and tensor/pullback comparison of `SpTowerShriek.Base` are compared with the pro-étale
  ones (`SpTowerProjection.LevelTensorCompatible`); this comparison is missing;
* `bijective_projectiveLineTraceCounit`, the nondegeneracy of the trace at level `n`: level `n`
  of the trace counit is the finite counit `proj⁻¹ ≫ (Tr ⊗ 1) ≫ λ`. It has to be compared with
  the counit of `levelAdjunctionProjectiveLine`, transported from the étale counit
  `AlgebraicGeometry.Etale.SfDiagonalKernel.counit`, which needs the comparison of the étale and
  pro-étale projection maps (as above) and of the étale trace with level `n` of the tower trace.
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

/-- The trace counit `Rq_*(q^* K (1)[2]) ⟶ K` on strict systems over `S`, restricted along a
functor `W` on whose values the projection map `Rq_*(O(1)[2]) ⊗ K ⟶ Rq_*(O(1)[2] ⊗ q^* K)` is
invertible: the composite of a comparison `ψ` of the twist with the tensor product by the Tate
line, the inverse of the projection map, a trace `τ : Rq_*(O(1)[2]) ⟶ O` and a unitor `lu`. -/
def towerTraceCounit (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    {c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)} (t : Twisting l E c)
    (ψ : t.T l E ⋙ shiftFunctor _ (2 : ℤ) ≅
      (Functor.curry.obj (SpTowerShriek.tensor l E b ℙ(Option (ULift.{u} (Fin 1)); S))).obj
        ((line l E c)⟦(2 : ℤ)⟧))
    (τ : (SpTowerShriek.push l E b (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))).obj
      ((line l E c)⟦(2 : ℤ)⟧) ⟶ unit S (Arings l E S))
    (lu : (Functor.curry.obj (SpTowerShriek.tensor l E b S)).obj (unit S (Arings l E S)) ≅ 𝟭 _)
    {C : Type*} [Category C] (W : C ⥤ SpTowerShriek.D l E S)
    (hπ : IsIso (Functor.whiskerLeft W (SpTowerProjection.projectionNatTrans l E b
      (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
      ((SpTowerShriek.openD l E b (o.openOp (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)))).obj
        ((line l E c)⟦(2 : ℤ)⟧))))) :
    W ⋙ (SpTowerShriek.pull l E b (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) ⋙
        t.T l E ⋙ shiftFunctor _ (2 : ℤ)) ⋙
      SpTowerShriek.F l E b o (projectiveLineCompactification S) ⟶ W :=
  let P := ℙ(Option (ULift.{u} (Fin 1)); S)
  let q := P ↘ S
  let L₂ := (line l E c)⟦(2 : ℤ)⟧
  let ι := openDIdIso l E b o P
  let χ : (SpTowerShriek.pull l E b (o.geometry q) ⋙ t.T l E ⋙ shiftFunctor _ (2 : ℤ)) ⋙
      SpTowerShriek.openD l E b (o.openOp (𝟙 P)) ≅
      SpTowerShriek.pull l E b (o.geometry q) ⋙
        (Functor.curry.obj (SpTowerShriek.tensor l E b P)).obj
          ((SpTowerShriek.openD l E b (o.openOp (𝟙 P))).obj L₂) :=
    Functor.isoWhiskerLeft _ ι ≪≫ Functor.rightUnitor _ ≪≫
      Functor.isoWhiskerLeft (SpTowerShriek.pull l E b (o.geometry q)) ψ ≪≫
      Functor.isoWhiskerLeft (SpTowerShriek.pull l E b (o.geometry q))
        ((Functor.curry.obj (SpTowerShriek.tensor l E b P)).mapIso (ι.app L₂).symm)
  Functor.whiskerLeft W (Functor.whiskerRight χ.hom
      (SpTowerShriek.push l E b (o.geometry q))) ≫
    @inv _ _ _ _ (Functor.whiskerLeft W (SpTowerProjection.projectionNatTrans l E b
      (o.geometry q) ((SpTowerShriek.openD l E b (o.openOp (𝟙 P))).obj L₂))) hπ ≫
    Functor.whiskerLeft W
      ((Functor.curry.obj (SpTowerShriek.tensor l E b S)).map
        ((SpTowerShriek.push l E b (o.geometry q)).map (ι.hom.app L₂) ≫ τ) ≫ lu.hom)

/-- The trace counit `Rq_{*,•} (q^* K (1)[2]) ⟶ K` on levelwise constructible towers on `S`: the
trace counit `towerTraceCounit` on strict systems, read through the realization of towers. -/
def projectiveLineTraceCounit (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b)
    {c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)} (t : Twisting l E c)
    (ψ : t.T l E ⋙ shiftFunctor _ (2 : ℤ) ≅
      (Functor.curry.obj (SpTowerShriek.tensor l E b ℙ(Option (ULift.{u} (Fin 1)); S))).obj
        ((line l E c)⟦(2 : ℤ)⟧))
    (τ : (SpTowerShriek.push l E b (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))).obj
      ((line l E c)⟦(2 : ℤ)⟧) ⟶ unit S (Arings l E S))
    (lu : (Functor.curry.obj (SpTowerShriek.tensor l E b S)).obj (unit S (Arings l E S)) ≅ 𝟭 _)
    (hπ : IsIso (Functor.whiskerLeft ((levelwiseConstructibleTowers l E b q S).ι ⋙
      (realization l E b S (q.abelian S)).functor) (SpTowerProjection.projectionNatTrans l E b
      (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
      ((SpTowerShriek.openD l E b (o.openOp (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)))).obj
        ((line l E c)⟦(2 : ℤ)⟧))))) :
    (levelwiseConstructibleTowers l E b q S).ι ⋙
        twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t ⋙
          F l E b o q (projectiveLineCompactification S) ⟶
      (levelwiseConstructibleTowers l E b q S).ι :=
  let RS := realization l E b S (q.abelian S)
  Functor.whiskerLeft (levelwiseConstructibleTowers l E b q S).ι
      (Functor.whiskerRight (twistedPullbackRealizationIso l E b o q
        (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).hom
        (SpTowerShriek.F l E b o (projectiveLineCompactification S) ⋙ RS.inverse)) ≫
    Functor.whiskerRight (towerTraceCounit l E S b o t ψ τ lu
      ((levelwiseConstructibleTowers l E b q S).ι ⋙ RS.functor) hπ) RS.inverse ≫
    Functor.whiskerLeft (levelwiseConstructibleTowers l E b q S).ι RS.unitIso.inv

omit [Fact l.Prime] in
/-- If `ℓ` is invertible in the field `k`, it is invertible on every scheme over `k`. -/
private theorem isUnit_natCast_of_hom (k : Type u) [Field k] [NeZero (l : k)] {T : Scheme.{u}}
    (f : T ⟶ Spec (.of k)) : IsUnit (l : Γ(T, ⊤)) := by
  simpa only [map_natCast] using (isUnit_iff_ne_zero.2 (NeZero.ne (l : k))).map
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

/-- **Projection formula at level `n`** for the projective line and the Tate line: the finite
proper projection map `Rq_*(O(1)[2]) ⊗ X_n ⟶ Rq_*(O(1)[2] ⊗ q^* X_n)` is invertible if the level
`n` of `X` is constructible of finite Tor dimension. -/
theorem isIso_finiteProperMap_projectiveLine (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (n : ℕ) (X : SpTowerShriek.D l E S)
    (hX : spFiniteConstructibleTor S (SpTowerShriek.R l E n) ((SpTowerShriek.Ev l E S n).obj X)) :
    IsIso (SpTowerProjection.finiteProperMap l E b
      (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) n
      ((SpTowerShriek.openD l E b (o.openOp (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)))).obj
        ((line l E c)⟦(2 : ℤ)⟧)) X) :=
  -- Missing: the level `n` tensor product and tensor/pullback comparison of `SpTowerShriek.Base`
  -- agree with the pro-étale ones (`SpTowerProjection.LevelTensorCompatible`).
  isIso_finiteProperMap_projectiveLine_of_levelTensorCompatible l E S k b o
    (isUnit_natCast_of_hom l k (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S ≫ S ↘ Spec (.of k))) c n X hX
    sorry

/-- The projection map `Rq_*(O(1)[2]) ⊗ K ⟶ Rq_*(O(1)[2] ⊗ q^* K)` of the projective line is
invertible on the realizations of levelwise constructible towers. -/
theorem isIso_projectiveLineProjection (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b)
    [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) :
    IsIso (Functor.whiskerLeft ((levelwiseConstructibleTowers l E b q S).ι ⋙
      (realization l E b S (q.abelian S)).functor) (SpTowerProjection.projectionNatTrans l E b
      (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S))
      ((SpTowerShriek.openD l E b (o.openOp (𝟙 ℙ(Option (ULift.{u} (Fin 1)); S)))).obj
        ((line l E c)⟦(2 : ℤ)⟧)))) := by
  have (K : (levelwiseConstructibleTowers l E b q S).FullSubcategory) :
      IsIso (SpTowerProjection.properMap l E b o (projectiveLineCompactification S)
        ((line l E c)⟦(2 : ℤ)⟧) ((realization l E b S (q.abelian S)).functor.obj K.obj)) :=
    SpTowerProjection.isIso_properMap_of_finite l E b o (projectiveLineCompactification S) _ _
      fun n ↦ isIso_finiteProperMap_projectiveLine l E S k b o c n _
        (spFiniteConstructibleTor_of_iso _ ((levelComparison l E b q S n).app K.obj).symm
          (K.property n))
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ this

/-- **Nondegeneracy of the trace at level `n`.** For the trace of a projective-line model on the
geometry of `q`, the level `n` of the trace counit `projectiveLineTraceCounit` at the tower `L_n M`
extended from a constructible complex `M` of finite Tor dimension at level `n` is a representing
pair: `β ↦ Rq_*(β) ≫ (ε_{L_n M})_n` is a bijection from `N ⟶ (G (L_n M))_n` to
`Rq_* N ⟶ (L_n M)_n` for every constructible complex `N` of finite Tor dimension on `P`. -/
theorem bijective_projectiveLineTraceCounit (k : Type u) [Field k] [NeZero (l : k)]
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b)
    [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (c : Chern l E ℙ(Option (ULift.{u} (Fin 1)); S)) (hc : c.Normalized l E)
    (t : Twisting l E c) (cS : Chern l E S) (hcS : cS.Normalized l E) (tS : Twisting l E cS)
    (p : DiagonalTrace.Model l E b S ℙ(Option (ULift.{u} (Fin 1)); S)
      (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) cS c tS t)
    (hp : p.geometry = o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) [IsIso (p.bq l E)]
    (ψ : t.T l E ⋙ shiftFunctor _ (2 : ℤ) ≅
      (Functor.curry.obj (SpTowerShriek.tensor l E b ℙ(Option (ULift.{u} (Fin 1)); S))).obj
        ((line l E c)⟦(2 : ℤ)⟧))
    (lu : (Functor.curry.obj (SpTowerShriek.tensor l E b S)).obj (unit S (Arings l E S)) ≅ 𝟭 _)
    (n : ℕ) (M : proEtaleDerivedCategory S (SpTowerShriek.R l E n))
    (hM : spFiniteConstructibleTor S (SpTowerShriek.R l E n) M)
    (N : proEtaleDerivedCategory ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n))
    (hN : spFiniteConstructibleTor ℙ(Option (ULift.{u} (Fin 1)); S) (SpTowerShriek.R l E n) N) :
    Function.Bijective fun β : N ⟶ (spDerivedCoefficientEvaluation l E
        ℙ(Option (ULift.{u} (Fin 1)); S) (q.abelian ℙ(Option (ULift.{u} (Fin 1)); S)) n).obj
          ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj
            ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M)) ↦
      (SpTowerShriek.finiteF l E b (projectiveLineCompactification S) n).map β ≫
        (compactSupportEvaluationIso l E b o q (projectiveLineCompactification S) n).inv.app
          ((twistedPullback l E b o q (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S) t).obj
            ((spDerivedCoefficientLevelExtension l E S (q.abelian S) n).obj M)) ≫
        (spDerivedCoefficientEvaluation l E S (q.abelian S) n).map
          ((projectiveLineTraceCounit l E S b o q t ψ
            (eqToHom (congrArg (fun g ↦ (SpTowerShriek.push l E b g).obj
              ((line l E c)⟦(2 : ℤ)⟧)) hp.symm) ≫ p.trace l E) lu
            (isIso_projectiveLineProjection l E S k b o q c)).app
            ⟨_, levelwiseConstructibleTowers_of_constructible l E b q
              (spConstructibleTorTowers_levelExtension_obj l E (q.abelian S) k n M hM)⟩) := by
  sorry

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
              ((adj n).counit.app ⟨_, hKn⟩).hom := by
  have hS : IsUnit (l : Γ(S, ⊤)) := isUnit_natCast_of_hom l k (S ↘ Spec (.of k))
  have : IsNoetherian S := isNoetherian_of_locallyOfFiniteType (S ↘ Spec (.of k))
  have : IsNoetherian ℙ(Option (ULift.{u} (Fin 1)); S) :=
    isNoetherian_of_locallyOfFiniteType (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)
  obtain ⟨cS, hcS, -, ⟨tS⟩⟩ := exists_chern_twisting l E S hS
  obtain ⟨m, hm⟩ := Etale.exists_projectiveLinePresentation S
  obtain ⟨p, -, hp⟩ := DiagonalTrace.exists_model_of_geometry l E
    (o.geometry (ℙ(Option (ULift.{u} (Fin 1)); S) ↘ S)) m hm hS cS c hcS hc tS t
  have := DiagonalTrace.isIso_bq l E p (finiteChernNormalization_of_normalized l E c hc) hS
  exact exists_traceCounit_levelAutomorphism_projectiveLine_of_bijective l E S k b o q hP c t adj
    ⟨_, bijective_projectiveLineTraceCounit l E S k b o q c hc t cS hcS tS p hp
      (twistShiftIsoTensor l E b c t) (tensorUnitIso l E b S)⟩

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
