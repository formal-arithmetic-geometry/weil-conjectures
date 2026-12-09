/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineBaseChange

/-!
# Kernel units on towers

Let `e : X ⟶ Y` have a compactification `c = (X ⟶[j] Z ⟶[p] Y)`, let `W = Z ×_Y X` with
projections `b : W ⟶ Z` and `a : W ⟶ X`, and let `Δ = (j, 𝟙) : X ⟶ W` be the graph of `j`
(`Compactification.selfGraph`). A *diagonal kernel* is a natural map
`κ_N : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` for `N` on `W`. For the projective line the intended one is
the action of the class of the diagonal followed by the projection formula along `a`. Its
*kernel unit* is
`M ⟶ j^* j_! M ⟶ a_* a^* j^* j_! M ⟶ a_* Δ_* Δ^* a^* j^* j_! M ≅ a_* Δ_* Δ^* b^* j_! M ⟶
(a_* b^* j_! M)(1)[2] ≅ (e^* p_* j_! M)(1)[2]`, where the last isomorphism is the inverse of base
change. We define it on towers and at every level `n`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelKernelPreUnit`: the level `n` kernel unit of a
  level `n` diagonal kernel, before the inverse of base change.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerKernelUnit`: the kernel unit of a diagonal
  kernel on towers, on constructible towers.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerKernelUnit_evaluation`: if a diagonal kernel on
  towers is given at level `n` by a level `n` diagonal kernel, the level `n` evaluation of its
  tower kernel unit, followed by base change, is the level `n` kernel pre-unit.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelFormula_towerKernelUnit`: the same, in the
  form used for the diagonal unit of the projective line.

## Implementation details

The tower kernel unit is the composite `towerKernelUnitSource ≫ κ ≫ towerKernelUnitTarget` of
natural transformations, so it is natural by construction; the inverse of base change is invertible
on extensions by zero of constructible towers (`isIso_towerBaseChange_app_openD`). Its level formula
`towerKernelUnit_evaluation` is assembled from the level formulas of the two outer parts, which are
still open (`sorry`):

* `towerKernelUnitSource_evaluation`: after `levelComparison` and the counits of the realization
  equivalences, it is the level formula of the tower pre-unit `towerKernelPreUnit`, which follows
  from the level formulas of the open unit (`ev_map_open_derivedAdjunction_unit_app`), of the units
  of the geometric adjunctions (`SpTowerShriek.geometry_adjunction_evaluation`, the second one
  pushed forward along `a`), and of the diagonal comparison (from `Operations.comp_evaluation` and
  `pull_eqToHom_evaluation`), together with the naturality of `levelDiagonalUnit`.
* `towerKernelUnitTarget_evaluation`: after the commutation of `towerTwist` and the shift with
  level `n` evaluation, it is the level formula of base change (`towerBaseChange_evaluation`),
  read through the evaluations of `j_!`, `p_*`, `e^*` and the counits of the realizations.

Both are formal diagram chases. Done directly on towers, they make the kernel compare the level
derived categories in the coordinates of `SpTowerShriek.Ev` (`SemilinearSections.D`) with those of
`proEtaleDerivedCategory`, which carry different (definitionally equal) abelian and derived
structures, and it runs out of time; they should be done in the abstract (as for
`comp_eq_of_squares`) after transporting the evaluation isomorphisms to one set of coordinates.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

section

-- Reuse the inherited coefficient-universe sheafification, as `towerBaseChange` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {X Y : Scheme.{u}} {e : X ⟶ Y} (c : Compactification e)




section Level

variable (b : SpTowerShriek.Base l E) (hX : IsUnit (l : Γ(X, ⊤))) (ch : Chern l E X) (n : ℕ)

/-- The level `n` Tate twist followed by the shift by two. -/
def levelTwistShift :
    proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory X (SpTowerShriek.R l E n) :=
  letI := (levelTwist_exact l E hX ch n).1
  letI := (levelTwist_exact l E hX ch n).2.1
  letI := (levelTwist_exact l E hX ch n).2.2
  (levelTwist l E ch n).mapDerivedCategory ⋙ shiftFunctor _ (2 : ℤ)

/-- The source `N ↦ a_* Δ_* Δ^* N` of a level `n` diagonal kernel. -/
abbrev levelKernelSource :
    proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory X (SpTowerShriek.R l E n) :=
  proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph ⋙
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor ⋙
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd c.g e)).rightDerivedFunctor

/-- The target `N ↦ (a_* N)(1)[2]` of a level `n` diagonal kernel. -/
abbrev levelKernelTarget :
    proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory X (SpTowerShriek.R l E n) :=
  (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd c.g e)).rightDerivedFunctor ⋙ levelTwistShift l E hX ch n

/-- The level `n` comparison `Δ^* a^* j^* N ≅ Δ^* b^* N`, from `Δ ≫ a ≫ j = j = Δ ≫ b`. -/
def levelDiagonalIso :
    proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e) ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph ≅
      proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e) ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph :=
  Functor.isoWhiskerLeft _ (proEtaleConstantRingPullbackComposition _ _ _) ≪≫
    proEtaleConstantRingPullbackComposition _ _ _ ≪≫
    eqToIso (congrArg (fun k ↦ proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) k)
      (by rw [c.selfGraph_snd, Category.id_comp, c.selfGraph_fst])) ≪≫
    (proEtaleConstantRingPullbackComposition _ _ _).symm

/-- Level `n` extension by zero along the open immersion `j` of the compactification. -/
abbrev levelOpen :
    proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n) :=
  @sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) _ (b.finite n) _ _ c.i _

/-- The level `n` derived inverse image and direct image adjunction along `f`. -/
abbrev levelGeometryAdjunction {X' Y' : Scheme.{u}} (f : X' ⟶ Y') :=
  (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
    f).mapDerivedCategoryRightDerivedAdjunction

/-- The level `n` diagonal unit
`K ⟶ j^* j_! K ⟶ a_* a^* j^* j_! K ⟶ a_* Δ_* Δ^* a^* j^* j_! K ≅ a_* Δ_* Δ^* b^* j_! K`. -/
def levelDiagonalUnit :
    𝟭 (proEtaleDerivedCategory X (SpTowerShriek.R l E n)) ⟶
      levelOpen l E c b n ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e) ⋙
        levelKernelSource l E c n :=
  (SpTowerShriek.comparisonLevelOpenAdjunction l E b c.i n).unit ≫
    Functor.whiskerLeft (levelOpen l E c b n ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i)
      (levelGeometryAdjunction l E n (pullback.snd c.g e)).unit ≫
    Functor.whiskerLeft (levelOpen l E c b n ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.i ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.snd c.g e))
      (Functor.whiskerRight (levelGeometryAdjunction l E n c.selfGraph).unit
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor) ≫
    Functor.whiskerLeft (levelOpen l E c b n)
      (Functor.whiskerRight (levelDiagonalIso l E c n).hom
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor ⋙
          (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor))


/-- The level `n` kernel pre-unit
`K ⟶ j^* j_! K ⟶ a_* a^* j^* j_! K ⟶ a_* Δ_* Δ^* a^* j^* j_! K ≅ a_* Δ_* Δ^* b^* j_! K ⟶
(a_* b^* j_! K)(1)[2]` of a level `n` diagonal kernel `κ`. Followed by the inverse of base change,
it is the kernel unit `K ⟶ (e^* p_* j_! K)(1)[2]`. -/
def levelKernelPreUnit (κ : levelKernelSource l E c n ⟶ levelKernelTarget l E c hX ch n)
    (K : proEtaleDerivedCategory X (SpTowerShriek.R l E n)) :
    K ⟶ (levelKernelTarget l E c hX ch n).obj
      ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        (pullback.fst c.g e)).obj ((levelOpen l E c b n).obj K)) :=
  (levelDiagonalUnit l E c b n).app K ≫ κ.app _

end Level

section Tower

variable (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

/-- The tower comparison `Δ^* a^* j^* ≅ Δ^* b^*`, from `Δ ≫ a ≫ j = j = Δ ≫ b`. -/
def towerDiagonalIso :
    SpTowerShriek.pull l E b (o.geometry c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.snd c.g e)) ⋙
        SpTowerShriek.pull l E b (o.geometry c.selfGraph) ≅
      SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)) ⋙
        SpTowerShriek.pull l E b (o.geometry c.selfGraph) :=
  Functor.isoWhiskerLeft _ (o.comp _ _) ≪≫
    pullCompOfEq l E b o _ _ (by rw [c.selfGraph_snd, Category.id_comp]) ≪≫
    (pullCompOfEq l E b o _ _ c.selfGraph_fst).symm

/-- The tower kernel pre-unit `K ⟶ j^* j_! K ⟶ a_* a^* j^* j_! K ⟶ a_* Δ_* Δ^* a^* j^* j_! K ≅
a_* Δ_* Δ^* b^* j_! K`. -/
def towerKernelPreUnit :
    𝟭 (SpTowerShriek.D l E X) ⟶
      SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)) ⋙
        SpTowerShriek.pull l E b (o.geometry c.selfGraph) ⋙
        SpTowerShriek.push l E b (o.geometry c.selfGraph) ⋙
        SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)) :=
  (o.openOp c.i).derivedAdjunction.unit ≫
    Functor.whiskerLeft (SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry c.i))
      (SpTowerShriek.adjunction l E b (o.geometry (pullback.snd c.g e))).unit ≫
    Functor.whiskerLeft (SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.snd c.g e)))
      (Functor.whiskerRight (SpTowerShriek.adjunction l E b (o.geometry c.selfGraph)).unit
        (SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)))) ≫
    Functor.whiskerLeft (SpTowerShriek.openD l E b (o.openOp c.i))
      (Functor.whiskerRight (towerDiagonalIso l E c b o).hom
        (SpTowerShriek.push l E b (o.geometry c.selfGraph) ⋙
          SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))))

variable (q : Coordinates l E b)

/-- The tower base change map is invertible on extensions by zero of constructible towers. -/
theorem isIso_towerBaseChange_app_openD
    {M : spDerivedCoefficientTowers l E X (q.abelian X)}
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    IsIso ((towerBaseChange l E b o e c).app
      ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
        ((realization l E b X (q.abelian X)).functor.obj M))) := by
  refine isIso_of_forall_isIso_ev l E b q _ fun n ↦ ?_
  obtain ⟨og⟩ := nonempty_origin_realization l E b q hM n
  obtain ⟨N, hN, ⟨α⟩⟩ := exists_realization_openD l E b o c.i n _ og
  rw [isIso_evaluation_towerBaseChange_app_iff, ← NatTrans.isIso_app_iff_of_iso _ α]
  exact isIso_levelBaseChange_app l E b e c n N hN

/-- The source `N ↦ a_* Δ_* Δ^* N` of a diagonal kernel on towers. -/
abbrev towerKernelSource :
    spDerivedCoefficientTowers l E (pullback c.g e) (q.abelian _) ⥤
      spDerivedCoefficientTowers l E X (q.abelian X) :=
  (realization l E b _ (q.abelian _)).functor ⋙
    (SpTowerShriek.pull l E b (o.geometry c.selfGraph) ⋙
      SpTowerShriek.push l E b (o.geometry c.selfGraph) ⋙
      SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))) ⋙
    (realization l E b X (q.abelian X)).inverse

/-- The target `N ↦ (a_* N)(1)[2]` of a diagonal kernel on towers. -/
abbrev towerKernelTarget {ch : Chern l E X} (t : Twisting l E ch) :
    spDerivedCoefficientTowers l E (pullback c.g e) (q.abelian _) ⥤
      spDerivedCoefficientTowers l E X (q.abelian X) :=
  ((realization l E b _ (q.abelian _)).functor ⋙
      SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)) ⋙
      (realization l E b X (q.abelian X)).inverse) ⋙
    towerTwist l E b q t ⋙ shiftFunctor _ (2 : ℤ)

/-- The tower base change map, on extensions by zero of constructible towers, as an isomorphism.
-/
def towerBaseChangeOpenIso :
    (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor ⋙
        SpTowerShriek.openD l E b (o.openOp c.i)) ⋙
      (SpTowerShriek.push l E b (o.geometry c.g) ⋙ SpTowerShriek.pull l E b (o.geometry e)) ≅
    (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor ⋙
        SpTowerShriek.openD l E b (o.openOp c.i)) ⋙
      (SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)) ⋙
        SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))) :=
  haveI : ∀ M, IsIso ((Functor.whiskerLeft (inclusion l E b q X ⋙
      (realization l E b X (q.abelian X)).functor ⋙ SpTowerShriek.openD l E b (o.openOp c.i))
      (towerBaseChange l E b o e c)).app M) :=
    fun M ↦ isIso_towerBaseChange_app_openD l E c b o q M.2
  haveI := NatIso.isIso_of_isIso_app (Functor.whiskerLeft (inclusion l E b q X ⋙
      (realization l E b X (q.abelian X)).functor ⋙ SpTowerShriek.openD l E b (o.openOp c.i))
      (towerBaseChange l E b o e c))
  asIso (Functor.whiskerLeft _ (towerBaseChange l E b o e c))

/-- The first part `M ⟶ a_* Δ_* Δ^* (b^* j_! M)` of the tower kernel unit, in the coordinates of
the source of a diagonal kernel. -/
def towerKernelUnitSource :
    inclusion l E b q X ⟶ inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor ⋙
      SpTowerShriek.openD l E b (o.openOp c.i) ⋙
      SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)) ⋙
      (realization l E b _ (q.abelian _)).inverse ⋙ towerKernelSource l E c b o q :=
  Functor.whiskerLeft (inclusion l E b q X) (realization l E b X (q.abelian X)).unitIso.hom ≫
    Functor.whiskerLeft (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor)
      (Functor.whiskerRight (towerKernelPreUnit l E c b o)
        (realization l E b X (q.abelian X)).inverse) ≫
    Functor.whiskerLeft (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor ⋙
        SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)))
      (Functor.whiskerRight (realization l E b _ (q.abelian _)).counitIso.inv
        (SpTowerShriek.pull l E b (o.geometry c.selfGraph) ⋙
          SpTowerShriek.push l E b (o.geometry c.selfGraph) ⋙
          SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)) ⋙
          (realization l E b X (q.abelian X)).inverse))

/-- The last part `a_* b^* j_! M ≅ e^* p_* j_! M` of the tower kernel unit: the inverse of base
change. -/
def towerKernelUnitTarget :
    inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor ⋙
        SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)) ⋙
        (realization l E b _ (q.abelian _)).inverse ⋙
        (realization l E b _ (q.abelian _)).functor ⋙
        SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)) ⋙
        (realization l E b X (q.abelian X)).inverse ⟶
      inclusion l E b q X ⋙ F l E b o q c ⋙ etalePullback l E b o q e :=
  Functor.whiskerLeft (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor ⋙
      SpTowerShriek.openD l E b (o.openOp c.i) ⋙
      SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)))
    (Functor.whiskerRight (realization l E b _ (q.abelian _)).counitIso.hom
      (SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)) ⋙
        (realization l E b X (q.abelian X)).inverse)) ≫
    Functor.whiskerRight (towerBaseChangeOpenIso l E c b o q).inv
      (realization l E b X (q.abelian X)).inverse ≫
    Functor.whiskerLeft (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor ⋙
        SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.push l E b (o.geometry c.g))
      (Functor.whiskerRight (realization l E b Y (q.abelian Y)).counitIso.inv
        (SpTowerShriek.pull l E b (o.geometry e) ⋙ (realization l E b X (q.abelian X)).inverse))

/-- The tower kernel unit `M ⟶ (e^* p_* j_! M)(1)[2]` on constructible towers of a diagonal
kernel `κ`: the kernel pre-unit, the kernel, and the inverse of base change. -/
def towerKernelUnit {ch : Chern l E X} (t : Twisting l E ch)
    (κ : towerKernelSource l E c b o q ⟶ towerKernelTarget l E c b o q t) :
    inclusion l E b q X ⟶ inclusion l E b q X ⋙ F l E b o q c ⋙ twistedPullback l E b o q e t :=
  towerKernelUnitSource l E c b o q ≫
    Functor.whiskerLeft (inclusion l E b q X ⋙ (realization l E b X (q.abelian X)).functor ⋙
        SpTowerShriek.openD l E b (o.openOp c.i) ⋙
        SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e)) ⋙
        (realization l E b _ (q.abelian _)).inverse) κ ≫
    Functor.whiskerRight (towerKernelUnitTarget l E c b o q)
      (towerTwist l E b q t ⋙ shiftFunctor _ (2 : ℤ))


/-- Level `n` evaluation of the source of a diagonal kernel on towers. -/
def towerKernelSourceEvaluationIso (n : ℕ) :
    towerKernelSource l E c b o q ⋙ spDerivedCoefficientEvaluation l E X (q.abelian X) n ≅
      spDerivedCoefficientEvaluation l E _ (q.abelian _) n ⋙ levelKernelSource l E c n :=
  realizationConjugateEvaluationIso l E b q n
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (SpTowerShriek.pull l E b (o.geometry c.selfGraph))
        (Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft (SpTowerShriek.push l E b (o.geometry c.selfGraph))
            ((o.geometry (pullback.snd c.g e)).pushEvaluation n) ≪≫
          (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight ((o.geometry c.selfGraph).pushEvaluation n)
            (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
              (pullback.snd c.g e)).rightDerivedFunctor ≪≫
          Functor.associator _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight ((o.geometry c.selfGraph).pullEvaluation n) _ ≪≫
      Functor.associator _ _ _)

/-- Level `n` evaluation of the target of a diagonal kernel on towers. -/
def towerKernelTargetEvaluationIso (hX : IsUnit (l : Γ(X, ⊤))) {ch : Chern l E X}
    (t : Twisting l E ch) (n : ℕ) :
    towerKernelTarget l E c b o q t ⋙ spDerivedCoefficientEvaluation l E X (q.abelian X) n ≅
      spDerivedCoefficientEvaluation l E _ (q.abelian _) n ⋙ levelKernelTarget l E c hX ch n :=
  letI := (levelTwist_exact l E hX ch n).1
  letI := (levelTwist_exact l E hX ch n).2.1
  letI := (levelTwist_exact l E hX ch n).2.2
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).commShiftIso (2 : ℤ)) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (towerTwistEvaluationIso l E b q hX t n) _ ≪≫
      Functor.associator _ _ _) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (realizationConjugateEvaluationIso l E b q n
      ((o.geometry (pullback.snd c.g e)).pushEvaluation n)) _ ≪≫
    Functor.associator _ _ _

/-- The level `n` comparison `Ev_n (R M) ≅ ev_n M` of a tower, as an isomorphism of level `n`
complexes. -/
def levelComparisonIso (n : ℕ) (M : spDerivedCoefficientTowers l E X (q.abelian X)) :
    @Iso (proEtaleDerivedCategory X (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E X n).obj ((realization l E b X (q.abelian X)).functor.obj M))
      ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M) :=
  (levelComparison l E b q X n).app M

/-- Level `n` evaluation of the extension by zero of a tower, as an isomorphism of level `n`
complexes. -/
def openEvaluationIso (n : ℕ) (K : SpTowerShriek.D l E X) :
    @Iso (proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E c.Z n).obj ((SpTowerShriek.openD l E b (o.openOp c.i)).obj K))
      ((levelOpen l E c b n).obj ((SpTowerShriek.Ev l E X n).obj K)) :=
  (SpTowerShriek.openEvaluation l E b (o.openOp c.i) n).app K

/-- The level `n` comparison `Ev_n Y ≅ ev_n (R⁻¹ Y)` for a tower `Y` in strict system
coordinates, as an isomorphism of level `n` complexes. -/
def levelRealizationIso {T : Scheme.{u}} (n : ℕ) (Y : SpTowerShriek.D l E T) :
    @Iso (proEtaleDerivedCategory T (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E T n).obj Y)
      ((spDerivedCoefficientEvaluation l E T (q.abelian T) n).obj
        ((realization l E b T (q.abelian T)).inverse.obj Y)) :=
  (SpTowerShriek.Ev l E T n).mapIso ((realization l E b T (q.abelian T)).counitIso.app Y).symm ≪≫
    (levelComparison l E b q T n).app _

/-- Level `n` evaluation of the inverse image of a tower, as an isomorphism of level `n`
complexes. -/
def pullEvaluationIso {T T' : Scheme.{u}} (f : T' ⟶ T) (n : ℕ) (Y : SpTowerShriek.D l E T) :
    @Iso (proEtaleDerivedCategory T' (SpTowerShriek.R l E n)) _
      ((SpTowerShriek.Ev l E T' n).obj ((SpTowerShriek.pull l E b (o.geometry f)).obj Y))
      ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).obj
        ((SpTowerShriek.Ev l E T n).obj Y)) :=
  ((o.geometry f).pullEvaluation n).app Y

/-- The level `n` comparison `b^* j_! (ev_n M) ≅ ev_n (b^* j_! M)` at which the diagonal kernel
is evaluated in the tower kernel unit of `M`. -/
def towerKernelPointIso (n : ℕ) (M : spDerivedCoefficientTowers l E X (q.abelian X)) :
    @Iso (proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n)) _
      ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e)).obj
        ((levelOpen l E c b n).obj ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M)))
      ((spDerivedCoefficientEvaluation l E _ (q.abelian _) n).obj
        ((realization l E b _ (q.abelian _)).inverse.obj
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
            ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
              ((realization l E b X (q.abelian X)).functor.obj M))))) :=
  (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (pullback.fst c.g e)).mapIso
      ((levelOpen l E c b n).mapIso (levelComparisonIso l E b q n M).symm ≪≫
        (openEvaluationIso l E c b o n _).symm) ≪≫
    (pullEvaluationIso l E b o (pullback.fst c.g e) n _).symm ≪≫ levelRealizationIso l E b q n _

/-- Level formula for the first part of the tower kernel unit: it is the level `n` diagonal
unit. -/
theorem towerKernelUnitSource_evaluation (n : ℕ)
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerKernelUnitSource l E c b o q).app ⟨M, hM⟩) ≫
      (towerKernelSourceEvaluationIso l E c b o q n).hom.app _ =
    (levelDiagonalUnit l E c b n).app
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M) ≫
      (levelKernelSource l E c n).map (towerKernelPointIso l E c b o q n M).hom := by
  sorry

/-- Level formula for the last part of the tower kernel unit: followed by base change, it is the
comparison of the evaluation points. -/
theorem towerKernelUnitTarget_evaluation (hX : IsUnit (l : Γ(X, ⊤))) {ch : Chern l E X}
    (t : Twisting l E ch) (n : ℕ)
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerTwist l E b q t ⋙ shiftFunctor _ (2 : ℤ)).map
          ((towerKernelUnitTarget l E c b o q).app ⟨M, hM⟩)) ≫
      (twistedPullbackEvaluationIso l E b o q e hX t n).hom.app ((F l E b o q c).obj M) ≫
      (levelTwistedPullback l E e hX ch n).map
        ((compactSupportEvaluationIso l E b o q c n).hom.app M) ≫
      (levelTwistShift l E hX ch n).map ((levelBaseChange l E e c n).app
        ((levelOpen l E c b n).obj
          ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M))) =
    (towerKernelTargetEvaluationIso l E c b o q hX t n).hom.app _ ≫
      (levelKernelTarget l E c hX ch n).map (towerKernelPointIso l E c b o q n M).inv := by
  sorry

/-- Composing three commutative squares. -/
private theorem comp_eq_of_squares {C : Type*} [Category* C]
    {A B B' Cc C' P Q : C} (S : A ⟶ B) (K : B ⟶ Cc) (T : Cc ⟶ Q) (s : B ⟶ B') (t : Cc ⟶ C')
    (D : A ⟶ P) (ks : P ⟶ B') (kn' : B' ⟶ C') (kn : P ⟶ Q) (kt : Q ⟶ C') (kti : C' ⟶ Q)
    (h₁ : S ≫ s = D ≫ ks) (h₂ : T = t ≫ kti) (h₃ : K ≫ t = s ≫ kn') (h₄ : ks ≫ kn' = kn ≫ kt)
    (h₅ : kt ≫ kti = 𝟙 _) : S ≫ K ≫ T = D ≫ kn := by
  rw [h₂, reassoc_of% h₃, reassoc_of% h₁, reassoc_of% h₄, h₅, Category.comp_id]

/-- **Level formula for the tower kernel unit.** If the diagonal kernel `κ` on towers is given at
level `n` by the level `n` diagonal kernel `κn`, then the level `n` evaluation of the tower kernel
unit, followed by base change, is the level `n` kernel pre-unit of `κn`. -/
theorem towerKernelUnit_evaluation (hX : IsUnit (l : Γ(X, ⊤))) {ch : Chern l E X}
    (t : Twisting l E ch) (κ : towerKernelSource l E c b o q ⟶ towerKernelTarget l E c b o q t)
    (n : ℕ) (κn : levelKernelSource l E c n ⟶ levelKernelTarget l E c hX ch n)
    (hκ : ∀ N, (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map (κ.app N) ≫
        (towerKernelTargetEvaluationIso l E c b o q hX t n).hom.app N =
      (towerKernelSourceEvaluationIso l E c b o q n).hom.app N ≫
        κn.app ((spDerivedCoefficientEvaluation l E _ (q.abelian _) n).obj N))
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerKernelUnit l E c b o q t κ).app ⟨M, hM⟩) ≫
      (twistedPullbackEvaluationIso l E b o q e hX t n).hom.app ((F l E b o q c).obj M) ≫
      (levelTwistedPullback l E e hX ch n).map
        ((compactSupportEvaluationIso l E b o q c n).hom.app M) ≫
      (levelTwistShift l E hX ch n).map ((levelBaseChange l E e c n).app
        ((levelOpen l E c b n).obj
          ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M))) =
    levelKernelPreUnit l E c b hX ch n κn
      ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M) := by
  have h₁ := towerKernelUnitSource_evaluation l E c b o q n M hM
  have h₂ := towerKernelUnitTarget_evaluation l E c b o q hX t n M hM
  have h₃ := hκ (((realization l E b _ (q.abelian _)).inverse.obj
    ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj
      ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
        ((realization l E b X (q.abelian X)).functor.obj M)))))
  have h₄ := κn.naturality (towerKernelPointIso l E c b o q n M).hom
  simp only [towerKernelUnit, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.map_comp, Category.assoc]
  exact comp_eq_of_squares _ _ _ _ _ _ _ _ _ _ _ h₁ (by simpa only [Category.assoc] using h₂) h₃ h₄
    (by rw [← Functor.map_comp, Iso.hom_inv_id]; exact CategoryTheory.Functor.map_id _ _)

/-- Invertibility of the level `n` base change map transports along isomorphisms. -/
theorem isIso_levelBaseChange_app_of_iso (n : ℕ)
    {A B : proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n)} (f : A ≅ B)
    (h : IsIso ((levelBaseChange l E e c n).app A)) :
    IsIso ((levelBaseChange l E e c n).app B) :=
  (NatTrans.isIso_app_iff_of_iso _ f).1 h

/-- Invertibility of the level `n` base change map on level `n` extensions by zero transports
along isomorphisms. -/
theorem isIso_levelBaseChange_app_levelOpen_of_iso (n : ℕ)
    {A B : proEtaleDerivedCategory X (SpTowerShriek.R l E n)} (f : A ≅ B)
    (h : IsIso ((levelBaseChange l E e c n).app ((levelOpen l E c b n).obj A))) :
    IsIso ((levelBaseChange l E e c n).app ((levelOpen l E c b n).obj B)) :=
  isIso_levelBaseChange_app_of_iso l E c n ((levelOpen l E c b n).mapIso f) h

include o in
/-- The level `n` base change map is invertible on the level `n` extension by zero of the level
`n` evaluation of a constructible tower. -/
theorem isIso_levelBaseChange_app_levelOpen (n : ℕ)
    {M : spDerivedCoefficientTowers l E X (q.abelian X)}
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    IsIso ((levelBaseChange l E e c n).app
      ((levelOpen l E c b n).obj
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M))) := by
  refine isIso_levelBaseChange_app_levelOpen_of_iso l E c b n (levelComparisonIso l E b q n M) ?_
  refine isIso_levelBaseChange_app_of_iso l E c n (openEvaluationIso l E c b o n _) ?_
  have := isIso_towerBaseChange_app_openD l E c b o q hM
  exact (isIso_evaluation_towerBaseChange_app_iff l E b o e c n _).1 inferInstance
/-- **Level formula for the kernel unit, unit form.** If the level `n` kernel pre-unit of a level
`n` diagonal kernel realizing `κ` is `U` followed by base change, then the level `n` evaluation of
the tower kernel unit of `κ` (with the twisted pullback formed along any `f = e`) is `U`. -/
theorem levelFormula_towerKernelUnit {f : X ⟶ Y} (h : e = f) (hX : IsUnit (l : Γ(X, ⊤)))
    {ch : Chern l E X} (t : Twisting l E ch)
    (κ : towerKernelSource l E c b o q ⟶ towerKernelTarget l E c b o q t)
    (n : ℕ) (κn : levelKernelSource l E c n ⟶ levelKernelTarget l E c hX ch n)
    (hκ : ∀ N, (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map (κ.app N) ≫
        (towerKernelTargetEvaluationIso l E c b o q hX t n).hom.app N =
      (towerKernelSourceEvaluationIso l E c b o q n).hom.app N ≫
        κn.app ((spDerivedCoefficientEvaluation l E _ (q.abelian _) n).obj N))
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M)
    (U : (spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M ⟶
      (levelTwistedPullback l E f hX ch n).obj ((SpTowerShriek.finiteF l E b c n).obj
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M)))
    (hU : levelKernelPreUnit l E c b hX ch n κn
        ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M) =
      U ≫ (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hX ch n) h.symm)).app _ ≫
        (levelTwistShift l E hX ch n).map ((levelBaseChange l E e c n).app
          ((levelOpen l E c b n).obj
            ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M)))) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerKernelUnit l E c b o q t κ ≫
          Functor.whiskerLeft (inclusion l E b q X ⋙ F l E b o q c)
          (eqToHom (congrArg (fun f ↦ twistedPullback l E b o q f t) h))).app ⟨M, hM⟩) ≫
      (twistedPullbackEvaluationIso l E b o q f hX t n).hom.app ((F l E b o q c).obj M) ≫
      (levelTwistedPullback l E f hX ch n).map
        ((compactSupportEvaluationIso l E b o q c n).hom.app M) = U := by
  subst h
  have := isIso_levelBaseChange_app_levelOpen l E c b o q n hM
  have key := towerKernelUnit_evaluation l E c b o q hX t κ n κn hκ M hM
  rw [hU] at key
  simp only [eqToHom_refl, NatTrans.id_app, Category.id_comp] at key
  simp only [← Category.assoc] at key
  rw [cancel_mono] at key
  simpa using key

end Tower

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
