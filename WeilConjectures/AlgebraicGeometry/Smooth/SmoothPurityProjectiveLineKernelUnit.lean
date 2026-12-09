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

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelKernelPreUnit`: the level `n` kernel unit
  before the inverse of base change.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerKernelUnit`: the kernel unit on constructible
  towers.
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

/-- The left adjoint of an adjunction. -/
abbrev _root_.CategoryTheory.Adjunction.leftAdjointFunctor {C D : Type*} [Category* C] [Category* D]
    {L : C ⥤ D} {R : D ⥤ C} (_ : L ⊣ R) : C ⥤ D := L

/-- Level `n` extension by zero along the open immersion `j` of the compactification. -/
abbrev levelOpen :
    proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory c.Z (SpTowerShriek.R l E n) :=
  (SpTowerShriek.comparisonLevelOpenAdjunction l E b c.i n).leftAdjointFunctor

/-- The level `n` derived inverse image and direct image adjunction along `f`. -/
abbrev levelGeometryAdjunction {X' Y' : Scheme.{u}} (f : X' ⟶ Y') :=
  (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).mapDerivedCategoryRightDerivedAdjunction

/-- The level `n` kernel pre-unit
`K ⟶ j^* j_! K ⟶ a_* a^* j^* j_! K ⟶ a_* Δ_* Δ^* a^* j^* j_! K ≅ a_* Δ_* Δ^* b^* j_! K ⟶
(a_* b^* j_! K)(1)[2]` of a level `n` diagonal kernel `κ`. Followed by the inverse of base change,
it is the kernel unit `K ⟶ (e^* p_* j_! K)(1)[2]`. -/
def levelKernelPreUnit (κ : levelKernelSource l E c n ⟶ levelKernelTarget l E c hX ch n)
    (K : proEtaleDerivedCategory X (SpTowerShriek.R l E n)) :
    K ⟶ (levelKernelTarget l E c hX ch n).obj
      ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        (pullback.fst c.g e)).obj ((levelOpen l E c b n).obj K)) :=
  (SpTowerShriek.comparisonLevelOpenAdjunction l E b c.i n).unit.app K ≫
    (levelGeometryAdjunction l E n (pullback.snd c.g e)).unit.app _ ≫
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd c.g e)).rightDerivedFunctor.map
      ((levelGeometryAdjunction l E n c.selfGraph).unit.app _) ≫
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd c.g e)).rightDerivedFunctor.map
      ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor.map
        ((levelDiagonalIso l E c n).hom.app ((levelOpen l E c b n).obj K))) ≫
    κ.app _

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

/-- The tower kernel unit `M ⟶ (e^* p_* j_! M)(1)[2]` on constructible towers of a diagonal
kernel `κ`: the kernel pre-unit, the kernel, and the inverse of base change. -/
def towerKernelUnit {ch : Chern l E X} (t : Twisting l E ch)
    (κ : towerKernelSource l E c b o q ⟶ towerKernelTarget l E c b o q t) :
    inclusion l E b q X ⟶ inclusion l E b q X ⋙ F l E b o q c ⋙ twistedPullback l E b o q e t where
  app M :=
    (realization l E b X (q.abelian X)).unitIso.hom.app M.1 ≫
      (realization l E b X (q.abelian X)).inverse.map
        ((towerKernelPreUnit l E c b o).app ((realization l E b X (q.abelian X)).functor.obj M.1)) ≫
      (realization l E b X (q.abelian X)).inverse.map
        ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).map
          ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).map
            ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).map
              ((realization l E b _ (q.abelian _)).counitIso.inv.app _)))) ≫
      κ.app _ ≫
      (shiftFunctor _ (2 : ℤ)).map ((towerTwist l E b q t).map
        ((realization l E b X (q.abelian X)).inverse.map
          ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).map
              ((realization l E b _ (q.abelian _)).counitIso.hom.app _) ≫
            @inv _ _ _ _ ((towerBaseChange l E b o e c).app
              ((SpTowerShriek.openD l E b (o.openOp c.i)).obj
                ((realization l E b X (q.abelian X)).functor.obj M.1))) (isIso_towerBaseChange_app_openD l E c b o q M.2) ≫
            (SpTowerShriek.pull l E b (o.geometry e)).map
              ((realization l E b Y (q.abelian Y)).counitIso.inv.app _))))
  naturality M M' f := by
    sorry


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
        ((levelOpen l E c b n).obj ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M))) =
    levelKernelPreUnit l E c b hX ch n κn
      ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M) := by
  sorry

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

include o in
/-- The level `n` base change map is invertible on the level `n` extension by zero of the level
`n` evaluation of a constructible tower. -/
theorem isIso_levelBaseChange_app_levelOpen (n : ℕ)
    {M : spDerivedCoefficientTowers l E X (q.abelian X)}
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    IsIso ((levelBaseChange l E e c n).app
      ((levelOpen l E c b n).obj ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M))) := by
  refine isIso_levelBaseChange_app_levelOpen_of_iso l E c b n (levelComparisonIso l E b q n M) ?_
  refine isIso_levelBaseChange_app_of_iso l E c n (openEvaluationIso l E c b o n _) ?_
  have := isIso_towerBaseChange_app_openD l E c b o q hM
  exact (isIso_evaluation_towerBaseChange_app_iff l E b o e c n _).1 inferInstance

/-- Changing the morphism along which the twisted pullback is formed commutes with the level `n`
evaluation. -/
@[reassoc]
theorem twistedPullbackEvaluationIso_eqToHom {f f' : X ⟶ Y} (h : f = f')
    (hX : IsUnit (l : Γ(X, ⊤))) {ch : Chern l E X} (t : Twisting l E ch) (n : ℕ)
    (K : spDerivedCoefficientTowers l E Y (q.abelian Y)) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((eqToHom (congrArg (fun f ↦ twistedPullback l E b o q f t) h)).app K) ≫
      (twistedPullbackEvaluationIso l E b o q f' hX t n).hom.app K =
    (twistedPullbackEvaluationIso l E b o q f hX t n).hom.app K ≫
      (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hX ch n) h)).app
        ((spDerivedCoefficientEvaluation l E Y (q.abelian Y) n).obj K) := by
  subst h
  simp
/-- Composing a map into the twisted pullback along `f` with the change of morphism `f = f'`
changes its level `n` formula by the corresponding change of the level `n` twisted pullback. -/
theorem levelFormula_comp_eqToHom {f f' : X ⟶ Y} (h : f = f') (hX : IsUnit (l : Γ(X, ⊤)))
    {ch : Chern l E X} (t : Twisting l E ch) {c' : Compactification e} (n : ℕ)
    (η : inclusion l E b q X ⟶ inclusion l E b q X ⋙ F l E b o q c' ⋙ twistedPullback l E b o q f t)
    (M : spDerivedCoefficientTowers l E X (q.abelian X))
    (hM : spConstructibleTorTowers l E X (q.abelian X) M) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((η ≫ Functor.whiskerLeft (inclusion l E b q X ⋙ F l E b o q c')
          (eqToHom (congrArg (fun f ↦ twistedPullback l E b o q f t) h))).app ⟨M, hM⟩) ≫
      (twistedPullbackEvaluationIso l E b o q f' hX t n).hom.app ((F l E b o q c').obj M) ≫
      (levelTwistedPullback l E f' hX ch n).map
        ((compactSupportEvaluationIso l E b o q c' n).hom.app M) =
    ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).map (η.app ⟨M, hM⟩) ≫
      (twistedPullbackEvaluationIso l E b o q f hX t n).hom.app ((F l E b o q c').obj M) ≫
      (levelTwistedPullback l E f hX ch n).map
        ((compactSupportEvaluationIso l E b o q c' n).hom.app M)) ≫
      (eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hX ch n) h)).app _ := by
  subst h
  simp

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
          ((levelOpen l E c b n).obj ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).obj M)))) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerKernelUnit l E c b o q t κ ≫ Functor.whiskerLeft (inclusion l E b q X ⋙ F l E b o q c)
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
