/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerClassKernel
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerGeometryAdjunctionEvaluation
public import WeilConjectures.CategoryTheory.Adjunction.UnitIsoDescent

/-!
# Levels of the twist comparisons along a morphism

Let `g` be a geometry of `f : X ⟶ Y` on strict towers, and `v` a pullback of the Tate twistings
`t_Y`, `t_X` along it, with derived comparison `t_Y ⋙ f^* ≅ f^* ⋙ t_X`
(`SpTowerClasses.PositivePullback.derivedIso`). If `ℓ` is invertible on `X` and `Y`, we compute
its level `n` evaluation: it is a natural isomorphism
`levelPositivePullbackIso : (- ⊗ L_{Y,n}) ⋙ Lf^* ≅ Lf^* ⋙ (- ⊗ L_{X,n})` of the level `n`
twists and derived pullbacks, read through the evaluation comparisons of the twists and of the
inverse image. The level isomorphism is obtained by descending the evaluated comparison along
level `n` evaluation, using any left adjoint of level evaluation with invertible unit; it does
not depend on that choice (`levelPositivePullbackIso_eq`).

For a morphism `a : W ⟶ X` of the recorded operations, the comparison
`twistPushIso : t_W ⋙ a_* ≅ a_* ⋙ t_X` is the inverse of the mate of `v.derivedIso`; at level
`n` it is the inverse of the mate of `levelPositivePullbackIso` for the level adjunction
`La^* ⊣ Ra_*`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelPositivePullbackIso`: the level `n` twist
  comparison.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistPushMate`: its mate for the level
  adjunction, the level `n` comparison of twists and direct images.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_derivedIso_hom_app`: the level formula for
  `v.derivedIso`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_twistPushIso_hom_app`: the level formula for
  `twistPushIso`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- Level `n` evaluation of the Tate twist of strict towers is the derived tensor product with
the level `n` Tate line: the localization of `twistEvaluationIso`. -/
def derivedTwistEvaluationIso {T : Scheme.{u}} (hT : IsUnit (l : Γ(T, ⊤))) {c : Chern l E T}
    (t : Twisting l E c) (n : ℕ) :
    letI := (levelTwist_exact l E hT c n).1
    letI := (levelTwist_exact l E hT c n).2.1
    letI := (levelTwist_exact l E hT c n).2.2
    t.T l E ⋙ SpTowerShriek.Ev l E T n ≅
      SpTowerShriek.Ev l E T n ⋙ (levelTwist l E c n).mapDerivedCategory :=
  letI := (levelTwist_exact l E hT c n).1
  letI := (levelTwist_exact l E hT c n).2.1
  letI := (levelTwist_exact l E hT c n).2.2
  Functor.mapDerivedCategorySquareIso (twistEvaluationIso l E t n)

section Geometry

variable {b : SpTowerShriek.Base l E} {X Y : Scheme.{u}} {f : X ⟶ Y}
  {g : SpTowerShriek.Geometry l E b f} {cY : Chern l E Y} {cX : Chern l E X}
  {tY : Twisting l E cY} {tX : Twisting l E cX} {p : LinePullback l E f g cY cX}

/-- The comparison `v.derivedIso` of the twists with the inverse image, read through level `n`
evaluation: `Ev_n ⋙ (- ⊗ L_{Y,n}) ⋙ Lf^* ≅ Ev_n ⋙ Lf^* ⋙ (- ⊗ L_{X,n})`. -/
def evaluatedPositivePullbackIso (v : PositivePullback l E f g tY tX p)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ) :
    letI := (levelTwist_exact l E hY cY n).1
    letI := (levelTwist_exact l E hY cY n).2.1
    letI := (levelTwist_exact l E hY cY n).2.2
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    SpTowerShriek.Ev l E Y n ⋙ (levelTwist l E cY n).mapDerivedCategory ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f ≅
      SpTowerShriek.Ev l E Y n ⋙ proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f ⋙
        (levelTwist l E cX n).mapDerivedCategory :=
  letI := (levelTwist_exact l E hY cY n).1
  letI := (levelTwist_exact l E hY cY n).2.1
  letI := (levelTwist_exact l E hY cY n).2.2
  letI := (levelTwist_exact l E hX cX n).1
  letI := (levelTwist_exact l E hX cX n).2.1
  letI := (levelTwist_exact l E hX cX n).2.2
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (derivedTwistEvaluationIso l E hY tY n).symm _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (tY.T l E) (g.pullEvaluation n).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (v.derivedIso l E) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedTwistEvaluationIso l E hX tX n) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (g.pullEvaluation n) _ ≪≫
    Functor.associator _ _ _

/-- **The level `n` twist comparison along a morphism.** The isomorphism
`(- ⊗ L_{Y,n}) ⋙ Lf^* ≅ Lf^* ⋙ (- ⊗ L_{X,n})` of level `n` derived functors obtained from the
comparison `v.derivedIso` of strict towers: `evaluatedPositivePullbackIso` descended along level
`n` evaluation, by a left adjoint `L ⊣ Ev_n` with invertible unit. It does not depend on that
adjunction (`levelPositivePullbackIso_eq`). -/
def levelPositivePullbackIso (v : PositivePullback l E f g tY tX p)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E Y}
    (adj : L ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj.unit] :
    letI := (levelTwist_exact l E hY cY n).1
    letI := (levelTwist_exact l E hY cY n).2.1
    letI := (levelTwist_exact l E hY cY n).2.2
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    (levelTwist l E cY n).mapDerivedCategory ⋙
        proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f ≅
      proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f ⋙
        (levelTwist l E cX n).mapDerivedCategory :=
  adj.isoOfWhiskerLeft (evaluatedPositivePullbackIso l E v hY hX n)

/-- On the level `n` evaluation of a tower, `levelPositivePullbackIso` is
`evaluatedPositivePullbackIso`. -/
theorem levelPositivePullbackIso_hom_app_ev (v : PositivePullback l E f g tY tX p)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E Y}
    (adj : L ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj.unit] (M : SpTowerShriek.D l E Y) :
    (levelPositivePullbackIso l E v hY hX n adj).hom.app ((SpTowerShriek.Ev l E Y n).obj M) =
      (evaluatedPositivePullbackIso l E v hY hX n).hom.app M :=
  adj.isoOfWhiskerLeft_hom_app_obj _ M

/-- `levelPositivePullbackIso` does not depend on the chosen left adjoint of level
evaluation. -/
theorem levelPositivePullbackIso_eq (v : PositivePullback l E f g tY tX p)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    {L L' : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E Y}
    (adj : L ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj.unit]
    (adj' : L' ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj'.unit] :
    levelPositivePullbackIso l E v hY hX n adj = levelPositivePullbackIso l E v hY hX n adj' :=
  Iso.ext (Adjunction.natTrans_ext_of_app_obj adj fun M ↦ by
    rw [levelPositivePullbackIso_hom_app_ev, levelPositivePullbackIso_hom_app_ev])

/-- **Level formula for the twist comparison along a morphism.** At level `n`, the comparison
`v.derivedIso : t_Y ⋙ f^* ≅ f^* ⋙ t_X` is the level `n` comparison `levelPositivePullbackIso`,
through the evaluation comparisons of the inverse image and of the twists. -/
theorem ev_map_derivedIso_hom_app (v : PositivePullback l E f g tY tX p)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E Y}
    (adj : L ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj.unit] (M : SpTowerShriek.D l E Y) :
    letI := (levelTwist_exact l E hY cY n).1
    letI := (levelTwist_exact l E hY cY n).2.1
    letI := (levelTwist_exact l E hY cY n).2.2
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    (SpTowerShriek.Ev l E X n).map ((v.derivedIso l E).hom.app M) =
      (g.pullEvaluation n).hom.app ((tY.T l E).obj M) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).map
          ((derivedTwistEvaluationIso l E hY tY n).hom.app M) ≫
        (levelPositivePullbackIso l E v hY hX n adj).hom.app
          ((SpTowerShriek.Ev l E Y n).obj M) ≫
        (levelTwist l E cX n).mapDerivedCategory.map ((g.pullEvaluation n).inv.app M) ≫
        (derivedTwistEvaluationIso l E hX tX n).inv.app
          ((SpTowerShriek.pull l E b g).obj M) := by
  rw [levelPositivePullbackIso_hom_app_ev]
  simp [evaluatedPositivePullbackIso]

/-- The level `n` comparison `Rf_* ⋙ (- ⊗ L_{Y,n}) ⟶ (- ⊗ L_{X,n}) ⋙ Rf_*` of the twists with
the derived direct image: the mate of `levelPositivePullbackIso` for the level adjunction
`Lf^* ⊣ Rf_*`. -/
def levelTwistPushMate (v : PositivePullback l E f g tY tX p)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E Y}
    (adj : L ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj.unit] :
    letI := (levelTwist_exact l E hY cY n).1
    letI := (levelTwist_exact l E hY cY n).2.1
    letI := (levelTwist_exact l E hY cY n).2.2
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    TwoSquare (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor
      (levelTwist l E cX n).mapDerivedCategory (levelTwist l E cY n).mapDerivedCategory
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor :=
  letI := (levelTwist_exact l E hY cY n).1
  letI := (levelTwist_exact l E hY cY n).2.1
  letI := (levelTwist_exact l E hY cY n).2.2
  letI := (levelTwist_exact l E hX cX n).1
  letI := (levelTwist_exact l E hX cX n).2.1
  letI := (levelTwist_exact l E hX cX n).2.2
  let A := (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f)
    |>.mapDerivedCategoryRightDerivedAdjunction
  mateEquiv A A (levelPositivePullbackIso l E v hY hX n adj).hom

/-- **Level formula for the mate of the twist comparison.** At level `n`, the mate
`f_* ⋙ t_Y ⟶ t_X ⋙ f_*` of `v.derivedIso` is the level mate `levelTwistPushMate`, through the
evaluation comparisons of the direct image and of the twists. -/
theorem ev_map_mateEquiv_derivedIso_app (v : PositivePullback l E f g tY tX p)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E Y}
    (adj : L ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj.unit] (N : SpTowerShriek.D l E X) :
    letI := (levelTwist_exact l E hY cY n).1
    letI := (levelTwist_exact l E hY cY n).2.1
    letI := (levelTwist_exact l E hY cY n).2.2
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    (SpTowerShriek.Ev l E Y n).map ((mateEquiv (SpTowerShriek.adjunction l E b g)
        (SpTowerShriek.adjunction l E b g) (v.derivedIso l E).hom).app N) ≫
        (g.pushEvaluation n).hom.app ((tX.T l E).obj N) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor.map
          ((derivedTwistEvaluationIso l E hX tX n).hom.app N) =
      (derivedTwistEvaluationIso l E hY tY n).hom.app ((SpTowerShriek.push l E b g).obj N) ≫
        (levelTwist l E cY n).mapDerivedCategory.map ((g.pushEvaluation n).hom.app N) ≫
        (levelTwistPushMate l E v hY hX n adj).app ((SpTowerShriek.Ev l E X n).obj N) :=
  map_mateEquiv_app_comp (SpTowerShriek.Ev l E Y n) (SpTowerShriek.Ev l E X n)
    (SpTowerShriek.adjunction l E b g)
    (proEtaleConstantRingAdjunction _ f).mapDerivedCategoryRightDerivedAdjunction
    (g.pullEvaluation n) (g.pushEvaluation n)
    (SpTowerShriek.geometry_adjunction_evaluation l E b g n).2
    (derivedTwistEvaluationIso l E hY tY n) (derivedTwistEvaluationIso l E hX tX n)
    (v.derivedIso l E).hom (levelPositivePullbackIso l E v hY hX n adj).hom
    (ev_map_derivedIso_hom_app l E v hY hX n adj) N

end Geometry

section TwistPush

variable (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
  {X W : Scheme.{u}} {a : W ⟶ X} {cX : Chern l E X} {cW : Chern l E W}
  {tX : Twisting l E cX} {tW : Twisting l E cW} {p : LinePullback l E a (o.geometry a) cX cW}

/-- **Level formula for the comparison of the twists with a direct image, mate form.** At level
`n`, the inverse of `twistPushIso : t_W ⋙ a_* ≅ a_* ⋙ t_X` is the level mate
`levelTwistPushMate` of `levelPositivePullbackIso`, through the evaluation comparisons of the
direct image and of the twists. -/
theorem ev_map_twistPushIso_inv_app (v : PositivePullback l E a (o.geometry a) tX tW p)
    (hX : IsUnit (l : Γ(X, ⊤))) (hW : IsUnit (l : Γ(W, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adj : L ⊣ SpTowerShriek.Ev l E X n) [IsIso adj.unit] (N : SpTowerShriek.D l E W) :
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    letI := (levelTwist_exact l E hW cW n).1
    letI := (levelTwist_exact l E hW cW n).2.1
    letI := (levelTwist_exact l E hW cW n).2.2
    (SpTowerShriek.Ev l E X n).map ((twistPushIso l E b o v).inv.app N) ≫
        ((o.geometry a).pushEvaluation n).hom.app ((tW.T l E).obj N) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) a).rightDerivedFunctor.map
          ((derivedTwistEvaluationIso l E hW tW n).hom.app N) =
      (derivedTwistEvaluationIso l E hX tX n).hom.app
          ((SpTowerShriek.push l E b (o.geometry a)).obj N) ≫
        (levelTwist l E cX n).mapDerivedCategory.map
          (((o.geometry a).pushEvaluation n).hom.app N) ≫
        (levelTwistPushMate l E v hX hW n adj).app ((SpTowerShriek.Ev l E W n).obj N) :=
  ev_map_mateEquiv_derivedIso_app l E v hX hW n adj N

/-- The level mate `levelTwistPushMate` is invertible on level `n` evaluations of towers. -/
instance isIso_levelTwistPushMate_app_ev (v : PositivePullback l E a (o.geometry a) tX tW p)
    (hX : IsUnit (l : Γ(X, ⊤))) (hW : IsUnit (l : Γ(W, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adj : L ⊣ SpTowerShriek.Ev l E X n) [IsIso adj.unit] (N : SpTowerShriek.D l E W) :
    IsIso ((levelTwistPushMate l E v hX hW n adj).app ((SpTowerShriek.Ev l E W n).obj N)) := by
  let := (levelTwist_exact l E hX cX n).1
  let := (levelTwist_exact l E hX cX n).2.1
  let := (levelTwist_exact l E hX cX n).2.2
  let := (levelTwist_exact l E hW cW n).1
  let := (levelTwist_exact l E hW cW n).2.1
  let := (levelTwist_exact l E hW cW n).2.2
  have h := ev_map_twistPushIso_inv_app l E b o v hX hW n adj N
  simp only [← Category.assoc] at h
  exact IsIso.of_isIso_fac_left h.symm

/-- **Level formula for the comparison of the twists with a direct image.** At level `n`,
`twistPushIso : t_W ⋙ a_* ≅ a_* ⋙ t_X` is the inverse of the level mate `levelTwistPushMate` of
`levelPositivePullbackIso` for the level adjunction `La^* ⊣ Ra_*`, through the evaluation
comparisons of the direct image and of the twists. -/
theorem ev_map_twistPushIso_hom_app (v : PositivePullback l E a (o.geometry a) tX tW p)
    (hX : IsUnit (l : Γ(X, ⊤))) (hW : IsUnit (l : Γ(W, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adj : L ⊣ SpTowerShriek.Ev l E X n) [IsIso adj.unit] (N : SpTowerShriek.D l E W) :
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    letI := (levelTwist_exact l E hW cW n).1
    letI := (levelTwist_exact l E hW cW n).2.1
    letI := (levelTwist_exact l E hW cW n).2.2
    (SpTowerShriek.Ev l E X n).map ((twistPushIso l E b o v).hom.app N) =
      ((o.geometry a).pushEvaluation n).hom.app ((tW.T l E).obj N) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) a).rightDerivedFunctor.map
          ((derivedTwistEvaluationIso l E hW tW n).hom.app N) ≫
        inv ((levelTwistPushMate l E v hX hW n adj).app ((SpTowerShriek.Ev l E W n).obj N)) ≫
        (levelTwist l E cX n).mapDerivedCategory.map
          (((o.geometry a).pushEvaluation n).inv.app N) ≫
        (derivedTwistEvaluationIso l E hX tX n).inv.app
          ((SpTowerShriek.push l E b (o.geometry a)).obj N) := by
  have h := ev_map_twistPushIso_inv_app l E b o v hX hW n adj N
  rw [← IsIso.eq_comp_inv] at h
  rw [← cancel_mono ((SpTowerShriek.Ev l E X n).map ((twistPushIso l E b o v).inv.app N)),
    ← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, h]
  simp

end TwistPush

end AlgebraicGeometry.ProEtale.SpTowerCalculus
