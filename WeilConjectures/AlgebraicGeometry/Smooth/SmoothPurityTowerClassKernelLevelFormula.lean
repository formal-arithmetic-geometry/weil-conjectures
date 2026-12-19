/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerClassKernelLevels

/-!
# Level formulas for the diagonal kernel of a tower class

Let `e : X ⟶ Y` have a compactification `c`, let `W = Z ×_Y X` with projection `a : W ⟶ X`, and
let `Δ : X ⟶ W` be the graph of the open immersion, a closed immersion into a noetherian scheme.
For a class `δ : Δ_* O_X ⟶ L_W[2]` on strict towers, we show that the level `n` evaluations of the
kernels `towerClassKernelW` and `towerClassKernelD` are the level kernels `levelClassKernelW` and
`levelClassKernel`, through the evaluation comparisons of the inverse and direct images, the twists
and the shift.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_towerClassKernelW_app`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_towerClassKernelD_app`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {X Y : Scheme.{u}} {e : X ⟶ Y} (c : Compactification e)
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
  [IsClosedImmersion c.selfGraph] [IsNoetherian (pullback c.g e)]

/-- **Level formula for the kernel of a tower class on `W`.** At level `n`, the kernel
`towerClassKernelW : Δ_* Δ^* N ⟶ N(1)[2]` of a class `δ` is the level kernel `levelClassKernelW`,
through the evaluation comparisons of the inverse image, the direct image, the twist and the
shift. -/
theorem ev_map_towerClassKernelW_app (hW : IsUnit (l : Γ(pullback c.g e, ⊤)))
    {cW : Chern l E (pullback c.g e)} (tW : Twisting l E cW)
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) (n : ℕ)
    {LX : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adjX : LX ⊣ SpTowerShriek.Ev l E X n) [IsIso adjX.unit]
    {LW : proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n) ⥤
      SpTowerShriek.D l E (pullback c.g e)}
    (adjW : LW ⊣ SpTowerShriek.Ev l E (pullback c.g e) n) [IsIso adjW.unit]
    (N : SpTowerShriek.D l E (pullback c.g e)) :
    letI := (levelTwist_exact l E hW cW n).1
    letI := (levelTwist_exact l E hW cW n).2.1
    letI := (levelTwist_exact l E hW cW n).2.2
    (SpTowerShriek.Ev l E (pullback c.g e) n).map ((towerClassKernelW l E c b o tW δ).app N) ≫
        ((SpTowerShriek.Ev l E (pullback c.g e) n).commShiftIso (2 : ℤ)).hom.app
          ((tW.T l E).obj N) ≫
        ((derivedTwistEvaluationIso l E hW tW n).hom.app N)⟦(2 : ℤ)⟧' =
      ((o.geometry c.selfGraph).pushEvaluation n).hom.app
          ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj N) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            c.selfGraph).rightDerivedFunctor.map
          (((o.geometry c.selfGraph).pullEvaluation n).hom.app N) ≫
        (levelClassKernelW l E c b o hW δ n adjX adjW).app
          ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N) := by
  let := (levelTwist_exact l E hW cW n).1
  let := (levelTwist_exact l E hW cW n).2.1
  let := (levelTwist_exact l E hW cW n).2.2
  have := SpTowerProjection.isIso_projectionNatTrans_of_isClosedImmersion l E b o c.selfGraph
    (unit X (Arings l E X))
  have := SpTowerProjection.isIso_levelProjectionNatTrans_ev l E b (o.geometry c.selfGraph) n
    adjW (unit X (Arings l E X))
  have key : (SpTowerShriek.Ev l E (pullback c.g e) n).map
        ((towerClassKernelW l E c b o tW δ).app N) =
      (SpTowerShriek.Ev l E (pullback c.g e) n).map
          ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).map ((tensorUnitIso l E b X).inv.app
            ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj N))) ≫
        inv ((SpTowerShriek.Ev l E (pullback c.g e) n).map
          ((SpTowerProjection.projectionNatTrans l E b (o.geometry c.selfGraph)
            (unit X (Arings l E X))).app N)) ≫
        (SpTowerShriek.Ev l E (pullback c.g e) n).map
          ((SpTowerShriek.tensor l E b (pullback c.g e)).map (Prod.mkHom δ (𝟙 N))) ≫
        (SpTowerShriek.Ev l E (pullback c.g e) n).map
          ((twistShiftIsoTensor l E b cW tW).inv.app N) := by
    simp only [towerClassKernelW, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, NatIso.isIso_inv_app, Functor.map_comp, Functor.map_inv,
      Functor.curry_obj_map_app]
  have key₂ : (levelClassKernelW l E c b o hW δ n adjX adjW).app
        ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N) =
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          c.selfGraph).rightDerivedFunctor.map
          ((levelTensorUnitIso l E b X n adjX).inv.app
            ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).obj
              ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N))) ≫
        inv ((SpTowerProjection.levelProjectionNatTrans l E b (o.geometry c.selfGraph) n
          ((SpTowerShriek.Ev l E X n).obj (unit X (Arings l E X)))).app
            ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N)) ≫
        ((b.calculus (pullback c.g e)).levelClosed n).tensor.map
          (Prod.mkHom (levelClassImage l E c b o δ n)
            (𝟙 ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N))) ≫
        (levelTwistShiftIsoTensor l E b hW cW n).inv.app
          ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N) := by
    simp only [levelClassKernelW, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, NatIso.isIso_inv_app, Functor.curry_obj_map_app]
  rw [key, key₂]
  simp only [Category.assoc]
  rw [ev_map_twistShiftIsoTensor_inv_app]
  have hδ := ((b.calculus (pullback c.g e)).tensorEvaluation n).hom.naturality
    (Prod.mkHom δ (𝟙 N))
  dsimp only [Functor.comp_map, Functor.prod_map] at hδ
  erw [reassoc_of% hδ,
    SpTowerProjection.ev_map_inv_projectionNatTrans_app_assoc]
  have hu := ((o.geometry c.selfGraph).pushEvaluation n).hom.naturality
    ((tensorUnitIso l E b X).inv.app ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj N))
  dsimp only [Functor.comp_map] at hu
  have hA :
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.selfGraph).rightDerivedFunctor.map
        ((SpTowerShriek.Ev l E X n).map ((tensorUnitIso l E b X).inv.app
          ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj N))) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          c.selfGraph).rightDerivedFunctor.map
        (((b.calculus X).tensorEvaluation n).hom.app (unit X (Arings l E X),
            (SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj N) ≫
          ((b.calculus X).levelClosed n).tensor.map
            (Prod.mkHom (𝟙 _) (((o.geometry c.selfGraph).pullEvaluation n).hom.app N))) =
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          c.selfGraph).rightDerivedFunctor.map
          (((o.geometry c.selfGraph).pullEvaluation n).hom.app N) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            c.selfGraph).rightDerivedFunctor.map
          ((levelTensorUnitIso l E b X n adjX).inv.app
            ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).obj
              ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N))) := by
    rw [← Functor.map_comp, ← Functor.map_comp, ← Category.assoc,
      ev_map_tensorUnitIso_inv_app l E b X n adjX]
    exact congrArg _
      ((levelTensorUnitIso l E b X n adjX).inv.naturality
        (((o.geometry c.selfGraph).pullEvaluation n).hom.app N)).symm
  erw [reassoc_of% hu, reassoc_of% hA]
  congr 4
  erw [← Category.assoc, ← Category.assoc]
  congr 1
  erw [← Functor.map_comp, ← Functor.map_comp, prod_comp, prod_comp,
    CategoryTheory.Functor.map_id]
  simp [levelClassImage]

/-- `towerClassKernelD` on a strict system, as a composite. -/
theorem towerClassKernelD_app {cX : Chern l E X} {cW : Chern l E (pullback c.g e)}
    {tX : Twisting l E cX} (tW : Twisting l E cW)
    {p : LinePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) cX cW}
    (v : PositivePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) tX tW p)
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) (N : SpTowerShriek.D l E (pullback c.g e)) :
    (towerClassKernelD l E c b o tW v δ).app N =
      (SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).map
          ((towerClassKernelW l E c b o tW δ).app N) ≫
        ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).commShiftIso (2 : ℤ)).hom.app
          ((tW.T l E).obj N) ≫
        ((twistPushIso l E b o v).hom.app N)⟦(2 : ℤ)⟧' :=
  rfl

/-- **Level formula for the kernel of a tower class on strict systems.** At level `n`, the
kernel `towerClassKernelD : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` of a class `δ` is the level diagonal
kernel `levelClassKernel`, through the evaluation comparisons of the inverse image, the direct
images, the twists and the shift. -/
theorem ev_map_towerClassKernelD_app (hX : IsUnit (l : Γ(X, ⊤)))
    (hW : IsUnit (l : Γ(pullback c.g e, ⊤))) {cX : Chern l E X} {cW : Chern l E (pullback c.g e)}
    {tX : Twisting l E cX} (tW : Twisting l E cW)
    {p : LinePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) cX cW}
    (v : PositivePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) tX tW p)
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) (n : ℕ)
    {LX : proEtaleDerivedCategory X (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E X}
    (adjX : LX ⊣ SpTowerShriek.Ev l E X n) [IsIso adjX.unit]
    {LW : proEtaleDerivedCategory (pullback c.g e) (SpTowerShriek.R l E n) ⥤
      SpTowerShriek.D l E (pullback c.g e)}
    (adjW : LW ⊣ SpTowerShriek.Ev l E (pullback c.g e) n) [IsIso adjW.unit]
    (N : SpTowerShriek.D l E (pullback c.g e)) :
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    (SpTowerShriek.Ev l E X n).map ((towerClassKernelD l E c b o tW v δ).app N) ≫
        ((SpTowerShriek.Ev l E X n).commShiftIso (2 : ℤ)).hom.app
          ((tX.T l E).obj ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj N)) ≫
        ((derivedTwistEvaluationIso l E hX tX n).hom.app
          ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj N))⟦(2 : ℤ)⟧' ≫
        ((levelTwist l E cX n).mapDerivedCategory.map
          (((o.geometry (pullback.snd c.g e)).pushEvaluation n).hom.app N))⟦(2 : ℤ)⟧' =
      ((o.geometry (pullback.snd c.g e)).pushEvaluation n).hom.app
          ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj
            ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj N)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          (((o.geometry c.selfGraph).pushEvaluation n).hom.app
              ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj N) ≫
            (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
                c.selfGraph).rightDerivedFunctor.map
              (((o.geometry c.selfGraph).pullEvaluation n).hom.app N)) ≫
        (levelClassKernel l E c b o hX hW v δ n adjX adjW).app
          ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N) := by
  let := (levelTwist_exact l E hX cX n).1
  let := (levelTwist_exact l E hX cX n).2.1
  let := (levelTwist_exact l E hX cX n).2.2
  let := (levelTwist_exact l E hW cW n).1
  let := (levelTwist_exact l E hW cW n).2.1
  let := (levelTwist_exact l E hW cW n).2.2
  have := isIso_levelTwistPushMate l E o v hX hW n adjX adjW
  rw [towerClassKernelD_app, levelClassKernel_app]
  exact NatTrans.map_pushKernel_comp 2 (SpTowerShriek.Ev l E (pullback c.g e) n)
    (SpTowerShriek.Ev l E X n) (SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)))
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd c.g e)).rightDerivedFunctor
    ((o.geometry (pullback.snd c.g e)).pushEvaluation n)
    (((o.geometry c.selfGraph).pushEvaluation n).hom.app
        ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj N) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          c.selfGraph).rightDerivedFunctor.map
        (((o.geometry c.selfGraph).pullEvaluation n).hom.app N))
    ((derivedTwistEvaluationIso l E hW tW n).hom.app N)
    ((levelTwist l E cX n).mapDerivedCategory.mapIso
      (((o.geometry (pullback.snd c.g e)).pushEvaluation n).app N).symm)
    ((derivedTwistEvaluationIso l E hX tX n).app
      ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj N)).symm
    ((towerClassKernelW l E c b o tW δ).app N)
    ((levelClassKernelW l E c b o hW δ n adjX adjW).app
      ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N))
    ((twistPushIso l E b o v).hom.app N)
    ((inv (levelTwistPushMate l E v hX hW n adjX)).app
      ((SpTowerShriek.Ev l E (pullback c.g e) n).obj N))
    ((ev_map_towerClassKernelW_app l E c b o hW tW δ n adjX adjW N).trans
      (Category.assoc _ _ _).symm)
    (by rw [NatIso.isIso_inv_app]; exact ev_map_twistPushIso_hom_app l E b o v hX hW n adjX N)
    (hpE := SpTowerShriek.Geometry.commShift_pushEvaluation l E b _ n)

end AlgebraicGeometry.ProEtale.SpTowerCalculus
