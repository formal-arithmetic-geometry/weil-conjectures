/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerClassKernelLevelFormula
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnitLevels
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityConstructibleTowersShift
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerRealizationShift
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import WeilConjectures.CategoryTheory.DerivedCategory.Shift.ExactFunctor

/-!
# Levels of the diagonal kernel of a tower class on towers

Let `e : X ⟶ Y` have a compactification `c`, let `W = Z ×_Y X` with projection `a : W ⟶ X`, and
let `Δ : X ⟶ W` be the graph of the open immersion, a closed immersion into a noetherian scheme.
For a class `δ : Δ_* O_X ⟶ L_W[2]` on strict towers, the diagonal kernel
`towerClassKernel : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers is realized at every level `n` by the
level diagonal kernel `levelClassKernel`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.ev_map_towerClassKernel_app`: the level `n`
  evaluation of `towerClassKernel` is `levelClassKernel`, through the level `n` evaluations
  `towerKernelSourceEvaluationIso` and `towerKernelTargetEvaluationIso` of its source and target.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Equivalence

variable {𝒯 𝒳 𝒳' : Type*} [Category* 𝒯] [Category* 𝒳] [Category* 𝒳']
  [HasShift 𝒯 ℤ] [HasShift 𝒳 ℤ] [HasShift 𝒳' ℤ]

/-- Let `R : 𝒯 ≌ 𝒳` be an equivalence commuting with the shifts, and let `E : 𝒳 ⥤ 𝒳'`,
`E' : 𝒯 ⥤ 𝒳'` be functors commuting with the shifts, compared by `R ⋙ E ≅ E'` commuting with
the shifts. The comparison `E'(R⁻¹ Z) ≅ E(R R⁻¹ Z) ≅ E Z` commutes with the shifts. -/
lemma map_inverse_commShiftIso_hom_app_comp (R : 𝒯 ≌ 𝒳) [R.functor.CommShift ℤ]
    [R.inverse.CommShift ℤ] [NatTrans.CommShift R.counitIso.hom ℤ] (EX : 𝒳 ⥤ 𝒳')
    (ET : 𝒯 ⥤ 𝒳') [EX.CommShift ℤ] [ET.CommShift ℤ] (lc : R.functor ⋙ EX ≅ ET)
    [NatTrans.CommShift lc.hom ℤ] (k : ℤ) (Z : 𝒳) :
    ET.map ((R.inverse.commShiftIso k).hom.app Z) ≫ (ET.commShiftIso k).hom.app (R.inverse.obj Z) ≫
        (lc.inv.app (R.inverse.obj Z) ≫ EX.map (R.counitIso.hom.app Z))⟦k⟧' =
      lc.inv.app (R.inverse.obj (Z⟦k⟧)) ≫ EX.map (R.counitIso.hom.app (Z⟦k⟧)) ≫
        (EX.commShiftIso k).hom.app Z := by
  have h₁ := NatTrans.shift_app_comm lc.inv k (R.inverse.obj Z)
  have h₂ := NatTrans.shift_app_comm R.counitIso.hom k Z
  have h₃ := lc.inv.naturality ((R.inverse.commShiftIso k).hom.app Z)
  rw [Functor.commShiftIso_comp_hom_app] at h₁ h₂
  rw [Functor.commShiftIso_id_hom_app] at h₂
  dsimp at h₁ h₂ h₃ ⊢
  rw [Category.comp_id] at h₂
  rw [Functor.map_comp, reassoc_of% h₁, reassoc_of% h₃, ← Functor.map_comp_assoc,
    ← Functor.commShiftIso_hom_naturality, ← Functor.map_comp_assoc, h₂]

/-- Evaluation of a shifted kernel conjugated by an equivalence. Let `R : 𝒯 ≌ 𝒳` be an
equivalence commuting with the shifts, `E : 𝒳 ⥤ 𝒳'` and `E' : 𝒯 ⥤ 𝒳'` functors commuting with the
shifts, compared by `R ⋙ E ≅ E'` commuting with the shifts, and `T : 𝒳 ⥤ 𝒳`, `T' : 𝒳' ⥤ 𝒳'`
compared by `T ⋙ E ≅ E ⋙ T'`. If a morphism `κ : B ⟶ (T Y)[k]` is compared with
`κ' : B' ⟶ (T' Y')[k]` through `s : E B ⟶ B'` and `g : E Y ⟶ Y'`, then the conjugated morphism
`R⁻¹ B ⟶ R⁻¹((T Y)[k]) ≅ (R⁻¹ T Y)[k] ≅ (R⁻¹ T R R⁻¹ Y)[k]` is compared with `κ'` through the
evaluations `E'(R⁻¹ Z) ≅ E Z`. -/
lemma map_conjugateShiftKernel_comp (R : 𝒯 ≌ 𝒳) [R.functor.CommShift ℤ]
    [R.inverse.CommShift ℤ] [NatTrans.CommShift R.counitIso.hom ℤ] (EX : 𝒳 ⥤ 𝒳')
    (ET : 𝒯 ⥤ 𝒳') [EX.CommShift ℤ] [ET.CommShift ℤ] (lc : R.functor ⋙ EX ≅ ET)
    [NatTrans.CommShift lc.hom ℤ] (k : ℤ) (TX : 𝒳 ⥤ 𝒳) (TX' : 𝒳' ⥤ 𝒳')
    (dX : TX ⋙ EX ≅ EX ⋙ TX') {B Y : 𝒳} {B' Y' : 𝒳'} (κ : B ⟶ (TX.obj Y)⟦k⟧)
    (κ' : B' ⟶ (TX'.obj Y')⟦k⟧) (s : EX.obj B ⟶ B') (g : EX.obj Y ⟶ Y')
    (h : EX.map κ ≫ (EX.commShiftIso k).hom.app (TX.obj Y) ≫ (dX.hom.app Y)⟦k⟧' ≫
      (TX'.map g)⟦k⟧' = s ≫ κ') :
    ET.map (R.inverse.map κ ≫ (R.inverse.commShiftIso k).hom.app (TX.obj Y) ≫
        (R.inverse.map (TX.map (R.counitIso.inv.app Y)))⟦k⟧') ≫
        (ET.commShiftIso k).hom.app (R.inverse.obj (TX.obj (R.functor.obj (R.inverse.obj Y)))) ≫
        (lc.inv.app (R.inverse.obj (TX.obj (R.functor.obj (R.inverse.obj Y)))) ≫
          EX.map (R.counitIso.hom.app (TX.obj (R.functor.obj (R.inverse.obj Y)))) ≫
          dX.hom.app (R.functor.obj (R.inverse.obj Y)) ≫
          TX'.map (lc.hom.app (R.inverse.obj Y)))⟦k⟧' ≫
        (TX'.map (lc.inv.app (R.inverse.obj Y) ≫ EX.map (R.counitIso.hom.app Y) ≫ g))⟦k⟧' =
      (lc.inv.app (R.inverse.obj B) ≫ EX.map (R.counitIso.hom.app B) ≫ s) ≫ κ' := by
  have hlc {Z Z' : 𝒳} (f : Z ⟶ Z') : ET.map (R.inverse.map f) ≫ lc.inv.app (R.inverse.obj Z') ≫
      EX.map (R.counitIso.hom.app Z') =
        (lc.inv.app (R.inverse.obj Z) ≫ EX.map (R.counitIso.hom.app Z)) ≫ EX.map f := by
    have h₁ := lc.inv.naturality (R.inverse.map f)
    have h₂ := R.counitIso.hom.naturality f
    dsimp at h₁ h₂
    rw [reassoc_of% h₁, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h₂]
  have hs := map_inverse_commShiftIso_hom_app_comp R EX ET lc k (TX.obj Y)
  have hinner : ET.map (R.inverse.map (TX.map (R.counitIso.inv.app Y))) ≫
      (lc.inv.app (R.inverse.obj (TX.obj (R.functor.obj (R.inverse.obj Y)))) ≫
        EX.map (R.counitIso.hom.app (TX.obj (R.functor.obj (R.inverse.obj Y)))) ≫
        dX.hom.app (R.functor.obj (R.inverse.obj Y)) ≫ TX'.map (lc.hom.app (R.inverse.obj Y))) ≫
      TX'.map (lc.inv.app (R.inverse.obj Y) ≫ EX.map (R.counitIso.hom.app Y) ≫ g) =
        (lc.inv.app (R.inverse.obj (TX.obj Y)) ≫ EX.map (R.counitIso.hom.app (TX.obj Y))) ≫
          dX.hom.app Y ≫ TX'.map g := by
    have h₃ := dX.hom.naturality (R.counitIso.inv.app Y)
    have h₄ := hlc (TX.map (R.counitIso.inv.app Y))
    dsimp at h₃ h₄
    simp only [Category.assoc] at h₄ ⊢
    rw [reassoc_of% h₄, reassoc_of% h₃, ← Functor.map_comp, ← Functor.map_comp,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc]
    simp
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  erw [Functor.commShiftIso_hom_naturality_assoc]
  rw [← Functor.map_comp, ← Functor.map_comp, hinner,
    Functor.map_comp, reassoc_of% hs, reassoc_of% hlc, Functor.map_comp, h]
  simp
end CategoryTheory.Equivalence

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The counit of the realization equivalence of towers commutes with the shifts. -/
instance commShift_realization_counitIso_hom (b : SpTowerShriek.Base l E) (T : Scheme.{u})
    (a : SpCoefficientTowersAbelian l E T) :
    NatTrans.CommShift (realization l E b T a).counitIso.hom ℤ := by
  let := a.hasDerived
  let := b.realizationAdditive T
  exact Equivalence.mapDerivedCategory_counit_commShift (b.realization T)

/-- The level `n` comparison of the realization of towers commutes with the shifts. -/
instance commShift_levelComparison_hom (b : SpTowerShriek.Base l E) (q : Coordinates l E b)
    (T : Scheme.{u}) (n : ℕ) : NatTrans.CommShift (levelComparison l E b q T n).hom ℤ := by
  let := (q.abelian T).hasDerived
  let := b.realizationAdditive T
  let := (q.abelian T).equivalenceAdditive
  let := (q.abelian T).evaluationLimits n
  let := (q.abelian T).evaluationColimits n
  let : (spCoefficientEvaluation l E T (q.abelian T).equivalence n).Additive :=
    Functor.additive_of_iso (q.ordinaryEvaluation T n)
  dsimp only [levelComparison, Iso.trans_hom]
  infer_instance

variable {X Y : Scheme.{u}} {e : X ⟶ Y} (c : Compactification e)
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b)
  [IsClosedImmersion c.selfGraph] [IsNoetherian (pullback c.g e)]

/-- `towerClassKernel` on a tower, as a composite. -/
theorem towerClassKernel_app {cX : Chern l E X} {cW : Chern l E (pullback c.g e)}
    {tX : Twisting l E cX} (tW : Twisting l E cW)
    {p : LinePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) cX cW}
    (v : PositivePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) tX tW p)
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) (N : spDerivedCoefficientTowers l E _ (q.abelian (pullback c.g e))) :
    (towerClassKernel l E c b o q tW v δ).app N =
      (realization l E b X (q.abelian X)).inverse.map ((towerClassKernelD l E c b o tW v δ).app
          ((realization l E b _ (q.abelian _)).functor.obj N)) ≫
        ((realization l E b X (q.abelian X)).inverse.commShiftIso (2 : ℤ)).hom.app
          ((tX.T l E).obj ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
            ((realization l E b _ (q.abelian _)).functor.obj N))) ≫
        ((realization l E b X (q.abelian X)).inverse.map ((tX.T l E).map
          ((realization l E b X (q.abelian X)).counitIso.inv.app
            ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
              ((realization l E b _ (q.abelian _)).functor.obj N)))))⟦(2 : ℤ)⟧' :=
  rfl

/-- **Level formula for the diagonal kernel of a tower class.** At level `n`, the diagonal kernel
`towerClassKernel : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers of a class `δ` on strict towers is the
level diagonal kernel `levelClassKernel`, through the level `n` evaluations of its source and
target. -/
theorem ev_map_towerClassKernel_app (hX : IsUnit (l : Γ(X, ⊤)))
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
    (N : spDerivedCoefficientTowers l E _ (q.abelian (pullback c.g e))) :
    (spDerivedCoefficientEvaluation l E X (q.abelian X) n).map
        ((towerClassKernel l E c b o q tW v δ).app N) ≫
        (towerKernelTargetEvaluationIso l E c b o q hX tX n).hom.app N =
      (towerKernelSourceEvaluationIso l E c b o q n).hom.app N ≫
        (levelClassKernel l E c b o hX hW v δ n adjX adjW).app
          ((spDerivedCoefficientEvaluation l E _ (q.abelian _) n).obj N) := by
  let := (levelTwist_exact l E hX cX n).1
  let := (levelTwist_exact l E hX cX n).2.1
  let := (levelTwist_exact l E hX cX n).2.2
  have hT : (towerKernelTargetEvaluationIso l E c b o q hX tX n).hom.app N =
      ((spDerivedCoefficientEvaluation l E X (q.abelian X) n).commShiftIso (2 : ℤ)).hom.app
          ((realization l E b X (q.abelian X)).inverse.obj ((tX.T l E).obj
            ((realization l E b X (q.abelian X)).functor.obj
              ((realization l E b X (q.abelian X)).inverse.obj
                ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
                  ((realization l E b _ (q.abelian _)).functor.obj N)))))) ≫
        ((levelComparison l E b q X n).inv.app
            ((realization l E b X (q.abelian X)).inverse.obj ((tX.T l E).obj
              ((realization l E b X (q.abelian X)).functor.obj
                ((realization l E b X (q.abelian X)).inverse.obj
                  ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
                    ((realization l E b _ (q.abelian _)).functor.obj N)))))) ≫
          (SpTowerShriek.Ev l E X n).map ((realization l E b X (q.abelian X)).counitIso.hom.app
            ((tX.T l E).obj ((realization l E b X (q.abelian X)).functor.obj
              ((realization l E b X (q.abelian X)).inverse.obj
                ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
                  ((realization l E b _ (q.abelian _)).functor.obj N)))))) ≫
          (derivedTwistEvaluationIso l E hX tX n).hom.app
            ((realization l E b X (q.abelian X)).functor.obj
              ((realization l E b X (q.abelian X)).inverse.obj
                ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
                  ((realization l E b _ (q.abelian _)).functor.obj N)))) ≫
          (levelTwist l E cX n).mapDerivedCategory.map ((levelComparison l E b q X n).hom.app
            ((realization l E b X (q.abelian X)).inverse.obj
              ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
                ((realization l E b _ (q.abelian _)).functor.obj N)))))⟦(2 : ℤ)⟧' ≫
        ((levelTwist l E cX n).mapDerivedCategory.map ((levelComparison l E b q X n).inv.app
            ((realization l E b X (q.abelian X)).inverse.obj
              ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
                ((realization l E b _ (q.abelian _)).functor.obj N))) ≫
          (SpTowerShriek.Ev l E X n).map ((realization l E b X (q.abelian X)).counitIso.hom.app
            ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
              ((realization l E b _ (q.abelian _)).functor.obj N))) ≫
          ((o.geometry (pullback.snd c.g e)).pushEvaluation n).hom.app
            ((realization l E b _ (q.abelian _)).functor.obj N) ≫
          (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
              (pullback.snd c.g e)).rightDerivedFunctor.map
            ((levelComparison l E b q (pullback c.g e) n).hom.app N)))⟦(2 : ℤ)⟧' := by
    rw [towerKernelTargetEvaluationIso_hom_app, realizationConjugateEvaluationIso_hom_app]
    simp only [towerTwistShiftEvaluationIso, Iso.trans_hom, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
      Functor.isoWhiskerRight_hom, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Category.id_comp, Category.assoc, Iso.symm_hom]
    rw [towerTwistEvaluationIso, realizationConjugateEvaluationIso_hom_app]
    rfl
  have hS : (towerKernelSourceEvaluationIso l E c b o q n).hom.app N =
      (levelComparison l E b q X n).inv.app ((towerKernelSource l E c b o q).obj N) ≫
        (SpTowerShriek.Ev l E X n).map ((realization l E b X (q.abelian X)).counitIso.hom.app
          ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).obj
            ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj
              ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj
                ((realization l E b _ (q.abelian _)).functor.obj N))))) ≫
        ((o.geometry (pullback.snd c.g e)).pushEvaluation n).hom.app
          ((SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj
            ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj
              ((realization l E b _ (q.abelian _)).functor.obj N))) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (pullback.snd c.g e)).rightDerivedFunctor.map
          (((o.geometry c.selfGraph).pushEvaluation n).hom.app
              ((SpTowerShriek.pull l E b (o.geometry c.selfGraph)).obj
                ((realization l E b _ (q.abelian _)).functor.obj N)) ≫
            (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
                c.selfGraph).rightDerivedFunctor.map
              (((o.geometry c.selfGraph).pullEvaluation n).hom.app
                ((realization l E b _ (q.abelian _)).functor.obj N))) ≫
        (levelKernelSource l E c n).map ((levelComparison l E b q (pullback c.g e) n).hom.app N) :=
    towerKernelSourceEvaluationIso_hom_app l E c b o q n N
  have hD := ev_map_towerClassKernelD_app l E c b o hX hW tW v δ n adjX adjW
    ((realization l E b _ (q.abelian _)).functor.obj N)
  have hnat := (levelClassKernel l E c b o hX hW v δ n adjX adjW).naturality
    ((levelComparison l E b q (pullback c.g e) n).hom.app N)
  rw [towerClassKernel_app, hT, hS]
  refine Equivalence.map_conjugateShiftKernel_comp (realization l E b X (q.abelian X))
    (SpTowerShriek.Ev l E X n) (spDerivedCoefficientEvaluation l E X (q.abelian X) n)
    (levelComparison l E b q X n) 2 (tX.T l E) (levelTwist l E cX n).mapDerivedCategory
    (derivedTwistEvaluationIso l E hX tX n) _ _ _ _ ?_
  rw [Functor.map_comp (levelTwist l E cX n).mapDerivedCategory,
    Functor.map_comp (shiftFunctor _ (2 : ℤ)), reassoc_of% hD]
  simp only [Category.assoc]
  rw [hnat]
  rfl

end AlgebraicGeometry.ProEtale.SpTowerCalculus
