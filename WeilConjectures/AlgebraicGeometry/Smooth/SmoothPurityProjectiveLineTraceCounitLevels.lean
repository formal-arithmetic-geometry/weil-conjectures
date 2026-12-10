/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnitLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerCompactSupportProjectionFormulaCore

/-!
# Level formulas for trace-type counits on towers

Let `ε = R⁻¹(Rf_*(h) ≫ π⁻¹ ≫ (x ⊗ 1) ≫ v) ≫ (unit of R)⁻¹` be a map of towers built from the
inverse of the proper projection map `π = SpTowerProjection.properMap`, where `R` is the
realization of towers. We compute level `n` of `ε`, read after the inverse of the level comparison
of compact support `compactSupportEvaluationIso`: it is `Rf_*` of an explicit map, followed by
the inverse of the finite proper projection map `SpTowerProjection.finiteProperMap`, the level
`n` tensor product with level `n` of `x`, and explicit comparisons
(`compactSupportEvaluationIso_inv_app_comp_map_properMap`). This is the level formula of the trace
counit of the projective line.

## Main statements

* `SpTowerCalculus.compactSupportEvaluationIso_inv_app_comp`
* `SpTowerCalculus.compactSupportEvaluationIso_inv_app_comp_map`
* `SpTowerCalculus.Fcomparison_inv_app_comp_evMap_properMap`
* `SpTowerCalculus.compactSupportEvaluationIso_inv_app_comp_map_properMap`

## Implementation details

The level functors carry different, definitionally equal, structures; as in
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnitLevels` we keep
`levelComparisonIso` and `evMap` irreducible and rewrite with `erw` where the structures meet.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory
namespace AlgebraicGeometry.ProEtale.SpTowerCalculus
open Scheme SpTowerClasses
variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

attribute [local irreducible] levelComparisonIso evMap
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

/-- The inverse level comparison of compact support, followed by the level comparison of the
realization, is the finite comparison of compact support. -/
@[reassoc]
theorem compactSupportEvaluationIso_inv_app_comp (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (c : Compactification f) (n : ℕ)
    (P : spDerivedCoefficientTowers l E X (q.abelian X)) :
    (compactSupportEvaluationIso l E b o q c n).inv.app P ≫
        (levelComparisonIso l E b q n ((realization l E b Y (q.abelian Y)).inverse.obj
          ((SpTowerShriek.F l E b o c).obj ((realization l E b X (q.abelian X)).functor.obj
            P)))).inv ≫
        evMap l E n ((realization l E b Y (q.abelian Y)).counitIso.hom.app
          ((SpTowerShriek.F l E b o c).obj ((realization l E b X (q.abelian X)).functor.obj P))) =
      (SpTowerShriek.finiteF l E b c n).map (levelComparisonIso l E b q n P).inv ≫
        (SpTowerShriek.Fcomparison l E b o c n).inv.app
          ((realization l E b X (q.abelian X)).functor.obj P) := by
  rw [← Iso.app_inv]
  erw [Iso.inv_comp_eq]
  rw [Iso.app_hom]
  erw [realizationConjugateEvaluationIso_hom_app]
  erw [Category.assoc, Category.assoc, Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]

attribute [local irreducible] compactSupportEvaluationIso

omit [Fact l.Prime] [Field E] [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] in
/-- `e (e⁻¹ z) ≫ e (η⁻¹) = ε ≫ z` for an equivalence `e`. -/
private theorem functor_map_inverse_map_comp {C D : Type*} [Category C] [Category D] (e : C ≌ D)
    {A : D} {B : C} (z : A ⟶ e.functor.obj B) :
    e.functor.map (e.inverse.map z) ≫ e.functor.map (e.unitIso.inv.app B) =
      e.counitIso.hom.app A ≫ z := by
  simp

/-- Level `n` of `R⁻¹(y) ≫ (unit of R)⁻¹`, read after the inverse level comparison of compact
support. -/
theorem compactSupportEvaluationIso_inv_app_comp_map (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (c : Compactification f) (n : ℕ)
    (P : spDerivedCoefficientTowers l E X (q.abelian X))
    (K : spDerivedCoefficientTowers l E Y (q.abelian Y))
    (y : (SpTowerShriek.F l E b o c).obj ((realization l E b X (q.abelian X)).functor.obj P) ⟶
      (realization l E b Y (q.abelian Y)).functor.obj K) :
    (compactSupportEvaluationIso l E b o q c n).inv.app P ≫
        (spDerivedCoefficientEvaluation l E Y (q.abelian Y) n).map
          ((realization l E b Y (q.abelian Y)).inverse.map y ≫
            (realization l E b Y (q.abelian Y)).unitIso.inv.app K) =
      (SpTowerShriek.finiteF l E b c n).map (levelComparisonIso l E b q n P).inv ≫
        (SpTowerShriek.Fcomparison l E b o c n).inv.app
          ((realization l E b X (q.abelian X)).functor.obj P) ≫
        evMap l E n y ≫ (levelComparisonIso l E b q n K).hom := by
  rw [spDerivedCoefficientEvaluation_map_eq l E b q, Functor.map_comp]
  erw [functor_map_inverse_map_comp, evMap_comp, Category.assoc (evMap l E n _)]
  erw [← compactSupportEvaluationIso_inv_app_comp_assoc]
  rfl

/-- Level `n` of `Rf_*(h) ≫ π⁻¹ ≫ (x ⊗ 1) ≫ v`, read after the inverse finite comparison of
compact support, through the inverse finite proper projection map. -/
theorem Fcomparison_inv_app_comp_evMap_properMap (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
    (n : ℕ) (Z C : SpTowerShriek.D l E X) (B : SpTowerShriek.D l E Y)
    (h : (SpTowerShriek.openD l E b (o.openOp c.i)).obj Z ⟶
      (SpTowerShriek.tensor l E b c.Z).obj ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C,
        (SpTowerShriek.pull l E b (o.geometry c.g)).obj B))
    {U W : SpTowerShriek.D l E Y} (x : (SpTowerShriek.F l E b o c).obj C ⟶ U)
    (v : (SpTowerShriek.tensor l E b Y).obj (U, B) ⟶ W)
    [IsIso (SpTowerProjection.properMap l E b o c C B)]
    [IsIso (SpTowerProjection.finiteProperMap l E b (o.geometry c.g) n
      ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C) B)] :
    (SpTowerShriek.Fcomparison l E b o c n).inv.app Z ≫
        (SpTowerShriek.Ev l E Y n).map ((SpTowerShriek.push l E b (o.geometry c.g)).map h ≫
          inv (SpTowerProjection.properMap l E b o c C B) ≫
          (SpTowerShriek.tensor l E b Y).map (Prod.mkHom x (𝟙 B)) ≫ v) =
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map
          ((SpTowerShriek.openEvaluation l E b (o.openOp c.i) n).inv.app Z ≫
            (SpTowerShriek.Ev l E c.Z n).map h ≫
            ((b.calculus c.Z).tensorEvaluation n).hom.app
              ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C,
                (SpTowerShriek.pull l E b (o.geometry c.g)).obj B) ≫
            (SpTowerProjection.levelTensor l E b c.Z n).map (Prod.mkHom (𝟙 _)
              (((o.geometry c.g).pullEvaluation n).hom.app B))) ≫
        inv (SpTowerProjection.finiteProperMap l E b (o.geometry c.g) n
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C) B) ≫
        (SpTowerProjection.levelTensor l E b Y n).map
          (Prod.mkHom (((o.geometry c.g).pushEvaluation n).inv.app
            ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C) ≫
              (SpTowerShriek.Ev l E Y n).map x) (𝟙 _)) ≫
        ((b.calculus Y).tensorEvaluation n).inv.app (U, B) ≫ (SpTowerShriek.Ev l E Y n).map v := by
  have hPE := SpTowerProjection.properMap_evaluation l E b o c n C B
  have hp : (SpTowerShriek.Ev l E Y n).map ((SpTowerShriek.push l E b (o.geometry c.g)).map h) ≫
      ((o.geometry c.g).pushEvaluation n).hom.app _ =
      ((o.geometry c.g).pushEvaluation n).hom.app _ ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map
          ((SpTowerShriek.Ev l E c.Z n).map h) :=
    ((o.geometry c.g).pushEvaluation n).hom.naturality h
  have ht : (SpTowerShriek.Ev l E Y n).map
        ((SpTowerShriek.tensor l E b Y).map (Prod.mkHom x (𝟙 B))) ≫
      ((b.calculus Y).tensorEvaluation n).hom.app (U, B) =
      ((b.calculus Y).tensorEvaluation n).hom.app _ ≫
        (SpTowerProjection.levelTensor l E b Y n).map
          (Prod.mkHom ((SpTowerShriek.Ev l E Y n).map x) (𝟙 _)) := by
    erw [((b.calculus Y).tensorEvaluation n).hom.naturality (Prod.mkHom x (𝟙 B))]
    simp
  have hK : (SpTowerShriek.Ev l E Y n).map
        ((SpTowerShriek.tensor l E b Y).map (Prod.mkHom x (𝟙 B))) =
      (SpTowerShriek.Ev l E Y n).map (SpTowerProjection.properMap l E b o c C B) ≫
        ((o.geometry c.g).pushEvaluation n).hom.app _ ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map
          (((b.calculus c.Z).tensorEvaluation n).hom.app
              ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C,
                (SpTowerShriek.pull l E b (o.geometry c.g)).obj B) ≫
            (SpTowerProjection.levelTensor l E b c.Z n).map (Prod.mkHom (𝟙 _)
              (((o.geometry c.g).pullEvaluation n).hom.app B))) ≫
        inv (SpTowerProjection.finiteProperMap l E b (o.geometry c.g) n
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C) B) ≫
        (SpTowerProjection.levelTensor l E b Y n).map
          (Prod.mkHom (((o.geometry c.g).pushEvaluation n).inv.app
            ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C) ≫
              (SpTowerShriek.Ev l E Y n).map x) (𝟙 _)) ≫
        ((b.calculus Y).tensorEvaluation n).inv.app (U, B) := by
    rw [reassoc_of% hPE, IsIso.hom_inv_id_assoc, ← Functor.map_comp_assoc]
    have hc : Prod.mkHom (((o.geometry c.g).pushEvaluation n).hom.app
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C))
          (𝟙 ((SpTowerShriek.Ev l E Y n).obj B)) ≫
        Prod.mkHom (((o.geometry c.g).pushEvaluation n).inv.app
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C) ≫ (SpTowerShriek.Ev l E Y n).map x)
          (𝟙 ((SpTowerShriek.Ev l E Y n).obj B)) =
        Prod.mkHom ((SpTowerShriek.Ev l E Y n).map x) (𝟙 ((SpTowerShriek.Ev l E Y n).obj B)) := by
      simp [Prod.mkHom]
    erw [hc, ← reassoc_of% ht, Iso.hom_inv_id_app, Category.comp_id]
  have hF := Fcomparison_hom_app l E c b o n Z
  rw [← cancel_epi ((SpTowerShriek.Fcomparison l E b o c n).hom.app Z), Iso.hom_inv_id_app_assoc,
    hF]
  simp only [Functor.map_comp, Functor.map_inv, Category.assoc]
  rw [hK]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [reassoc_of% hp]
  simp only [openEvaluationIso, pushEvaluationIso, Iso.app_hom, Functor.map_comp, Category.assoc]
  have hc : (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map
        ((SpTowerShriek.openEvaluation l E b (o.openOp c.i) n).hom.app Z) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map
        ((SpTowerShriek.openEvaluation l E b (o.openOp c.i) n).inv.app Z) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
  rw [reassoc_of% hc]

/-- **Level formula for a trace-type counit.** Level `n` of
`R⁻¹(Rf_*(h) ≫ π⁻¹ ≫ (x ⊗ 1) ≫ v) ≫ (unit of R)⁻¹`, read after the inverse compact support
comparison, through the inverse finite proper projection map. -/
theorem compactSupportEvaluationIso_inv_app_comp_map_properMap (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}}
    {f : X ⟶ Y} (c : Compactification f) (n : ℕ)
    (P : spDerivedCoefficientTowers l E X (q.abelian X))
    (K : spDerivedCoefficientTowers l E Y (q.abelian Y)) (C : SpTowerShriek.D l E X)
    (B : SpTowerShriek.D l E Y)
    (h : (SpTowerShriek.openD l E b (o.openOp c.i)).obj
        ((realization l E b X (q.abelian X)).functor.obj P) ⟶
      (SpTowerShriek.tensor l E b c.Z).obj ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C,
        (SpTowerShriek.pull l E b (o.geometry c.g)).obj B))
    {U : SpTowerShriek.D l E Y} (x : (SpTowerShriek.F l E b o c).obj C ⟶ U)
    (v : (SpTowerShriek.tensor l E b Y).obj (U, B) ⟶
      (realization l E b Y (q.abelian Y)).functor.obj K)
    [IsIso (SpTowerProjection.properMap l E b o c C B)]
    [IsIso (SpTowerProjection.finiteProperMap l E b (o.geometry c.g) n
      ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C) B)] :
    (compactSupportEvaluationIso l E b o q c n).inv.app P ≫
        (spDerivedCoefficientEvaluation l E Y (q.abelian Y) n).map
          ((realization l E b Y (q.abelian Y)).inverse.map
            ((SpTowerShriek.push l E b (o.geometry c.g)).map h ≫
              inv (SpTowerProjection.properMap l E b o c C B) ≫
              (SpTowerShriek.tensor l E b Y).map (Prod.mkHom x (𝟙 B)) ≫ v) ≫
            (realization l E b Y (q.abelian Y)).unitIso.inv.app K) =
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map
          ((levelOpen l E c b n).map (levelComparisonIso l E b q n P).inv ≫
            (SpTowerShriek.openEvaluation l E b (o.openOp c.i) n).inv.app
              ((realization l E b X (q.abelian X)).functor.obj P) ≫
            (SpTowerShriek.Ev l E c.Z n).map h ≫
            ((b.calculus c.Z).tensorEvaluation n).hom.app
              ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C,
                (SpTowerShriek.pull l E b (o.geometry c.g)).obj B) ≫
            (SpTowerProjection.levelTensor l E b c.Z n).map (Prod.mkHom (𝟙 _)
              (((o.geometry c.g).pullEvaluation n).hom.app B))) ≫
        inv (SpTowerProjection.finiteProperMap l E b (o.geometry c.g) n
          ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C) B) ≫
        (SpTowerProjection.levelTensor l E b Y n).map
          (Prod.mkHom (((o.geometry c.g).pushEvaluation n).inv.app
            ((SpTowerShriek.openD l E b (o.openOp c.i)).obj C) ≫
              (SpTowerShriek.Ev l E Y n).map x) (𝟙 _)) ≫
        ((b.calculus Y).tensorEvaluation n).inv.app (U, B) ≫ (SpTowerShriek.Ev l E Y n).map v ≫
        (levelComparisonIso l E b q n K).hom := by
  rw [compactSupportEvaluationIso_inv_app_comp_map, evMap_eq]
  erw [reassoc_of% Fcomparison_inv_app_comp_evMap_properMap]
  rw [finiteF_map]
  simp only [Functor.map_comp, Category.assoc]

end AlgebraicGeometry.ProEtale.SpTowerCalculus
