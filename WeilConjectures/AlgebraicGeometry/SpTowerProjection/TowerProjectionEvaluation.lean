/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerProjectionNatTrans
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerFiniteProperProjection
public import WeilConjectures.CategoryTheory.Adjunction.HomEquivComparison

import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerBaseChangeLevels
import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerGeometryAdjunctionEvaluation
import Mathlib.CategoryTheory.Products.Bifunctor

/-!
# Levels of the proper projection map on towers

For a geometry `g` of `f : X ⟶ Y` on strict towers and an arbitrary tower `M` on `X`, the
proper projection map `projectionNatTrans : Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` is computed at level
`n` by the finite proper projection map `finiteProperMap`, which is the right adjoint projection
map of the level `n` adjunction `Lf^* ⊣ Rf_*`, through the evaluation comparisons of the tensor
product, the inverse image and the direct image.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerProjection.projectionNatTrans_evaluation`: the level `n`
  formula for the proper projection map in terms of `finiteProperMap`.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.projectionNatTrans_evaluation_eq_rightAdjoint`:
  the same formula in terms of the right adjoint projection map of the level adjunction.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.isIso_projectionNatTrans_app_iff`: the proper
  projection map is invertible if and only if all finite proper projection maps are.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (b : Base l E)

/-- **Level formula for the proper projection map.** At level `n`, the proper projection map
`Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` of an arbitrary tower `M` is the finite proper projection map
`finiteProperMap`, through the evaluation comparisons of the tensor product, the inverse image
and the direct image. -/
theorem projectionNatTrans_evaluation {X Y : Scheme.{u}} {f : X ⟶ Y} (g : Geometry l E b f)
    (n : ℕ) (M : D l E X) (B : D l E Y) :
    (Ev l E Y n).map ((projectionNatTrans l E b g M).app B) ≫
        (g.pushEvaluation n).hom.app ((tensor l E b X).obj (M, (pull l E b g).obj B)) ≫
        (proEtaleConstantRingPushforward (R l E n) f).rightDerivedFunctor.map
          (((b.calculus X).tensorEvaluation n).hom.app (M, (pull l E b g).obj B) ≫
            (levelTensor l E b X n).map (Prod.mkHom (𝟙 _) ((g.pullEvaluation n).hom.app B))) =
      ((b.calculus Y).tensorEvaluation n).hom.app ((push l E b g).obj M, B) ≫
        (levelTensor l E b Y n).map (Prod.mkHom ((g.pushEvaluation n).hom.app M) (𝟙 _)) ≫
        finiteProperMap l E b g n M B := by
  have h := geometry_adjunction_evaluation l E b g n
  rw [projectionNatTrans, Adjunction.rightAdjointProjectionMap_app_app]
  dsimp only [Functor.id_obj, Functor.curry_obj_obj_obj, Functor.curry_obj_map_app,
    tensorPullbackBifunctor]
  rw [← Category.assoc, Adjunction.map_homEquiv_comp_eq_homEquiv (Ev l E Y n) (Ev l E X n)
      (adjunction l E b g) (levelAdjunction l E f n) (g.pullEvaluation n) (g.pushEvaluation n) h.2,
    ← Adjunction.homEquiv_naturality_right, finiteProperMap,
    ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_left]
  congr 1
  rw [h.2 M]
  have hn := ((b.calculus X).tensorEvaluation n).hom.naturality
    (Prod.mkHom ((adjunction l E b g).counit.app M) (𝟙 ((pull l E b g).obj B)))
  dsimp at hn
  simp only [levelPullTensor, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.app_inv, Iso.prod_hom, Category.assoc, Functor.map_comp, reassoc_of% hn]
  simp only [← Functor.map_comp_assoc, ← Functor.map_comp]
  simp

/-- **Level formula for the proper projection map, in adjunction form.** At level `n`, the proper
projection map `Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` of an arbitrary tower `M` is the right adjoint
projection map of the level `n` adjunction `Lf^* ⊣ Rf_*` and of the level tensor/pullback
comparison `levelTensorPullbackIso`, through the evaluation comparisons of the tensor product,
the inverse image and the direct image. -/
theorem projectionNatTrans_evaluation_eq_rightAdjointProjectionMap {X Y : Scheme.{u}}
    {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ) (M : D l E X) (B : D l E Y) :
    (Ev l E Y n).map ((projectionNatTrans l E b g M).app B) ≫
        (g.pushEvaluation n).hom.app ((tensor l E b X).obj (M, (pull l E b g).obj B)) ≫
        (proEtaleConstantRingPushforward (R l E n) f).rightDerivedFunctor.map
          (((b.calculus X).tensorEvaluation n).hom.app (M, (pull l E b g).obj B) ≫
            (levelTensor l E b X n).map (Prod.mkHom (𝟙 _) ((g.pullEvaluation n).hom.app B))) =
      ((b.calculus Y).tensorEvaluation n).hom.app ((push l E b g).obj M, B) ≫
        (levelTensor l E b Y n).map (Prod.mkHom ((g.pushEvaluation n).hom.app M) (𝟙 _)) ≫
        (((levelAdjunction l E f n).rightAdjointProjectionMap
          (Functor.curriedComparison (levelTensorPullbackIso l E b g n).hom)).app
            ((Ev l E X n).obj M)).app ((Ev l E Y n).obj B) := by
  rw [projectionNatTrans_evaluation, finiteProperMap_eq_rightAdjointProjectionMap l E b g n _
    (levelTensorPullbackIso_hom_app l E b g n)]

/-- **Levels detect the proper projection formula.** The proper projection map
`Rf_* M ⊗ B ⟶ Rf_*(M ⊗ f^* B)` of an arbitrary tower `M` is invertible if and only if the finite
proper projection maps `finiteProperMap` are invertible at every level. -/
theorem isIso_projectionNatTrans_app_iff {X Y : Scheme.{u}} {f : X ⟶ Y} (g : Geometry l E b f)
    (M : D l E X) (B : D l E Y) :
    IsIso ((projectionNatTrans l E b g M).app B) ↔
      ∀ n : ℕ, IsIso (finiteProperMap l E b g n M B) := by
  have key (n : ℕ) : IsIso ((Ev l E Y n).map ((projectionNatTrans l E b g M).app B)) ↔
      IsIso (finiteProperMap l E b g n M B) := by
    have : IsIso (Prod.mkHom (𝟙 ((Ev l E X n).obj M)) ((g.pullEvaluation n).hom.app B)) :=
      (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
    have : IsIso (Prod.mkHom ((g.pushEvaluation n).hom.app M) (𝟙 ((Ev l E Y n).obj B))) :=
      (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
    exact isIso_iff_of_comp_eq_comp (projectionNatTrans_evaluation l E b g n M B)
  exact ⟨fun _ n ↦ (key n).1 inferInstance,
    fun h ↦ (b.calculus Y).detects _ fun n ↦ (key n).2 (h n)⟩

end AlgebraicGeometry.ProEtale.SpTowerProjection
