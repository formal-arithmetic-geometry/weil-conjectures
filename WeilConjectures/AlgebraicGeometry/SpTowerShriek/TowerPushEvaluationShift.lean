/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoCommShift
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOpenLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerGeometryAdjunctionEvaluation
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitShift
public import WeilConjectures.Mathlib.CategoryTheory.Shift.Adjunction

/-!
# Shift compatibility of the level evaluation of tower direct images

For a recorded geometric operation `g` over `f : X ⟶ Y`, the level-`n` evaluation
`g.pushEvaluation n : push ⋙ Ev_Y n ≅ Ev_X n ⋙ R(f_*)` of the derived direct image of strict
towers commutes with the canonical shifts (`SpTowerShriek.Geometry.commShift_pushEvaluation`).

The evaluation is the transpose, along the derived level adjunction `Lf^* ⊣ Rf_*`, of the
composite of the inverse inverse-image evaluation with the counit of the tower adjunction
(`geometry_adjunction_evaluation`). All the ingredients commute with the shifts: the inverse-image
evaluation is a termwise localization (`pullEvaluation_eq_mapDerivedCategorySquareIso`), and both
derived adjunctions commute with the shifts
(`Adjunction.commShift_mapDerivedCategoryRightDerivedAdjunction`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale.SpTowerShriek

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The derived adjunction of a recorded geometric operation commutes with the shifts. -/
instance commShift_adjunction (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) : (adjunction l E b g).CommShift ℤ :=
  Adjunction.commShift_mapDerivedCategoryRightDerivedAdjunction g.ordinaryAdjunction

/-- The derived inverse-image evaluation of a recorded geometric operation commutes with the
shifts. -/
instance Geometry.commShift_pullEvaluation (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) : NatTrans.CommShift (g.pullEvaluation n).hom ℤ := by
  rw [SpTowerCalculus.pullEvaluation_eq_mapDerivedCategorySquareIso]
  exact Functor.commShift_mapDerivedCategorySquareIso_hom _ _ _ _ _

/-- **Shift compatibility of the direct-image evaluation.** The level-`n` evaluation of the
derived direct image of strict towers commutes with the canonical shifts. -/
instance Geometry.commShift_pushEvaluation (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) : NatTrans.CommShift (g.pushEvaluation n).hom ℤ := by
  refine NatTrans.CommShift.of_homEquiv
    (proEtaleConstantRingAdjunction (R l E n) f).mapDerivedCategoryRightDerivedAdjunction
    ((Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft g.push.rightDerivedFunctor (g.pullEvaluation n).inv ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (adjunction l E b g).counit (Ev l E X n) ≫
      (Functor.leftUnitor _).hom) _ fun N ↦ ?_
  refine (Equiv.symm_apply_eq _).1 ((Adjunction.homEquiv_counit _ _ _ _).trans ?_)
  simpa using (geometry_adjunction_evaluation l E b g n).2 N

/-- The level-`n` direct-image evaluation commutes with the shift by any `k : ℤ`. -/
@[reassoc]
theorem Geometry.commShiftIso_hom_app_comp_pushEvaluation_shift (b : Base l E)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (g : Geometry l E b f) (n : ℕ) (k : ℤ)
    (M : D l E X) :
    ((g.push.rightDerivedFunctor ⋙ Ev l E Y n).commShiftIso k).hom.app M ≫
        ((g.pushEvaluation n).hom.app M)⟦k⟧' =
      (g.pushEvaluation n).hom.app (M⟦k⟧) ≫
        ((Ev l E X n ⋙
          (proEtaleConstantRingPushforward (R l E n) f).rightDerivedFunctor).commShiftIso
            k).hom.app M :=
  NatTrans.shift_app_comm _ _ _

end AlgebraicGeometry.ProEtale.SpTowerShriek
