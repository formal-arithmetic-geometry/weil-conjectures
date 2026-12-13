/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.TensorCoordinates.TowerClassTensorAdjointEvaluation
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassFiniteUnit
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassDiagonal
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareSingle
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOpenLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerGeometryAdjunctionEvaluation

/-!
# Level `n` evaluation of coefficient pullbacks

A coefficient pullback `θ : f^* O_Y ≅ O_X` along a morphism `f : X ⟶ Y`
(`AlgebraicGeometry.ProEtale.SpTowerClasses.CoefficientPullback`) is normalized by the sections of
its adjoint. At every level `n` this pins it down: through the evaluation of the inverse image,
it is the canonical identification `Lf^* Λ_Y ≅ Λ_X` of the level `n` regular modules, the unique
one whose adjoint is the constant direct image map on sections.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerClasses.finiteUnitPullIso`: the identification
  `f^* Λ_Y ≅ Λ_X` of level `n` regular modules.
* `AlgebraicGeometry.ProEtale.SpTowerClasses.levelUnitPullIso`: the identification
  `Lf^* (O_Y)_n ≅ (O_X)_n` of the level `n` evaluations of the coefficient units.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerClasses.finiteUnit_ext`: uniqueness of the identification.
* `SpTowerClasses.CoefficientPullback.pullEvaluation_inv_app_comp_map_derivedIso_hom`: level
  `n` of a coefficient pullback is `levelUnitPullIso`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- A map `f^* Λ_Y ⟶ Λ_X` of level `n` regular modules whose adjoint is the constant direct
image map on sections is unique. -/
theorem finiteUnit_ext {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ)
    {d d' : (Scheme.proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).obj
        ((SpTowerShriek.ev l E Y n).obj (coefficient Y (Arings l E Y))) ⟶
      (SpTowerShriek.ev l E X n).obj (coefficient X (Arings l E X))}
    (hd : ∀ (U : Y.ProEtᵒᵖ) (x : (SpTowerShriek.B l E Y n).obj.obj U)
        (x' : ((SpTowerShriek.ev l E Y n).obj (coefficient Y (Arings l E Y))).val.obj U),
        HEq x x' → HEq
          (((Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv
            _ _ d).val.app U x')
          ((Scheme.proEtaleConstantDirectImageMap f CommRingCat.{u + 1}
            (CommRingCat.of (ULift.{u + 1} (SpTowerShriek.R l E n)))).hom.app U x))
    (hd' : ∀ (U : Y.ProEtᵒᵖ) (x : (SpTowerShriek.B l E Y n).obj.obj U)
        (x' : ((SpTowerShriek.ev l E Y n).obj (coefficient Y (Arings l E Y))).val.obj U),
        HEq x x' → HEq
          (((Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv
            _ _ d').val.app U x')
          ((Scheme.proEtaleConstantDirectImageMap f CommRingCat.{u + 1}
            (CommRingCat.of (ULift.{u + 1} (SpTowerShriek.R l E n)))).hom.app U x)) :
    d = d' := by
  apply ((Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv _ _).injective
  ext U x'
  exact eq_of_heq ((hd U x' x' HEq.rfl).trans (hd' U x' x' HEq.rfl).symm)

/-- At level `n`, the identification of the inverse image of the coefficient unit given by a
coefficient pullback `θ` is the unique map of regular modules whose adjoint is the constant direct
image map on sections. -/
theorem CoefficientPullback.ordinaryPullEvaluation_inv_app_comp_map_iso_hom
    {b : SpTowerShriek.Base l E} {X Y : Scheme.{u}} {f : X ⟶ Y}
    {g : SpTowerShriek.Geometry l E b f} (θ : CoefficientPullback l E b f g) (n : ℕ)
    {d : (Scheme.proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).obj
        ((SpTowerShriek.ev l E Y n).obj (coefficient Y (Arings l E Y))) ⟶
      (SpTowerShriek.ev l E X n).obj (coefficient X (Arings l E X))}
    (hd : ∀ (U : Y.ProEtᵒᵖ) (x : (SpTowerShriek.B l E Y n).obj.obj U)
        (x' : ((SpTowerShriek.ev l E Y n).obj (coefficient Y (Arings l E Y))).val.obj U),
        HEq x x' → HEq
          (((Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) f).homEquiv
            _ _ d).val.app U x')
          ((Scheme.proEtaleConstantDirectImageMap f CommRingCat.{u + 1}
            (CommRingCat.of (ULift.{u + 1} (SpTowerShriek.R l E n)))).hom.app U x)) :
    (g.ordinaryPullEvaluation n).inv.app (coefficient Y (Arings l E Y)) ≫
      (SpTowerShriek.ev l E X n).map θ.iso.hom = d := by
  refine finiteUnit_ext l E f n (fun U x x' hx ↦ ?_) hd
  rw [← TensorCoordinates.tensorComparison_adjoint_evaluation l E g θ.iso.hom n]
  exact θ.normalization n U x x' hx

/-- The level `n` identification `f^* Λ_Y ≅ Λ_X` of regular modules whose adjoint is the constant
direct image map on sections. -/
def finiteUnitPullIso {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (Scheme.proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).obj
        ((SpTowerShriek.ev l E Y n).obj (coefficient Y (Arings l E Y))) ≅
      (SpTowerShriek.ev l E X n).obj (coefficient X (Arings l E X)) :=
  (exists_finiteUnitIso l E f n).choose

/-- The level `n` identification `Lf^* (Λ_Y) ≅ Λ_X` of the evaluations of the coefficient units:
`finiteUnitPullIso` placed in degree zero. -/
def levelUnitPullIso {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (Scheme.proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).obj
        ((SpTowerShriek.Ev l E Y n).obj (unit Y (Arings l E Y))) ≅
      (SpTowerShriek.Ev l E X n).obj (unit X (Arings l E X)) :=
  (Scheme.proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).mapIso
      (((SpTowerShriek.ev l E Y n).mapDerivedCategorySingleFunctor 0).app _) ≪≫
    ((Scheme.proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).mapDerivedCategorySingleFunctor
      0).app _ ≪≫
    (DerivedCategory.singleFunctor _ 0).mapIso (finiteUnitPullIso l E f n) ≪≫
    (((SpTowerShriek.ev l E X n).mapDerivedCategorySingleFunctor 0).app _).symm

/-- **Level `n` of a coefficient pullback.** At level `n`, the identification
`f^* O_Y ≅ O_X` of a coefficient pullback is the canonical identification `levelUnitPullIso`. -/
theorem CoefficientPullback.pullEvaluation_inv_app_comp_map_derivedIso_hom
    {b : SpTowerShriek.Base l E} {X Y : Scheme.{u}} {f : X ⟶ Y}
    {g : SpTowerShriek.Geometry l E b f} (θ : CoefficientPullback l E b f g) (n : ℕ) :
    (g.pullEvaluation n).inv.app (unit Y (Arings l E Y)) ≫
      (SpTowerShriek.Ev l E X n).map (θ.derivedIso l E).hom = (levelUnitPullIso l E f n).hom := by
  have hd := θ.ordinaryPullEvaluation_inv_app_comp_map_iso_hom l E n
    (exists_finiteUnitIso l E f n).choose_spec
  have hs := Functor.mapDerivedCategorySquareIso_inv_app_singleFunctor_comp_map
    (g.ordinaryPullEvaluation n) θ.iso (finiteUnitPullIso l E f n) hd
  rw [← SpTowerCalculus.pullEvaluation_eq_mapDerivedCategorySquareIso] at hs
  exact hs

/-- Let `L ⊣ R` and `L' ⊣ R'` be adjunctions with comparisons `e : L ⋙ q ≅ p ⋙ L'` and
`d : R ⋙ p ≅ q ⋙ R'` carrying the unit at `M` to the unit at `p M`. If `θ : L M ≅ N` is carried
by `e` to `κ : L' (p M) ≅ q N`, then `p` carries the adjoint of `θ` to the adjoint of `κ`. -/
theorem _root_.CategoryTheory.Adjunction.map_homEquiv_comp_app_eq_unit_comp_map
    {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
    {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'} (a : L ⊣ R) (a' : L' ⊣ R')
    {p : C ⥤ C'} {q : D ⥤ D'} (e : L ⋙ q ≅ p ⋙ L') (d : R ⋙ p ≅ q ⋙ R') {M : C}
    (hu : p.map (a.unit.app M) ≫ d.hom.app (L.obj M) ≫ R'.map (e.hom.app M) =
      a'.unit.app (p.obj M)) {N : D} (θ : L.obj M ≅ N) (κ : L'.obj (p.obj M) ≅ q.obj N)
    (hθ : e.inv.app M ≫ q.map θ.hom = κ.hom) :
    p.map (a.unit.app M ≫ R.map θ.hom) ≫ d.hom.app N = a'.unit.app (p.obj M) ≫ R'.map κ.hom := by
  have hn := d.hom.naturality θ.hom
  simp only [Functor.comp_map] at hn
  rw [← hθ, ← hu, Functor.map_comp, Category.assoc, hn, Category.assoc, Category.assoc,
    ← R'.map_comp, Iso.hom_inv_id_app_assoc]

/-- **Level `n` of the unit arrow.** At level `n`, the unit `O_Y ⟶ f_* O_X` of a coefficient
pullback is the unit of the level `n` adjunction `Lf^* ⊣ Rf_*` followed by the canonical
identification `Lf^* Λ_Y ≅ Λ_X`. -/
@[reassoc]
theorem map_unitArrow_comp_pushEvaluation_hom_app {b : SpTowerShriek.Base l E}
    {X Y : Scheme.{u}} {f : X ⟶ Y} {g : SpTowerShriek.Geometry l E b f}
    (θ : CoefficientPullback l E b f g) (n : ℕ) :
    (SpTowerShriek.Ev l E Y n).map (unitArrow l E θ) ≫
        (g.pushEvaluation n).hom.app (unit X (Arings l E X)) =
      (Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
          f).mapDerivedCategoryRightDerivedAdjunction.unit.app
          ((SpTowerShriek.Ev l E Y n).obj (unit Y (Arings l E Y))) ≫
        (Scheme.proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor.map
          (levelUnitPullIso l E f n).hom := by
  exact Adjunction.map_homEquiv_comp_app_eq_unit_comp_map (SpTowerShriek.adjunction l E b g)
    (Scheme.proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
      f).mapDerivedCategoryRightDerivedAdjunction
    (g.pullEvaluation n) (g.pushEvaluation n)
    ((SpTowerShriek.geometry_adjunction_evaluation l E b g n).1 (unit Y (Arings l E Y)))
    (θ.derivedIso l E) (levelUnitPullIso l E f n)
    (θ.pullEvaluation_inv_app_comp_map_derivedIso_hom l E n)

end AlgebraicGeometry.ProEtale.SpTowerClasses
