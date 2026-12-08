/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOpenLevels
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerBaseChangeLevels
import WeilConjectures.Tactic.HEqCongr

/-!
# Realization squares of tower operations

Fix a coefficient level `n`. A tower `K` on `T` is realized by a fixed-scalar complex `N` through
an isomorphism `a : Ψ_T N ≅ Ev_n K`, where `Ψ_T` is `comparisonFiniteRealization`. This file
transports realizations along the tower operations (inverse image, extension by zero along an
open immersion, direct image), and records when a map of fixed-scalar complexes realizes a map
of towers (`RealizationSquare`). The basic squares are those of the units of the geometric
adjunctions and of the counits of the open adjunctions.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.RealizationSquare`: `x'` realizes `x` through the
  realizations `a₁`, `a₂`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.pullRealizationIso`,
  `openRealizationIso`, `pushRealizationIso`: the transported realizations.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
-- Reuse the inherited coefficient-universe sheafification instead of small-site transport.
section
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.Scheme
open WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b) (n : ℕ)

/-- The derived category of fixed-scalar sheaves of modules at level `n`. -/
abbrev LevelSheaves (T : Scheme.{u}) :=
  DerivedCategory (Sheaf (ProEt.topology T)
    (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))))

/-- **Realization squares.** The map `x'` of fixed-scalar complexes realizes the map `x` of
towers at level `n`, through the realizations `a₁` and `a₂`. -/
def RealizationSquare {T : Scheme.{u}} {N₁ N₂ : LevelSheaves l E n T}
    {K₁ K₂ : SpTowerShriek.D l E T}
    (a₁ : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N₁ ≅
      (SpTowerShriek.Ev l E T n).obj K₁)
    (a₂ : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N₂ ≅
      (SpTowerShriek.Ev l E T n).obj K₂)
    (x' : N₁ ⟶ N₂) (x : K₁ ⟶ K₂) : Prop :=
  (SpTowerShriek.comparisonFiniteRealization l E b T n).map x' ≫ a₂.hom =
    a₁.hom ≫ (SpTowerShriek.Ev l E T n).map x

variable {l E b n}

namespace RealizationSquare

variable {T : Scheme.{u}} {N₁ N₂ N₃ : LevelSheaves l E n T}
  {K₁ K₂ K₃ : SpTowerShriek.D l E T}
  {a₁ : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N₁ ≅
    (SpTowerShriek.Ev l E T n).obj K₁}
  {a₂ : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N₂ ≅
    (SpTowerShriek.Ev l E T n).obj K₂}
  {a₃ : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N₃ ≅
    (SpTowerShriek.Ev l E T n).obj K₃}

/-- Realization squares compose. -/
theorem comp {x' : N₁ ⟶ N₂} {y' : N₂ ⟶ N₃} {x : K₁ ⟶ K₂} {y : K₂ ⟶ K₃}
    (h₁ : RealizationSquare l E b n a₁ a₂ x' x)
    (h₂ : RealizationSquare l E b n a₂ a₃ y' y) :
    RealizationSquare l E b n a₁ a₃ (x' ≫ y') (x ≫ y) := by
  unfold RealizationSquare at *
  rw [Functor.map_comp, Category.assoc, h₂, reassoc_of% h₁, Functor.map_comp]

/-- The identity realizes the identity. -/
theorem id : RealizationSquare l E b n a₁ a₁ (𝟙 N₁) (𝟙 K₁) := by
  unfold RealizationSquare
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
  exact (Category.comp_id _).symm

/-- Inverses of isomorphisms realize inverses. -/
theorem inv {x' : N₁ ⟶ N₂} {x : K₁ ⟶ K₂} [IsIso x'] [IsIso x]
    (h : RealizationSquare l E b n a₁ a₂ x' x) :
    RealizationSquare l E b n a₂ a₁ (CategoryTheory.inv x') (CategoryTheory.inv x) := by
  unfold RealizationSquare at *
  rw [Functor.map_inv, Functor.map_inv, IsIso.inv_comp_eq, ← Category.assoc, h, Category.assoc,
    IsIso.hom_inv_id, Category.comp_id]

end RealizationSquare


/-- The realization of an inverse image: through `comparisonFinitePull` and the inverse-image
evaluation, a realization `Ψ N ≅ Ev_n K` induces `Ψ (Lf^* N) ≅ Ev_n (f^* K)`. -/
def pullRealizationIso {T' T : Scheme.{u}} (f : T' ⟶ T) {N : LevelSheaves l E n T}
    {K : SpTowerShriek.D l E T}
    (a : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N ≅
      (SpTowerShriek.Ev l E T n).obj K) :
    (SpTowerShriek.comparisonFiniteRealization l E b T' n).obj
        ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
          f).leftDerivedFunctor.obj N) ≅
      (SpTowerShriek.Ev l E T' n).obj ((SpTowerShriek.pull l E b (o.geometry f)).obj K) :=
  (SpTowerShriek.comparisonFinitePull l E b f n).app N ≪≫
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).mapIso a ≪≫
    (((o.geometry f).pullEvaluation n).app K).symm

/-- The realization of an extension by zero along an open immersion, through
`comparisonFiniteOpen` and `openEvaluation`. -/
def openRealizationIso {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j]
    {N : LevelSheaves l E n U} {K : SpTowerShriek.D l E U}
    (a : (SpTowerShriek.comparisonFiniteRealization l E b U n).obj N ≅
      (SpTowerShriek.Ev l E U n).obj K) :
    (SpTowerShriek.comparisonFiniteRealization l E b T n).obj
        ((openImmersionLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
          j).mapDerivedCategory.obj N) ≅
      (SpTowerShriek.Ev l E T n).obj ((SpTowerShriek.openD l E b (o.openOp j)).obj K) :=
  (SpTowerShriek.comparisonFiniteOpen l E b j n).app N ≪≫
    (sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) j).mapIso a ≪≫
    ((SpTowerShriek.openEvaluation l E b (o.openOp j) n).app K).symm

/-- The realization of a derived direct image, through the push coordinates
`comparisonFiniteCoordinates` and the direct-image evaluation. -/
def pushRealizationIso {T' T : Scheme.{u}} (f : T' ⟶ T) {N : LevelSheaves l E n T'}
    {K : SpTowerShriek.D l E T'}
    (a : (SpTowerShriek.comparisonFiniteRealization l E b T' n).obj N ≅
      (SpTowerShriek.Ev l E T' n).obj K) :
    (SpTowerShriek.comparisonFiniteRealization l E b T n).obj
        ((lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
          f).rightDerivedFunctor.obj N) ≅
      (SpTowerShriek.Ev l E T n).obj ((SpTowerShriek.push l E b (o.geometry f)).obj K) :=
  (SpTowerShriek.comparisonFiniteCoordinates l E b f n).right.app N ≪≫
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor.mapIso a ≪≫
    (((o.geometry f).pushEvaluation n).app K).symm

variable {o}

namespace RealizationSquare

variable {T : Scheme.{u}} {N₁ N₂ : LevelSheaves l E n T} {K₁ K₂ : SpTowerShriek.D l E T}
  {a₁ : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N₁ ≅
    (SpTowerShriek.Ev l E T n).obj K₁}
  {a₂ : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N₂ ≅
    (SpTowerShriek.Ev l E T n).obj K₂}
  {x' : N₁ ⟶ N₂} {x : K₁ ⟶ K₂}

/-- Inverse images of realization squares are realization squares. -/
theorem pull {T' : Scheme.{u}} (f : T' ⟶ T) (h : RealizationSquare l E b n a₁ a₂ x' x) :
    RealizationSquare l E b n (pullRealizationIso o f a₁) (pullRealizationIso o f a₂)
      ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
        f).leftDerivedFunctor.map x')
      ((SpTowerShriek.pull l E b (o.geometry f)).map x) := by
  unfold RealizationSquare at *
  have h₁ := (SpTowerShriek.comparisonFinitePull l E b f n).hom.naturality x'
  have h₂ := ((o.geometry f).pullEvaluation n).inv.naturality x
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  simp only [pullRealizationIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Category.assoc]
  have h₃ := congrArg (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).map h
  rw [Functor.map_comp, Functor.map_comp] at h₃
  rw [reassoc_of% h₁, reassoc_of% h₃, h₂]

/-- Extensions by zero of realization squares are realization squares. -/
theorem openD {U : Scheme.{u}} {T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j]
    {N₁ N₂ : LevelSheaves l E n U} {K₁ K₂ : SpTowerShriek.D l E U}
    {a₁ : (SpTowerShriek.comparisonFiniteRealization l E b U n).obj N₁ ≅
      (SpTowerShriek.Ev l E U n).obj K₁}
    {a₂ : (SpTowerShriek.comparisonFiniteRealization l E b U n).obj N₂ ≅
      (SpTowerShriek.Ev l E U n).obj K₂}
    {x' : N₁ ⟶ N₂} {x : K₁ ⟶ K₂} (h : RealizationSquare l E b n a₁ a₂ x' x) :
    RealizationSquare l E b n (openRealizationIso o j a₁) (openRealizationIso o j a₂)
      ((openImmersionLowerShriek (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
        j).mapDerivedCategory.map x')
      ((SpTowerShriek.openD l E b (o.openOp j)).map x) := by
  unfold RealizationSquare at *
  have h₁ := (SpTowerShriek.comparisonFiniteOpen l E b j n).hom.naturality x'
  have h₂ := (SpTowerShriek.openEvaluation l E b (o.openOp j) n).inv.naturality x
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  simp only [openRealizationIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Category.assoc]
  rw [reassoc_of% h₁, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc, h₂]

/-- Direct images of realization squares are realization squares. -/
theorem push {T' : Scheme.{u}} (f : T' ⟶ T)
    {N₁ N₂ : LevelSheaves l E n T'} {K₁ K₂ : SpTowerShriek.D l E T'}
    {a₁ : (SpTowerShriek.comparisonFiniteRealization l E b T' n).obj N₁ ≅
      (SpTowerShriek.Ev l E T' n).obj K₁}
    {a₂ : (SpTowerShriek.comparisonFiniteRealization l E b T' n).obj N₂ ≅
      (SpTowerShriek.Ev l E T' n).obj K₂}
    {x' : N₁ ⟶ N₂} {x : K₁ ⟶ K₂} (h : RealizationSquare l E b n a₁ a₂ x' x) :
    RealizationSquare l E b n (pushRealizationIso o f a₁) (pushRealizationIso o f a₂)
      ((lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
        f).rightDerivedFunctor.map x')
      ((SpTowerShriek.push l E b (o.geometry f)).map x) := by
  unfold RealizationSquare at *
  have h₁ := (SpTowerShriek.comparisonFiniteCoordinates l E b f n).right.hom.naturality x'
  have h₂ := ((o.geometry f).pushEvaluation n).inv.naturality x
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁ h₂
  simp only [pushRealizationIso, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom,
    Iso.app_inv, Category.assoc]
  rw [reassoc_of% h₁, ← Functor.map_comp_assoc, h, Functor.map_comp_assoc, h₂]

end RealizationSquare

/-- **The geometric unit is realized by the derived unit.** For `f : T' ⟶ T`, the unit
`N ⟶ Rf_* Lf^* N` realizes the unit `K ⟶ f_* f^* K` of the tower geometry adjunction. -/
theorem realizationSquare_unit {T' T : Scheme.{u}} (f : T' ⟶ T) {N : LevelSheaves l E n T}
    {K : SpTowerShriek.D l E T}
    (a : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N ≅
      (SpTowerShriek.Ev l E T n).obj K) :
    RealizationSquare l E b n a (pushRealizationIso o f (pullRealizationIso o f a))
      ((derivedUpperStarLowerStarAdjunction
        (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) f).unit.app N)
      ((SpTowerShriek.adjunction l E b (o.geometry f)).unit.app K) := by
  unfold RealizationSquare
  have h₁ : (SpTowerShriek.comparisonFiniteRealization l E b T n).map
        ((derivedUpperStarLowerStarAdjunction
          (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) f).unit.app N) ≫
      (SpTowerShriek.comparisonFiniteCoordinates l E b f n).right.hom.app _ ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) f).rightDerivedFunctor.map
        ((SpTowerShriek.comparisonFinitePull l E b f n).hom.app N) =
      ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
        f).mapDerivedCategoryRightDerivedAdjunction).unit.app _ :=
    (SpTowerShriek.comparisonFiniteCoordinates l E b f n).unit N
  have h₂ := (SpTowerShriek.geometry_adjunction_evaluation l E b (o.geometry f) n).1 K
  simp only [pushRealizationIso, pullRealizationIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, reassoc_of% ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
    f).mapDerivedCategoryRightDerivedAdjunction.unit_naturality a.hom), ← h₂]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id]

set_option maxHeartbeats 1000000 in
-- The level operations and the realization use different instance paths for the same derived
-- category, and matching composites across them is slow.
/-- **The open counit is realized by the derived open counit.** For an open immersion `j`, the
counit `Dj_! Lj^* N ⟶ N` realizes the counit `j_! j^* K ⟶ K` of the open adjunction. -/
theorem realizationSquare_openCounit {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j]
    {N : LevelSheaves l E n T} {K : SpTowerShriek.D l E T}
    (a : (SpTowerShriek.comparisonFiniteRealization l E b T n).obj N ≅
      (SpTowerShriek.Ev l E T n).obj K) :
    RealizationSquare l E b n (openRealizationIso o j (pullRealizationIso o j a)) a
      ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction
        (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) j).counit.app N)
      ((o.openOp j).derivedAdjunction.counit.app K) := by
  unfold RealizationSquare
  rw [ev_map_open_derivedAdjunction_counit_app]
  rw [comparisonFiniteRealization_map_counit_app]
  simp only [openRealizationIso, pullRealizationIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  have hid := ((sfIntrinsicDerivedOpen (SpTowerShriek.R l E n) j).mapIso
    (((o.geometry j).pullEvaluation n).app K)).inv_hom_id
  simp only [Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom] at hid
  rw [reassoc_of% hid,
    (SpTowerShriek.comparisonLevelOpenAdjunction l E b j n).counit_naturality a.hom]

/-- **The open unit is realized by the derived open unit.** For an open immersion `j`, the
unit `N ⟶ Lj^* Dj_! N` realizes the unit `K ⟶ j^* j_! K` of the open adjunction. -/
theorem realizationSquare_openUnit {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j]
    {N : LevelSheaves l E n U} {K : SpTowerShriek.D l E U}
    (a : (SpTowerShriek.comparisonFiniteRealization l E b U n).obj N ≅
      (SpTowerShriek.Ev l E U n).obj K) :
    RealizationSquare l E b n a (pullRealizationIso o j (openRealizationIso o j a))
      ((derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction
        (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))) j).unit.app N)
      ((o.openOp j).derivedAdjunction.unit.app K) := by
  unfold RealizationSquare
  have H := ev_map_open_derivedAdjunction_unit_app_realization l E b o j n K N a.symm
  rw [Iso.symm_hom, Iso.eq_inv_comp] at H
  simp only [openRealizationIso, pullRealizationIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv]
  rw [← reassoc_of% H]
  simp

section BaseChange

variable {X Y : Scheme.{u}} (e : X ⟶ Y) (c : Compactification e)

/-- The proper exchange face for the level base change map: in fixed-scalar coordinates, the
pro-étale derived base change map of the square of `c.g` along `e` is the level base change
map. -/
theorem realization_derivedBaseChangeMap_app (N : LevelSheaves l E n c.Z) :
    (SpTowerShriek.comparisonFiniteRealization l E b X n).map
        ((derivedBaseChangeMap (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
          (IsPullback.of_hasPullback c.g e).toCommSq).app N) ≫
      (SpTowerShriek.comparisonFiniteCoordinates l E b (pullback.snd c.g e) n).right.hom.app
        ((upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
          (pullback.fst c.g e)).leftDerivedFunctor.obj N) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (pullback.snd c.g e)).rightDerivedFunctor.map
        ((SpTowerShriek.comparisonFinitePull l E b (pullback.fst c.g e) n).hom.app N) =
    (SpTowerShriek.comparisonFinitePull l E b e n).hom.app
        ((lowerStar (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
          c.g).rightDerivedFunctor.obj N) ≫
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map
        ((SpTowerShriek.comparisonFiniteCoordinates l E b c.g n).right.hom.app N) ≫
      (levelBaseChange l E e c n).app
        ((SpTowerShriek.comparisonFiniteRealization l E b c.Z n).obj N) := by
  refine Eq.mp ?_ (SpTowerShriek.strictFiniteProperExchangeFace l E b
    (SpTowerShriek.strictFiniteCoordinates l E b) (IsPullback.of_hasPullback c.g e) n N)
  heq_congr

set_option maxHeartbeats 1000000 in
-- The level operations and the realization use different instance paths for the same derived
-- category, and matching composites across them is slow.
/-- **Level formula for the tower base change map, solved form**: at level `n`, the evaluation
of `towerBaseChange` is the constant-ring base change map, conjugated by the evaluation
comparisons. -/
theorem ev_map_towerBaseChange_app [Etale e] (K : SpTowerShriek.D l E c.Z) :
    (SpTowerShriek.Ev l E X n).map ((towerBaseChange l E b o e c).app K) =
      ((o.geometry e).pullEvaluation n).hom.app
          ((SpTowerShriek.push l E b (o.geometry c.g)).obj K) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map
          (((o.geometry c.g).pushEvaluation n).hom.app K) ≫
        (levelBaseChange l E e c n).app ((SpTowerShriek.Ev l E c.Z n).obj K) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
          (((o.geometry (pullback.fst c.g e)).pullEvaluation n).inv.app K) ≫
        ((o.geometry (pullback.snd c.g e)).pushEvaluation n).inv.app
          ((SpTowerShriek.pull l E b (o.geometry (pullback.fst c.g e))).obj K) := by
  have H := towerBaseChange_evaluation l E b o e c n K
  have hid := ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
    (pullback.snd c.g e)).rightDerivedFunctor.mapIso
      (((o.geometry (pullback.fst c.g e)).pullEvaluation n).app K)).hom_inv_id
  simp only [Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom] at hid
  rw [← reassoc_of% H, reassoc_of% hid, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm


set_option maxHeartbeats 1000000 in
-- The level operations and the realization use different instance paths for the same derived
-- category, and matching composites across them is slow.
/-- **The tower base change map is realized by the pro-étale derived base change map.** -/
theorem realizationSquare_baseChange [Etale e] {N : LevelSheaves l E n c.Z}
    {K : SpTowerShriek.D l E c.Z}
    (a : (SpTowerShriek.comparisonFiniteRealization l E b c.Z n).obj N ≅
      (SpTowerShriek.Ev l E c.Z n).obj K) :
    RealizationSquare l E b n (pullRealizationIso o e (pushRealizationIso o c.g a))
      (pushRealizationIso o (pullback.snd c.g e) (pullRealizationIso o (pullback.fst c.g e) a))
      ((derivedBaseChangeMap (ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n)))
          (IsPullback.of_hasPullback c.g e).toCommSq).app N)
      ((towerBaseChange l E b o e c).app K) := by
  unfold RealizationSquare
  have hnat : (levelBaseChange l E e c n).app
        ((SpTowerShriek.comparisonFiniteRealization l E b c.Z n).obj N) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (pullback.snd c.g e)).rightDerivedFunctor.map
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
          (pullback.fst c.g e)).map a.hom) =
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).map
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n) c.g).rightDerivedFunctor.map
          a.hom) ≫
      (levelBaseChange l E e c n).app ((SpTowerShriek.Ev l E c.Z n).obj K) :=
    ((levelBaseChange l E e c n).naturality a.hom).symm
  have hid := ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) e).mapIso
      (((o.geometry c.g).pushEvaluation n).app K)).inv_hom_id
  simp only [Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom] at hid
  rw [ev_map_towerBaseChange_app]
  simp only [pullRealizationIso, pushRealizationIso, Iso.trans_hom, Iso.app_hom,
    Functor.mapIso_hom, Iso.symm_hom, Iso.app_inv, Functor.map_comp, Category.assoc,
    Iso.inv_hom_id_app_assoc]
  rw [reassoc_of% realization_derivedBaseChangeMap_app, reassoc_of% hnat, reassoc_of% hid]

end BaseChange

end AlgebraicGeometry.ProEtale.SpTowerCalculus

end
