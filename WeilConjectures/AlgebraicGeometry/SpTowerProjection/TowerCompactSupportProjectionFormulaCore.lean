/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.SmoothPurityTowerShriekLevels
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityNormalizedTowers
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.MapDerivedCategory

import WeilConjectures.CategoryTheory.Adjunction.ProjectionMap
import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerGeometryAdjunctionEvaluation
import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerOpenAdjunctionEvaluation
import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerBaseChangeLevels

/-!
# Tower compact-support projection over an arbitrary standing field

The section-site model, its tensor and all geometric operations are the recorded
SpTowerShriek operations. Constructibility is transported from the recorded full
subcategory of the ordinary derived category of coefficient towers. No normalization
or etale-origin witness is imposed. Index n always means positive exponent n+1.

The tower projection map `SpTowerShriek.projection` of a compactification `f = p ∘ j` is the
proper counit transpose `properMap` (for `p`) followed by an isomorphism built from the open
tensor comparison of `j`. We compute `properMap` level by level.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerProjection.properMap_evaluation`: at level `n`, the proper
  projection map is the finite proper projection map `finiteProperMap`.
* `AlgebraicGeometry.ProEtale.SpTowerProjection.isIso_projection_iff`: the tower projection map
  is invertible if and only if the finite proper projection maps are invertible at every level.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- Exact derived transport of the recorded sectionwise realization of towers. -/
def realization (b : Base l E) (T : Scheme.{u})
    (A : SpCoefficientTowersAbelian l E T) :
    spDerivedCoefficientTowers l E T A ≌ D l E T :=
  letI := A.hasDerived
  letI := b.realizationAdditive T
  (b.realization T).mapDerivedCategory

/-- The proper counit transpose, formed before any finite-level test or Tor hypothesis. -/
def properMap (b : Base l E) (o : Operations l E b)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
    (C : D l E X) (B : D l E Y) :
    (tensor l E b Y).obj ((F l E b o c).obj C, B) ⟶
      (push l E b (o.geometry c.g)).obj
        ((tensor l E b c.Z).obj ((openD l E b (o.openOp c.i)).obj C,
          (pull l E b (o.geometry c.g)).obj B)) :=
  ((adjunction l E b (o.geometry c.g)).homEquiv _ _)
    (((o.geometry c.g).tensorPullback).hom.app ((F l E b o c).obj C, B) ≫
      (tensor l E b c.Z).map (Prod.mkHom
        ((adjunction l E b (o.geometry c.g)).counit.app
          ((openD l E b (o.openOp c.i)).obj C)) (𝟙 _)))

/-- The open-unit transpose pi_j, then Rp_*. The dependency's openTensor_mate fixes
its inverse direction as exactly that transpose, including the pullback/tensor comparison. -/
def openMap (b : Base l E) (o : Operations l E b)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
    (C : D l E X) (B : D l E Y) :=
  (push l E b (o.geometry c.g)).map
    ((o.openTensor c.i C ((pull l E b (o.geometry c.g)).obj B)).inv)

/-- The source of the proper projection arrow, as a functor of both inputs. -/
def source (b : Base l E) (o : Operations l E b)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) :=
  ((F l E b o c).prod (𝟭 (D l E Y))) ⋙ tensor l E b Y

/-- The common target of the two arrows, as a functor of both inputs. -/
def middle (b : Base l E) (o : Operations l E b)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) :=
  ((openD l E b (o.openOp c.i)).prod (pull l E b (o.geometry c.g))) ⋙
    tensor l E b c.Z ⋙ push l E b (o.geometry c.g)

/-- The source of the open projection arrow, using j^{-1}p^{-1}=f^{-1}.
The comparison to the single pullback is the recorded o.comp followed by c.comm. -/
def openSource (b : Base l E) (o : Operations l E b)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) :=
  ((𝟭 (D l E X)).prod
    (pull l E b (o.geometry c.g) ⋙ pull l E b (o.geometry c.i))) ⋙
      tensor l E b X ⋙ F l E b o c

/-- The finite-level tensor is the same recorded K-flat total tensor. -/
abbrev levelTensor (b : Base l E) (T : Scheme.{u}) (n : ℕ) :=
  ((b.calculus T).levelClosed n).tensor

/-- The finite inverse-image/tensor comparison in the normalized evaluated coordinates.
Every factor is a specified comparison of the section model. Its representative map is
therefore the canonical pure-tensor pullback comparison by Geometry.tensorPullback_eq. -/
def levelPullTensor (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) (N B : D l E Y) :=
  (proEtaleConstantRingDerivedPullback (R l E n) f).mapIso
      (((b.calculus Y).tensorEvaluation n).app (N, B)).symm ≪≫
    ((g.pullEvaluation n).app ((tensor l E b Y).obj (N, B))).symm ≪≫
    (Ev l E X n).mapIso (g.tensorPullback.app (N, B)) ≪≫
    ((b.calculus X).tensorEvaluation n).app
      ((pull l E b g).obj N, (pull l E b g).obj B) ≪≫
    (levelTensor l E b X n).mapIso
      (((g.pullEvaluation n).app N).prod ((g.pullEvaluation n).app B))

/-- The finite derived inverse-image/direct-image adjunction, with its canonical
ordinary normalization. -/
abbrev levelAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :=
  (proEtaleConstantRingAdjunction (R l E n) f).mapDerivedCategoryRightDerivedAdjunction

/-- The finite proper projection map: the finite counit transpose of the canonical
finite pullback/tensor comparison. Evaluation comparisons only change coordinates;
the arrow is constructed by the finite adjunction, independently of properMap. -/
def finiteProperMap (b : Base l E) {X Y : Scheme.{u}} {f : X ⟶ Y}
    (g : Geometry l E b f) (n : ℕ) (N : D l E X) (B : D l E Y) :=
  ((levelAdjunction l E f n).homEquiv _ _)
    ((proEtaleConstantRingDerivedPullback (R l E n) f).map
        ((levelTensor l E b Y n).map
          (Prod.mkHom ((g.pushEvaluation n).inv.app N) (𝟙 _))) ≫
      (levelPullTensor l E b g n ((push l E b g).obj N) B).hom ≫
      (levelTensor l E b X n).map (Prod.mkHom
        ((proEtaleConstantRingDerivedPullback (R l E n) f).map
            ((g.pushEvaluation n).hom.app N) ≫
          (levelAdjunction l E f n).counit.app ((Ev l E X n).obj N))
        (𝟙 _)))

/-- The finite exact open adjunction, obtained by termwise localization of the
specified finite ordinary adjunction. No adjunction is chosen independently. -/
def levelOpenAdjunction (b : Base l E) {U T : Scheme.{u}} (j : U ⟶ T)
    [IsOpenImmersion j] (n : ℕ) :
    sfIntrinsicDerivedOpen (R l E n) j ⊣
      proEtaleConstantRingDerivedPullback (R l E n) j :=
  ((finiteOpenAdjunction l E b j n).mapDerivedCategoryRightDerivedAdjunction).ofNatIsoRight
    (proEtaleConstantRingPullback (R l E n) j).rightDerivedFunctorIsoMapDerivedCategory

/-- The finite open projection arrow is the finite unit transpose, using the same
normalized pullback/tensor comparison. It is constructed before comparing with the
open tower arrow. The occurrence of openEvaluation changes only the j_! coordinates. -/
def finiteOpenMap (b : Base l E) (o : Operations l E b)
    {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] (n : ℕ)
    (C : D l E U) (L : D l E T) :=
  ((levelOpenAdjunction l E b j n).homEquiv _ _).symm
    ((levelTensor l E b U n).map (Prod.mkHom
        ((levelOpenAdjunction l E b j n).unit.app ((Ev l E U n).obj C) ≫
          (proEtaleConstantRingDerivedPullback (R l E n) j).map
            ((openEvaluation l E b (o.openOp j) n).inv.app C)) (𝟙 _)) ≫
      (levelPullTensor l E b (o.geometry j) n
        ((openD l E b (o.openOp j)).obj C) L).inv ≫
      (proEtaleConstantRingDerivedPullback (R l E n) j).map
        ((levelTensor l E b T n).map
          (Prod.mkHom ((openEvaluation l E b (o.openOp j) n).hom.app C) (𝟙 _))))

section ProperEvaluation

attribute [local irreducible] realization properMap openMap source middle
  openSource levelPullTensor finiteProperMap finiteOpenMap


private theorem transpose_evaluation_aux
    {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    (E₀ : A ⥤ A') (E₁ : B ⥤ B')
    {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'}
    (adj : L ⊣ R) (adj' : L' ⊣ R')
    (a : L ⋙ E₁ ≅ E₀ ⋙ L') (b : R ⋙ E₀ ≅ E₁ ⋙ R')
    (hu : ∀ M, E₀.map (adj.unit.app M) ≫ b.hom.app (L.obj M) ≫
      R'.map (a.hom.app M) = adj'.unit.app (E₀.obj M))
    {P : A} {N : B} (h : L.obj P ⟶ N) :
    E₀.map ((adj.homEquiv _ _) h) ≫ b.hom.app N =
      (adj'.homEquiv _ _) (a.inv.app P ≫ E₁.map h) := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit]
  simp only [Functor.map_comp, Category.assoc]
  have hr := b.hom.naturality h
  dsimp only [Functor.comp_map] at hr
  rw [hr]
  have hu' : E₀.map (adj.unit.app P) ≫ b.hom.app (L.obj P) =
      adj'.unit.app (E₀.obj P) ≫ R'.map (a.inv.app P) := by
    rw [← hu P]
    have hi := (R'.mapIso (a.app P)).hom_inv_id
    change R'.map (a.hom.app P) ≫ R'.map (a.inv.app P) = 𝟙 _ at hi
    simp only [Category.assoc, hi]
    erw [Category.comp_id]
  rw [← Category.assoc, hu', Category.assoc]

private theorem projection_evaluation_aux
    {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    (E₀ : A ⥤ A') (E₁ : B ⥤ B')
    {L : A ⥤ B} {R : B ⥤ A} {L' : A' ⥤ B'} {R' : B' ⥤ A'}
    (adj : L ⊣ R) (adj' : L' ⊣ R')
    (a : L ⋙ E₁ ≅ E₀ ⋙ L') (b : R ⋙ E₀ ≅ E₁ ⋙ R')
    (hu : ∀ M, E₀.map (adj.unit.app M) ≫ b.hom.app (L.obj M) ≫
      R'.map (a.hom.app M) = adj'.unit.app (E₀.obj M))
    (hc : ∀ N, L'.map (b.hom.app N) ≫ adj'.counit.app (E₁.obj N) =
      a.inv.app (R.obj N) ≫ E₁.map (adj.counit.app N))
    (T₀ : A × A ⥤ A) (T₁ : B × B ⥤ B)
    (t₀ : A' × A' ⥤ A') (t₁ : B' × B' ⥤ B')
    (e₀ : T₀ ⋙ E₀ ≅ (E₀.prod E₀) ⋙ t₀)
    (e₁ : T₁ ⋙ E₁ ≅ (E₁.prod E₁) ⋙ t₁)
    (t : T₀ ⋙ L ≅ (L.prod L) ⋙ T₁)
    (N : B) (P : A) :
    E₀.map ((adj.homEquiv _ _)
        (t.hom.app (R.obj N, P) ≫ T₁.map (Prod.mkHom (adj.counit.app N) (𝟙 _)))) ≫
      b.hom.app (T₁.obj (N, L.obj P)) ≫
        R'.map (e₁.hom.app (N, L.obj P) ≫ t₁.map (Prod.mkHom (𝟙 _) (a.hom.app P))) =
    e₀.hom.app (R.obj N, P) ≫ t₀.map (Prod.mkHom (b.hom.app N) (𝟙 _)) ≫
      (adj'.homEquiv _ _)
        (L'.map (t₀.map (Prod.mkHom (b.inv.app N) (𝟙 _))) ≫
          ((L'.mapIso (e₀.app (R.obj N, P))).symm ≪≫
            (a.app (T₀.obj (R.obj N, P))).symm ≪≫
            E₁.mapIso (t.app (R.obj N, P)) ≪≫
            e₁.app (L.obj (R.obj N), L.obj P) ≪≫
            t₁.mapIso ((a.app (R.obj N)).prod (a.app P))).hom ≫
          t₁.map (Prod.mkHom (L'.map (b.hom.app N) ≫ adj'.counit.app (E₁.obj N))
            (𝟙 _))) := by
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.mapIso_inv, Iso.prod_hom,
    Iso.app_hom, Iso.app_inv, Category.assoc]
  rw [← Category.assoc]
  erw [transpose_evaluation_aux E₀ E₁ adj adj' a b hu]
  rw [← adj'.homEquiv_naturality_right]
  simp only [← Category.assoc]
  rw [← adj'.homEquiv_naturality_left]
  congr 1
  simp only [Functor.map_comp, Category.assoc]
  have hn := e₁.hom.naturality (Prod.mkHom (adj.counit.app N) (𝟙 (L.obj P)))
  dsimp only [Functor.comp_map, Functor.prod_map] at hn
  rw [reassoc_of% hn]
  have he : E₁.map (adj.counit.app N) =
      a.hom.app (R.obj N) ≫ L'.map (b.hom.app N) ≫ adj'.counit.app (E₁.obj N) := by
    rw [hc]
    simp only [Iso.hom_inv_id_app_assoc]
  rw [he]
  simp only [CategoryTheory.Functor.map_id]
  simp only [← Functor.map_comp, CategoryTheory.prod_comp, Prod.mkHom, Category.id_comp,
    Category.comp_id]
  simp only [← Functor.map_comp_assoc, CategoryTheory.prod_comp,
    Category.comp_id, Iso.hom_inv_id_app]
  simp only [← CategoryTheory.prod_id]
  erw [t₀.map_id]
  simp only [Category.id_comp]
  erw [Iso.hom_inv_id_app]
  erw [L'.map_id]
  simp only [Category.id_comp]

/-- **Level formula for the proper projection map.** At level `n`, the proper counit
transpose `properMap` is the finite counit transpose `finiteProperMap`, through the evaluation
comparisons of the tensor product, the inverse image and the direct image. -/
theorem properMap_evaluation (b : Base l E) (o : Operations l E b)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)
    (n : ℕ) (C : D l E X) (B : D l E Y) :
    (Ev l E Y n).map (properMap l E b o c C B) ≫
        ((o.geometry c.g).pushEvaluation n).hom.app
          ((tensor l E b c.Z).obj ((openD l E b (o.openOp c.i)).obj C,
            (pull l E b (o.geometry c.g)).obj B)) ≫
        (proEtaleConstantRingPushforward (R l E n) c.g).rightDerivedFunctor.map
          (((b.calculus c.Z).tensorEvaluation n).hom.app
              ((openD l E b (o.openOp c.i)).obj C,
                (pull l E b (o.geometry c.g)).obj B) ≫
            (levelTensor l E b c.Z n).map (Prod.mkHom (𝟙 _)
              (((o.geometry c.g).pullEvaluation n).hom.app B))) =
      ((b.calculus Y).tensorEvaluation n).hom.app ((F l E b o c).obj C, B) ≫
        (levelTensor l E b Y n).map
          (Prod.mkHom (((o.geometry c.g).pushEvaluation n).hom.app
            ((openD l E b (o.openOp c.i)).obj C)) (𝟙 _)) ≫
        finiteProperMap l E b (o.geometry c.g) n
          ((openD l E b (o.openOp c.i)).obj C) B := by
  have h := geometry_adjunction_evaluation l E b (o.geometry c.g) n
  simpa only [properMap, finiteProperMap, levelPullTensor, F, Functor.mapIso_symm,
    Functor.comp_obj, Functor.id_obj] using
    projection_evaluation_aux (Ev l E Y n) (Ev l E c.Z n)
      (adjunction l E b (o.geometry c.g)) (levelAdjunction l E c.g n)
      ((o.geometry c.g).pullEvaluation n) ((o.geometry c.g).pushEvaluation n) h.1 h.2
      (tensor l E b Y) (tensor l E b c.Z)
      (levelTensor l E b Y n) (levelTensor l E b c.Z n)
      ((b.calculus Y).tensorEvaluation n) ((b.calculus c.Z).tensorEvaluation n)
      (o.geometry c.g).tensorPullback ((openD l E b (o.openOp c.i)).obj C) B

end ProperEvaluation

private theorem isIso_prod_mkHom {A₁ A₂ : Type*} [Category A₁] [Category A₂] {W₁ X₁ : A₁}
    {W₂ X₂ : A₂} (g₁ : W₁ ⟶ X₁) (g₂ : W₂ ⟶ X₂) [IsIso g₁] [IsIso g₂] :
    IsIso (Prod.mkHom g₁ g₂) :=
  (isIso_prod_iff A₁ A₂).2 ⟨inferInstance, inferInstance⟩

/-- The tower projection map is the proper counit transpose `properMap` followed by an
isomorphism. -/
theorem projection_eq_properMap_comp (b : Base l E) (o : Operations l E b)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) (C : D l E X) (B : D l E Y) :
    projection l E b o c C B = properMap l E b o c C B ≫
      (push l E b (o.geometry c.g)).map
        ((o.openTensor c.i C ((pull l E b (o.geometry c.g)).obj B)).hom ≫
          (openD l E b (o.openOp c.i)).map ((tensor l E b X).map
            (Prod.mkHom (𝟙 C) ((o.comp c.i c.g).hom.app B ≫
              (eqToIso (congrArg (fun h ↦ pull l E b (o.geometry h))
                c.comm.symm)).hom.app B)))) :=
  rfl

/-- **Levels detect the projection formula on towers.** The tower projection map
`Rf_! C ⊗ B ⟶ Rf_!(C ⊗ f^* B)` is invertible if and only if, at every level `n`, the finite
proper projection map `finiteProperMap` is invertible at the evaluations of `j_! C` and `B`. -/
theorem isIso_projection_iff (b : Base l E) (o : Operations l E b)
    {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f) (C : D l E X) (B : D l E Y) :
    IsIso (projection l E b o c C B) ↔
      ∀ n : ℕ, IsIso (finiteProperMap l E b (o.geometry c.g) n
        ((openD l E b (o.openOp c.i)).obj C) B) := by
  have := isIso_prod_mkHom (𝟙 C) ((o.comp c.i c.g).hom.app B ≫
    (eqToIso (congrArg (fun h ↦ pull l E b (o.geometry h)) c.comm.symm)).hom.app B)
  rw [projection_eq_properMap_comp, isIso_comp_right_iff]
  have key (n : ℕ) :
      IsIso ((Ev l E Y n).map (properMap l E b o c C B)) ↔
        IsIso (finiteProperMap l E b (o.geometry c.g) n
          ((openD l E b (o.openOp c.i)).obj C) B) := by
    have hp := isIso_prod_mkHom (((o.geometry c.g).pushEvaluation n).hom.app
      ((openD l E b (o.openOp c.i)).obj C)) (𝟙 ((Ev l E Y n).obj B))
    have hq := isIso_prod_mkHom (𝟙 ((Ev l E c.Z n).obj ((openD l E b (o.openOp c.i)).obj C)))
      (((o.geometry c.g).pullEvaluation n).hom.app B)
    exact @isIso_iff_of_comp_eq_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (properMap_evaluation l E b o c n C B) inferInstance
      (@Functor.map_isIso _ _ _ _ _ _ _ _
        (@IsIso.comp_isIso _ _ _ _ _ _ _ inferInstance (@Functor.map_isIso _ _ _ _ _ _ _ _ hq)))
      inferInstance (@Functor.map_isIso _ _ _ _ _ _ _ _ hp)
  refine ⟨fun _ n ↦ (key n).1 inferInstance, fun h ↦ (b.calculus Y).detects _ fun n ↦ ?_⟩
  exact (key n).2 (h n)

section OpenEvaluation

attribute [local irreducible] realization properMap openMap source middle
  openSource levelPullTensor finiteProperMap finiteOpenMap
  Functor.mapDerivedCategory Functor.rightDerivedFunctor

end OpenEvaluation

end AlgebraicGeometry.ProEtale.SpTowerProjection
