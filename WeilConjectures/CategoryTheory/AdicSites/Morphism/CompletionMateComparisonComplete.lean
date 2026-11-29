/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import WeilConjectures.CategoryTheory.Adjunction.MateConjugateComp
import WeilConjectures.CategoryTheory.Adjunction.ConjugateHomEquiv

/-!
# The completed mate as the derived limit of the tower mate

Source: Stacks Project, Tags 099N, 0941 and 0E48.

## Main statements

- `completeExchange_comparison`: under `comparisonS` and `comparisonT`, the mate of the
  completed adjunctions is the derived limit of the strict tower mate.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
universe u
open CategoryTheory CategoryTheory.Limits Opposite

namespace CategoryTheory.AdicSites
attribute [local irreducible] HasDerivedCategory.standard constantSheaf
  SheafOfModules.monoidalCategory SheafOfModules.symmetricCategory
  CochainComplex.IsAcyclicTensorKFlat CochainComplex.IsKFlatIndependentCoefficients

attribute [local irreducible] ConstantCompletion.quotientPresentation
  ConstantCompletion.strictLimit ConstantCompletion.derivedExtension ConstantCompletion.derivedPull
  ConstantCompletion.pull

variable {Y X Y' X' : Site.{u}}

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The unit of the completed adjunction is the ordinary unit followed by the direct image
of the completion unit. -/
theorem Morphism.completeAdjunction_unit_app_hom {V U : Site.{u}} (f : Morphism V U)
    (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) (M : V.Complete A I) :
    ((f.completeAdjunction A I).unit.app M).hom =
      (f.adj A).unit.app M.obj ≫ (f.push A).map ((U.unit A I).app ((f.pull A).obj M.obj)) := by
  have h := (f.completeAdjunction_existsUnique A I).exists.choose_spec M _ (𝟙 _)
  change ((f.completeAdjunction A I).homEquiv _ _ (𝟙 _)).hom = _ at h
  rw [Adjunction.homEquiv_id] at h
  rw [h, Adjunction.homEquiv_unit, ObjectProperty.FullSubcategory.id_hom]
  erw [Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The completion unit followed by the counit of the completed adjunction is the ordinary
counit. -/
theorem Morphism.unit_comp_completeAdjunction_counit_app_hom {V U : Site.{u}}
    (f : Morphism V U) (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (L : U.Complete A I) :
    (U.unit A I).app ((f.pull A).obj ((f.push A).obj L.obj)) ≫
        ((f.completeAdjunction A I).counit.app L).hom = (f.adj A).counit.app L.obj := by
  have h := (f.completeAdjunction_existsUnique A I).exists.choose_spec
    ((f.completePush A I).obj L) L ((f.completeAdjunction A I).counit.app L)
  change ((f.completeAdjunction A I).homEquiv _ _ _).hom = _ at h
  rw [Adjunction.homEquiv_unit, Adjunction.right_triangle_components,
    ObjectProperty.FullSubcategory.id_hom] at h
  have h' := congrArg ((f.adj A).homEquiv _ _).symm h
  erw [Equiv.symm_apply_apply] at h'
  exact h'.symm.trans ((f.adj A).homEquiv_symm_id _)

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Precomposed with the completion unit, the completed exchange is the ordinary exchange
followed by the direct image of the completion unit. -/
theorem unit_comp_completeExchange_app_hom
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A)
    (K : X.Complete A I) :
    (Y'.unit A I).app ((g.pull A).obj ((f.push A).obj K.obj)) ≫
        ((completeExchange sq A I).app K).hom =
      (ordinaryExchange sq A).app K.obj ≫
        (k.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj)) := by
  have hc : conjugateEquiv ((f.completeAdjunction A I).comp (h.completeAdjunction A I))
      ((g.completeAdjunction A I).comp (k.completeAdjunction A I)) (completeSquare sq A I).hom =
      (completeRightSquare sq A I).hom := by
    rw [← conjugateIsoEquiv_apply_hom]
    exact congrArg Iso.hom (Equiv.apply_symm_apply _ _)
  have ho : conjugateEquiv ((f.adj A).comp (h.adj A)) ((g.adj A).comp (k.adj A))
      (derivedSquare sq A).hom = (rightSquare sq A).hom := by
    rw [← conjugateIsoEquiv_apply_hom]
    rfl
  dsimp only [completeExchange, ordinaryExchange]
  rw [mateEquiv_app_eq_conjugateEquiv _ (g.completeAdjunction A I) (h.completeAdjunction A I),
    mateEquiv_app_eq_conjugateEquiv _ (g.adj A) (h.adj A), hc, ho]
  simp only [ObjectProperty.FullSubcategory.comp_hom, Category.assoc]
  erw [← (Y'.unit A I).naturality_assoc, ← (Y'.unit A I).naturality_assoc,
    Morphism.unit_comp_completeAdjunction_counit_app_hom]
  change (g.pull A).map ((f.push A).map ((h.completeAdjunction A I).unit.app K).hom) ≫
      (g.pull A).map ((rightSquare sq A).hom.app
        ((X'.completion A I).obj ((h.pull A).obj K.obj))) ≫
      (g.adj A).counit.app ((k.push A).obj ((X'.completion A I).obj ((h.pull A).obj K.obj))) = _
  have hr : (f.push A).map ((h.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj))) ≫
      (rightSquare sq A).hom.app ((X'.completion A I).obj ((h.pull A).obj K.obj)) =
      (rightSquare sq A).hom.app ((h.pull A).obj K.obj) ≫
        (g.push A).map ((k.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj))) :=
    (rightSquare sq A).hom.naturality _
  have he : (g.pull A).map ((g.push A).map
      ((k.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj)))) ≫
      (g.adj A).counit.app ((k.push A).obj ((X'.completion A I).obj ((h.pull A).obj K.obj))) =
      (g.adj A).counit.app ((k.push A).obj ((h.pull A).obj K.obj)) ≫
        (k.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj)) :=
    (g.adj A).counit.naturality _
  calc _ = (g.pull A).map ((f.push A).map ((h.adj A).unit.app K.obj) ≫
          (f.push A).map ((h.push A).map ((X'.unit A I).app ((h.pull A).obj K.obj))) ≫
          (rightSquare sq A).hom.app ((X'.completion A I).obj ((h.pull A).obj K.obj))) ≫
        (g.adj A).counit.app
          ((k.push A).obj ((X'.completion A I).obj ((h.pull A).obj K.obj))) := by
        rw [Morphism.completeAdjunction_unit_app_hom]
        simp only [Functor.map_comp, Category.assoc]
    _ = _ := by
        rw [hr]
        simp only [Functor.map_comp, Category.assoc]
        rw [he]

/-- The completion unit, with its target written as the derived limit of the reduction. -/
def Site.limitUnit (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A) :
    𝟭 (T.derived A) ⟶ T.reduction A I ⋙ T.rlim A :=
  T.unit A I

theorem Site.limitUnit_app (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A)
    (M : T.derived A) : (T.limitUnit A I).app M = (T.unit A I).app M :=
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The derived constant tower maps to the derived quotient tower: the adjunct of the
completion unit under the constant-tower/derived-limit adjunction.
Source: Stacks 0941, 099M. -/
def Site.deltaReduction (T : Site.{u}) (A : Type u) [CommRing A] (I : Ideal A) :
    T.delta A ⟶ T.reduction A I where
  app M := ((T.deltaAdjunction A).homEquiv _ _).symm ((T.limitUnit A I).app M)
  naturality M N a := by
    rw [← Adjunction.homEquiv_naturality_left_symm,
      ← Adjunction.homEquiv_naturality_right_symm]
    congr 1
    exact (T.limitUnit A I).naturality a

/-- The completion unit factors through the derived constant tower. -/
theorem Site.unit_app_eq_deltaReduction (T : Site.{u}) (A : Type u) [CommRing A]
    (I : Ideal A) (M : T.derived A) :
    (T.limitUnit A I).app M =
      (T.deltaAdjunction A).unit.app M ≫ (T.rlim A).map ((T.deltaReduction A I).app M) := by
  exact ((Equiv.apply_symm_apply ((T.deltaAdjunction A).homEquiv _ _) _).symm.trans
    ((T.deltaAdjunction A).homEquiv_unit _ _ _))

/-- The derived constant-tower/reduction map commutes with inverse image.
Source: Stacks 0941, 07A4. -/
theorem Morphism.deltaReduction_pull {V U : Site.{u}} (f : Morphism V U) (A : Type u)
    [CommRing A] (I : Ideal A) (N : V.derived A) :
    (f.towerPull A).map ((V.deltaReduction A I).app N) ≫ (f.reductionPullIso A I).hom.app N =
      (f.constantPullIso A).hom.app N ≫ (U.deltaReduction A I).app ((f.pull A).obj N) := by
  sorry

/-- The constant-tower comparisons are compatible with the tower and derived squares. -/
theorem constantPullIso_cube
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (N : Y.derived A) :
    (k.towerPull A).map ((g.constantPullIso A).hom.app N) ≫
        (k.constantPullIso A).hom.app ((g.pull A).obj N) ≫
        (X'.delta A).map ((derivedSquare sq A).hom.app N) =
      (towerSquare sq A).hom.app ((Y.delta A).obj N) ≫
        (h.towerPull A).map ((f.constantPullIso A).hom.app N) ≫
        (h.constantPullIso A).hom.app ((f.pull A).obj N) := by
  sorry

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- The two adjuncts in `unit_comp_rlim_towerExchange` agree. -/
private theorem towerExchange_adjunct
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (I : Ideal A) (K : X.derived A) :
    (k.towerPull A).map ((Y'.deltaReduction A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
        projectionComparison (f := f) (g := g) A I K) ≫
      (towerSquare sq A).hom.app ((f.towerPush A).obj ((X.reduction A I).obj K)) ≫
      (h.towerPull A).map ((f.towerAdjunction A).counit.app ((X.reduction A I).obj K)) =
    (k.constantPullIso A).hom.app ((g.pull A).obj ((f.push A).obj K)) ≫
      (X'.delta A).map ((derivedSquare sq A).hom.app ((f.push A).obj K) ≫
        (h.pull A).map ((f.adj A).counit.app K)) ≫
      (X'.deltaReduction A I).app ((h.pull A).obj K) ≫ (h.reductionPullIso A I).inv.app K := by
  have bg := g.deltaReduction_pull A I ((f.push A).obj K)
  have bf := f.deltaReduction_pull A I ((f.push A).obj K)
  have bh := h.deltaReduction_pull A I K
  have cube := constantPullIso_cube sq A ((f.push A).obj K)
  have ha : (Y'.deltaReduction A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
      projectionComparison (f := f) (g := g) A I K =
      (g.constantPullIso A).inv.app ((f.push A).obj K) ≫ (g.towerPull A).map
        ((Y.deltaReduction A I).app ((f.push A).obj K) ≫ f.towerProjection A I K) := by
    dsimp only [projectionComparison]
    rw [Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    rw [← cancel_epi ((g.constantPullIso A).hom.app _), Iso.hom_inv_id_app_assoc,
      ← Category.assoc, ← bg, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hb : (Y.deltaReduction A I).app ((f.push A).obj K) ≫ f.towerProjection A I K =
      (f.towerAdjunction A).homEquiv _ _ ((f.constantPullIso A).hom.app ((f.push A).obj K) ≫
        (X.delta A).map ((f.adj A).counit.app K) ≫ (X.deltaReduction A I).app K) := by
    dsimp only [Morphism.towerProjection]
    rw [← Adjunction.homEquiv_naturality_left, ← Category.assoc, bf, Category.assoc]
    congr 2
    exact ((X.deltaReduction A I).naturality ((f.adj A).counit.app K)).symm
  have hbh : (X'.deltaReduction A I).app ((h.pull A).obj K) ≫ (h.reductionPullIso A I).inv.app K =
      (h.constantPullIso A).inv.app K ≫ (h.towerPull A).map ((X.deltaReduction A I).app K) := by
    rw [← cancel_epi ((h.constantPullIso A).hom.app _), Iso.hom_inv_id_app_assoc,
      ← Category.assoc, ← bh, Category.assoc, Iso.hom_inv_id_app]
    erw [Category.comp_id]
  have hcube : (k.constantPullIso A).hom.app ((g.pull A).obj ((f.push A).obj K)) ≫
      (X'.delta A).map ((derivedSquare sq A).hom.app ((f.push A).obj K)) ≫
      (h.constantPullIso A).inv.app ((f.pull A).obj ((f.push A).obj K)) =
      (k.towerPull A).map ((g.constantPullIso A).inv.app ((f.push A).obj K)) ≫
        (towerSquare sq A).hom.app ((Y.delta A).obj ((f.push A).obj K)) ≫
        (h.towerPull A).map ((f.constantPullIso A).hom.app ((f.push A).obj K)) := by
    rw [← cancel_epi ((k.towerPull A).map ((g.constantPullIso A).hom.app _)),
      ← (k.towerPull A).map_comp_assoc, Iso.hom_inv_id_app, (k.towerPull A).map_id,
      Category.id_comp, ← cancel_mono ((h.constantPullIso A).hom.app _)]
    simp only [Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    exact cube
  have hw := ((f.towerAdjunction A).homEquiv_counit _ _
    ((f.towerAdjunction A).homEquiv _ _ ((f.constantPullIso A).hom.app ((f.push A).obj K) ≫
      (X.delta A).map ((f.adj A).counit.app K) ≫ (X.deltaReduction A I).app K))).symm
  rw [Equiv.symm_apply_apply] at hw
  have hs := (towerSquare sq A).hom.naturality ((f.towerAdjunction A).homEquiv _ _
    ((f.constantPullIso A).hom.app ((f.push A).obj K) ≫
      (X.delta A).map ((f.adj A).counit.app K) ≫ (X.deltaReduction A I).app K))
  have hn := (h.constantPullIso A).inv.naturality ((f.adj A).counit.app K)
  dsimp only [Functor.comp_map] at hs hn
  rw [ha, hb, Functor.map_comp, Category.assoc]
  erw [reassoc_of% hs]
  rw [← (h.towerPull A).map_comp, hw, hbh, (X'.delta A).map_comp, Category.assoc]
  erw [reassoc_of% hn, reassoc_of% hcube]
  simp only [Functor.map_comp, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
/-- Precomposed with the completion unit, the derived limit of the tower exchange is the
ordinary exchange followed by the completion unit and the direct-image/limit comparison.
Source: Stacks 0941, 0E48, 0A07. -/
theorem unit_comp_rlim_towerExchange
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] (I : Ideal A) (K : X.derived A) :
    (Y'.limitUnit A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
        (Y'.rlim A).map (projectionComparison (f := f) (g := g) A I K) ≫
        (Y'.rlim A).map ((towerExchange sq A).app ((X.reduction A I).obj K)) =
      (ordinaryExchange sq A).app K ≫ (k.push A).map ((X'.limitUnit A I).app ((h.pull A).obj K)) ≫
        (k.directLimitIso A).hom.app ((X'.reduction A I).obj ((h.pull A).obj K)) ≫
        (Y'.rlim A).map ((k.towerPush A).map ((h.reductionPullIso A I).inv.app K)) := by
  let adj₁ := (k.adj A).comp (X'.deltaAdjunction A)
  let adj₂ := (Y'.deltaAdjunction A).comp (k.towerAdjunction A)
  have hdl : (k.directLimitIso A).hom = conjugateEquiv adj₁ adj₂ (k.constantPullIso A).hom :=
    rfl
  apply (adj₂.homEquiv _ _).symm.injective
  have hL : (adj₂.homEquiv _ _).symm ((Y'.limitUnit A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
        (Y'.rlim A).map (projectionComparison (f := f) (g := g) A I K) ≫
        (Y'.rlim A).map ((towerExchange sq A).app ((X.reduction A I).obj K))) =
      (k.towerPull A).map ((Y'.deltaReduction A I).app ((g.pull A).obj ((f.push A).obj K)) ≫
          projectionComparison (f := f) (g := g) A I K) ≫
        (towerSquare sq A).hom.app ((f.towerPush A).obj ((X.reduction A I).obj K)) ≫
        (h.towerPull A).map ((f.towerAdjunction A).counit.app ((X.reduction A I).obj K)) := by
    simp only [adj₂, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    rw [← Functor.map_comp]
    erw [Adjunction.homEquiv_naturality_right_symm]
    change ((k.towerAdjunction A).homEquiv _ _).symm
      ((Y'.deltaReduction A I).app _ ≫ _ ≫ _) = _
    rw [← Category.assoc, Adjunction.homEquiv_naturality_left_symm, Adjunction.homEquiv_counit]
    congr 1
    exact mateEquiv_counit (f.towerAdjunction A) (k.towerAdjunction A)
      (TwoSquare.mk _ _ _ _ (towerSquare sq A).hom) ((X.reduction A I).obj K)
  have hR : (adj₂.homEquiv _ _).symm ((ordinaryExchange sq A).app K ≫
        (k.push A).map ((X'.limitUnit A I).app ((h.pull A).obj K)) ≫
        (k.directLimitIso A).hom.app ((X'.reduction A I).obj ((h.pull A).obj K)) ≫
        (Y'.rlim A).map ((k.towerPush A).map ((h.reductionPullIso A I).inv.app K))) =
      (k.constantPullIso A).hom.app ((g.pull A).obj ((f.push A).obj K)) ≫
        (X'.delta A).map ((derivedSquare sq A).hom.app ((f.push A).obj K) ≫
          (h.pull A).map ((f.adj A).counit.app K)) ≫
        (X'.deltaReduction A I).app ((h.pull A).obj K) ≫ (h.reductionPullIso A I).inv.app K := by
    have h1 := Adjunction.homEquiv_naturality_right_symm adj₂
      ((ordinaryExchange sq A).app K ≫
        (k.push A).map ((X'.limitUnit A I).app ((h.pull A).obj K)) ≫
        (k.directLimitIso A).hom.app ((X'.reduction A I).obj ((h.pull A).obj K)))
      ((h.reductionPullIso A I).inv.app K)
    simp only [Category.assoc] at h1
    erw [h1]
    have h2 := Adjunction.homEquiv_comp_conjugateEquiv_app adj₁ adj₂ (k.constantPullIso A).hom
      ((adj₁.homEquiv _ _).symm ((ordinaryExchange sq A).app K ≫
        (k.push A).map ((X'.limitUnit A I).app ((h.pull A).obj K))))
    rw [Equiv.apply_symm_apply] at h2
    rw [hdl, ← Category.assoc ((ordinaryExchange sq A).app K)]
    erw [h2, Equiv.symm_apply_apply]
    rw [Category.assoc]
    congr 1
    have h3 := mateEquiv_counit (f.adj A) (k.adj A)
      (TwoSquare.mk _ _ _ _ (derivedSquare sq A).hom) K
    simp only [adj₁, Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
    erw [Adjunction.homEquiv_naturality_right_symm, Adjunction.homEquiv_counit]
    change ((X'.deltaAdjunction A).homEquiv _ _).symm
      (((k.pull A).map ((ordinaryExchange sq A).app K) ≫ (k.adj A).counit.app _) ≫ _) ≫ _ = _
    dsimp only [ordinaryExchange] at h3 ⊢
    rw [h3, Adjunction.homEquiv_naturality_left_symm, Category.assoc]
    rfl
  rw [hL]
  erw [hR]
  exact towerExchange_adjunct sq A I K

/-- The completed exchange agrees with the derived limit of the tower exchange, under
the comparisons `comparisonS` and `comparisonT`.
Source: Stacks 099N, 0941, 0E48. -/
theorem completeExchange_comparison
    {f : Morphism Y X} {g : Morphism Y Y'} {h : Morphism X X'} {k : Morphism Y' X'}
    (sq : Square f g h k) (A : Type u) [CommRing A] [IsNoetherianRing A] (I : Ideal A) :
    Functor.whiskerRight (completeExchange sq A I) (ObjectProperty.ι (Y'.IsComplete A I)) ≫
        (comparisonT (h := h) (k := k) A I).hom =
      comparisonS (f := f) (g := g) A I ≫
        Functor.whiskerRight
          (Functor.whiskerLeft (ObjectProperty.ι (X.IsComplete A I) ⋙ X.reduction A I)
            (towerExchange sq A)) (Y'.rlim A) := by
  ext K
  let e := comparisonTComponent (h := h) (k := k) A I K
  have h2 := unit_comp_rlim_towerExchange sq A I K.obj
  have key : ((completeExchange sq A I).app K).hom =
      ((Y'.rlim A).map (projectionComparison (f := f) (g := g) A I K.obj) ≫
        (Y'.rlim A).map ((towerExchange sq A).app ((X.reduction A I).obj K.obj))) ≫ e.inv := by
    apply ((Y'.completion_properties A I).2.1 ((g.pull A).obj ((f.push A).obj K.obj)) _
      ((k.completePush A I).obj ((h.completePull A I).obj K)).property).1
    dsimp only
    rw [unit_comp_completeExchange_app_hom]
    refine ((Iso.eq_comp_inv e).2 ?_).trans (Category.assoc _ _ _)
    exact (Category.assoc _ _ _).trans h2.symm
  change ((completeExchange sq A I).app K).hom ≫ e.hom = _
  rw [key]
  exact (Category.assoc _ _ _).trans ((congrArg (fun t ↦ _ ≫ t) (Iso.inv_hom_id e)).trans
    (Category.comp_id _))

end CategoryTheory.AdicSites
