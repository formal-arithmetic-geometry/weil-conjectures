/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import all WeilConjectures.CategoryTheory.AdicSites.Morphism.CompletionMateComparison
import WeilConjectures.CategoryTheory.Adjunction.MateConjugateComp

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
  sorry

end CategoryTheory.AdicSites
