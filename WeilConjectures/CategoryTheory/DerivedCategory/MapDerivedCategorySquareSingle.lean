/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFunctor
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate

/-!
# The derived square of exact functors on objects placed in degree zero

For exact functors and an isomorphism `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂`, the induced isomorphism
`D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` (`CategoryTheory.Functor.mapDerivedCategorySquareIso`) is `e`
placed in degree zero on objects placed in degree zero.

## Main statements

* `CategoryTheory.Functor.mapDerivedCategorySquareIso_hom_app_singleFunctor`
* `CategoryTheory.Functor.mapDerivedCategorySquareIso_inv_app_singleFunctor_comp_map`
-/
@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory.Functor

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {A B B' E : Type*} [Category A] [Category B] [Category B'] [Category E] [Abelian A]
  [Abelian B] [Abelian B'] [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory B'] [HasDerivedCategory E]
  {F₁ : A ⥤ B} {F₂ : B ⥤ E} {G₁ : A ⥤ B'} {G₂ : B' ⥤ E}
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]

/-- On an object placed in degree zero, the isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` induced
by `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` is `e` placed in degree zero. -/
@[reassoc]
lemma mapDerivedCategorySquareIso_hom_app_singleFunctor (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂) (X : A) :
    (mapDerivedCategorySquareIso e).hom.app ((DerivedCategory.singleFunctor A 0).obj X) ≫
        G₂.mapDerivedCategory.map ((G₁.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (G₂.mapDerivedCategorySingleFunctor 0).hom.app (G₁.obj X) =
      F₂.mapDerivedCategory.map ((F₁.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (F₂.mapDerivedCategorySingleFunctor 0).hom.app (F₁.obj X) ≫
        (DerivedCategory.singleFunctor E 0).map (e.hom.app X) := by
  have hG := mapDerivedCategoryCompIso_hom_app_singleFunctor G₁ G₂ X
  have hF := mapDerivedCategoryCompIso_hom_app_singleFunctor F₁ F₂ X
  have he := mapDerivedCategoryNatIso_hom_app_singleFunctor e X
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rw [hG, he, ← hF]
  simp

/-- Let `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂`, and let `θ : F₁ M ≅ N` and `d : G₂ (G₁ M) ≅ F₂ N` with
`e⁻¹_M ≫ F₂ θ = d`. Then the inverse of the derived square at `M` followed by `D(F₂)` of `θ`
placed in degree zero is `d` placed in degree zero. -/
lemma mapDerivedCategorySquareIso_inv_app_singleFunctor_comp_map (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂)
    {X : A} {N : B} (θ : F₁.obj X ≅ N) (d : G₂.obj (G₁.obj X) ≅ F₂.obj N)
    (h : e.inv.app X ≫ F₂.map θ.hom = d.hom) :
    (mapDerivedCategorySquareIso e).inv.app ((DerivedCategory.singleFunctor A 0).obj X) ≫
        F₂.mapDerivedCategory.map ((F₁.mapDerivedCategorySingleFunctor 0).hom.app X ≫
          (DerivedCategory.singleFunctor B 0).map θ.hom) =
      G₂.mapDerivedCategory.map ((G₁.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (G₂.mapDerivedCategorySingleFunctor 0).hom.app (G₁.obj X) ≫
        (DerivedCategory.singleFunctor E 0).map d.hom ≫
        (F₂.mapDerivedCategorySingleFunctor 0).inv.app N := by
  apply (cancel_epi ((mapDerivedCategorySquareIso e).hom.app _)).1
  rw [Iso.hom_inv_id_app_assoc, mapDerivedCategorySquareIso_hom_app_singleFunctor_assoc, ← h]
  have hn := (F₂.mapDerivedCategorySingleFunctor 0).hom.naturality θ.hom
  simp only [Functor.comp_map] at hn
  rw [Functor.map_comp, Functor.map_comp, Category.assoc]
  congr 1
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  erw [Functor.map_id, Category.id_comp]
  rw [← reassoc_of% hn, Iso.hom_inv_id_app]
  erw [Category.comp_id]

end CategoryTheory.Functor
