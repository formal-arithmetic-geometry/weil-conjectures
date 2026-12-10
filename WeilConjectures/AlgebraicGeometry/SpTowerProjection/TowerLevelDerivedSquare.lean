/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate

/-!
# Derived squares of exact functors on localizations of complexes

For a square `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` of exact functors, the induced isomorphism
`D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` is, on the localization `Q K` of a complex, the localization of
the termwise square `e`, up to the factorizations `Functor.mapDerivedCategoryFactors`.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory Limits

namespace CategoryTheory

variable {A B B' E : Type*} [Category* A] [Category* B] [Category* B'] [Category* E] [Abelian A]
  [Abelian B] [Abelian B'] [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory B'] [HasDerivedCategory E]
  {F₁ : A ⥤ B} {F₂ : B ⥤ E} {G₁ : A ⥤ B'} {G₂ : B' ⥤ E}
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]

/-- On the localization `Q K` of a complex, the isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)`
induced by `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` is the localization of `e` applied termwise. -/
lemma Functor.mapDerivedCategorySquareIso_hom_app_Q_obj_comp (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂)
    (K : CochainComplex A ℤ) :
    (mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Q.obj K) ≫
        G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactors.hom.app K) ≫
        G₂.mapDerivedCategoryFactors.hom.app ((G₁.mapHomologicalComplex (.up ℤ)).obj K) =
      F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.hom.app K) ≫
        F₂.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K) := by
  have hF := Functor.mapDerivedCategoryCompIso_hom_app_Q_obj F₁ F₂ K
  have hG := Functor.mapDerivedCategoryCompIso_fac G₁ G₂ K
  have he := Functor.mapDerivedCategoryNatIso_fac e K
  rw [Functor.mapHomologicalComplexCompIso_refl_hom_app] at hF hG
  erw [CategoryTheory.Functor.map_id, Category.id_comp] at hF
  erw [CategoryTheory.Functor.map_id, Category.comp_id] at hG
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc]
  rw [hG, he, hF]
  simp

end CategoryTheory
