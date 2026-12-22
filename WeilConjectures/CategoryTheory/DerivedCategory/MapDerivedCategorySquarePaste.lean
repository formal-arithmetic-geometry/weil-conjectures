/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoFactors

/-!
# Derived squares on complexes and their pasting

For a natural isomorphism `e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` of exact functors between abelian categories,
the induced isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` (`Functor.mapDerivedCategorySquareIso`)
is, on the image of a complex, the localization of `e` applied termwise
(`CategoryTheory.Functor.mapDerivedCategorySquareIso_hom_app_Q_obj`). The derived square of a
horizontal pasting of squares is the pasting of their derived squares
(`CategoryTheory.Functor.mapDerivedCategorySquareIso_paste_hom_app`).
-/

@[expose] public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {A B B' E : Type*} [Category A] [Category B] [Category B'] [Category E] [Abelian A]
  [Abelian B] [Abelian B'] [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B]
  [HasDerivedCategory B'] [HasDerivedCategory E]
  {F₁ : A ⥤ B} {F₂ : B ⥤ E} {G₁ : A ⥤ B'} {G₂ : B' ⥤ E}
  [F₁.Additive] [PreservesFiniteLimits F₁] [PreservesFiniteColimits F₁]
  [F₂.Additive] [PreservesFiniteLimits F₂] [PreservesFiniteColimits F₂]
  [G₁.Additive] [PreservesFiniteLimits G₁] [PreservesFiniteColimits G₁]
  [G₂.Additive] [PreservesFiniteLimits G₂] [PreservesFiniteColimits G₂]

/-- On the image `Q K` of a complex, the isomorphism `D(F₁) ⋙ D(F₂) ≅ D(G₁) ⋙ D(G₂)` induced by
`e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂` is the image of `e` applied termwise. -/
private lemma mapDerivedCategorySquareIso_hom_app_Q_obj (e : F₁ ⋙ F₂ ≅ G₁ ⋙ G₂)
    (K : CochainComplex A ℤ) :
    F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.inv.app K) ≫
      (mapDerivedCategorySquareIso e).hom.app (DerivedCategory.Q.obj K) ≫
      G₂.mapDerivedCategory.map (G₁.mapDerivedCategoryFactors.hom.app K) ≫
      G₂.mapDerivedCategoryFactors.hom.app ((G₁.mapHomologicalComplex (.up ℤ)).obj K) =
    F₂.mapDerivedCategoryFactors.hom.app ((F₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
      DerivedCategory.Q.map
        ((mapHomologicalComplexCompIso e (.up ℤ) ≪≫
          (mapHomologicalComplexCompIso (Iso.refl (G₁ ⋙ G₂)) (.up ℤ)).symm).hom.app K) := by
  rw [← cancel_epi (F₂.mapDerivedCategory.map (F₁.mapDerivedCategoryFactors.hom.app K)),
    ← F₂.mapDerivedCategory.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, mapDerivedCategorySquareIso_hom_app_factors]
  congr 2
  refine congrArg (fun f ↦ DerivedCategory.Q.map f) ?_
  ext n
  simp [Functor.mapHomologicalComplexCompIso]
end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {A B E : Type*} [Category A] [Category B] [Category E] [Abelian A] [Abelian B]
  [Abelian E] [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory E]
  {T₁ : A ⥤ A} {T₂ : B ⥤ B} {T₃ : E ⥤ E} {F : A ⥤ B} {G : B ⥤ E}
  [T₁.Additive] [PreservesFiniteLimits T₁] [PreservesFiniteColimits T₁]
  [T₂.Additive] [PreservesFiniteLimits T₂] [PreservesFiniteColimits T₂]
  [T₃.Additive] [PreservesFiniteLimits T₃] [PreservesFiniteColimits T₃]
  [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- **Pasting of derived squares.** The derived square of the horizontal pasting of
`e₁ : T₁ ⋙ F ≅ F ⋙ T₂` and `e₂ : T₂ ⋙ G ≅ G ⋙ T₃` is the pasting of the derived squares of `e₁`
and `e₂`, through `D(F ⋙ G) ≅ D(F) ⋙ D(G)`. -/
lemma mapDerivedCategorySquareIso_paste_hom_app (e₁ : T₁ ⋙ F ≅ F ⋙ T₂)
    (e₂ : T₂ ⋙ G ≅ G ⋙ T₃) (X : DerivedCategory A) :
    (mapDerivedCategorySquareIso (F₁ := T₁) (F₂ := F ⋙ G) (G₁ := F ⋙ G) (G₂ := T₃)
        ((Functor.associator T₁ F G).symm ≪≫ isoWhiskerRight e₁ G ≪≫
          Functor.associator F T₂ G ≪≫ isoWhiskerLeft F e₂ ≪≫
          (Functor.associator F G T₃).symm)).hom.app X =
      (mapDerivedCategoryCompIso F G).inv.app (T₁.mapDerivedCategory.obj X) ≫
        G.mapDerivedCategory.map ((mapDerivedCategorySquareIso e₁).hom.app X) ≫
        (mapDerivedCategorySquareIso e₂).hom.app (F.mapDerivedCategory.obj X) ≫
        T₃.mapDerivedCategory.map ((mapDerivedCategoryCompIso F G).hom.app X) := by
  have hQ (K : CochainComplex A ℤ) :
      (mapDerivedCategorySquareIso (F₁ := T₁) (F₂ := F ⋙ G) (G₁ := F ⋙ G) (G₂ := T₃)
        ((Functor.associator T₁ F G).symm ≪≫ isoWhiskerRight e₁ G ≪≫
          Functor.associator F T₂ G ≪≫ isoWhiskerLeft F e₂ ≪≫
          (Functor.associator F G T₃).symm)).hom.app (DerivedCategory.Q.obj K) =
      (mapDerivedCategoryCompIso F G).inv.app
          (T₁.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
        G.mapDerivedCategory.map ((mapDerivedCategorySquareIso e₁).hom.app
          (DerivedCategory.Q.obj K)) ≫
        (mapDerivedCategorySquareIso e₂).hom.app
          (F.mapDerivedCategory.obj (DerivedCategory.Q.obj K)) ≫
        T₃.mapDerivedCategory.map ((mapDerivedCategoryCompIso F G).hom.app
          (DerivedCategory.Q.obj K)) := by
    have hL := mapDerivedCategorySquareIso_hom_app_Q_obj (F₁ := T₁) (F₂ := F ⋙ G)
      (G₁ := F ⋙ G) (G₂ := T₃) ((Functor.associator T₁ F G).symm ≪≫ isoWhiskerRight e₁ G ≪≫
          Functor.associator F T₂ G ≪≫ isoWhiskerLeft F e₂ ≪≫
          (Functor.associator F G T₃).symm) K
    have h₁ := mapDerivedCategorySquareIso_hom_app_Q_obj e₁ K
    have h₂ := mapDerivedCategorySquareIso_hom_app_Q_obj e₂ ((F.mapHomologicalComplex _).obj K)
    have n₂ := (mapDerivedCategorySquareIso e₂).hom.naturality
      (F.mapDerivedCategoryFactors.hom.app K)
    have c₂ := mapDerivedCategoryCompIso_fac F G K
    have c₃ := mapDerivedCategoryCompIso_fac F G ((T₁.mapHomologicalComplex _).obj K)
    have nκ := (mapDerivedCategoryCompIso F G).inv.naturality
      (T₁.mapDerivedCategoryFactors.inv.app K)
    have nT₃ := T₃.mapDerivedCategoryFactors.hom.naturality ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K)
    have nG := G.mapDerivedCategoryFactors.hom.naturality ((Functor.mapHomologicalComplexCompIso
      e₁ (.up ℤ) ≪≫ (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ T₂))
        (.up ℤ)).symm).hom.app K)
    rw [← cancel_epi ((F ⋙ G).mapDerivedCategory.map (T₁.mapDerivedCategoryFactors.inv.app K)),
      ← cancel_mono (T₃.mapDerivedCategory.map ((F ⋙ G).mapDerivedCategoryFactors.hom.app K) ≫
        T₃.mapDerivedCategoryFactors.hom.app (((F ⋙ G).mapHomologicalComplex (.up ℤ)).obj K))]
    simp only [Category.assoc] at hL ⊢
    rw [hL]
    have c₂' : (mapDerivedCategoryCompIso F G).hom.app (DerivedCategory.Q.obj K) ≫
        (F ⋙ G).mapDerivedCategoryFactors.hom.app K =
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app K) ≫
          G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj K) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
            (Iso.refl (F ⋙ G)) (.up ℤ)).hom.app K) := by
      rw [← c₂, Iso.hom_inv_id_app_assoc]
    erw [reassoc_of% nκ]
    rw [← T₃.mapDerivedCategory.map_comp_assoc, c₂', Functor.map_comp, Functor.map_comp,
      Category.assoc, Category.assoc]
    erw [← reassoc_of% n₂]
    have h₂' : (mapDerivedCategorySquareIso e₂).hom.app
          (DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        T₃.mapDerivedCategory.map (G.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        T₃.mapDerivedCategoryFactors.hom.app ((G.mapHomologicalComplex (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj K)) =
        G.mapDerivedCategory.map (T₂.mapDerivedCategoryFactors.hom.app
          ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        G.mapDerivedCategoryFactors.hom.app ((T₂.mapHomologicalComplex (.up ℤ)).obj
          ((F.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso e₂ (.up ℤ) ≪≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (G ⋙ T₃)) (.up ℤ)).symm).hom.app
            ((F.mapHomologicalComplex (.up ℤ)).obj K)) := by
      rw [← h₂, ← G.mapDerivedCategory.map_comp_assoc, Iso.hom_inv_id_app,
        CategoryTheory.Functor.map_id, Category.id_comp]
    erw [nT₃]
    erw [reassoc_of% h₂']
    rw [← G.mapDerivedCategory.map_comp_assoc,
      ← G.mapDerivedCategory.map_comp_assoc, ← G.mapDerivedCategory.map_comp_assoc]
    simp only [Category.assoc]
    rw [h₁]
    have c₃' : (mapDerivedCategoryCompIso F G).inv.app
          (DerivedCategory.Q.obj ((T₁.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app
          ((T₁.mapHomologicalComplex (.up ℤ)).obj K)) ≫
        G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj
          ((T₁.mapHomologicalComplex (.up ℤ)).obj K)) =
        (F ⋙ G).mapDerivedCategoryFactors.hom.app ((T₁.mapHomologicalComplex (.up ℤ)).obj K) ≫
          DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
            (Iso.refl (F ⋙ G)) (.up ℤ)).inv.app ((T₁.mapHomologicalComplex (.up ℤ)).obj K)) := by
      rw [← c₃, Category.assoc, Category.assoc, Category.assoc, ← DerivedCategory.Q.map_comp,
        Iso.hom_inv_id_app]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    rw [Functor.map_comp, Category.assoc]
    erw [reassoc_of% nG]
    rw [reassoc_of% c₃']
    simp only [Functor.comp_map, ← DerivedCategory.Q.map_comp]
    congr 1
    refine congrArg (fun f ↦ DerivedCategory.Q.map f) ?_
    ext n
    simp [Functor.mapHomologicalComplexCompIso]
  obtain ⟨K, ⟨e⟩⟩ : ∃ K, Nonempty (DerivedCategory.Q.obj K ≅ X) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso X⟩⟩
  have n₀ := (mapDerivedCategorySquareIso (F₁ := T₁) (F₂ := F ⋙ G) (G₁ := F ⋙ G) (G₂ := T₃)
    ((Functor.associator T₁ F G).symm ≪≫ isoWhiskerRight e₁ G ≪≫
      Functor.associator F T₂ G ≪≫ isoWhiskerLeft F e₂ ≪≫
      (Functor.associator F G T₃).symm)).hom.naturality e.hom
  have n₁ := (mapDerivedCategoryCompIso F G).inv.naturality (T₁.mapDerivedCategory.map e.hom)
  have n₂ := (mapDerivedCategorySquareIso e₁).hom.naturality e.hom
  have n₃ := (mapDerivedCategorySquareIso e₂).hom.naturality (F.mapDerivedCategory.map e.hom)
  have n₄ := (mapDerivedCategoryCompIso F G).hom.naturality e.hom
  dsimp only [Functor.comp_map, Functor.comp_obj] at n₀ n₁ n₂ n₃ n₄
  rw [← cancel_epi ((F ⋙ G).mapDerivedCategory.map (T₁.mapDerivedCategory.map e.hom)), n₀,
    hQ, reassoc_of% n₁, ← G.mapDerivedCategory.map_comp_assoc, n₂,
    G.mapDerivedCategory.map_comp_assoc, reassoc_of% n₃,
    ← T₃.mapDerivedCategory.map_comp, n₄]
  simp only [Category.assoc, Functor.map_comp]

end CategoryTheory.Functor
