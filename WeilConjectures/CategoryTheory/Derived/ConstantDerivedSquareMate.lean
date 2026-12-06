/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.Derived.DerivedExactCube
public import WeilConjectures.CategoryTheory.Adjunction.MateUnitInverse
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import WeilConjectures.CategoryTheory.SmoothBaseChange.TowerDerivedEvaluationNormalization
public import Mathlib.CategoryTheory.Sites.Abelian

/-! # Constant-diagram mates of exact functors paste along commutative squares

For an exact functor `V`, the derived constant-diagram square `constDerivedSquare V` compares
`V` with its termwise extension to inverse systems. Its mates under adjunctions
`(Functor.const ℕᵒᵖ).mapDerivedCategory ⊣ R` (for instance with `R` a derived inverse limit)
paste along a commutative square of exact functors (`mateEquiv_constDerivedSquare_comm`).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

namespace CategoryTheory

open TwoSquare

variable {C₁ C₂ C₃ C₄ : Type*}
  [Category C₁] [Abelian C₁] [HasDerivedCategory C₁] [HasDerivedCategory (ℕᵒᵖ ⥤ C₁)]
  [Category C₂] [Abelian C₂] [HasDerivedCategory C₂] [HasDerivedCategory (ℕᵒᵖ ⥤ C₂)]
  [Category C₃] [Abelian C₃] [HasDerivedCategory C₃] [HasDerivedCategory (ℕᵒᵖ ⥤ C₃)]
  [Category C₄] [Abelian C₄] [HasDerivedCategory C₄] [HasDerivedCategory (ℕᵒᵖ ⥤ C₄)]

/-- The derived constant-diagram square of an exact functor `V`, built from
`Functor.compConstIso` by exact localization. -/
abbrev constDerivedSquare (V : C₁ ⥤ C₂) [V.Additive] [PreservesFiniteLimits V]
    [PreservesFiniteColimits V] :
    V.mapDerivedCategory ⋙ (Functor.const ℕᵒᵖ).mapDerivedCategory ≅
      (Functor.const ℕᵒᵖ).mapDerivedCategory ⋙
        ((Functor.whiskeringRight ℕᵒᵖ _ _).obj V).mapDerivedCategory :=
  Functor.mapDerivedCategoryCompIso _ _ ≪≫
    Functor.mapDerivedCategoryNatIso (Functor.compConstIso ℕᵒᵖ V) ≪≫
      (Functor.mapDerivedCategoryCompIso _ _).symm

/-- The constant-diagram mate of the derived constant squares of a commutative square of exact
functors is compatible with the derived square and the termwise derived tower square. -/
theorem mateEquiv_constDerivedSquare_comm
    {R₁ : DerivedCategory (ℕᵒᵖ ⥤ C₁) ⥤ DerivedCategory C₁}
    {R₂ : DerivedCategory (ℕᵒᵖ ⥤ C₂) ⥤ DerivedCategory C₂}
    {R₃ : DerivedCategory (ℕᵒᵖ ⥤ C₃) ⥤ DerivedCategory C₃}
    {R₄ : DerivedCategory (ℕᵒᵖ ⥤ C₄) ⥤ DerivedCategory C₄}
    (adj₁ : (Functor.const ℕᵒᵖ : C₁ ⥤ _).mapDerivedCategory ⊣ R₁)
    (adj₂ : (Functor.const ℕᵒᵖ : C₂ ⥤ _).mapDerivedCategory ⊣ R₂)
    (adj₃ : (Functor.const ℕᵒᵖ : C₃ ⥤ _).mapDerivedCategory ⊣ R₃)
    (adj₄ : (Functor.const ℕᵒᵖ : C₄ ⥤ _).mapDerivedCategory ⊣ R₄)
    (F : C₁ ⥤ C₂) (G : C₂ ⥤ C₄) (H : C₁ ⥤ C₃) (K : C₃ ⥤ C₄)
    [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [K.Additive] [PreservesFiniteLimits K] [PreservesFiniteColimits K]
    (e : F ⋙ G ≅ H ⋙ K) (P : DerivedCategory (ℕᵒᵖ ⥤ C₁)) :
    G.mapDerivedCategory.map ((mateEquiv adj₁ adj₂ (constDerivedSquare F).hom).app P) ≫
        (mateEquiv adj₂ adj₄ (constDerivedSquare G).hom).app
          (((Functor.whiskeringRight ℕᵒᵖ _ _).obj F).mapDerivedCategory.obj P) ≫
        R₄.map ((Functor.mapDerivedCategoryCompIso _ _ ≪≫
          Functor.mapDerivedCategoryNatIso
            (Functor.whiskeringRightObjCompIso _ _ ≪≫
              (Functor.whiskeringRight ℕᵒᵖ _ _).mapIso e ≪≫
              (Functor.whiskeringRightObjCompIso _ _).symm) ≪≫
          (Functor.mapDerivedCategoryCompIso _ _).symm).hom.app P) =
      (Functor.mapDerivedCategoryCompIso F G ≪≫ Functor.mapDerivedCategoryNatIso e ≪≫
          (Functor.mapDerivedCategoryCompIso H K).symm).hom.app (R₁.obj P) ≫
        K.mapDerivedCategory.map ((mateEquiv adj₁ adj₃ (constDerivedSquare H).hom).app P) ≫
        (mateEquiv adj₃ adj₄ (constDerivedSquare K).hom).app
          (((Functor.whiskeringRight ℕᵒᵖ _ _).obj H).mapDerivedCategory.obj P) := by
  have hc := Functor.mapDerivedCategory_exactCube F G (Functor.const ℕᵒᵖ) H K
    (Functor.const ℕᵒᵖ) ((Functor.whiskeringRight ℕᵒᵖ _ _).obj K) (Functor.const ℕᵒᵖ)
    ((Functor.whiskeringRight ℕᵒᵖ _ _).obj H) (Functor.const ℕᵒᵖ)
    ((Functor.whiskeringRight ℕᵒᵖ _ _).obj G) ((Functor.whiskeringRight ℕᵒᵖ _ _).obj F)
    e (Functor.compConstIso ℕᵒᵖ K) (Functor.compConstIso ℕᵒᵖ H)
    (Functor.compConstIso ℕᵒᵖ G) (Functor.compConstIso ℕᵒᵖ F)
    (Functor.whiskeringRightObjCompIso _ _ ≪≫ (Functor.whiskeringRight ℕᵒᵖ _ _).mapIso e ≪≫
      (Functor.whiskeringRightObjCompIso _ _).symm) (by
        intro X
        ext n
        simp)
  have hFG := NatTrans.congr_app (mateEquiv_vcomp adj₁ adj₂ adj₄
    (constDerivedSquare F).hom (constDerivedSquare G).hom) P
  have hHK := NatTrans.congr_app (mateEquiv_vcomp adj₁ adj₃ adj₄
    (constDerivedSquare H).hom (constDerivedSquare K).hom) P
  simp only [vComp, NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp,
    Category.comp_id] at hFG hHK
  rw [← reassoc_of% hFG, ← hHK]
  refine mateEquiv_app_naturality adj₁ adj₄ _ _ _ _ (fun X ↦ ?_) P
  simpa [hComp] using NatTrans.congr_app hc X

end CategoryTheory
