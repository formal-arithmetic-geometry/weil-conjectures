/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Functor.Category
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalIso

/-!
# Unit comparisons of left derived functors through their counits

The unit comparison `η : LF(𝟙) ⟶ 𝟙` of the monoidal structure of a left derived functor `LF`
(`CategoryTheory.Functor.leftDerivedFunctorMonoidal`, and the monoidal structure of the derived
pullback of étale sheaves) is computed through the counit `c : Q ⋙ LF ⟶ F ⋙ Q` of `LF` at the
unit:
```
LF(𝟙) ──LF(ε)──▶ LF(Q 𝟙) ──c──▶ Q(F 𝟙) ──Q(η)──▶ Q 𝟙 ──ε⁻¹──▶ 𝟙
```
where `ε : 𝟙 ≅ Q 𝟙` is the unit comparison of the localization functor `Q`.

Consider a square of left derived functors with an isomorphism `α : LG₁ ⋙ LG₂ ≅ LF₁ ⋙ LF₂`
induced through the counits by morphisms `t X : G₂(G₁ X) ⟶ F₂(F₁ X)` compatible with the unit
comparisons of the underived functors (for instance a monoidal isomorphism
`G₁ ⋙ G₂ ≅ F₁ ⋙ F₂`). Then `α` is compatible with the composites of the unit comparisons
(`CategoryTheory.Functor.app_unit_comp_map_comp_eq_of_counit`). The functors need not be exact.
The statement is formulated for arbitrary functors and counits, so that it applies to unit
comparisons given by their formulas rather than by instances.

For derived categories, with `Q = Qh` and the underived functors induced on homotopy categories
by monoidal functors, the hypothesis on the unit comparisons of the underived functors holds
when the morphisms `t X` are induced by a monoidal natural transformation `τ : G₁ ⋙ G₂ ⟶ F₁ ⋙ F₂`
(`CategoryTheory.Functor.app_unit_comp_map_comp_eq_of_isMonoidal`). It is proved for general
monoidal abelian categories: its applications to concrete categories then involve no comparison
of the different instance paths of the monoidal structure on the homotopy category.
-/

@[expose] public section

universe u

open CategoryTheory Category

namespace CategoryTheory.Functor

variable {HC HD HD' HE C D D' E : Type*} [Category* HC] [Category* HD] [Category* HD']
  [Category* HE] [Category* C] [Category* D] [Category* D'] [Category* E]
  {QC : HC ⥤ C} {QD : HD ⥤ D} {QD' : HD' ⥤ D'} {QE : HE ⥤ E}
  {F₁ : HC ⥤ HD} {F₂ : HD ⥤ HE} {G₁ : HC ⥤ HD'} {G₂ : HD' ⥤ HE}
  {LF₁ : C ⥤ D} {LF₂ : D ⥤ E} {LG₁ : C ⥤ D'} {LG₂ : D' ⥤ E}
  (cF₁ : QC ⋙ LF₁ ⟶ F₁ ⋙ QD) (cF₂ : QD ⋙ LF₂ ⟶ F₂ ⋙ QE)
  (cG₁ : QC ⋙ LG₁ ⟶ G₁ ⋙ QD') (cG₂ : QD' ⋙ LG₂ ⟶ G₂ ⋙ QE)
  {oHC : HC} {oHD : HD} {oHD' : HD'} {oHE : HE} {oC : C} {oD : D} {oD' : D'} {oE : E}
  (εC : oC ≅ QC.obj oHC) (εD : oD ≅ QD.obj oHD) (εD' : oD' ≅ QD'.obj oHD')
  (εE : oE ≅ QE.obj oHE)
  (ηF₁ : F₁.obj oHC ⟶ oHD) (ηF₂ : F₂.obj oHD ⟶ oHE) (ηG₁ : G₁.obj oHC ⟶ oHD')
  (ηG₂ : G₂.obj oHD' ⟶ oHE)

/-- **The unit comparisons of a square of left derived functors.** Let
`α : LG₁ ⋙ LG₂ ≅ LF₁ ⋙ LF₂` be induced through the counits by morphisms
`t X : G₂(G₁ X) ⟶ F₂(F₁ X)` compatible with the unit comparisons `η` of the underived functors.
Then `α` is compatible with the composites of the unit comparisons
`LF(𝟙) ⟶ LF(Q 𝟙) ⟶ Q(F 𝟙) ⟶ Q 𝟙 ≅ 𝟙` of the left derived functors:
```
LG₂(LG₁ 𝟙) ──α──▶ LF₂(LF₁ 𝟙) ──LF₂(η)──▶ LF₂ 𝟙
     │                                      │ η
     │ LG₂(η)                               ▼
     ▼                                      𝟙
  LG₂ 𝟙 ─────────────────η────────────────▶ 𝟙
``` -/
lemma app_unit_comp_map_comp_eq_of_counit (α : LG₁ ⋙ LG₂ ≅ LF₁ ⋙ LF₂)
    (t : ∀ X : HC, G₂.obj (G₁.obj X) ⟶ F₂.obj (F₁.obj X))
    (hα : ∀ X, α.hom.app (QC.obj X) ≫ LF₂.map (cF₁.app X) ≫ cF₂.app (F₁.obj X) =
      LG₂.map (cG₁.app X) ≫ cG₂.app (G₁.obj X) ≫ QE.map (t X))
    (ht : t oHC ≫ F₂.map ηF₁ ≫ ηF₂ = G₂.map ηG₁ ≫ ηG₂) :
    α.hom.app oC ≫
        LF₂.map (LF₁.map εC.hom ≫ cF₁.app oHC ≫ QD.map ηF₁ ≫ εD.inv) ≫
          LF₂.map εD.hom ≫ cF₂.app oHD ≫ QE.map ηF₂ ≫ εE.inv =
      LG₂.map (LG₁.map εC.hom ≫ cG₁.app oHC ≫ QD'.map ηG₁ ≫ εD'.inv) ≫
          LG₂.map εD'.hom ≫ cG₂.app oHD' ≫ QE.map ηG₂ ≫ εE.inv := by
  have hF := cF₂.naturality ηF₁
  have hG := cG₂.naturality ηG₁
  have hn := α.hom.naturality εC.hom
  simp only [Functor.comp_obj, Functor.comp_map] at hF hG hn
  simp only [Functor.map_comp, assoc]
  rw [← LF₂.map_comp_assoc εD.inv, Iso.inv_hom_id, LF₂.map_id, id_comp,
    ← LG₂.map_comp_assoc εD'.inv, Iso.inv_hom_id, LG₂.map_id, id_comp, reassoc_of% hF,
    reassoc_of% hG, ← reassoc_of% hn, reassoc_of% (hα oHC), ← QE.map_comp_assoc,
    ← QE.map_comp_assoc, ← QE.map_comp_assoc, assoc, ht, QE.map_comp_assoc]

section DerivedCategory

open MonoidalCategory LaxMonoidal OplaxMonoidal _root_.DerivedCategory Abelian

variable {C₁ : Type*} [Category.{u + 1} C₁] [Abelian C₁] [IsGrothendieckAbelian.{u + 1} C₁]
  [MonoidalCategory C₁] [MonoidalPreadditive C₁] [MonoidalClosed C₁] [BraidedCategory C₁]
  [HasFunctorialFlatResolution C₁]
  {C₂ : Type*} [Category.{u + 1} C₂] [Abelian C₂] [IsGrothendieckAbelian.{u + 1} C₂]
  [MonoidalCategory C₂] [MonoidalPreadditive C₂] [MonoidalClosed C₂] [BraidedCategory C₂]
  [HasFunctorialFlatResolution C₂]
  {C₃ : Type*} [Category.{u + 1} C₃] [Abelian C₃] [IsGrothendieckAbelian.{u + 1} C₃]
  [MonoidalCategory C₃] [MonoidalPreadditive C₃] [MonoidalClosed C₃] [BraidedCategory C₃]
  [HasFunctorialFlatResolution C₃]
  {C₄ : Type*} [Category.{u + 1} C₄] [Abelian C₄] [IsGrothendieckAbelian.{u + 1} C₄]
  [MonoidalCategory C₄] [MonoidalPreadditive C₄] [MonoidalClosed C₄] [BraidedCategory C₄]
  [HasFunctorialFlatResolution C₄]
  {F₁ : C₁ ⥤ C₂} [F₁.Additive] [F₁.IsLeftAdjoint] [F₁.Monoidal]
  {F₂ : C₂ ⥤ C₄} [F₂.Additive] [F₂.IsLeftAdjoint] [F₂.Monoidal]
  {G₁ : C₁ ⥤ C₃} [G₁.Additive] [G₁.IsLeftAdjoint] [G₁.Monoidal]
  {G₂ : C₃ ⥤ C₄} [G₂.Additive] [G₂.IsLeftAdjoint] [G₂.Monoidal]
  {LF₁ : DerivedCategory C₁ ⥤ DerivedCategory C₂} {LF₂ : DerivedCategory C₂ ⥤ DerivedCategory C₄}
  {LG₁ : DerivedCategory C₁ ⥤ DerivedCategory C₃} {LG₂ : DerivedCategory C₃ ⥤ DerivedCategory C₄}

/-- **The unit comparisons of a square of left derived functors induced by a monoidal natural
transformation.** Let `α : LG₁ ⋙ LG₂ ≅ LF₁ ⋙ LF₂` be induced through the composite counits
`cF`, `cG` by the transformation `e` of the functors on homotopy categories induced by a monoidal
natural transformation `τ : G₁ ⋙ G₂ ⟶ F₁ ⋙ F₂`. Then `α` is compatible with the composites
`LF(𝟙) ⟶ LF(Qh 𝟙) ⟶ Qh(F 𝟙) ⟶ Qh 𝟙 ≅ 𝟙` of the unit comparisons of the left derived
functors. -/
lemma app_unit_comp_map_comp_eq_of_isMonoidal
    (cF₁ : Qh ⋙ LF₁ ⟶ F₁.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (cF₂ : Qh ⋙ LF₂ ⟶ F₂.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (cG₁ : Qh ⋙ LG₁ ⟶ G₁.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (cG₂ : Qh ⋙ LG₂ ⟶ G₂.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    [IsIso (ε (Qh (C := C₂)))] [IsIso (ε (Qh (C := C₃)))] [IsIso (ε (Qh (C := C₄)))]
    (α : LG₁ ⋙ LG₂ ≅ LF₁ ⋙ LF₂)
    (e : G₁.mapHomotopyCategory (.up ℤ) ⋙ G₂.mapHomotopyCategory (.up ℤ) ⟶
      F₁.mapHomotopyCategory (.up ℤ) ⋙ F₂.mapHomotopyCategory (.up ℤ))
    (τ : G₁ ⋙ G₂ ⟶ F₁ ⋙ F₂) [NatTrans.IsMonoidal τ]
    (he : e = (mapHomotopyCategoryCompIso (Iso.refl (G₁ ⋙ G₂)) (.up ℤ)).hom ≫
      NatTrans.mapHomotopyCategory τ (.up ℤ) ≫
        (mapHomotopyCategoryCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).inv)
    (cF : Qh ⋙ LF₁ ⋙ LF₂ ⟶
      F₁.mapHomotopyCategory (.up ℤ) ⋙ F₂.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (hcF : cF = whiskerRight cF₁ LF₂ ≫ whiskerLeft (F₁.mapHomotopyCategory (.up ℤ)) cF₂)
    (cG : Qh ⋙ LG₁ ⋙ LG₂ ⟶
      G₁.mapHomotopyCategory (.up ℤ) ⋙ G₂.mapHomotopyCategory (.up ℤ) ⋙ Qh)
    (hcG : cG = whiskerRight cG₁ LG₂ ≫ whiskerLeft (G₁.mapHomotopyCategory (.up ℤ)) cG₂)
    (hα : ∀ X, α.hom.app (Qh.obj X) ≫ cF.app X = cG.app X ≫ Qh.map (e.app X)) :
    α.hom.app (𝟙_ _) ≫
        LF₂.map (LF₁.map (ε Qh) ≫ cF₁.app (𝟙_ _) ≫ Qh.map (η (F₁.mapHomotopyCategory (.up ℤ))) ≫
          CategoryTheory.inv (ε Qh)) ≫
          LF₂.map (ε Qh) ≫ cF₂.app (𝟙_ _) ≫ Qh.map (η (F₂.mapHomotopyCategory (.up ℤ))) ≫
            CategoryTheory.inv (ε Qh) =
      LG₂.map (LG₁.map (ε Qh) ≫ cG₁.app (𝟙_ _) ≫ Qh.map (η (G₁.mapHomotopyCategory (.up ℤ))) ≫
          CategoryTheory.inv (ε Qh)) ≫
        LG₂.map (ε Qh) ≫ cG₂.app (𝟙_ _) ≫ Qh.map (η (G₂.mapHomotopyCategory (.up ℤ))) ≫
          CategoryTheory.inv (ε Qh) := by
  have := isIso_ε_Qh C₁
  subst hcF hcG
  refine app_unit_comp_map_comp_eq_of_counit cF₁ cF₂ cG₁ cG₂ (asIso (ε Qh)) (asIso (ε Qh))
    (asIso (ε Qh)) (asIso (ε Qh)) _ _ _ _ α (fun X ↦ e.app X) (fun X ↦ by simpa using hα X) ?_
  have hinv (X : HomotopyCategory C₁ (.up ℤ)) :
      (mapHomotopyCategoryCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).inv.app X = 𝟙 _ := by
    rw [← cancel_epi ((mapHomotopyCategoryCompIso (Iso.refl (F₁ ⋙ F₂)) (.up ℤ)).hom.app X),
      Iso.hom_inv_id_app, mapHomotopyCategoryCompIso_refl_hom_app, Category.comp_id]
  subst he
  simp only [NatTrans.comp_app, mapHomotopyCategoryCompIso_refl_hom_app, hinv, Category.id_comp,
    Category.comp_id]
  rw [mapHomotopyCategory_map_η_comp_η, mapHomotopyCategory_map_η_comp_η]
  exact natTransMapHomotopyCategory_app_unit_comp_η τ

end DerivedCategory

end CategoryTheory.Functor
