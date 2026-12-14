/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Whiskering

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
comparisons given by their formulas rather than by instances. The variant
`CategoryTheory.Functor.app_unit_comp_map_comp_eq_of_counit_of_eq` takes the unit comparisons
together with equations giving their formulas.
-/

@[expose] public section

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

/-- `CategoryTheory.Functor.app_unit_comp_map_comp_eq_of_counit` for unit comparisons `u` of the
left derived functors given by their formulas `u = LF(ε) ≫ c ≫ Q(η) ≫ ε⁻¹` through the counits,
with the counits of the composites `LF₁ ⋙ LF₂` and `LG₁ ⋙ LG₂` given as whiskered composites. -/
lemma app_unit_comp_map_comp_eq_of_counit_of_eq (α : LG₁ ⋙ LG₂ ≅ LF₁ ⋙ LF₂)
    (t : ∀ X : HC, G₂.obj (G₁.obj X) ⟶ F₂.obj (F₁.obj X))
    (hα : ∀ X, α.hom.app (QC.obj X) ≫ (whiskerRight cF₁ LF₂ ≫ whiskerLeft F₁ cF₂).app X =
      (whiskerRight cG₁ LG₂ ≫ whiskerLeft G₁ cG₂).app X ≫ QE.map (t X))
    (ht : t oHC ≫ F₂.map ηF₁ ≫ ηF₂ = G₂.map ηG₁ ≫ ηG₂)
    (εC : oC ⟶ QC.obj oHC) (εD : oD ⟶ QD.obj oHD) (εD' : oD' ⟶ QD'.obj oHD')
    (εE : oE ⟶ QE.obj oHE) [IsIso εC] [IsIso εD] [IsIso εD'] [IsIso εE]
    {uF₁ : LF₁.obj oC ⟶ oD} {uF₂ : LF₂.obj oD ⟶ oE} {uG₁ : LG₁.obj oC ⟶ oD'}
    {uG₂ : LG₂.obj oD' ⟶ oE}
    (huF₁ : uF₁ = LF₁.map εC ≫ cF₁.app oHC ≫ QD.map ηF₁ ≫ inv εD)
    (huF₂ : uF₂ = LF₂.map εD ≫ cF₂.app oHD ≫ QE.map ηF₂ ≫ inv εE)
    (huG₁ : uG₁ = LG₁.map εC ≫ cG₁.app oHC ≫ QD'.map ηG₁ ≫ inv εD')
    (huG₂ : uG₂ = LG₂.map εD' ≫ cG₂.app oHD' ≫ QE.map ηG₂ ≫ inv εE) :
    α.hom.app oC ≫ LF₂.map uF₁ ≫ uF₂ = LG₂.map uG₁ ≫ uG₂ := by
  subst huF₁ huF₂ huG₁ huG₂
  simpa only [asIso_hom, asIso_inv] using app_unit_comp_map_comp_eq_of_counit cF₁ cF₂ cG₁ cG₂
    (asIso εC) (asIso εD) (asIso εD') (asIso εE) ηF₁ ηF₂ ηG₁ ηG₂ α t
    (fun X ↦ by simpa using hα X) ht

end CategoryTheory.Functor
