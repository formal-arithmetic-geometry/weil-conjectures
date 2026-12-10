/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Naturality of the comparison of right adjoints

Let `F₁ ⊣ G₁`, `F₁ ⊣ G₁'`, `F₂ ⊣ G₂`, `F₂ ⊣ G₂'` be adjunctions and `α : F₁ ⟶ F₂`. The
comparisons `G₁ ≅ G₁'` and `G₂ ≅ G₂'` of right adjoints
(`CategoryTheory.Adjunction.rightAdjointUniq`) commute with the conjugates of `α`
(`CategoryTheory.Adjunction.conjugateEquiv_comp_rightAdjointUniq_hom`).

For an adjunction with a parameter `F ⊣₂ G`, the conjugate of `F.map f` is `G.map f.op`
(`CategoryTheory.ParametrizedAdjunction.conjugateEquiv_map`). Combining both, the comparison of
the right adjoints of `S ⋙ F.obj M` and `F'.obj (L.obj M) ⋙ S` induced by an isomorphism
`S ⋙ F.obj M ≅ F'.obj (L.obj M) ⋙ S` natural in `M` is natural in `M`
(`CategoryTheory.ParametrizedAdjunction.rightAdjointUniq_comp_hom_app_naturality`).
-/

@[expose] public section

namespace CategoryTheory

open Opposite CategoryTheory.Functor

section

variable {C D : Type*} [Category* C] [Category* D]

/-- Conjugation along adjunctions transported along isomorphisms of left adjoints
(`CategoryTheory.Adjunction.ofNatIsoLeft`) is conjugation along the original adjunctions of the
transformation conjugated by the isomorphisms. -/
lemma conjugateEquiv_ofNatIsoLeft {L₁ L₁' L₂ L₂' : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁)
    (adj₂ : L₂ ⊣ R₂) (e₁ : L₁ ≅ L₁') (e₂ : L₂ ≅ L₂') (α : L₂' ⟶ L₁') :
    conjugateEquiv (adj₁.ofNatIsoLeft e₁) (adj₂.ofNatIsoLeft e₂) α =
      conjugateEquiv adj₁ adj₂ (e₂.hom ≫ α ≫ e₁.inv) := by
  ext X
  simp [conjugateEquiv_apply_app, Adjunction.ofNatIsoLeft]

/-- The comparisons of right adjoints `G₁ ≅ G₁'` and `G₂ ≅ G₂'`
(`CategoryTheory.Adjunction.rightAdjointUniq`) commute with the conjugates of a transformation
`α : F₁ ⟶ F₂` of the left adjoints. -/
lemma conjugateEquiv_comp_rightAdjointUniq_hom {F₁ F₂ : C ⥤ D} {G₁ G₁' G₂ G₂' : D ⥤ C}
    (adj₁ : F₁ ⊣ G₁) (adj₁' : F₁ ⊣ G₁') (adj₂ : F₂ ⊣ G₂) (adj₂' : F₂ ⊣ G₂') (α : F₁ ⟶ F₂) :
    conjugateEquiv adj₂ adj₁ α ≫ (adj₁.rightAdjointUniq adj₁').hom =
      (adj₂.rightAdjointUniq adj₂').hom ≫ conjugateEquiv adj₂' adj₁' α := by
  simp only [Adjunction.rightAdjointUniq, conjugateIsoEquiv_apply_hom, Iso.refl_hom,
    conjugateEquiv_comp, Category.id_comp, Category.comp_id]

end

namespace ParametrizedAdjunction

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  {F : C₁ ⥤ C₂ ⥤ C₃} {G : C₁ᵒᵖ ⥤ C₃ ⥤ C₂}

/-- For an adjunction with a parameter `F ⊣₂ G`, the conjugate of `F.map f` is `G.map f.op`. -/
lemma conjugateEquiv_map (adj₂ : F ⊣₂ G) {X₁ Y₁ : C₁} (f : X₁ ⟶ Y₁) :
    conjugateEquiv (adj₂.adj Y₁) (adj₂.adj X₁) (F.map f) = G.map f.op := by
  ext X₃
  apply ((adj₂.adj X₁).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, conjugateEquiv_counit]
  have h := congr_app (adj₂.whiskerLeft_map_counit f) X₃
  rw [NatTrans.comp_app, NatTrans.comp_app] at h
  exact h

/-- Let `S ⊣ R`, `F ⊣₂ G` (on the target of `S`) and `F' ⊣₂ G'` (on the source of `S`) be
adjunctions and `e M : S ⋙ F.obj M ≅ F'.obj (L.obj M) ⋙ S` isomorphisms natural in `M`. The
comparison `R ⋙ G.obj M ≅ G'.obj (L.obj M) ⋙ R` of the right adjoints of
`S ⋙ F.obj M` (`CategoryTheory.Adjunction.rightAdjointUniq`) is natural in `M`. -/
lemma rightAdjointUniq_comp_hom_app_naturality {P P' C D : Type*} [Category* P] [Category* P']
    [Category* C] [Category* D] {S : D ⥤ C} {R : C ⥤ D} (adjS : S ⊣ R)
    {F : P ⥤ C ⥤ C} {G : Pᵒᵖ ⥤ C ⥤ C} (adjF : F ⊣₂ G)
    {F' : P' ⥤ D ⥤ D} {G' : P'ᵒᵖ ⥤ D ⥤ D} (adjF' : F' ⊣₂ G') (L : P ⥤ P')
    (e : ∀ M, S ⋙ F.obj M ≅ F'.obj (L.obj M) ⋙ S)
    (he : ∀ {M M' : P} (m : M ⟶ M'),
      whiskerLeft S (F.map m) ≫ (e M').hom = (e M).hom ≫ whiskerRight (F'.map (L.map m)) S)
    {M M' : P} (m : M ⟶ M') (N : C) :
    R.map ((G.map m.op).app N) ≫
        ((adjS.comp (adjF.adj M)).rightAdjointUniq
          (((adjF'.adj (L.obj M)).comp adjS).ofNatIsoLeft (e M).symm)).hom.app N =
      ((adjS.comp (adjF.adj M')).rightAdjointUniq
          (((adjF'.adj (L.obj M')).comp adjS).ofNatIsoLeft (e M').symm)).hom.app N ≫
        (G'.map (L.map m).op).app (R.obj N) := by
  have h := congr_app (conjugateEquiv_comp_rightAdjointUniq_hom (adjS.comp (adjF.adj M))
    (((adjF'.adj (L.obj M)).comp adjS).ofNatIsoLeft (e M).symm) (adjS.comp (adjF.adj M'))
    (((adjF'.adj (L.obj M')).comp adjS).ofNatIsoLeft (e M').symm) (whiskerLeft S (F.map m))) N
  rw [conjugateEquiv_whiskerLeft, conjugateEquiv_map, conjugateEquiv_ofNatIsoLeft, Iso.symm_hom,
    Iso.symm_inv, (Iso.inv_comp_eq _).2 (he m), conjugateEquiv_whiskerRight,
    conjugateEquiv_map, NatTrans.comp_app, NatTrans.comp_app] at h
  exact h

end ParametrizedAdjunction

end CategoryTheory
