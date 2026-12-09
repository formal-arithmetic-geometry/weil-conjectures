/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Triangle composites detected through comparison functors

Let `F : 𝒯ₚ ⥤ 𝒯ₛ` and `G : 𝒯ₛ ⥤ 𝒯ₚ` be functors, together with "evaluation" functors
`Evₛ : 𝒯ₛ ⥤ ℒₛ`, `Evₚ : 𝒯ₚ ⥤ ℒₚ` and functors `L : ℒₚ ⥤ ℒₛ`, `R : ℒₛ ⥤ ℒₚ` with natural
isomorphisms `G ⋙ Evₚ ≅ Evₛ ⋙ R` and `F ⋙ Evₛ ≅ Evₚ ⋙ L`. Suppose that `L` and `R` restrict to
full subcategories `Qₚ ⊆ ℒₚ` and `Qₛ ⊆ ℒₛ`, and that `L ⊣ R` there in two ways, by adjunctions
`adj₁` and `adj₂`. If a counit-like morphism `ε_K : F (G K) ⟶ K` evaluates to the counit of
`adj₁` and a unit-like morphism `η_M : M ⟶ G (F M)` evaluates to the unit of `adj₂`, then both
triangle composites `η_{G K} ≫ G ε_K` and `F η_M ≫ ε_{F M}` evaluate to isomorphisms: up to the
comparison isomorphisms they are the components of the canonical isomorphisms
`Adjunction.rightAdjointUniq adj₁ adj₂` and `Adjunction.leftAdjointUniq adj₁ adj₂`.

This is used for towers, where the evaluation functors are the level evaluations and the two
adjunctions are finite-level adjunctions.

## Main statements

* `CategoryTheory.Adjunction.isIso_map_comp_map_of_unit_of_counit`: the composite
  `η_{G K} ≫ G ε_K` evaluates to an isomorphism.
* `CategoryTheory.Adjunction.isIso_map_map_comp_of_unit_of_counit`: the composite
  `F η_M ≫ ε_{F M}` evaluates to an isomorphism.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

variable {TS TP LS LP : Type*} [Category* TS] [Category* TP] [Category* LS] [Category* LP]
  {G : TS ⥤ TP} {F : TP ⥤ TS} {EvS : TS ⥤ LS} {EvP : TP ⥤ LP} {L : LP ⥤ LS} {R : LS ⥤ LP}
  (ζ : G ⋙ EvP ≅ EvS ⋙ R) (Φ : F ⋙ EvS ≅ EvP ⋙ L)
  {QP : ObjectProperty LP} {QS : ObjectProperty LS}
  {hL : ∀ X : QP.FullSubcategory, QS ((QP.ι ⋙ L).obj X)}
  {hR : ∀ Y : QS.FullSubcategory, QP ((QS.ι ⋙ R).obj Y)}
  (adj₁ adj₂ : QS.lift (QP.ι ⋙ L) hL ⊣ QP.lift (QS.ι ⋙ R) hR)

include ζ Φ adj₁ adj₂ in
/-- If `ε_K : F (G K) ⟶ K` evaluates to the counit of `adj₁` and `η_{G K}` evaluates to the unit
of `adj₂`, then `η_{G K} ≫ G ε_K` evaluates to an isomorphism. -/
theorem isIso_map_comp_map_of_unit_of_counit {K : TS} (hK : QS (EvS.obj K))
    (hGK : QP (EvP.obj (G.obj K))) (ε : F.obj (G.obj K) ⟶ K)
    (η : G.obj K ⟶ G.obj (F.obj (G.obj K)))
    (hε : EvS.map ε = Φ.hom.app (G.obj K) ≫ L.map (ζ.hom.app K) ≫
      (adj₁.counit.app ⟨_, hK⟩).hom)
    (hη : EvP.map η ≫ ζ.hom.app (F.obj (G.obj K)) ≫ R.map (Φ.hom.app (G.obj K)) =
      (adj₂.unit.app ⟨_, hGK⟩).hom) :
    IsIso (EvP.map (η ≫ G.map ε)) := by
  have hnat := congrArg (fun f ↦ f.hom)
    (adj₂.unit.naturality (ObjectProperty.homMk (ζ.hom.app K) :
      (⟨_, hGK⟩ : QP.FullSubcategory) ⟶ (QP.lift (QS.ι ⋙ R) hR).obj ⟨_, hK⟩))
  simp only [Functor.id_map, Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.homMk_hom, ObjectProperty.lift_map, Functor.comp_obj,
    ObjectProperty.ι_map] at hnat
  have hU : (rightAdjointUniq adj₁ adj₂).hom.app ⟨_, hK⟩ =
      adj₂.unit.app _ ≫ (QP.lift (QS.ι ⋙ R) hR).map (adj₁.counit.app ⟨_, hK⟩) := by
    have h := homEquiv_symm_rightAdjointUniq_hom_app adj₁ adj₂ ⟨_, hK⟩
    rw [Equiv.symm_apply_eq] at h
    rw [h, homEquiv_unit]
  have e : EvP.map (η ≫ G.map ε) ≫ ζ.hom.app K =
      ζ.hom.app K ≫ ((rightAdjointUniq adj₁ adj₂).hom.app ⟨_, hK⟩).hom := by
    have h₁ := ζ.hom.naturality ε
    simp only [Functor.comp_map] at h₁
    rw [Functor.map_comp, Category.assoc, h₁, hε, R.map_comp, R.map_comp, reassoc_of% hη, hU,
      ObjectProperty.FullSubcategory.comp_hom]
    rw [reassoc_of% hnat]
    rfl
  have : IsIso (EvP.map (η ≫ G.map ε) ≫ ζ.hom.app K) := by
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (ζ.hom.app K)

include ζ Φ adj₁ adj₂ in
/-- If `ε_{F M} : F (G (F M)) ⟶ F M` evaluates to the counit of `adj₁` and `η_M` evaluates to
the unit of `adj₂`, then `F η_M ≫ ε_{F M}` evaluates to an isomorphism. -/
theorem isIso_map_map_comp_of_unit_of_counit {M : TP} (hM : QP (EvP.obj M))
    (hFM : QS (EvS.obj (F.obj M))) (η : M ⟶ G.obj (F.obj M))
    (ε : F.obj (G.obj (F.obj M)) ⟶ F.obj M)
    (hε : EvS.map ε = Φ.hom.app (G.obj (F.obj M)) ≫ L.map (ζ.hom.app (F.obj M)) ≫
      (adj₁.counit.app ⟨_, hFM⟩).hom)
    (hη : EvP.map η ≫ ζ.hom.app (F.obj M) ≫ R.map (Φ.hom.app M) =
      (adj₂.unit.app ⟨_, hM⟩).hom) :
    IsIso (EvS.map (F.map η ≫ ε)) := by
  have hnat := congrArg (fun f ↦ f.hom)
    (adj₁.counit.naturality (ObjectProperty.homMk (Φ.hom.app M) :
      (⟨_, hFM⟩ : QS.FullSubcategory) ⟶ (QS.lift (QP.ι ⋙ L) hL).obj ⟨_, hM⟩))
  simp only [Functor.id_map, Functor.comp_map, ObjectProperty.FullSubcategory.comp_hom,
    ObjectProperty.homMk_hom, ObjectProperty.lift_map, Functor.comp_obj,
    ObjectProperty.ι_map] at hnat
  have hU : (leftAdjointUniq adj₁ adj₂).hom.app ⟨_, hM⟩ =
      (QS.lift (QP.ι ⋙ L) hL).map (adj₂.unit.app ⟨_, hM⟩) ≫ adj₁.counit.app _ := by
    have h := homEquiv_leftAdjointUniq_hom_app adj₁ adj₂ ⟨_, hM⟩
    rw [← Equiv.eq_symm_apply] at h
    rw [h, homEquiv_counit]
  have e : EvS.map (F.map η ≫ ε) ≫ Φ.hom.app M =
      Φ.hom.app M ≫ ((leftAdjointUniq adj₁ adj₂).hom.app ⟨_, hM⟩).hom := by
    have h₁ := Φ.hom.naturality η
    simp only [Functor.comp_map] at h₁
    rw [Functor.map_comp, Category.assoc, hε]
    simp only [Category.assoc]
    rw [reassoc_of% h₁, ← hnat, hU, ObjectProperty.FullSubcategory.comp_hom]
    change _ = _ ≫ L.map (adj₂.unit.app ⟨_, hM⟩).hom ≫ _
    simp only [← hη, Functor.map_comp, Category.assoc]
  have : IsIso (EvS.map (F.map η ≫ ε) ≫ Φ.hom.app M) := by
    rw [e]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (Φ.hom.app M)

end CategoryTheory.Adjunction
