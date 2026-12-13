/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMate

/-!
# Pasting and transport of compatible tensor comparisons

The compatibility `CategoryTheory.Adjunction.ComparisonCompatible` of tensor comparisons `φ`,
`φ'` of functors `F`, `F'` and of tensor isomorphisms `m_C`, `m_D` of functors `N_C`, `N_D` with a
square `α : N_D ⋙ F' ≅ F ⋙ N_C` is stable under the following operations.

* Horizontal pasting of squares (`CategoryTheory.Adjunction.ComparisonCompatible.hComp`), for the
  composite tensor isomorphisms `CategoryTheory.Adjunction.tensorCompIso`
  `N₂ N₁ (a ⊗ b) ≅ N₂ (N₁ a ⊗ N₁ b) ≅ N₂ N₁ a ⊗ N₂ N₁ b`.
* Replacing `N_C` and `N_D` by isomorphic functors
  (`CategoryTheory.Adjunction.ComparisonCompatible.transport`), for the transported tensor
  isomorphisms `CategoryTheory.Adjunction.tensorIsoOfIso`.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory.Functor

section TensorIso

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  {T₁ : C₁ ⥤ C₁ ⥤ C₁} {T₂ : C₂ ⥤ C₂ ⥤ C₂} {T₃ : C₃ ⥤ C₃ ⥤ C₃}

/-- The composite `M₂ (M₁ (a ⊗ b)) ≅ M₂ (M₁ a ⊗ M₁ b) ≅ M₂ (M₁ a) ⊗ M₂ (M₁ b)` of tensor
isomorphisms of `M₁` and `M₂`. -/
def tensorCompIso {M₁ : C₁ ⥤ C₂} {M₂ : C₂ ⥤ C₃}
    (m₁ : (postcompose₂.obj M₁).obj T₁ ≅ (((whiskeringLeft₂ C₂).obj M₁).obj M₁).obj T₂)
    (m₂ : (postcompose₂.obj M₂).obj T₂ ≅ (((whiskeringLeft₂ C₃).obj M₂).obj M₂).obj T₃) :
    (postcompose₂.obj (M₁ ⋙ M₂)).obj T₁ ≅
      (((whiskeringLeft₂ C₃).obj (M₁ ⋙ M₂)).obj (M₁ ⋙ M₂)).obj T₃ :=
  NatIso.ofComponents
    (fun a ↦ NatIso.ofComponents
      (fun b ↦ M₂.mapIso ((m₁.app a).app b) ≪≫ (m₂.app (M₁.obj a)).app (M₁.obj b))
      (fun {b b'} g ↦ by
        have h₁ := (m₁.hom.app a).naturality g
        have h₂ := (m₂.hom.app (M₁.obj a)).naturality (M₁.map g)
        dsimp at h₁ h₂ ⊢
        rw [← M₂.map_comp_assoc, h₁, M₂.map_comp_assoc, h₂, Category.assoc]))
    (fun {a a'} g ↦ by
      ext b
      have h₁ := NatTrans.congr_app (m₁.hom.naturality g) b
      have h₂ := NatTrans.congr_app (m₂.hom.naturality (M₁.map g)) (M₁.obj b)
      dsimp at h₁ h₂ ⊢
      rw [← M₂.map_comp_assoc, h₁, M₂.map_comp_assoc, h₂, Category.assoc])

@[simp]
lemma tensorCompIso_hom_app_app {M₁ : C₁ ⥤ C₂} {M₂ : C₂ ⥤ C₃}
    (m₁ : (postcompose₂.obj M₁).obj T₁ ≅ (((whiskeringLeft₂ C₂).obj M₁).obj M₁).obj T₂)
    (m₂ : (postcompose₂.obj M₂).obj T₂ ≅ (((whiskeringLeft₂ C₃).obj M₂).obj M₂).obj T₃)
    (a b : C₁) :
    ((tensorCompIso m₁ m₂).hom.app a).app b =
      M₂.map ((m₁.hom.app a).app b) ≫ (m₂.hom.app (M₁.obj a)).app (M₁.obj b) :=
  rfl

/-- The tensor isomorphism `M' (a ⊗ b) ≅ M' a ⊗ M' b` obtained from a tensor isomorphism of `M`
along an isomorphism `e : M ≅ M'`. -/
def tensorIsoOfIso {M M' : C₁ ⥤ C₂}
    (m : (postcompose₂.obj M).obj T₁ ≅ (((whiskeringLeft₂ C₂).obj M).obj M).obj T₂)
    (e : M ≅ M') :
    (postcompose₂.obj M').obj T₁ ≅ (((whiskeringLeft₂ C₂).obj M').obj M').obj T₂ :=
  NatIso.ofComponents
    (fun a ↦ NatIso.ofComponents
      (fun b ↦ (e.app ((T₁.obj a).obj b)).symm ≪≫ (m.app a).app b ≪≫
        (T₂.mapIso (e.app a)).app (M.obj b) ≪≫ (T₂.obj (M'.obj a)).mapIso (e.app b))
      (fun {b b'} g ↦ by
        have h₁ := e.inv.naturality ((T₁.obj a).map g)
        have h₂ := (m.hom.app a).naturality g
        have h₃ := (T₂.map (e.hom.app a)).naturality (M.map g)
        have h₄ := (T₂.obj (M'.obj a)).congr_map (e.hom.naturality g)
        simp only [Functor.map_comp] at h₄
        dsimp at h₁ h₂ h₃ h₄ ⊢
        simp only [Category.assoc]
        rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄]))
    (fun {a a'} g ↦ by
      ext b
      have h₁ := e.inv.naturality ((T₁.map g).app b)
      have h₂ := NatTrans.congr_app (m.hom.naturality g) b
      have h₃ := NatTrans.congr_app (T₂.congr_map (e.hom.naturality g)) (M.obj b)
      have h₄ := (T₂.map (M'.map g)).naturality (e.hom.app b)
      simp only [Functor.map_comp, NatTrans.comp_app] at h₃
      dsimp at h₁ h₂ h₃ h₄ ⊢
      simp only [Category.assoc]
      rw [reassoc_of% h₁, reassoc_of% h₂, reassoc_of% h₃, h₄])

@[simp]
lemma tensorIsoOfIso_hom_app_app {M M' : C₁ ⥤ C₂}
    (m : (postcompose₂.obj M).obj T₁ ≅ (((whiskeringLeft₂ C₂).obj M).obj M).obj T₂)
    (e : M ≅ M') (a b : C₁) :
    ((tensorIsoOfIso m e).hom.app a).app b =
      e.inv.app ((T₁.obj a).obj b) ≫ (m.hom.app a).app b ≫
        (T₂.map (e.hom.app a)).app (M.obj b) ≫ (T₂.obj (M'.obj a)).map (e.hom.app b) :=
  rfl

end TensorIso

section Paste

variable {C₁ C₂ C₃ D₁ D₂ D₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  [Category* D₁] [Category* D₂] [Category* D₃]
  {T₁ : C₁ ⥤ C₁ ⥤ C₁} {T₂ : C₂ ⥤ C₂ ⥤ C₂} {T₃ : C₃ ⥤ C₃ ⥤ C₃}
  {S₁ : D₁ ⥤ D₁ ⥤ D₁} {S₂ : D₂ ⥤ D₂ ⥤ D₂} {S₃ : D₃ ⥤ D₃ ⥤ D₃}
  {F₁ : D₁ ⥤ C₁} {F₂ : D₂ ⥤ C₂} {F₃ : D₃ ⥤ C₃}
  {N₁ : D₁ ⥤ D₂} {N₂ : D₂ ⥤ D₃} {M₁ : C₁ ⥤ C₂} {M₂ : C₂ ⥤ C₃}
  {α₁ : N₁ ⋙ F₂ ≅ F₁ ⋙ M₁} {α₂ : N₂ ⋙ F₃ ≅ F₂ ⋙ M₂}
  {φ₁ : (postcompose₂.obj F₁).obj S₁ ⟶ (((whiskeringLeft₂ C₁).obj F₁).obj F₁).obj T₁}
  {φ₂ : (postcompose₂.obj F₂).obj S₂ ⟶ (((whiskeringLeft₂ C₂).obj F₂).obj F₂).obj T₂}
  {φ₃ : (postcompose₂.obj F₃).obj S₃ ⟶ (((whiskeringLeft₂ C₃).obj F₃).obj F₃).obj T₃}
  {mC₁ : (postcompose₂.obj M₁).obj T₁ ≅ (((whiskeringLeft₂ C₂).obj M₁).obj M₁).obj T₂}
  {mD₁ : (postcompose₂.obj N₁).obj S₁ ≅ (((whiskeringLeft₂ D₂).obj N₁).obj N₁).obj S₂}
  {mC₂ : (postcompose₂.obj M₂).obj T₂ ≅ (((whiskeringLeft₂ C₃).obj M₂).obj M₂).obj T₃}
  {mD₂ : (postcompose₂.obj N₂).obj S₂ ≅ (((whiskeringLeft₂ D₃).obj N₂).obj N₂).obj S₃}

/-- **Horizontal pasting of compatible squares.** If the comparisons `φ₁`, `φ₂` are compatible
with `α₁ : N₁ ⋙ F₂ ≅ F₁ ⋙ M₁` and `φ₂`, `φ₃` with `α₂ : N₂ ⋙ F₃ ≅ F₂ ⋙ M₂`, then `φ₁` and `φ₃`
are compatible with the pasted square `(N₁ ⋙ N₂) ⋙ F₃ ≅ F₁ ⋙ (M₁ ⋙ M₂)`, for the composite
tensor isomorphisms. -/
lemma ComparisonCompatible.hComp (H₁ : ComparisonCompatible α₁ φ₁ φ₂ mC₁ mD₁)
    (H₂ : ComparisonCompatible α₂ φ₂ φ₃ mC₂ mD₂) :
    ComparisonCompatible
      (Functor.associator _ _ _ ≪≫ isoWhiskerLeft N₁ α₂ ≪≫ (Functor.associator _ _ _).symm ≪≫
        isoWhiskerRight α₁ M₂ ≪≫ Functor.associator _ _ _)
      φ₁ φ₃ (tensorCompIso mC₁ mC₂) (tensorCompIso mD₁ mD₂) := by
  intro a b
  have h₁ := congrArg M₂.map (H₁ a b)
  have h₂ := H₂ (N₁.obj a) (N₁.obj b)
  have hm₁ := NatTrans.congr_app (mC₂.hom.naturality (α₁.hom.app a)) (F₂.obj (N₁.obj b))
  have hm₂ := (mC₂.hom.app (M₁.obj (F₁.obj a))).naturality (α₁.hom.app b)
  have hα := α₂.inv.naturality ((mD₁.hom.app a).app b)
  simp only [Functor.map_comp] at h₁
  dsimp at h₁ h₂ hm₁ hm₂ hα ⊢
  simp only [Category.assoc, Category.comp_id, Category.id_comp, Functor.map_comp,
    NatTrans.comp_app]
  rw [reassoc_of% h₁, hm₂, reassoc_of% hm₁, reassoc_of% h₂, reassoc_of% hα]
  erw [(T₃.map (M₂.map (α₁.hom.app a))).naturality_assoc]
  simp

end Paste

section Transport

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {T_C : C ⥤ C ⥤ C} {T_D : D ⥤ D ⥤ D} {T_C' : C' ⥤ C' ⥤ C'} {T_D' : D' ⥤ D' ⥤ D'}
  {F : D ⥤ C} {F' : D' ⥤ C'} {N_D N_D' : D ⥤ D'} {N_C N_C' : C ⥤ C'}
  {α : N_D ⋙ F' ≅ F ⋙ N_C}
  {φ : (postcompose₂.obj F).obj T_D ⟶ (((whiskeringLeft₂ C).obj F).obj F).obj T_C}
  {φ' : (postcompose₂.obj F').obj T_D' ⟶ (((whiskeringLeft₂ C').obj F').obj F').obj T_C'}
  {m_C : (postcompose₂.obj N_C).obj T_C ≅ (((whiskeringLeft₂ C').obj N_C).obj N_C).obj T_C'}
  {m_D : (postcompose₂.obj N_D).obj T_D ≅ (((whiskeringLeft₂ D').obj N_D).obj N_D).obj T_D'}

/-- **Transport of compatible squares.** The compatibility of comparisons with a square
`α : N_D ⋙ F' ≅ F ⋙ N_C` survives replacing `N_C` and `N_D` by isomorphic functors, with the
transported tensor isomorphisms. -/
lemma ComparisonCompatible.transport (H : ComparisonCompatible α φ φ' m_C m_D)
    (e_C : N_C ≅ N_C') (e_D : N_D ≅ N_D') :
    ComparisonCompatible (isoWhiskerRight e_D.symm F' ≪≫ α ≪≫ isoWhiskerLeft F e_C) φ φ'
      (tensorIsoOfIso m_C e_C) (tensorIsoOfIso m_D e_D) := by
  intro a b
  have h := H a b
  dsimp
  rw [e_C.inv.naturality_assoc, reassoc_of% h]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← F'.map_comp_assoc, Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]
  have h₁ := NatTrans.congr_app (φ'.naturality (e_D.hom.app a)) (N_D.obj b)
  have h₂ := (φ'.app (N_D'.obj a)).naturality (e_D.hom.app b)
  dsimp at h₁ h₂
  rw [reassoc_of% h₂, reassoc_of% h₁]
  congr 4
  simp only [NatTrans.naturality_assoc]
  simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp_assoc, ← NatTrans.comp_app,
    ← Functor.map_comp]
  simp

end Transport

end CategoryTheory.Adjunction
