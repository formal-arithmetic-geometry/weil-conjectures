/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Inverse mates determined by counits

The inverse mate `G ⋙ L₂ ⟶ L₁ ⋙ H` of a 2-square `R₁ ⋙ G ⟶ H ⋙ R₂` is determined by its
compatibility with the counits (`CategoryTheory.mateEquiv_symm_eq_of_counit`). We also record the
counit of an adjunction transported along an isomorphism of right adjoints
(`CategoryTheory.Adjunction.ofNatIsoRight_counit_app`) and the transposes of an inverse mate
(`CategoryTheory.homEquiv_mateEquiv_symm_app_comp`).
-/

@[expose] public section

namespace CategoryTheory

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- The counit of `adj.ofNatIsoRight e` is `F e⁻¹` followed by the counit of `adj`. -/
lemma Adjunction.ofNatIsoRight_counit_app {F : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G)
    (e : G ≅ G') (X : B) :
    (adj.ofNatIsoRight e).counit.app X = F.map (e.inv.app X) ≫ adj.counit.app X := by
  rw [← Adjunction.homEquiv_symm_id, Adjunction.homEquiv_ofNatIsoRight_symm_apply,
    Category.id_comp, Adjunction.homEquiv_counit]

/-- The unit of `adj.ofNatIsoRight e` is the unit of `adj` followed by `e`. -/
lemma Adjunction.ofNatIsoRight_unit_app {F : A ⥤ B} {G G' : B ⥤ A} (adj : F ⊣ G)
    (e : G ≅ G') (X : A) :
    (adj.ofNatIsoRight e).unit.app X = adj.unit.app X ≫ e.hom.app (F.obj X) := by
  rw [← Adjunction.homEquiv_id, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.homEquiv_unit,
    Functor.map_id]
  simp

variable {G : A ⥤ C} {H : B ⥤ D} {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

/-- The inverse mate of a 2-square `α : R₁ ⋙ G ⟶ H ⋙ R₂` is determined by its compatibility
with the counits (`CategoryTheory.mateEquiv_counit_symm`): a 2-square `κ : G ⋙ L₂ ⟶ L₁ ⋙ H`
satisfying it is the inverse mate of `α`. -/
lemma mateEquiv_symm_eq_of_counit (α : TwoSquare R₁ H G R₂) (κ : TwoSquare G L₁ L₂ H)
    (h : ∀ b, L₂.map (α.app b) ≫ adj₂.counit.app (H.obj b) =
      κ.app (R₁.obj b) ≫ H.map (adj₁.counit.app b)) :
    (mateEquiv adj₁ adj₂).symm α = κ := by
  ext a
  have hκ := κ.naturality (adj₁.unit.app a)
  have hm := ((mateEquiv adj₁ adj₂).symm α).naturality (adj₁.unit.app a)
  have e₁ := mateEquiv_counit_symm adj₁ adj₂ α (L₁.obj a)
  have e₂ := h (L₁.obj a)
  dsimp at hκ hm e₁ e₂ ⊢
  calc ((mateEquiv adj₁ adj₂).symm α).app a
      = ((mateEquiv adj₁ adj₂).symm α).app a ≫
          H.map (L₁.map (adj₁.unit.app a) ≫ adj₁.counit.app (L₁.obj a)) := by
        simp
    _ = L₂.map (G.map (adj₁.unit.app a)) ≫ L₂.map (α.app (L₁.obj a)) ≫
          adj₂.counit.app (H.obj (L₁.obj a)) := by
        rw [e₁, Functor.map_comp, ← Category.assoc, ← hm, Category.assoc]
    _ = κ.app a ≫ H.map (L₁.map (adj₁.unit.app a) ≫ adj₁.counit.app (L₁.obj a)) := by
        rw [e₂, Functor.map_comp, ← Category.assoc, hκ, Category.assoc]
    _ = κ.app a := by simp

/-- Transposes of an inverse mate: for `f : L₁ a ⟶ b`, the transpose of
`(mateEquiv adj₁ adj₂).symm α` followed by `H f` is `G` of the transpose of `f` followed by `α`. -/
lemma homEquiv_mateEquiv_symm_app_comp (α : TwoSquare R₁ H G R₂) {a : A} {b : B}
    (f : L₁.obj a ⟶ b) :
    adj₂.homEquiv _ _ (((mateEquiv adj₁ adj₂).symm α).app a ≫ H.map f) =
      G.map (adj₁.homEquiv _ _ f) ≫ α.app b := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
    ← Category.assoc]
  erw [← unit_mateEquiv_symm adj₁ adj₂ α a]
  simp only [Category.assoc]
  congr 1
  exact (α.naturality f).symm

end CategoryTheory
