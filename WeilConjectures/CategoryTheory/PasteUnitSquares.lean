/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.NatIso

/-!
# Pasting three squares compatible with given morphisms

Let `p : L ⋙ R₂ ≅ R₁ ⋙ LA`, `q : LA ⋙ Φ₂ ≅ Φ₁ ⋙ LP` and `b : ν₁ ⋙ LE ⟶ LP ⋙ ν₂` be three
squares of functors, each compatible with given morphisms out of the images of fixed objects.
Then the composite square of `p`, `q` and `b` is compatible with the composites of these morphisms
(`CategoryTheory.comp_map_comp_eq_of_unit_comp`). This is used for unit comparisons, the
morphisms being `F 𝟙 ⟶ 𝟙`.
-/

@[expose] public section

namespace CategoryTheory

variable {D₁ D₂ A₁ A₂ P₁ P₂ E₁ E₂ : Type*} [Category* D₁] [Category* D₂] [Category* A₁]
  [Category* A₂] [Category* P₁] [Category* P₂] [Category* E₁] [Category* E₂]
  {L : D₁ ⥤ D₂} {R₁ : D₁ ⥤ A₁} {R₂ : D₂ ⥤ A₂} {LA : A₁ ⥤ A₂} {Φ₁ : A₁ ⥤ P₁} {Φ₂ : A₂ ⥤ P₂}
  {LP : P₁ ⥤ P₂} {ν₁ : P₁ ⥤ E₁} {ν₂ : P₂ ⥤ E₂} {LE : E₁ ⥤ E₂}

/-- Three squares `p`, `q`, `b` compatible with morphisms `εL`, `εA`, `εP`, `εE` out of the images
of fixed objects and morphisms `r₁`, `r₂`, `φ₁`, `φ₂`, `n₁`, `n₂` between them paste to a square
compatible with the composites `n ∘ φ ∘ r`. -/
lemma comp_map_comp_eq_of_unit_comp (p : L ⋙ R₂ ≅ R₁ ⋙ LA) (q : LA ⋙ Φ₂ ≅ Φ₁ ⋙ LP)
    (b : ν₁ ⋙ LE ⟶ LP ⋙ ν₂) {o : D₁} {o' : D₂} {a : A₁} {a' : A₂} {x : P₁} {x' : P₂} {e : E₁}
    {e' : E₂} (εL : L.obj o ⟶ o') (r₁ : R₁.obj o ⟶ a) (r₂ : R₂.obj o' ⟶ a') (εA : LA.obj a ⟶ a')
    (φ₁ : Φ₁.obj a ⟶ x) (φ₂ : Φ₂.obj a' ⟶ x') (εP : LP.obj x ⟶ x') (n₁ : ν₁.obj x ⟶ e)
    (n₂ : ν₂.obj x' ⟶ e') (εE : LE.obj e ⟶ e')
    (hA : p.hom.app o ≫ LA.map r₁ ≫ εA = R₂.map εL ≫ r₂)
    (hB : q.hom.app a ≫ LP.map φ₁ ≫ εP = Φ₂.map εA ≫ φ₂)
    (hC : b.app x ≫ ν₂.map εP ≫ n₂ = LE.map n₁ ≫ εE) :
    b.app (Φ₁.obj (R₁.obj o)) ≫
        ν₂.map (q.inv.app (R₁.obj o) ≫ Φ₂.map (p.inv.app o ≫ R₂.map εL ≫ r₂) ≫ φ₂) ≫ n₂ =
      LE.map (ν₁.map (Φ₁.map r₁ ≫ φ₁) ≫ n₁) ≫ εE := by
  have hA' : p.inv.app o ≫ R₂.map εL ≫ r₂ = LA.map r₁ ≫ εA := by
    rw [← hA, Iso.inv_hom_id_app_assoc]
  have hB' : q.inv.app a ≫ Φ₂.map εA ≫ φ₂ = LP.map φ₁ ≫ εP := by
    rw [← hB, Iso.inv_hom_id_app_assoc]
  have hq := q.inv.naturality r₁
  have hb := b.naturality (Φ₁.map r₁ ≫ φ₁)
  simp only [Functor.comp_obj, Functor.comp_map] at hq hb
  have hin : q.inv.app (R₁.obj o) ≫ Φ₂.map (LA.map r₁ ≫ εA) ≫ φ₂ =
      LP.map (Φ₁.map r₁ ≫ φ₁) ≫ εP := by
    rw [Functor.map_comp, Category.assoc, reassoc_of% hq.symm, hB', LP.map_comp, Category.assoc]
  rw [hA', hin, ν₂.map_comp, Category.assoc, reassoc_of% hb.symm, hC, LE.map_comp, Category.assoc]

end CategoryTheory
