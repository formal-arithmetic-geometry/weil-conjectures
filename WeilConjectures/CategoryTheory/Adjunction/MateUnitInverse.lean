/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-! # Exchange maps inverse to mates, along invertible units

If the units of two adjunctions are invertible, a left inverse of the mate of a square of right
adjoints restricts, along the inverse units, to the inverse of that square
(`map_app_comp_inv_unit_app_of_mateEquiv_symm_comp`).
-/

@[expose] public section

namespace CategoryTheory

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]

/-- Let `S : R₁ ⋙ G ≅ H ⋙ R₂` be a square of right adjoints and `ex` a left inverse of its mate.
If both units are invertible, `R₂ ex` followed by the inverse unit is the inverse of `S` followed
by the inverse unit. -/
theorem map_app_comp_inv_unit_app_of_mateEquiv_symm_comp {G : A ⥤ C} {H : B ⥤ D}
    {L₁ : A ⥤ B} {R₁ : B ⥤ A} {L₂ : C ⥤ D} {R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
    (S : R₁ ⋙ G ≅ H ⋙ R₂) (ex : L₁ ⋙ H ⟶ G ⋙ L₂)
    (hex : (mateEquiv adj₁ adj₂).symm S.hom ≫ ex = 𝟙 _) [IsIso adj₁.unit] [IsIso adj₂.unit]
    (K : A) :
    R₂.map (ex.app K) ≫ inv (adj₂.unit.app (G.obj K)) =
      S.inv.app (L₁.obj K) ≫ G.map (inv (adj₁.unit.app K)) := by
  have hu := unit_mateEquiv_symm adj₁ adj₂ S.hom K
  have hm : ((mateEquiv adj₁ adj₂).symm S.hom).app K ≫ ex.app K = 𝟙 _ := by
    simpa using NatTrans.congr_app hex K
  have hu' : adj₂.unit.app (G.obj K) =
      G.map (adj₁.unit.app K) ≫ S.hom.app (L₁.obj K) ≫ R₂.map (ex.app K) := by
    simp only [Functor.id_obj, Functor.comp_obj] at hu hm
    rw [← Category.assoc, hu, Category.assoc, ← Functor.map_comp, hm,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [IsIso.comp_inv_eq, hu']
  simp only [Functor.comp_obj, Category.assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp_assoc, IsIso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end CategoryTheory
