/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.KernelAdjunction
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The projection map at the unit

For an adjunction `F ⊣ G` between braided monoidal categories with monoidal left adjoint, the
projection map `G F 𝟙 ⊗ N ⟶ G (F 𝟙 ⊗ F N)` at the unit, read through the braidings and
`F 𝟙 ≅ 𝟙`, is the unit of the adjunction
(`CategoryTheory.Adjunction.whiskerLeft_unit_braiding_monoidalProjection`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- **The projection map at the unit**: for `N : C`,
`N ≅ N ⊗ 𝟙 ⟶ N ⊗ G F 𝟙 ≅ G F 𝟙 ⊗ N ⟶ G (F 𝟙 ⊗ F N) ≅ G (F N ⊗ F 𝟙) ≅ G (F N ⊗ 𝟙) ≅ G F N`
is the unit `N ⟶ G F N`. -/
lemma whiskerLeft_unit_braiding_monoidalProjection (N : C) :
    N ◁ adj.unit.app (𝟙_ C) ≫ (β_ N (G.obj (F.obj (𝟙_ C)))).hom ≫
        adj.monoidalProjection (F.obj (𝟙_ C)) N ≫
        G.map ((β_ (F.obj N) (F.obj (𝟙_ C))).inv ≫ F.obj N ◁ η F ≫ (ρ_ (F.obj N)).hom) =
      (ρ_ N).hom ≫ adj.unit.app N := by
  erw [BraidedCategory.braiding_naturality_right_assoc]
  erw [braiding_tensorUnit_right]
  simp only [Category.assoc]
  congr 1
  rw [← cancel_epi (λ_ N).hom, Iso.hom_inv_id_assoc]
  apply (adj.homEquiv _ _).symm.injective
  simp only [homEquiv_counit, Functor.map_comp, Category.assoc,
    Adjunction.left_triangle_components, Category.comp_id]
  rw [adj.counit_naturality, adj.counit_naturality_assoc, adj.counit_naturality_assoc,
    map_monoidalProjection_counit_assoc]
  erw [← δ_natural_left_assoc]
  rw [← comp_whiskerRight_assoc]
  erw [Adjunction.left_triangle_components]
  rw [id_whiskerRight, Category.id_comp, ← Category.assoc (β_ (F.obj N) (F.obj (𝟙_ C))).inv,
    ← BraidedCategory.braiding_inv_naturality_left, braiding_inv_tensorUnit_right]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact left_unitality_hom F N

end CategoryTheory.Adjunction
