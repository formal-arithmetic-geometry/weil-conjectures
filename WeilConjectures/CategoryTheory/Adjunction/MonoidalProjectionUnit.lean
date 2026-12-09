/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.KernelAdjunction
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The projection map of a monoidal adjunction at the unit

Let `F ⊣ G` be an adjunction between braided monoidal categories with `F : C ⥤ D` strong
monoidal. The projection map `π_{M, N} : G M ⊗ N ⟶ G (M ⊗ F N)`
(`CategoryTheory.Adjunction.monoidalProjection`) at `M = 𝟙`, preceded by the unit
`𝟙 ⟶ G F 𝟙 ≅ G 𝟙` and followed by `G (𝟙 ⊗ F N ≅ F N)`, is `N ⊗ 𝟙 ≅ N` followed by the unit of
the adjunction (`CategoryTheory.Adjunction.whiskerLeft_unit_comp_monoidalProjection`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {G : D ⥤ C} (adj : F ⊣ G)

/-- The unit followed by the projection map is the unit followed by `G` of the comparison
`F (M ⊗ N) ≅ F M ⊗ F N`. -/
@[reassoc]
lemma unit_app_whiskerRight_comp_monoidalProjection (M N : C) :
    (adj.unit.app M ▷ N : M ⊗ N ⟶ G.obj (F.obj M) ⊗ N) ≫ adj.monoidalProjection (F.obj M) N =
      adj.unit.app (M ⊗ N) ≫ G.map (δ F M N) := by
  apply (adj.homEquiv _ _).symm.injective
  simp only [homEquiv_counit, Functor.map_comp, assoc, map_monoidalProjection_counit]
  have h₁ := δ_natural_left F (adj.unit.app M) N
  have h₂ := adj.counit.naturality (δ F M N)
  simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at h₁ h₂
  rw [← reassoc_of% h₁, ← comp_whiskerRight, left_triangle_components, id_whiskerRight, comp_id, h₂]
  erw [left_triangle_components_assoc]

variable [BraidedCategory C] [BraidedCategory D]

/-- The projection map at the unit: `N ⊗ 𝟙 ⟶ N ⊗ G F 𝟙 ⟶ N ⊗ G 𝟙 ≅ G 𝟙 ⊗ N ⟶ G (𝟙 ⊗ F N)
⟶ G (F N ⊗ 𝟙) ≅ G F N` is `N ⊗ 𝟙 ≅ N` followed by the unit. -/
lemma whiskerLeft_unit_comp_monoidalProjection (N : C) :
    N ◁ (adj.unit.app (𝟙_ C) ≫ G.map (η F)) ≫ (β_ (G.obj (𝟙_ D)) N).inv ≫
        adj.monoidalProjection (𝟙_ D) N ≫
        G.map ((β_ (𝟙_ D) (F.obj N)).hom ≫ (ρ_ (F.obj N)).hom) =
      (ρ_ N).hom ≫ adj.unit.app N := by
  have h₁ := BraidedCategory.braiding_inv_naturality_right N (adj.unit.app (𝟙_ C) ≫ G.map (η F))
  have h₂ := adj.unit.naturality (λ_ N).hom
  simp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map, Functor.id_map] at h₁ h₂
  rw [reassoc_of% h₁, comp_whiskerRight, assoc, monoidalProjection_naturality_left_assoc,
    unit_app_whiskerRight_comp_monoidalProjection_assoc, ← G.map_comp, ← G.map_comp,
    braiding_rightUnitor, left_unitality_hom, ← h₂]
  simp

/-- `CategoryTheory.Adjunction.whiskerLeft_unit_comp_monoidalProjection`, read through an
identification `I : S ≅ G` and a map `π : S 𝟙 ⊗ N ⟶ S (𝟙 ⊗ F N)` which is the projection map
through `I`. -/
lemma whiskerLeft_unit_comp_inv_app_comp_eq {S : D ⥤ C} (I : S ≅ G) (N : C)
    (π : S.obj (𝟙_ D) ⊗ N ⟶ S.obj (𝟙_ D ⊗ F.obj N))
    (hπ : π ≫ I.hom.app _ = I.hom.app _ ▷ N ≫ adj.monoidalProjection (𝟙_ D) N)
    (ε : F.obj (𝟙_ C) ⟶ 𝟙_ D) (hε : ε = η F) :
    N ◁ (adj.unit.app (𝟙_ C) ≫ G.map ε ≫ I.inv.app (𝟙_ D)) ≫ (β_ (S.obj (𝟙_ D)) N).inv ≫ π ≫
        S.map ((β_ (𝟙_ D) (F.obj N)).hom ≫ (ρ_ (F.obj N)).hom) =
      (ρ_ N).hom ≫ adj.unit.app N ≫ I.inv.app (F.obj N) := by
  subst hε
  rw [← cancel_mono (I.hom.app (F.obj N))]
  simp only [assoc, Iso.inv_hom_id_app]
  erw [comp_id]
  rw [I.hom.naturality, reassoc_of% hπ, ← whiskerLeft_unit_comp_monoidalProjection adj N]
  simp only [whiskerLeft_comp, assoc]
  rw [BraidedCategory.braiding_inv_naturality_right_assoc, ← comp_whiskerRight_assoc,
    Iso.inv_hom_id_app, id_whiskerRight, id_comp]

end CategoryTheory.Adjunction
