/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates and identifications through invertible units

Let `L₁ ⊣ R₁`, `L₂ ⊣ R₂` be adjunctions, `α : L₁ ⋙ H ≅ G ⋙ L₂` and `β` the mate of `α⁻¹`. If the
units at `c₀`, `c₀'` are invertible, isomorphisms `m₁ : L₁ c₀ ≅ d₀`, `m₂ : L₂ c₀' ≅ d₀'` induce
identifications `R₁ d₀ ≅ c₀`, `R₂ d₀' ≅ c₀'`. Morphisms `G c₀ ⟶ c₀'` and `H d₀ ⟶ d₀'` compatible
with `α`, `m₁`, `m₂` are then compatible with `β` and these identifications
(`CategoryTheory.mateEquiv_inv_app_comp_map_comp_of_unit`).
-/

@[expose] public section

namespace CategoryTheory

open Adjunction

variable {C C' D D' : Type*} [Category* C] [Category* C'] [Category* D] [Category* D']
  {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : C' ⥤ D'} {R₂ : D' ⥤ C'} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  {G : C ⥤ C'} {H : D ⥤ D'}

/-- Let `β` be the mate of the inverse of `α : L₁ ⋙ H ≅ G ⋙ L₂`, and let `R₁ d₀ ≅ c₀`,
`R₂ d₀' ≅ c₀'` be obtained from `m₁ : L₁ c₀ ≅ d₀`, `m₂ : L₂ c₀' ≅ d₀'` and invertible units.
Morphisms `eG : G c₀ ⟶ c₀'`, `eH : H d₀ ⟶ d₀'` compatible with `α`, `m₁`, `m₂` are then compatible
with `β` and these identifications. -/
lemma mateEquiv_inv_app_comp_map_comp_of_unit (α : L₁ ⋙ H ≅ G ⋙ L₂) {c₀ : C} {d₀ : D}
    {c₀' : C'} {d₀' : D'} (m₁ : L₁.obj c₀ ≅ d₀) (m₂ : L₂.obj c₀' ≅ d₀') (eG : G.obj c₀ ⟶ c₀')
    (eH : H.obj d₀ ⟶ d₀') [IsIso (adj₁.unit.app c₀)] [IsIso (adj₂.unit.app c₀')]
    (h : α.hom.app c₀ ≫ L₂.map eG ≫ m₂.hom = H.map m₁.hom ≫ eH) :
    (mateEquiv adj₁ adj₂ α.inv).app d₀ ≫ R₂.map eH ≫ R₂.map m₂.inv ≫
        inv (adj₂.unit.app c₀') =
      G.map (R₁.map m₁.inv ≫ inv (adj₁.unit.app c₀)) ≫ eG := by
  have hn := (mateEquiv adj₁ adj₂ α.inv).naturality m₁.hom
  have hu := unit_mateEquiv adj₁ adj₂ α.inv c₀
  have hη := adj₂.unit.naturality eG
  have h' : α.inv.app c₀ ≫ H.map m₁.hom ≫ eH = L₂.map eG ≫ m₂.hom := by
    rw [← h, Iso.inv_hom_id_app_assoc]
  simp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hn hu hη h'
  rw [← cancel_epi (G.map (adj₁.unit.app c₀ ≫ R₁.map m₁.hom)), Functor.map_comp,
    Category.assoc, reassoc_of% hn, reassoc_of% hu, ← R₂.map_comp_assoc, ← R₂.map_comp_assoc,
    Category.assoc, h', R₂.map_comp_assoc, ← reassoc_of% hη, ← R₂.map_comp_assoc,
    Iso.hom_inv_id, R₂.map_id, Category.id_comp, IsIso.hom_inv_id, Category.comp_id]
  simp only [Category.assoc, ← G.map_comp_assoc, ← R₁.map_comp_assoc, Iso.hom_inv_id,
    R₁.map_id, IsIso.hom_inv_id, G.map_id, Category.id_comp]

end CategoryTheory
