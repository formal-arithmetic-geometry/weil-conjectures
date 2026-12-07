/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The uniqueness of left adjoints and transport of adjunctions

The isomorphism `CategoryTheory.Adjunction.leftAdjointUniq adj₁ adj₂ : F ≅ F'` between two left
adjoints of the same functor is characterized by its compatibility with the units
(`CategoryTheory.Adjunction.leftAdjointUniq_eq_of_unit`). We record how it changes when the
adjunctions are transported along isomorphisms of functors
(`CategoryTheory.Adjunction.leftAdjointUniq_ofNatIsoLeft_left`,
`CategoryTheory.Adjunction.leftAdjointUniq_ofNatIsoLeft_right`,
`CategoryTheory.Adjunction.leftAdjointUniq_ofNatIsoRight_left`).

Finally, for adjunctions `a : F₁ ⊣ G₁`, `b : F₂ ⊣ G₂`, `c : G₁ ⊣ G₂` and `d : G₂ ⊣ G₁` such that
`d` is inverse to `c` (`d.unit ≫ c.counit = 𝟙`), the isomorphisms `F₂ ≅ G₁` and `F₁ ≅ G₂` given
by the uniqueness of left adjoints relate the counit of `b` and the unit of `a`
(`CategoryTheory.Adjunction.leftAdjointUniq_inv_app_comp_map_comp_counit_comp_unit`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D]

/-- The isomorphism `Adjunction.leftAdjointUniq adj₁ adj₂` is the unique isomorphism compatible
with the units of `adj₁` and `adj₂`. -/
lemma leftAdjointUniq_eq_of_unit {F F' : C ⥤ D} {G : D ⥤ C} (adj₁ : F ⊣ G) (adj₂ : F' ⊣ G)
    (σ : F ≅ F') (h : adj₁.unit ≫ Functor.whiskerRight σ.hom G = adj₂.unit) :
    leftAdjointUniq adj₁ adj₂ = σ := by
  ext x
  apply (adj₁.homEquiv _ _).injective
  rw [homEquiv_leftAdjointUniq_hom_app, homEquiv_unit, ← h]
  rfl

/-- Transporting the first adjunction along an isomorphism `i` of left adjoints precomposes
`Adjunction.leftAdjointUniq` with `i⁻¹`. -/
lemma leftAdjointUniq_ofNatIsoLeft_left {F F' F'' : C ⥤ D} {G : D ⥤ C} (adj₁ : F ⊣ G)
    (adj₂ : F' ⊣ G) (i : F ≅ F'') :
    leftAdjointUniq (adj₁.ofNatIsoLeft i) adj₂ = i.symm ≪≫ leftAdjointUniq adj₁ adj₂ := by
  apply leftAdjointUniq_eq_of_unit
  ext x
  simp

/-- Transporting the second adjunction along an isomorphism `i` of left adjoints postcomposes
`Adjunction.leftAdjointUniq` with `i`. -/
lemma leftAdjointUniq_ofNatIsoLeft_right {F F' F'' : C ⥤ D} {G : D ⥤ C} (adj₁ : F ⊣ G)
    (adj₂ : F' ⊣ G) (i : F' ≅ F'') :
    leftAdjointUniq adj₁ (adj₂.ofNatIsoLeft i) = leftAdjointUniq adj₁ adj₂ ≪≫ i := by
  apply leftAdjointUniq_eq_of_unit
  ext x
  simp

/-- Transporting the first adjunction along an isomorphism `i : G ≅ G'` of right adjoints is the
same, for `Adjunction.leftAdjointUniq`, as transporting the second one along `i⁻¹`. -/
lemma leftAdjointUniq_ofNatIsoRight_left {F F' : C ⥤ D} {G G' : D ⥤ C} (adj₁ : F ⊣ G)
    (adj₂ : F' ⊣ G') (i : G ≅ G') :
    leftAdjointUniq (adj₁.ofNatIsoRight i) adj₂ =
      leftAdjointUniq adj₁ (adj₂.ofNatIsoRight i.symm) := by
  apply leftAdjointUniq_eq_of_unit
  ext x
  have h := unit_leftAdjointUniq_hom_app adj₁ (adj₂.ofNatIsoRight i.symm) x
  simp only [ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app, Iso.symm_hom] at h
  simp only [ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Category.assoc]
  rw [← i.hom.naturality, reassoc_of% h]
  simp

/-- Let `a : F₁ ⊣ G₁`, `b : F₂ ⊣ G₂`, `c : G₁ ⊣ G₂` and `d : G₂ ⊣ G₁` be adjunctions such that the
unit of `d` is invertible with inverse the counit of `c`. Then the isomorphisms
`σ : F₂ ≅ G₁` and `σ' : F₁ ≅ G₂` of left adjoints of `G₂` and `G₁` satisfy
`σ⁻¹ ≫ F₂ σ' ≫ ε_b ≫ η_a = 𝟙` on `G₁ F₁ B`. -/
lemma leftAdjointUniq_inv_app_comp_map_comp_counit_comp_unit {F₁ : D ⥤ C} {G₁ : C ⥤ D}
    {F₂ : C ⥤ D} {G₂ : D ⥤ C} (a : F₁ ⊣ G₁) (b : F₂ ⊣ G₂) (c : G₁ ⊣ G₂) (d : G₂ ⊣ G₁)
    [IsIso d.unit] (h : d.unit ≫ c.counit = 𝟙 _) (B : D) :
    (leftAdjointUniq b c).inv.app (F₁.obj B) ≫
        F₂.map ((leftAdjointUniq a d).hom.app B) ≫ b.counit.app B ≫ a.unit.app B = 𝟙 _ := by
  have hu := unit_leftAdjointUniq_hom_app a d B
  have h' : d.unit.app B ≫ c.counit.app B = 𝟙 B := by
    simpa using NatTrans.congr_app h B
  have ha : a.unit.app B = d.unit.app B ≫ G₁.map ((leftAdjointUniq a d).inv.app B) := by
    rw [← hu, Category.assoc, ← G₁.map_comp]
    simp
  have : IsIso (a.unit.app B) := by
    rw [ha]
    infer_instance
  rw [← leftAdjointUniq_hom_app_counit_assoc b c B, (leftAdjointUniq b c).hom.naturality_assoc,
    Iso.inv_hom_id_app_assoc, ← cancel_epi (a.unit.app B), reassoc_of% hu,
    reassoc_of% h']
  simp

end CategoryTheory.Adjunction
