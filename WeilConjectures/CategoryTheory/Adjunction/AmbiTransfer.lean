/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Transfer of morphisms along an ambidextrous adjunction

Let `L : D ⥤ C` and `S : C ⥤ D` be functors with adjunctions `adj₁ : L ⊣ S` and
`adj₂ : S ⊣ L`. A morphism `ψ : L T₁ ⟶ L T₂` then induces a morphism `T₁ ⟶ T₂`
(`CategoryTheory.Adjunction.ambiTransfer`):

`T₁ ⟶ S L T₁ ⟶ S L T₂ ⟶ T₂`,

by the unit of `adj₁` and the counit of `adj₂`. The typical example is the restriction `L` to an
open and closed piece, with `S` the extension by zero: then `ambiTransfer ψ` is "restrict, apply
`ψ`, and extend by zero".

We record its naturality (`CategoryTheory.Adjunction.ambiTransfer_comp`), that `L` of it is `ψ`
when the counit of `adj₁` inverts the unit of `adj₂`
(`CategoryTheory.Adjunction.map_ambiTransfer`), and its compatibility with functors commuting with
`L` and `S` (`CategoryTheory.Adjunction.ambiTransfer_transport`).
-/

@[expose] public section

namespace CategoryTheory

namespace Adjunction

variable {C D : Type*} [Category C] [Category D] {L : D ⥤ C} {S : C ⥤ D}
  (adj₁ : L ⊣ S) (adj₂ : S ⊣ L)

/-- **Transfer along an ambidextrous adjunction.** For adjunctions `L ⊣ S` and `S ⊣ L`, the
morphism `T₁ ⟶ S L T₁ ⟶ S L T₂ ⟶ T₂` induced by `ψ : L T₁ ⟶ L T₂`, by the unit of `L ⊣ S` and
the counit of `S ⊣ L`. -/
def ambiTransfer {T₁ T₂ : D} (ψ : L.obj T₁ ⟶ L.obj T₂) : T₁ ⟶ T₂ :=
  adj₁.unit.app T₁ ≫ S.map ψ ≫ adj₂.counit.app T₂

/-- `ambiTransfer` is natural in both variables. -/
lemma ambiTransfer_comp {T₀ T₁ T₂ T₃ : D} (a : T₀ ⟶ T₁) (ψ : L.obj T₁ ⟶ L.obj T₂)
    (b : T₂ ⟶ T₃) :
    ambiTransfer adj₁ adj₂ (L.map a ≫ ψ ≫ L.map b) = a ≫ ambiTransfer adj₁ adj₂ ψ ≫ b := by
  simp only [ambiTransfer, Functor.map_comp, Category.assoc]
  rw [← adj₂.counit_naturality, ← adj₁.unit_naturality_assoc]

/-- `ambiTransfer` is natural in the source. -/
lemma ambiTransfer_comp_left {T₀ T₁ T₂ : D} (a : T₀ ⟶ T₁) (ψ : L.obj T₁ ⟶ L.obj T₂) :
    ambiTransfer adj₁ adj₂ (L.map a ≫ ψ) = a ≫ ambiTransfer adj₁ adj₂ ψ := by
  simpa using ambiTransfer_comp adj₁ adj₂ a ψ (𝟙 _)

/-- `ambiTransfer` is natural in the target. -/
lemma ambiTransfer_comp_right {T₁ T₂ T₃ : D} (ψ : L.obj T₁ ⟶ L.obj T₂) (b : T₂ ⟶ T₃) :
    ambiTransfer adj₁ adj₂ (ψ ≫ L.map b) = ambiTransfer adj₁ adj₂ ψ ≫ b := by
  simpa using ambiTransfer_comp adj₁ adj₂ (𝟙 _) ψ b

variable {adj₁ adj₂} in
/-- If the counit of `L ⊣ S` is a left inverse of the unit of `S ⊣ L`, then `L` of the unit of
`L ⊣ S` is the unit of `S ⊣ L`. -/
lemma map_unit_eq_unit (h : ∀ X, adj₁.counit.app X ≫ adj₂.unit.app X = 𝟙 _) (T : D) :
    L.map (adj₁.unit.app T) = adj₂.unit.app (L.obj T) := by
  have := adj₁.left_triangle_components T =≫ adj₂.unit.app (L.obj T)
  rw [Category.assoc, h] at this
  simpa using this

variable {adj₁ adj₂} in
/-- If the counit of `L ⊣ S` is a left inverse of the unit of `S ⊣ L`, then `L` of
`ambiTransfer ψ` is `ψ`. -/
lemma map_ambiTransfer (h : ∀ X, adj₁.counit.app X ≫ adj₂.unit.app X = 𝟙 _) {T₁ T₂ : D}
    (ψ : L.obj T₁ ⟶ L.obj T₂) : L.map (ambiTransfer adj₁ adj₂ ψ) = ψ := by
  simp only [ambiTransfer, Functor.map_comp, map_unit_eq_unit h]
  rw [adj₂.unit_naturality_assoc, adj₂.right_triangle_components,
    Category.comp_id]

section Normalize

variable {adj₂} [IsIso adj₂.unit]

/-- If the unit of `S ⊣ L` is invertible, any adjunction `L ⊣ S` can be modified to an adjunction
`L ⊣ S` whose counit is the inverse of the unit of `S ⊣ L`
(`CategoryTheory.Adjunction.ambiAdjunction_counit_app`): its counit differs from the inverse of
that unit by an automorphism `β` of the identity functor, which is absorbed into the left
adjoint. -/
noncomputable def ambiAdjunction (adj : L ⊣ S) : L ⊣ S :=
  have : S.Full := adj₂.fullyFaithfulLOfIsIsoUnit.full
  have : S.Faithful := adj₂.fullyFaithfulLOfIsIsoUnit.faithful
  adj.ofNatIsoLeft (L.rightUnitor.symm ≪≫ Functor.isoWhiskerLeft L (asIso (adj₂.unit ≫ adj.counit))
    ≪≫ L.rightUnitor)

/-- The counit of `CategoryTheory.Adjunction.ambiAdjunction` is the inverse of the unit of
`S ⊣ L`. -/
lemma ambiAdjunction_counit_app (adj : L ⊣ S) (X : C) :
    (ambiAdjunction (adj₂ := adj₂) adj).counit.app X = inv (adj₂.unit.app X) := by
  have : S.Full := adj₂.fullyFaithfulLOfIsIsoUnit.full
  have : S.Faithful := adj₂.fullyFaithfulLOfIsIsoUnit.faithful
  rw [← cancel_epi (adj₂.unit.app X), IsIso.hom_inv_id]
  simp only [ambiAdjunction, ofNatIsoLeft_counit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv, asIso_inv]
  dsimp
  rw [Category.id_comp, Category.comp_id]
  have h := (inv (adj₂.unit ≫ adj.counit)).naturality (adj.counit.app X)
  dsimp at h
  rw [← h, NatIso.isIso_inv_app, ← Category.assoc]
  exact IsIso.hom_inv_id _

/-- The counit of `CategoryTheory.Adjunction.ambiAdjunction` is a left inverse of the unit of
`S ⊣ L`. -/
@[reassoc]
lemma ambiAdjunction_counit_app_comp_unit_app (adj : L ⊣ S) (X : C) :
    (ambiAdjunction (adj₂ := adj₂) adj).counit.app X ≫ adj₂.unit.app X = 𝟙 _ := by
  rw [ambiAdjunction_counit_app, IsIso.inv_hom_id]

/-- The counit of `CategoryTheory.Adjunction.ambiAdjunction` is a right inverse of the unit of
`S ⊣ L`. -/
@[reassoc]
lemma unit_app_comp_ambiAdjunction_counit_app (adj : L ⊣ S) (X : C) :
    adj₂.unit.app X ≫ (ambiAdjunction (adj₂ := adj₂) adj).counit.app X = 𝟙 _ := by
  rw [ambiAdjunction_counit_app, IsIso.hom_inv_id]

end Normalize

section Transport

variable {C' D' : Type*} [Category C'] [Category D'] {L' : D' ⥤ C'} {S' : C' ⥤ D'}
  {adj₁ adj₂} {adj₁' : L' ⊣ S'} {adj₂' : S' ⊣ L'} {ΦD : D ⥤ D'} {ΦC : C ⥤ C'}
  (a : L ⋙ ΦC ≅ ΦD ⋙ L') (b : S ⋙ ΦD ≅ ΦC ⋙ S')

/-- If `ΦC`, `ΦD` commute with the unit of `S ⊣ L` and `S' ⊣ L'` (through `a`, `b`), they commute
with the counits. -/
lemma map_counit_eq_of_unit
    (hu : ∀ X, ΦC.map (adj₂.unit.app X) ≫ a.hom.app (S.obj X) ≫ L'.map (b.hom.app X) =
      adj₂'.unit.app (ΦC.obj X)) (T : D) :
    ΦD.map (adj₂.counit.app T) =
      b.hom.app (L.obj T) ≫ S'.map (a.hom.app T) ≫ adj₂'.counit.app (ΦD.obj T) := by
  rw [← cancel_epi (b.inv.app (L.obj T)), Iso.inv_hom_id_app_assoc]
  apply (adj₂'.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Functor.map_comp]
  have h₁ := hu (L.obj T)
  have h₂ := a.hom.naturality (adj₂.counit.app T)
  have h₃ := adj₂'.unit.naturality (a.hom.app T)
  dsimp at h₁ h₂ h₃ ⊢
  rw [← reassoc_of% h₃, adj₂'.right_triangle_components, Category.comp_id, ← h₁]
  simp only [Category.assoc, ← L'.map_comp, Iso.hom_inv_id_app_assoc]
  rw [← h₂, ← ΦC.map_comp_assoc, adj₂.right_triangle_components, ΦC.map_id, Category.id_comp]

/-- If `ΦC`, `ΦD` commute with the unit of `S ⊣ L` and `S' ⊣ L'`, and the counits of `L ⊣ S`
and `L' ⊣ S'` invert these units, then `ΦC`, `ΦD` commute with the units of `L ⊣ S` and
`L' ⊣ S'`. -/
lemma map_unit_eq_of_unit
    (hu : ∀ X, ΦC.map (adj₂.unit.app X) ≫ a.hom.app (S.obj X) ≫ L'.map (b.hom.app X) =
      adj₂'.unit.app (ΦC.obj X))
    (h₁ : ∀ X, adj₁.counit.app X ≫ adj₂.unit.app X = 𝟙 _)
    (h₁' : ∀ X, adj₂'.unit.app X ≫ adj₁'.counit.app X = 𝟙 _) (T : D) :
    ΦD.map (adj₁.unit.app T) ≫ b.hom.app (L.obj T) ≫ S'.map (a.hom.app T) =
      adj₁'.unit.app (ΦD.obj T) := by
  apply (adj₁'.homEquiv _ _).symm.injective
  simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc]
  have h₂ := adj₁'.counit.naturality (a.hom.app T)
  have h₃ := a.hom.naturality (adj₁.unit.app T)
  have h₄ := hu (L.obj T)
  dsimp at h₂ h₃ h₄ ⊢
  rw [map_unit_eq_unit h₁] at h₃
  rw [h₂, ← cancel_epi (a.hom.app T), ← reassoc_of% h₃, reassoc_of% h₄,
    reassoc_of% (h₁' (ΦC.obj (L.obj T))), adj₁'.left_triangle_components]
  exact (Category.comp_id _).symm

/-- **`ambiTransfer` commutes with transport** along functors `ΦD`, `ΦC` commuting with `L`, `S`
(through `a`, `b`) and with the units of `S ⊣ L`, `S' ⊣ L'`, when the counits of `L ⊣ S` and
`L' ⊣ S'` invert these units. -/
lemma ambiTransfer_transport
    (hu : ∀ X, ΦC.map (adj₂.unit.app X) ≫ a.hom.app (S.obj X) ≫ L'.map (b.hom.app X) =
      adj₂'.unit.app (ΦC.obj X))
    (h₁ : ∀ X, adj₁.counit.app X ≫ adj₂.unit.app X = 𝟙 _)
    (h₁' : ∀ X, adj₂'.unit.app X ≫ adj₁'.counit.app X = 𝟙 _) {T₁ T₂ : D}
    (ψ : L.obj T₁ ⟶ L.obj T₂) :
    ΦD.map (ambiTransfer adj₁ adj₂ ψ) =
      ambiTransfer adj₁' adj₂' (a.inv.app T₁ ≫ ΦC.map ψ ≫ a.hom.app T₂) := by
  have hn := b.hom.naturality ψ
  dsimp at hn
  simp only [ambiTransfer, Functor.map_comp, map_counit_eq_of_unit a b hu,
    ← map_unit_eq_of_unit a b hu h₁ h₁' T₁, Category.assoc]
  rw [reassoc_of% hn, ← S'.map_comp_assoc, ← S'.map_comp_assoc, Iso.hom_inv_id_app]
  simp

end Transport

end Adjunction

end CategoryTheory
