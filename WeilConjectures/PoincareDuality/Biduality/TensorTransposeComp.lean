/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.Biduality.EtaleReadingHomAdjunction

/-!
# Transposed tensor maps along composites with an equivalence

Let `L : C ⥤ D` be left adjoint to `G`, with a tensor isomorphism `δ` for `L`, and let
`e : D' ≌ D` be an equivalence with a tensor isomorphism `τ` for `e.functor`. The right adjoint
`e.functor ⋙ G` of `L ⋙ e.inverse` carries the transposed tensor maps
`G (e A) ⊗ G (e B) ⟶ G (e (A ⊗ B))` (`CategoryTheory.Adjunction.tensorTranspose`); they are the
transposed tensor maps of `G` at `e A` and `e B`, followed by `τ⁻¹`
(`CategoryTheory.Adjunction.tensorTranspose_comp_symm_toAdjunction`).

We also describe the transposed tensor maps on objects mapping to `G A` and `G B`
(`CategoryTheory.Adjunction.tensorHom_comp_tensorTranspose`), and deduce a criterion for the
transposed tensor maps to be compatible with given identifications
`G y ≅ s` of the images under `G` of objects `y ≅ L s` with the unit invertible at `s`
(`CategoryTheory.Adjunction.tensorTranspose_comp_map_comp_eq`).
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory D']

namespace Functor.TensorIso

/-- A tensor isomorphism is natural in both variables. -/
@[reassoc]
lemma iso_hom_naturality {L : C ⥤ D} (δ : L.TensorIso) {X X' Y Y' : C} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    L.map (f ⊗ₘ g) ≫ (δ.iso X' Y').hom = (δ.iso X Y).hom ≫ (L.map f ⊗ₘ L.map g) := by
  rw [tensorHom_def, L.map_comp, Category.assoc, δ.iso_hom_natural_right,
    δ.iso_hom_natural_left_assoc, ← tensorHom_def]

/-- The tensor isomorphism of the inverse of an equivalence `e`, at objects of the form `e A`
and `e B`, followed by the unit isomorphisms, is `e⁻¹` of the inverse of `τ`, followed by the
unit isomorphism. -/
lemma inverse_iso_hom_comp_tensorHom (e : D' ≌ D) (τ : e.functor.TensorIso) (A B : D') :
    ((inverse e τ).iso (e.functor.obj A) (e.functor.obj B)).hom ≫
        (e.unitInv.app A ⊗ₘ e.unitInv.app B) =
      e.inverse.map (τ.iso A B).inv ≫ e.unitInv.app (A ⊗ B) := by
  have hτ : (τ.iso (e.inverse.obj (e.functor.obj A)) (e.inverse.obj (e.functor.obj B))).inv ≫
      e.functor.map (e.unitInv.app A ⊗ₘ e.unitInv.app B) =
      (e.functor.map (e.unitInv.app A) ⊗ₘ e.functor.map (e.unitInv.app B)) ≫ (τ.iso A B).inv := by
    rw [Iso.inv_comp_eq, ← iso_hom_naturality_assoc]
    erw [Iso.hom_inv_id, Category.comp_id]
  have hη := e.unitInv.naturality (e.unitInv.app A ⊗ₘ e.unitInv.app B)
  dsimp only [Functor.comp_map, Functor.id_map] at hη
  rw [inverse, ofCompIso_iso_hom, ofIso_iso_hom,
    show ∀ X Y : D', ((id D').iso X Y).hom = 𝟙 _ from fun _ _ ↦ rfl]
  simp only [Category.id_comp, Category.assoc, tensorHom_comp_tensorHom,
    Equivalence.unit_inverse_comp_assoc]
  erw [← hη]
  rw [← e.inverse.map_comp_assoc, Category.assoc, hτ, ← Category.assoc, tensorHom_comp_tensorHom]
  erw [Equivalence.counitInv_functor_comp, Equivalence.counitInv_functor_comp]
  erw [id_tensorHom_id, Category.id_comp]
  rfl

end Functor.TensorIso

namespace Adjunction

variable {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) (δ : L.TensorIso)

/-- The transposed tensor map `G A ⊗ G B ⟶ G (A ⊗ B)` precomposed with `x ⊗ y` for
`x : X ⟶ G A` and `y : Y ⟶ G B` is the transpose of `δ` followed by the transposes of `x`
and `y`. -/
@[reassoc]
lemma tensorHom_comp_tensorTranspose {X Y : C} {A B : D} (x : X ⟶ G.obj A) (y : Y ⟶ G.obj B) :
    (x ⊗ₘ y) ≫ adj.tensorTranspose δ A B =
      adj.homEquiv _ _ ((δ.iso X Y).hom ≫
        ((adj.homEquiv _ _).symm x ⊗ₘ (adj.homEquiv _ _).symm y)) := by
  apply (adj.homEquiv _ _).symm.injective
  rw [adj.homEquiv_naturality_left_symm, homEquiv_symm_tensorTranspose, Equiv.symm_apply_apply,
    δ.iso_hom_naturality_assoc, tensorHom_comp_tensorHom, homEquiv_counit, homEquiv_counit]

/-- The transposed tensor maps of the composite of `L ⊣ G` with an equivalence `e⁻¹ ⊣ e`,
for the tensor isomorphism of `L ⋙ e⁻¹` deduced from a tensor isomorphism `τ` of `e`, are the
transposed tensor maps of `G` followed by `τ⁻¹`. -/
lemma tensorTranspose_comp_symm_toAdjunction (e : D' ≌ D) (τ : e.functor.TensorIso)
    (A B : D') :
    (adj.comp e.symm.toAdjunction).tensorTranspose (δ.comp (Functor.TensorIso.inverse e τ)) A B =
      adj.tensorTranspose δ (e.functor.obj A) (e.functor.obj B) ≫ G.map (τ.iso A B).inv := by
  apply ((adj.comp e.symm.toAdjunction).homEquiv _ _).symm.injective
  rw [homEquiv_symm_tensorTranspose, homEquiv_counit, comp_counit_app, comp_counit_app,
    comp_counit_app]
  have h₁ := adj.homEquiv_symm_tensorTranspose δ (e.functor.obj A) (e.functor.obj B)
  rw [homEquiv_counit] at h₁
  simp only [Equivalence.symm_functor, Equivalence.symm_inverse, Equivalence.toAdjunction_counit,
    Equivalence.symm_counit, Functor.comp_map, Functor.comp_obj, Functor.TensorIso.comp_iso,
    Iso.trans_hom, Functor.mapIso_hom, Category.assoc, Functor.map_comp]
  rw [← tensorHom_comp_tensorHom, ← (Functor.TensorIso.inverse e τ).iso_hom_naturality_assoc,
    Functor.TensorIso.inverse_iso_hom_comp_tensorHom]
  simp only [← Functor.map_comp_assoc]
  congr 2
  rw [L.map_comp, Category.assoc, adj.counit_naturality, reassoc_of% h₁]

/-- Let `M`, `N` be objects of `D'` whose images under `e` are identified with `y₁ ≅ L s₁` and
`y₂ ≅ L s₂`, where the unit of `L ⊣ G` is invertible at `s₁` and `s₂`, so that
`G (e M) ≅ G y₁ ≅ G L s₁ ≅ s₁`, and similarly for `N`. Let `σ : s₁ ⊗ s₂ ⟶ s₁₂` and
`σ' : y₁ ⊗ y₂ ⟶ y₁₂` be compatible, through `δ` and an identification `L s₁₂ ≅ y₁₂`, the
unit being invertible at `s₁₂`. Then the transposed tensor map of `e ⋙ G` at `M` and `N`,
followed by `τ`, `y₁ ⊗ y₂ ⟶ y₁₂` and `G y₁₂ ≅ s₁₂`, is `σ`. -/
lemma tensorTranspose_comp_map_comp_eq (e : D' ≌ D) (τ : e.functor.TensorIso) {M N : D'}
    {s₁ s₂ s₁₂ : C} {y₁ y₂ y₁₂ : D} (u₁ : e.functor.obj M ≅ y₁) (u₂ : e.functor.obj N ≅ y₂)
    (v₁ : L.obj s₁ ≅ y₁) (v₂ : L.obj s₂ ≅ y₂) (v₁₂ : L.obj s₁₂ ≅ y₁₂)
    [IsIso (adj.unit.app s₁)] [IsIso (adj.unit.app s₂)] [IsIso (adj.unit.app s₁₂)]
    (σ : s₁ ⊗ s₂ ⟶ s₁₂) (σ' : y₁ ⊗ y₂ ⟶ y₁₂)
    (hσ : L.map σ ≫ v₁₂.hom = (δ.iso s₁ s₂).hom ≫ (v₁.hom ⊗ₘ v₂.hom) ≫ σ') :
    (adj.comp e.symm.toAdjunction).tensorTranspose (δ.comp (Functor.TensorIso.inverse e τ)) M N ≫
        G.map ((τ.iso M N).hom ≫ (u₁.hom ⊗ₘ u₂.hom) ≫ σ') ≫ G.map v₁₂.inv ≫
        inv (adj.unit.app s₁₂) =
      ((G.map u₁.hom ≫ G.map v₁.inv ≫ inv (adj.unit.app s₁)) ⊗ₘ
        (G.map u₂.hom ≫ G.map v₂.inv ≫ inv (adj.unit.app s₂))) ≫ σ := by
  rw [tensorTranspose_comp_symm_toAdjunction, Category.assoc, ← G.map_comp_assoc,
    Iso.inv_hom_id_assoc]
  have hw {s : C} {y : D} {X : D'} (u : e.functor.obj X ≅ y) (v : L.obj s ≅ y)
      [IsIso (adj.unit.app s)] :
      adj.homEquiv _ _ (v.hom ≫ u.inv) ≫ G.map u.hom ≫ G.map v.inv ≫ inv (adj.unit.app s) =
        𝟙 _ := by
    simp only [homEquiv_unit, Category.assoc, ← G.map_comp_assoc, Iso.inv_hom_id_assoc,
      Iso.hom_inv_id, G.map_id, Category.id_comp, IsIso.hom_inv_id]
  have : IsIso (adj.homEquiv _ _ (v₁.hom ≫ u₁.inv)) := by rw [homEquiv_unit]; infer_instance
  have : IsIso (adj.homEquiv _ _ (v₂.hom ≫ u₂.inv)) := by rw [homEquiv_unit]; infer_instance
  rw [← cancel_epi (adj.homEquiv _ _ (v₁.hom ≫ u₁.inv) ⊗ₘ adj.homEquiv _ _ (v₂.hom ≫ u₂.inv)),
    tensorHom_comp_tensorTranspose_assoc, tensorHom_comp_tensorHom_assoc, hw, hw,
    id_tensorHom_id, Category.id_comp,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply, ← G.map_comp_assoc, ← Category.assoc,
    ← homEquiv_naturality_right]
  have h : ((δ.iso s₁ s₂).hom ≫ ((v₁.hom ≫ u₁.inv) ⊗ₘ (v₂.hom ≫ u₂.inv))) ≫
      ((u₁.hom ⊗ₘ u₂.hom) ≫ σ') ≫ v₁₂.inv = L.map σ := by
    rw [← cancel_mono v₁₂.hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, tensorHom_comp_tensorHom_assoc,
      Iso.inv_hom_id, hσ]
  rw [h, homEquiv_unit]
  erw [adj.unit_naturality]
  rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id]

end Adjunction

end CategoryTheory
