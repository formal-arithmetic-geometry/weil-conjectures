/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Composition of twisted purity maps

Abstract form of the compatibility of smooth purity with composition. Let `F : D ⥤ C` be a
monoidal functor between braided categories compatible with the braidings (the pullback `f^*`).
A *twisted purity map* is a composite `γ = (M ◁ o) ≫ β ≫ θ : M ⊗ T ⟶ M' `, where `o : T ⟶ W` is an
orientation, `β` the braiding and `θ : W ⊗ M ⟶ M'` a tensor map.
`CategoryTheory.BraidedCategory.twistedMap_comp` shows that if the orientation of a composite is
the tensor product of the orientations, and the tensor maps are compatible with composition, then
the twisted purity map of the composite is the composite of the twisted purity maps.
-/

@[expose] public section

namespace CategoryTheory.BraidedCategory

open MonoidalCategory Functor.LaxMonoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [BraidedCategory C]
  [MonoidalCategory D] [BraidedCategory D] (F : D ⥤ C) [F.Monoidal]

omit [MonoidalCategory D] [BraidedCategory D] in
/-- The Yang–Baxter equation, with one of the braidings of a tensor product. -/
theorem whiskerLeft_braiding_comp_braiding_comp_associator (P W₂ W : C) :
    P ◁ (β_ W₂ W).hom ≫ (β_ P (W ⊗ W₂)).hom ≫ (α_ _ _ _).hom =
      (α_ _ _ _).inv ≫ (β_ P W₂).hom ▷ W ≫ (β_ (W₂ ⊗ P) W).hom := by
  rw [braiding_tensor_right_hom, braiding_tensor_left_hom]
  have := yang_baxter P W₂ W
  rw [← cancel_epi (α_ P W₂ W).hom]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [Iso.inv_hom_id, Category.comp_id, ← this, Iso.hom_inv_id_assoc]

/-- **Twisted purity maps of a composite.** Let `γ_h = (A ◁ oₕ) ≫ β ≫ θₕ`,
`γ_g = (K ◁ o_g) ≫ β ≫ θ_g` and `γ_f(V) = (F V ◁ o_f) ≫ β ≫ θ_f'`. Assume that `F` is compatible
with the braidings, that the orientation of the composite is
`oₕ = τ ≫ β ≫ (o_f ⊗ F o_g) ≫ θ_f ≫ ρ'` and that the tensor maps are compatible with
composition. Then `γ_h ≫ ρ` is `γ ▷ _ ≫ F K ◁ τ ≫ α⁻¹ ≫ μ ▷ _` followed by `F γ_g ▷ T_d` and
`γ_f(V)`. -/
theorem twistedMap_comp
    (hF : ∀ X Y : D, μ F X Y ≫ F.map (β_ X Y).hom = (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X)
    {A Tde Td Wf Wh Vh P Q : C} {K Te Wg V : D} (γ : A ⟶ F.obj K)
    (τ : Tde ⟶ F.obj Te ⊗ Td) (of : Td ⟶ Wf) (og : Te ⟶ Wg) (oh : Tde ⟶ Wh)
    (θf : Wf ⊗ F.obj Wg ⟶ P) (θf' : Wf ⊗ F.obj V ⟶ Q) (θg : Wg ⊗ K ⟶ V) (θh : Wh ⊗ A ⟶ Vh)
    (ρ : Vh ⟶ Q) (ρ' : P ⟶ Wh)
    (horient : oh = τ ≫ (β_ _ _).hom ≫ (of ⊗ₘ F.map og) ≫ θf ≫ ρ')
    (hcomp : (θf ≫ ρ') ▷ A ≫ θh ≫ ρ =
      (α_ _ _ _).hom ≫ Wf ◁ (F.obj Wg ◁ γ ≫ μ F Wg K ≫ F.map θg) ≫ θf') :
    A ◁ oh ≫ (β_ A Wh).hom ≫ θh ≫ ρ =
      γ ▷ Tde ≫ F.obj K ◁ τ ≫ (α_ _ _ _).inv ≫ μ F K Te ▷ Td ≫
        F.map (K ◁ og ≫ (β_ K Wg).hom ≫ θg) ▷ Td ≫ F.obj V ◁ of ≫ (β_ (F.obj V) Wf).hom ≫
          θf' := by
  subst horient
  -- move the orientation of the composite through the braiding
  have h1 : A ◁ (τ ≫ (β_ _ _).hom ≫ (of ⊗ₘ F.map og) ≫ θf ≫ ρ') ≫ (β_ A Wh).hom =
      (β_ A Tde).hom ≫ (τ ≫ (β_ _ _).hom ≫ (of ⊗ₘ F.map og)) ▷ A ≫ (θf ≫ ρ') ▷ A := by
    rw [braiding_naturality_right]
    simp only [comp_whiskerRight, Category.assoc]
  rw [reassoc_of% h1, hcomp]
  -- move `γ` to the front
  have h2 : (β_ A Tde).hom ≫ (τ ≫ (β_ _ _).hom ≫ (of ⊗ₘ F.map og)) ▷ A ≫ (α_ _ _ _).hom ≫
      Wf ◁ F.obj Wg ◁ γ = γ ▷ Tde ≫ F.obj K ◁ (τ ≫ (β_ _ _).hom ≫ (of ⊗ₘ F.map og)) ≫
        (β_ _ _).hom ≫ (α_ _ _ _).hom := by
    rw [← associator_naturality_right, ← whisker_exchange_assoc, ← braiding_naturality_left_assoc,
      ← braiding_naturality_right_assoc]
  simp only [whiskerLeft_comp, ← Category.assoc] at h2 ⊢
  rw [h2]
  simp only [Category.assoc]
  congr 2
  have e1 : μ F K Te ≫ F.map (K ◁ og ≫ (β_ K Wg).hom ≫ θg) =
      F.obj K ◁ F.map og ≫ (β_ _ _).hom ≫ μ F Wg K ≫ F.map θg := by
    rw [Functor.map_comp, Functor.map_comp, ← μ_natural_right_assoc, reassoc_of% (hF K Wg)]
  rw [← comp_whiskerRight_assoc, e1, comp_whiskerRight, comp_whiskerRight, comp_whiskerRight,
    Category.assoc, Category.assoc, Category.assoc, ← comp_whiskerRight_assoc (μ F Wg K),
    ← whisker_exchange_assoc, braiding_naturality_left_assoc, ← whiskerLeft_comp_assoc,
    ← braiding_naturality, whiskerLeft_comp_assoc,
    reassoc_of% (whiskerLeft_braiding_comp_braiding_comp_associator (F.obj K) (F.obj Wg) Wf),
    tensorHom_def, whiskerLeft_comp_assoc, associator_inv_naturality_right_assoc,
    associator_inv_naturality_middle_assoc, whisker_exchange_assoc, whiskerLeft_comp,
    Category.assoc]

end CategoryTheory.BraidedCategory
