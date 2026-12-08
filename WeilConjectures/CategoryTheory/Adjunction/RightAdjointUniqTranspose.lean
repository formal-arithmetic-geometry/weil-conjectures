/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Transposes of comparisons of right adjoints

For two adjunctions `adj₁ : F ⊣ G` and `adj₂ : F ⊣ G'` with the same left adjoint, a morphism
`f : X ⟶ G Y` followed by the comparison `G ≅ G'` of right adjoints
(`CategoryTheory.Adjunction.rightAdjointUniq`) is the transpose along `adj₂` of the transpose of
`f` along `adj₁` (`CategoryTheory.Adjunction.comp_rightAdjointUniq_hom_app`).

We use this to compute a composite of such comparisons arising from an exceptional inverse image
along an isomorphism and a composition isomorphism
(`CategoryTheory.Adjunction.unit_comp_rightAdjointUniq_ofNatIsoLeft_comp_eq_id`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category* C] [Category* D]

/-- A morphism into `G Y` followed by the comparison `G ≅ G'` of two right adjoints of `F` is the
transpose along `F ⊣ G'` of its transpose along `F ⊣ G`. -/
lemma comp_rightAdjointUniq_hom_app {F : C ⥤ D} {G G' : D ⥤ C} (adj₁ : F ⊣ G) (adj₂ : F ⊣ G')
    {X : C} {Y : D} (f : X ⟶ G.obj Y) :
    f ≫ (rightAdjointUniq adj₁ adj₂).hom.app Y =
      adj₂.homEquiv _ _ ((adj₁.homEquiv _ _).symm f) := by
  apply (adj₂.homEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, homEquiv_naturality_left_symm,
    homEquiv_symm_rightAdjointUniq_hom_app, homEquiv_counit]

/-- The unit of `𝟭 ⊣ 𝟭` transported along `z.symm : 𝟭 ≅ F`. -/
lemma id_ofNatIsoLeft_unit_app {F : C ⥤ C} (z : F ≅ 𝟭 C) (X : C) :
    (Adjunction.id.ofNatIsoLeft z.symm).unit.app X = z.inv.app X := by
  simp [Adjunction.ofNatIsoLeft]

/-- The transpose along `F ⊣ 𝟭` (transported from `𝟭 ⊣ 𝟭` along `z.symm : 𝟭 ≅ F`) of a
morphism `f : F X ⟶ Y` is `z⁻¹ ≫ f`. -/
lemma id_ofNatIsoLeft_homEquiv {F : C ⥤ C} (z : F ≅ 𝟭 C) {X Y : C} (f : F.obj X ⟶ Y) :
    (Adjunction.id.ofNatIsoLeft z.symm).homEquiv X Y f = z.inv.app X ≫ f := by
  rw [homEquiv_unit, id_ofNatIsoLeft_unit_app]
  rfl

/-- A morphism into `G Y` followed by the comparison `G ≅ 𝟭` of the right adjoints of `F ⊣ G`
and of `F ⊣ 𝟭` (transported from `𝟭 ⊣ 𝟭` along `z.symm : 𝟭 ≅ F`) is `z⁻¹` followed by its
transpose along `F ⊣ G`. -/
lemma comp_rightAdjointUniq_id_hom_app {F G : C ⥤ C} (adj : F ⊣ G) (z : F ≅ 𝟭 C) {X Y : C}
    (f : X ⟶ G.obj Y) :
    f ≫ (rightAdjointUniq adj (Adjunction.id.ofNatIsoLeft z.symm)).hom.app Y =
      z.inv.app X ≫ F.map f ≫ adj.counit.app Y := by
  rw [comp_rightAdjointUniq_hom_app, id_ofNatIsoLeft_homEquiv, homEquiv_counit]

section Composite

variable {F₁ F₁' : C ⥤ D} {G₁ H : D ⥤ C} {F₂ : D ⥤ C} {G₂ : C ⥤ D} {F₃ G₃ : C ⥤ C}
  (a₁ : F₁ ⊣ G₁) (b : F₁' ⊣ H) (a₂ : F₂ ⊣ G₂) (a₃ : F₃ ⊣ G₃) (c : F₁ ≅ F₁')
  (e : F₃ ≅ F₁ ⋙ F₂) (z : F₃ ≅ 𝟭 C)

/-- Let `F₁ ⊣ G₁`, `F₂ ⊣ G₂` and `F₃ ⊣ G₃` be adjunctions, `F₁' ⊣ H` an adjunction with
`c : F₁ ≅ F₁'`, `e : F₃ ≅ F₁ ⋙ F₂` and `z : F₃ ≅ 𝟭`. The identification
`H G₂ ≅ G₁ G₂ ≅ G₃ ≅ 𝟭` built from the comparisons of right adjoints has inverse the transpose
along `F₁' ⋙ F₂ ⊣ G₂ ⋙ H` of `F₂ F₁' ≅ F₂ F₁ ≅ F₃ ≅ 𝟭`. -/
lemma unit_comp_rightAdjointUniq_ofNatIsoLeft_comp_eq_id (K : C) :
    b.unit.app K ≫ H.map (a₂.unit.app (F₁'.obj K) ≫
        G₂.map (F₂.map (c.inv.app K) ≫ e.inv.app K ≫ z.hom.app K)) ≫
      (rightAdjointUniq (a₁.ofNatIsoLeft c) b).inv.app (G₂.obj K) ≫
      (rightAdjointUniq (a₃.ofNatIsoLeft e) (a₁.comp a₂)).inv.app K ≫
      (rightAdjointUniq a₃ (Adjunction.id.ofNatIsoLeft z.symm)).hom.app K = 𝟙 K := by
  set g := a₂.unit.app (F₁'.obj K) ≫ G₂.map (F₂.map (c.inv.app K) ≫ e.inv.app K ≫ z.hom.app K)
    with hg
  have h₁ : (b.unit.app K ≫ H.map g) ≫
      (rightAdjointUniq (a₁.ofNatIsoLeft c) b).inv.app (G₂.obj K) =
      a₁.unit.app K ≫ G₁.map (c.hom.app K ≫ g) := by
    rw [rightAdjointUniq_inv_app]
    refine (comp_rightAdjointUniq_hom_app b (a₁.ofNatIsoLeft c) (Y := G₂.obj K) _).trans ?_
    have hb : b.homEquiv K (G₂.obj K) g = b.unit.app K ≫ H.map g := b.homEquiv_unit _ _ g
    rw [← hb]
    erw [Equiv.symm_apply_apply]
    rw [homEquiv_unit]
    simp [Adjunction.ofNatIsoLeft]
  have h₂ : (a₂.homEquiv _ _).symm (c.hom.app K ≫ g) = e.inv.app K ≫ z.hom.app K := by
    rw [homEquiv_counit, hg]
    simp
  have h₃ : (a₁.unit.app K ≫ G₁.map (c.hom.app K ≫ g)) ≫
      (rightAdjointUniq (a₃.ofNatIsoLeft e) (a₁.comp a₂)).inv.app K =
      a₃.unit.app K ≫ G₃.map (z.hom.app K) := by
    rw [rightAdjointUniq_inv_app]
    refine (comp_rightAdjointUniq_hom_app (a₁.comp a₂) (a₃.ofNatIsoLeft e) (Y := K) _).trans ?_
    have ha : a₁.homEquiv K (G₂.obj K) (c.hom.app K ≫ g) =
        a₁.unit.app K ≫ G₁.map (c.hom.app K ≫ g) := a₁.homEquiv_unit _ _ _
    rw [comp_homEquiv, Equiv.symm_trans_apply, ← ha]
    erw [Equiv.symm_apply_apply]
    erw [h₂]
    rw [homEquiv_unit]
    simp [Adjunction.ofNatIsoLeft]
  have h₄ : (a₃.unit.app K ≫ G₃.map (z.hom.app K)) ≫
      (rightAdjointUniq a₃ (Adjunction.id.ofNatIsoLeft z.symm)).hom.app K = 𝟙 K := by
    refine (comp_rightAdjointUniq_id_hom_app _ _ _).trans ?_
    simp
  simp only [← Category.assoc] at h₁ h₃ h₄ ⊢
  rw [h₁, h₃, h₄]

/-- In the situation of `unit_comp_rightAdjointUniq_ofNatIsoLeft_comp_eq_id`, let moreover
`L₀ ⊣ R₀` be an adjunction with `z₀ : L₀ ≅ 𝟭`, `λ : H' ≅ 𝟭` and `α : H ⋙ L₀ ⟶ F₂ ⋙ H'`. If the
transpose of `F₂ F₁' ≅ 𝟭` is compatible with `α`, then the identification `H G₂ ≅ 𝟭` is the mate
of `α` followed by `R₀ λ` and `R₀ ≅ 𝟭`. -/
lemma rightAdjointUniq_ofNatIsoLeft_comp_eq_mateEquiv {L₀ R₀ H' : C ⥤ C} (a₀ : L₀ ⊣ R₀)
    (z₀ : L₀ ≅ 𝟭 C) (lam : H' ≅ 𝟭 C) (α : TwoSquare H F₂ L₀ H') (K : C)
    (h : b.unit.app K ≫ z₀.inv.app (H.obj (F₁'.obj K)) ≫ α.app (F₁'.obj K) ≫
      H'.map (F₂.map (c.inv.app K) ≫ e.inv.app K ≫ z.hom.app K) ≫ lam.hom.app K = 𝟙 K) :
    (rightAdjointUniq (a₁.ofNatIsoLeft c) b).inv.app (G₂.obj K) ≫
      (rightAdjointUniq (a₃.ofNatIsoLeft e) (a₁.comp a₂)).inv.app K ≫
      (rightAdjointUniq a₃ (Adjunction.id.ofNatIsoLeft z.symm)).hom.app K =
    (mateEquiv a₂ a₀ α).app K ≫ R₀.map (lam.hom.app K) ≫
      (rightAdjointUniq a₀ (Adjunction.id.ofNatIsoLeft z₀.symm)).hom.app K := by
  set ψ := F₂.map (c.inv.app K) ≫ e.inv.app K ≫ z.hom.app K with hψ
  set σ := b.unit.app K ≫ H.map (a₂.unit.app (F₁'.obj K) ≫ G₂.map ψ) with hσ
  have h₀ := unit_comp_rightAdjointUniq_ofNatIsoLeft_comp_eq_id a₁ b a₂ a₃ c e z K
  rw [← hψ, ← Category.assoc, ← hσ] at h₀
  have hσi : σ = inv ((rightAdjointUniq (a₁.ofNatIsoLeft c) b).inv.app (G₂.obj K) ≫
      (rightAdjointUniq (a₃.ofNatIsoLeft e) (a₁.comp a₂)).inv.app K ≫
      (rightAdjointUniq a₃ (Adjunction.id.ofNatIsoLeft z.symm)).hom.app K) :=
    IsIso.eq_inv_of_inv_hom_id h₀
  have : Epi σ := by
    rw [hσi]
    infer_instance
  apply (cancel_epi σ).1
  rw [h₀]
  symm
  rw [← Category.assoc, ← Category.assoc]
  refine (comp_rightAdjointUniq_id_hom_app a₀ z₀ (X := K) (Y := K) _).trans ?_
  have key {X Y : D} (f : X ⟶ Y) : H.map f ≫ z₀.inv.app (H.obj Y) ≫ α.app Y =
      z₀.inv.app (H.obj X) ≫ α.app X ≫ H'.map (F₂.map f) := by
    have h₁ := z₀.inv.naturality (H.map f)
    have h₂ := α.naturality f
    simp only [Functor.id_map, Functor.comp_map] at h₁ h₂
    rw [reassoc_of% h₁, h₂]
  have hm := mateEquiv_counit a₂ a₀ α K
  have hc := a₀.counit_naturality (lam.hom.app K)
  have hz := z₀.inv.naturality σ
  simp only [Functor.id_map] at hz
  simp only [Functor.map_comp, Category.assoc]
  erw [hc, reassoc_of% hm, ← reassoc_of% hz]
  rw [hσ, Category.assoc, Functor.map_comp, Category.assoc]
  erw [reassoc_of% (key (G₂.map ψ)), reassoc_of% (key (a₂.unit.app (F₁'.obj K)))]
  have hψ' : F₂.map (a₂.unit.app (F₁'.obj K) ≫ G₂.map ψ) ≫ a₂.counit.app K = ψ := by
    rw [Functor.map_comp, Category.assoc]
    erw [a₂.counit_naturality]
    erw [a₂.left_triangle_components_assoc]
  rw [Functor.map_comp, Category.assoc] at hψ'
  rw [← H'.map_comp_assoc, ← H'.map_comp_assoc, Category.assoc, hψ']
  exact h

/-- A variant of `CategoryTheory.Adjunction.rightAdjointUniq_ofNatIsoLeft_comp_eq_mateEquiv` for
the mate of the inverse of an isomorphism `E`, with the unit of `F₁' ⊣ H` given by `u`. -/
lemma rightAdjointUniq_ofNatIsoLeft_comp_eq_mateEquiv_inv {L₀ R₀ H' : C ⥤ C} (a₀ : L₀ ⊣ R₀)
    (z₀ : L₀ ≅ 𝟭 C) (lam : H' ≅ 𝟭 C) (E : F₂ ⋙ H' ⟶ H ⋙ L₀) [IsIso E] (K : C)
    (u : K ⟶ H.obj (F₁'.obj K)) [IsIso u] (hb : b.unit.app K = u)
    (hE : E.app (F₁'.obj K) = (H'.map (F₂.map (c.inv.app K) ≫ e.inv.app K ≫ z.hom.app K) ≫
      lam.hom.app K) ≫ (u ≫ z₀.inv.app _)) :
    (rightAdjointUniq (a₁.ofNatIsoLeft c) b).inv.app (G₂.obj K) ≫
      (rightAdjointUniq (a₃.ofNatIsoLeft e) (a₁.comp a₂)).inv.app K ≫
      (rightAdjointUniq a₃ (Adjunction.id.ofNatIsoLeft z.symm)).hom.app K =
    (mateEquiv a₂ a₀ (inv E)).app K ≫ R₀.map (lam.hom.app K) ≫
      (rightAdjointUniq a₀ (Adjunction.id.ofNatIsoLeft z₀.symm)).hom.app K := by
  refine rightAdjointUniq_ofNatIsoLeft_comp_eq_mateEquiv a₁ b a₂ a₃ c e z a₀ z₀ lam (inv E) K ?_
  rw [NatIso.isIso_inv_app, hb, ← Category.assoc]
  refine (hom_comp_eq_id _).2 ?_
  rw [IsIso.inv_comp_eq,
    IsIso.eq_comp_inv, hE]

end Composite

end CategoryTheory.Adjunction
