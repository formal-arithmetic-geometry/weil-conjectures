/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import WeilConjectures.CategoryTheory.Adjunction.MateSymmCounit

/-!
# Mates under changes of horizontal functors and of left adjoints

* `CategoryTheory.Adjunction.eq_whisker_leftAdjointUniq_mateEquiv_symm`: a transformation of left
  adjoints with a prescribed transpose is an inverse mate, in the coordinates given by the unique
  comparisons with other left adjoints.
* `CategoryTheory.mateEquiv_app_of_eq_whisker`: mates commute with whiskering by isomorphisms of
  the horizontal functors.
-/

@[expose] public section

namespace CategoryTheory

/-- A transformation `c : G ⋙ T₂ ⟶ T₁ ⋙ H` between left adjoints whose transpose is a
right-adjoint square `ρ` is, in the coordinates given by the unique comparisons of `T₁`, `T₂`
with other left adjoints `E₁`, `E₂` (of right adjoints isomorphic to those of `T₁`, `T₂`), the
inverse mate of the square `β` corresponding to `ρ`. -/
theorem Adjunction.eq_whisker_leftAdjointUniq_mateEquiv_symm
    {A₁ B₁ A₂ B₂ : Type*} [Category A₁] [Category B₁] [Category A₂] [Category B₂]
    {T₁ E₁ : A₁ ⥤ B₁} {U₁ V₁ : B₁ ⥤ A₁} {T₂ E₂ : A₂ ⥤ B₂} {U₂ V₂ : B₂ ⥤ A₂}
    (s₁ : T₁ ⊣ U₁) (s₂ : T₂ ⊣ U₂) (a₁ : E₁ ⊣ V₁) (a₂ : E₂ ⊣ V₂) (e₁ : V₁ ≅ U₁) (e₂ : V₂ ≅ U₂)
    {G : A₁ ⥤ A₂} {H : B₁ ⥤ B₂} (β : V₁ ⋙ G ⟶ H ⋙ V₂) (ρ : U₁ ⋙ G ⟶ H ⋙ U₂)
    (hρ : Functor.whiskerRight e₁.hom G ≫ ρ = β ≫ Functor.whiskerLeft H e₂.hom)
    (c : G ⋙ T₂ ⟶ T₁ ⋙ H)
    (hc : ∀ P, s₂.homEquiv _ _ (c.app P) = G.map (s₁.unit.app P) ≫ ρ.app (T₁.obj P)) :
    c = Functor.whiskerLeft G (s₂.leftAdjointUniq (a₂.ofNatIsoRight e₂)).hom ≫
      (mateEquiv a₁ a₂).symm β ≫
        Functor.whiskerRight (s₁.leftAdjointUniq (a₁.ofNatIsoRight e₁)).inv H := by
  ext P
  apply (s₂.homEquiv _ _).injective
  rw [hc, NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app, Adjunction.ofNatIsoRight_unit_app]
  have hu : s₁.unit.app P = (a₁.ofNatIsoRight e₁).unit.app P ≫
      U₁.map ((s₁.leftAdjointUniq (a₁.ofNatIsoRight e₁)).inv.app P) := by
    rw [← Adjunction.unit_leftAdjointUniq_hom_app s₁ (a₁.ofNatIsoRight e₁), Category.assoc,
      ← U₁.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id]
    exact (Category.comp_id _).symm
  have hn := ρ.naturality ((s₁.leftAdjointUniq (a₁.ofNatIsoRight e₁)).inv.app P)
  have hρP := NatTrans.congr_app hρ (E₁.obj P)
  have hm := unit_mateEquiv_symm a₁ a₂ β P
  simp only [Functor.comp_obj, Functor.comp_map, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app] at hn hρP hm
  rw [hu, Adjunction.ofNatIsoRight_unit_app, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, hn, reassoc_of% hρP, reassoc_of% hm]
  simp

/-- Mates commute with whiskering by isomorphisms of the horizontal functors. -/
theorem mateEquiv_app_of_eq_whisker
    {C D C' D' : Type*} [Category C] [Category D] [Category C'] [Category D']
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : C' ⥤ D'} {R₂ : D' ⥤ C'}
    (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {G G' : C ⥤ C'} {H H' : D ⥤ D'}
    (sG : G ≅ G') (sH : H ≅ H') (α : G ⋙ L₂ ⟶ L₁ ⋙ H) (α' : G' ⋙ L₂ ⟶ L₁ ⋙ H')
    (hα : α = Functor.whiskerRight sG.hom L₂ ≫ α' ≫ Functor.whiskerLeft L₁ sH.inv) (K : D) :
    (mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ α)).app K =
      sG.hom.app (R₁.obj K) ≫ (mateEquiv adj₁ adj₂ (TwoSquare.mk _ _ _ _ α')).app K ≫
        R₂.map (sH.inv.app K) := by
  subst hα
  simp only [mateEquiv_apply, TwoSquare.mk, NatTrans.comp_app, Functor.comp_obj,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.comp_map, Functor.map_comp,
    Category.assoc]
  simp

end CategoryTheory
