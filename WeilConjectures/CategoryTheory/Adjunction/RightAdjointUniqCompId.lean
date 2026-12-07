/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The composition isomorphism of right adjoints with an identity

Let `Sₑ ⊣ Rₑ`, `Sᵢ ⊣ Rᵢ` and `S₁ ⊣ R₁` be adjunctions with `S₁ ≅ 𝟭` and a composition isomorphism
`Sₑ ≅ Sᵢ ⋙ S₁`, the abstract shape of `R(i ≫ 𝟙)_! ≅ Ri_! ⋙ R(𝟙)_!` and `R(𝟙)_! ≅ 𝟭` in a
six-functor formalism. If the composition isomorphism followed by `S₁ ≅ 𝟭` is an isomorphism
`c : Sₑ ≅ Sᵢ`, then the induced isomorphism `Rᵢ R₁ ≅ Rₑ` followed by the conjugate `Rₑ ≅ Rᵢ` of
`c` is `Rᵢ` applied to the induced isomorphism `R₁ ≅ 𝟭`
(`CategoryTheory.Adjunction.rightAdjointUniq_ofNatIsoLeft_comp_inv_app_comp`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D]

/-- Let `bₑ : Sₑ ⊣ Rₑ`, `bᵢ : Sᵢ ⊣ Rᵢ`, `b₁ : S₁ ⊣ R₁`, `comp : Sₑ ≅ Sᵢ ⋙ S₁` and `ι : S₁ ≅ 𝟭`
with `comp ≫ ι = c` for an isomorphism `c : Sₑ ≅ Sᵢ` whose conjugate is `cR : Rₑ ≅ Rᵢ`. Then
`Rᵢ R₁ ≅ Rₑ ≅ Rᵢ` is `Rᵢ` applied to `R₁ ≅ 𝟭`. -/
lemma rightAdjointUniq_ofNatIsoLeft_comp_inv_app_comp {Sₑ Sᵢ : D ⥤ C} {Rₑ Rᵢ : C ⥤ D}
    {S₁ R₁ : C ⥤ C} (bₑ : Sₑ ⊣ Rₑ) (bᵢ : Sᵢ ⊣ Rᵢ) (b₁ : S₁ ⊣ R₁) (comp : Sₑ ≅ Sᵢ ⋙ S₁)
    (ι : S₁ ≅ 𝟭 C) (c : Sₑ ≅ Sᵢ)
    (hc : ∀ K, comp.hom.app K ≫ ι.hom.app (Sᵢ.obj K) = c.hom.app K) (cR : Rₑ ≅ Rᵢ)
    (hcR : cR.hom = conjugateEquiv bₑ bᵢ c.inv) (ω : C) :
    (((bₑ.ofNatIsoLeft comp).rightAdjointUniq (bᵢ.comp b₁)).symm.app ω).hom ≫ cR.hom.app ω =
      Rᵢ.map ((b₁.rightAdjointUniq (Adjunction.id.ofNatIsoLeft ι.symm)).hom.app ω) := by
  apply (bᵢ.homEquiv _ _).symm.injective
  simp only [homEquiv_counit, Functor.map_comp, Category.assoc, hcR, conjugateEquiv_counit,
    Iso.app_hom, Iso.symm_hom]
  have hD := rightAdjointUniq_hom_app_counit (bₑ.ofNatIsoLeft comp) (bᵢ.comp b₁) ω
  have hι := rightAdjointUniq_hom_app_counit b₁ (Adjunction.id.ofNatIsoLeft ι.symm) ω
  simp only [ofNatIsoLeft_counit, comp_counit_app, Functor.comp_map, Iso.symm_inv, id_counit]
    at hD hι
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at hD
  have hc' : c.inv.app (Rₑ.obj ω) = ι.inv.app _ ≫ comp.inv.app _ := by
    rw [← cancel_epi (c.hom.app _), Iso.hom_inv_id_app, ← hc, Category.assoc,
      Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app]
  rw [hc', Category.assoc, ← hD, ← ι.inv.naturality_assoc, ← ι.inv.naturality_assoc, ← hι,
    ← ι.inv.naturality_assoc]
  simp

end CategoryTheory.Adjunction
