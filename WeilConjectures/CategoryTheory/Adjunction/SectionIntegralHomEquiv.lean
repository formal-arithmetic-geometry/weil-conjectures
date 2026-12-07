/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.SectionIntegral

/-!
# The integral of the adjoint of a section

For adjunctions `U ⊣ L`, `S ⊣ R` and an identification `I : S ≅ L`, the integral
(`CategoryTheory.Adjunction.sectionIntegral`) of the `U ⊣ L` adjoint of `w ≫ L d` is
`w ≫ I⁻¹ ≫ S d ≫ ε`, where `ε` is the counit of `S ⊣ R`
(`CategoryTheory.Adjunction.sectionIntegral_homEquiv_symm`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

variable {C₁ C₂ : Type*} [Category C₁] [Category C₂]

/-- The integral of the `U ⊣ L` adjoint of `w ≫ L d`, read through `U e₂ ≅ e₁`, is
`w ≫ I⁻¹ ≫ S d` followed by the counit of `S ⊣ R`. -/
lemma sectionIntegral_homEquiv_symm {U : C₂ ⥤ C₁} {L : C₁ ⥤ C₂} (a : U ⊣ L) {S : C₁ ⥤ C₂}
    {R : C₂ ⥤ C₁} (b : S ⊣ R) (I : S ≅ L) {e₂ : C₂} {e₁ : C₁} (ε : U.obj e₂ ≅ e₁) {X : C₁}
    {ω : C₂} (d : X ⟶ R.obj ω) (w : e₂ ⟶ L.obj X) :
    sectionIntegral a b I ε (ε.inv ≫ (a.homEquiv _ _).symm (w ≫ L.map d)) =
      w ≫ I.inv.app X ≫ S.map d ≫ b.counit.app ω := by
  rw [sectionIntegral, inv_app_comp_homEquiv_symm, ← Functor.map_comp_assoc, Iso.hom_inv_id_assoc,
    ← Category.assoc, ← homEquiv_unit, Equiv.apply_symm_apply, Category.assoc,
    I.inv.naturality_assoc]

end CategoryTheory.Adjunction
