/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Transport of the counit along the mate of an inverse comparison

Let `L ⊣ R` and `L' ⊣ R'` be adjunctions and `e : L ⋙ T' ≅ T ⋙ L'` a comparison isomorphism of
the left adjoints (e.g. the change of coefficients for `Rf_!`). The right adjoint comparison
`ρ : R ⋙ T ⟶ T' ⋙ R'`, the mate of `e⁻¹`, carries `T'` of the counit of `L ⊣ R` to the counit of
`L' ⊣ R'` (`CategoryTheory.hom_app_comp_map_mateEquiv_app_comp_counit`):
`ε'_{T' N} ∘ L'(ρ_N) ∘ e_{R N} = T'(ε_N)`.
-/

@[expose] public section

namespace CategoryTheory

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {L : C ⥤ D} {R : D ⥤ C} {L' : C' ⥤ D'} {R' : D' ⥤ C'} {T : C ⥤ C'} {T' : D ⥤ D'}
  (adj : L ⊣ R) (adj' : L' ⊣ R')

/-- The comparison `L' T R ⟶ L' R' T'` given by the mate of the inverse of an isomorphism
`e : L ⋙ T' ≅ T ⋙ L'` carries `T'` of the counit of `L ⊣ R` to the counit of `L' ⊣ R'`:
`ε'_{T' N} ∘ L'(ρ_N) ∘ e_{R N} = T'(ε_N)`. -/
lemma hom_app_comp_map_mateEquiv_app_comp_counit (e : L ⋙ T' ≅ T ⋙ L') (N : D) :
    e.hom.app (R.obj N) ≫ L'.map ((mateEquiv adj adj' (.mk _ _ _ _ e.inv)).app N) ≫
        adj'.counit.app (T'.obj N) =
      T'.map (adj.counit.app N) := by
  rw [mateEquiv_counit]
  simp

/-- The form of `CategoryTheory.hom_app_comp_map_mateEquiv_app_comp_counit` for a comparison
`α : L ⋙ T' ⟶ T ⋙ L'` which is an isomorphism. -/
lemma app_comp_map_mateEquiv_inv_app_comp_counit (α : L ⋙ T' ⟶ T ⋙ L') [IsIso α] (N : D) :
    α.app (R.obj N) ≫ L'.map ((mateEquiv adj adj' (.mk _ _ _ _ (inv α))).app N) ≫
        adj'.counit.app (T'.obj N) =
      T'.map (adj.counit.app N) :=
  hom_app_comp_map_mateEquiv_app_comp_counit adj adj' (asIso α) N

section HComp

open TwoSquare


variable {A₁ B₁ A₂ B₂ A₃ B₃ : Type*} [Category* A₁] [Category* B₁] [Category* A₂] [Category* B₂]
  [Category* A₃] [Category* B₃] {G₁ : A₁ ⥤ A₂} {G₂ : A₂ ⥤ A₃} {L₁ : A₁ ⥤ B₁} {R₁ : B₁ ⥤ A₁}
  {L₂ : A₂ ⥤ B₂} {R₂ : B₂ ⥤ A₂} {L₃ : A₃ ⥤ B₃} {R₃ : B₃ ⥤ A₃} {H₁ : B₁ ⥤ B₂} {H₂ : B₂ ⥤ B₃}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃)

/-- The components of the mate of a horizontal composite of 2-squares: the right adjoint
comparison for the composite is `G₂` of the first one followed by the second one. -/
lemma mateEquiv_hComp_app (α : TwoSquare G₁ L₁ L₂ H₁) (β : TwoSquare G₂ L₂ L₃ H₂) (N : B₁) :
    (mateEquiv adj₁ adj₃ (α ≫ₕ β)).app N =
      G₂.map ((mateEquiv adj₁ adj₂ α).app N) ≫ (mateEquiv adj₂ adj₃ β).app (H₁.obj N) := by
  rw [mateEquiv_vcomp adj₁ adj₂ adj₃]
  simp [TwoSquare.vComp]

end HComp

end CategoryTheory
