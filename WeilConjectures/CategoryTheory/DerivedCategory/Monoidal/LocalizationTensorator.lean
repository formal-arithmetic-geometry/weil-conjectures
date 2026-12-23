/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.FromJoel.Algebra.Homology.DerivedCategory.Monoidal

/-!
# The tensorator of the localization functor `Q`

The lax monoidal structure of `Q : CochainComplex C ℤ ⥤ DerivedCategory C` is transported from the
one of `Qh` along `quotientCompQhIso`; its tensorator is the one of `Qh`
(`DerivedCategory.μ_Q_eq_μ_Qh`), up to the components of `quotientCompQhIso`, which are
identities.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

universe w v u

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [Qh.HasDerivedMonoidalCategory (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]

/-- The tensorator of the localization functor `Q` is the one of `Qh`, through
`quotientCompQhIso`. The components of `quotientCompQhIso` are identities, but this is not visible
in the statement of a public declaration. -/
lemma μ_Q_eq_μ_Qh (K M : CochainComplex C ℤ) :
    Functor.LaxMonoidal.μ Q K M =
      ((quotientCompQhIso C).inv.app K ⊗ₘ (quotientCompQhIso C).inv.app M) ≫
        Functor.LaxMonoidal.μ Qh ((HomotopyCategory.quotient C (.up ℤ)).obj K)
          ((HomotopyCategory.quotient C (.up ℤ)).obj M) ≫
        (quotientCompQhIso C).hom.app (K ⊗ M) := by
  have h : Functor.LaxMonoidal.μ Q K M =
      ((quotientCompQhIso C).inv.app K ⊗ₘ (quotientCompQhIso C).inv.app M) ≫
        (Functor.LaxMonoidal.μ Qh ((HomotopyCategory.quotient C (.up ℤ)).obj K)
          ((HomotopyCategory.quotient C (.up ℤ)).obj M) ≫
        Qh.map (Functor.LaxMonoidal.μ (HomotopyCategory.quotient C (.up ℤ)) K M)) ≫
        (quotientCompQhIso C).hom.app (K ⊗ M) :=
    rfl
  rw [h]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

end DerivedCategory
