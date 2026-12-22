/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ComparisonCompatibleComp

/-!
# Components of a transported composite tensor isomorphism

`CategoryTheory.Adjunction.tensorIsoOfIso_tensorCompIso_hom_app_app` computes the components of
`tensorIsoOfIso (tensorCompIso m₁ m₂) (isoWhiskerRight ε M₂ ≪≫ κ)` through the tensor comparison of
`M₁'` obtained by transporting `m₁` along `ε : M₁ ≅ M₁'`.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory.Functor

variable {C₁ C₂ C₃ : Type*} [Category* C₁] [Category* C₂] [Category* C₃]
  {T₁ : C₁ ⥤ C₁ ⥤ C₁} {T₂ : C₂ ⥤ C₂ ⥤ C₂} {T₃ : C₃ ⥤ C₃ ⥤ C₃}

/-- The components of `tensorIsoOfIso (tensorCompIso m₁ m₂) (isoWhiskerRight ε M₂ ≪≫ κ)`, through
the tensor isomorphism `m₁'` of `M₁'` transported along `ε : M₁ ≅ M₁'`. -/
theorem tensorIsoOfIso_tensorCompIso_hom_app_app {M₁ M₁' : C₁ ⥤ C₂} {M₂ : C₂ ⥤ C₃}
    {M : C₁ ⥤ C₃}
    (m₁ : (postcompose₂.obj M₁).obj T₁ ≅ (((whiskeringLeft₂ C₂).obj M₁).obj M₁).obj T₂)
    (m₁' : (postcompose₂.obj M₁').obj T₁ ⟶ (((whiskeringLeft₂ C₂).obj M₁').obj M₁').obj T₂)
    (m₂ : (postcompose₂.obj M₂).obj T₂ ≅ (((whiskeringLeft₂ C₃).obj M₂).obj M₂).obj T₃)
    (ε : M₁ ≅ M₁') (κ : M₁' ⋙ M₂ ≅ M)
    (hm : ∀ a b, (m₁'.app a).app b = ε.inv.app ((T₁.obj a).obj b) ≫ (m₁.hom.app a).app b ≫
      (T₂.map (ε.hom.app a)).app (M₁.obj b) ≫ (T₂.obj (M₁'.obj a)).map (ε.hom.app b))
    (a b : C₁) :
    ((tensorIsoOfIso (tensorCompIso m₁ m₂) (isoWhiskerRight ε M₂ ≪≫ κ)).hom.app a).app b =
      κ.inv.app ((T₁.obj a).obj b) ≫ M₂.map ((m₁'.app a).app b) ≫
        (m₂.hom.app (M₁'.obj a)).app (M₁'.obj b) ≫
        (T₃.map (κ.hom.app a)).app (M₂.obj (M₁'.obj b)) ≫
        (T₃.obj (M.obj a)).map (κ.hom.app b) := by
  rw [hm, tensorIsoOfIso_hom_app_app, tensorCompIso_hom_app_app]
  have h₁ := (m₂.hom.app (M₁.obj a)).naturality (ε.hom.app b)
  have h₂ := NatTrans.congr_app (m₂.hom.naturality (ε.hom.app a)) (M₁'.obj b)
  dsimp at h₁ h₂ ⊢
  simp only [Functor.map_comp, Category.assoc, NatTrans.comp_app]
  have h₃ := (T₂.map (ε.hom.app a)).naturality (ε.hom.app b)
  have h₄ := (T₃.map (M₂.map (ε.hom.app a) ≫ κ.hom.app a)).naturality (M₂.map (ε.hom.app b))
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc] at h₄
  rw [← M₂.map_comp_assoc ((T₂.map (ε.hom.app a)).app (M₁.obj b)), ← h₃, M₂.map_comp_assoc,
    reassoc_of% h₂, reassoc_of% h₁,
    reassoc_of% h₄]

end CategoryTheory.Adjunction
