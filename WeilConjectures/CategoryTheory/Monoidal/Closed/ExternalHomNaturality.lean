/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Closed.ExternalHom
public import WeilConjectures.CategoryTheory.Monoidal.Closed.ExternalIhom

/-!
# Naturality of the Künneth–Verdier map in a monoidal closed category

Let `P : C₁ ⥤ C` be monoidal and `Q : C₂ ⥤ C` lax monoidal, with `C` braided monoidal closed.
For objects `M` of `C₁`, `N`, `ω` of `C₂` and a map `a : P M ⊗ Q ω ⟶ B`, the composite
```
P M ⊗ Q RHom(N, ω) ⟶ P RHom(𝟙, M) ⊗ Q RHom(N, ω) ⟶ RHom(P 𝟙 ⊗ Q N, P M ⊗ Q ω)
  ⟶ RHom(Q N, P M ⊗ Q ω) ⟶ RHom(Q N, B)
```
(the abstract Künneth–Verdier map, see `CategoryTheory.curry_eq_externalHomMap_comp`) is natural
in `M`, provided `a` is (`CategoryTheory.externalIhomMap_comp_naturality_left`), and in `N`,
contravariantly along `RHom(-, ω)` (`CategoryTheory.externalIhomMap_comp_naturality_right`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Functor.LaxMonoidal

namespace CategoryTheory

variable {C₁ C₂ C : Type*} [Category C₁] [MonoidalCategory C₁] [MonoidalClosed C₁]
  [Category C₂] [MonoidalCategory C₂] [MonoidalClosed C₂]
  [Category C] [MonoidalCategory C] [BraidedCategory C] [MonoidalClosed C]
  (P : C₁ ⥤ C) (Q : C₂ ⥤ C) [P.Monoidal] [Q.LaxMonoidal]

/-- The abstract Künneth–Verdier map is the transpose of the pairing
`Q N ⊗ (P M ⊗ Q RHom(N, ω)) ⟶ P M ⊗ (Q N ⊗ Q RHom(N, ω)) ⟶ P M ⊗ Q ω ⟶ B`. -/
lemma externalIhomMap_comp_eq_curry (M : C₁) (N ω : C₂) {B : C} (a : P.obj M ⊗ Q.obj ω ⟶ B) :
    P.map (unitNatIso.hom.app M) ▷ Q.obj ((ihom N).obj ω) ≫
        externalIhomMap P Q (𝟙_ C₁) M N ω ≫ (pre (unitExternalMap P Q N)).app _ ≫
          (ihom (Q.obj N)).map a =
      curry ((α_ _ _ _).inv ≫ (β_ (Q.obj N) (P.obj M)).hom ▷ _ ≫ (α_ _ _ _).hom ≫
        P.obj M ◁ μ Q N ((ihom N).obj ω) ≫ P.obj M ◁ Q.map ((ihom.ev N).app ω) ≫ a) := by
  have h : externalIhomMap P Q (𝟙_ C₁) M N ω = externalHomMap P Q (𝟙_ C₁) M N ω := by
    rw [externalHomMap, externalHomPairing, externalIhomMap, tensorHom_comp_tensorHom]
  rw [h, curry_eq_externalHomMap_comp]
  simp only [Category.assoc]

/-- The abstract Künneth–Verdier map is natural in `M`, provided `a` is. -/
lemma externalIhomMap_comp_naturality_left {M M' : C₁} (f : M ⟶ M') (N ω : C₂) {B B' : C}
    (a : P.obj M ⊗ Q.obj ω ⟶ B) (a' : P.obj M' ⊗ Q.obj ω ⟶ B') (g : B ⟶ B')
    (h : P.map f ▷ Q.obj ω ≫ a' = a ≫ g) :
    P.map f ▷ Q.obj ((ihom N).obj ω) ≫
        (P.map (unitNatIso.hom.app M') ▷ Q.obj ((ihom N).obj ω) ≫
          externalIhomMap P Q (𝟙_ C₁) M' N ω ≫ (pre (unitExternalMap P Q N)).app _ ≫
            (ihom (Q.obj N)).map a') =
      (P.map (unitNatIso.hom.app M) ▷ Q.obj ((ihom N).obj ω) ≫
          externalIhomMap P Q (𝟙_ C₁) M N ω ≫ (pre (unitExternalMap P Q N)).app _ ≫
            (ihom (Q.obj N)).map a) ≫ (ihom (Q.obj N)).map g := by
  rw [externalIhomMap_comp_eq_curry, externalIhomMap_comp_eq_curry, ← curry_natural_left,
    ← curry_natural_right]
  congr 1
  dsimp only [Functor.id_obj]
  simp only [Category.assoc]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc,
    BraidedCategory.braiding_naturality_right, comp_whiskerRight_assoc,
    associator_naturality_left_assoc, ← whisker_exchange_assoc, ← whisker_exchange_assoc, h]

omit [MonoidalClosed C₁] [BraidedCategory C] [MonoidalClosed C] in
/-- The image under a lax monoidal functor of the dinaturality of the evaluation. -/
lemma whiskerLeft_map_pre_app_comp_μ_comp_map_ev (F : C₂ ⥤ C) [F.LaxMonoidal]
    {N N' : C₂} (g : N' ⟶ N) (ω : C₂) :
    F.obj N' ◁ F.map ((pre g).app ω) ≫ μ F N' ((ihom N').obj ω) ≫
        F.map ((ihom.ev N').app ω) =
      F.map g ▷ F.obj ((ihom N).obj ω) ≫ μ F N ((ihom N).obj ω) ≫
        F.map ((ihom.ev N).app ω) := by
  rw [μ_natural_right_assoc, μ_natural_left_assoc, ← F.map_comp, ← F.map_comp,
    id_tensor_pre_app_comp_ev]

/-- The abstract Künneth–Verdier map is natural in `N`, contravariantly along `RHom(-, ω)`. -/
lemma externalIhomMap_comp_naturality_right (M : C₁) {N N' : C₂} (g : N' ⟶ N) (ω : C₂) {B : C}
    (a : P.obj M ⊗ Q.obj ω ⟶ B) :
    P.obj M ◁ Q.map ((pre g).app ω) ≫
        (P.map (unitNatIso.hom.app M) ▷ Q.obj ((ihom N').obj ω) ≫
          externalIhomMap P Q (𝟙_ C₁) M N' ω ≫ (pre (unitExternalMap P Q N')).app _ ≫
            (ihom (Q.obj N')).map a) =
      (P.map (unitNatIso.hom.app M) ▷ Q.obj ((ihom N).obj ω) ≫
          externalIhomMap P Q (𝟙_ C₁) M N ω ≫ (pre (unitExternalMap P Q N)).app _ ≫
            (ihom (Q.obj N)).map a) ≫ (pre (Q.map g)).app B := by
  rw [externalIhomMap_comp_eq_curry, externalIhomMap_comp_eq_curry, ← curry_natural_left,
    curry_pre_app]
  congr 1
  dsimp only [Functor.id_obj]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, associator_inv_naturality_left_assoc,
    ← comp_whiskerRight_assoc, BraidedCategory.braiding_naturality_left,
    comp_whiskerRight_assoc, associator_naturality_middle_assoc]
  simp only [← whiskerLeft_comp_assoc,
    whiskerLeft_map_pre_app_comp_μ_comp_map_ev Q g ω]

end CategoryTheory
