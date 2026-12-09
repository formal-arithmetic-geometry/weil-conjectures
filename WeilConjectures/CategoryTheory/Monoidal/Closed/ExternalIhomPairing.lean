/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Monoidal.Closed.ExternalHom
public import WeilConjectures.CategoryTheory.Monoidal.Closed.ExternalIhom

/-!
# The inverse of an external internal-hom isomorphism and the evaluation

For monoidal functors `P : C₁ ⥤ C` and `Q : C₂ ⥤ C` into a braided monoidal closed category, an
isomorphism `κ : P M ⊗ Q D ≅ RHom(Q N, B)` built from the unit identification, the external
internal-hom map and a map `a : P M ⊗ Q ω ⟶ B`, where `D = RHom(N, ω)`, is the transpose of the
pairing `Q N ⊗ (P M ⊗ Q D) ⟶ P M ⊗ Q (N ⊗ D) ⟶ P M ⊗ Q ω ⟶ B`
(`CategoryTheory.MonoidalClosed.whiskerLeft_inv_comp_pairing_heq_counit`).
-/

@[expose] public section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace CategoryTheory.MonoidalClosed

/-- The abstract form of `AlgebraicGeometry.Etale.whiskerLeft_kunnethVerdierIso_inv_comp_pairing`:
if `κ` is the composite of `M ≅ RHom(𝟙, M)`, the external Hom map, `RHom(𝟙 ⊠ N ≅ Q N, 1)` and
`RHom(1, a)`, then `κ⁻¹` followed by the pairing of `CategoryTheory.curry_eq_externalHomMap_comp`
is the evaluation.

The internal hom `H`, the tensor product `T`, the dual `D` of `N`, the evaluation `ev` and the
tensor–hom adjunction `adj` are variables, so that the lemma can be instantiated in the spelling
of the derived categories of étale sheaves without definitional unfolding. -/
lemma whiskerLeft_inv_comp_pairing_heq_counit {C₁ C₂ C : Type*} [Category C₁]
    [MonoidalCategory C₁] [MonoidalClosed C₁] [Category C₂] [MonoidalCategory C₂]
    [MonoidalClosed C₂] [Category C] [MonoidalCategory C]
    [hβ : BraidedCategory C] [MonoidalClosed C] (P : C₁ ⥤ C) (Q : C₂ ⥤ C) [P.Monoidal]
    [Q.LaxMonoidal] (H : Cᵒᵖ ⥤ C ⥤ C) (T : C ⥤ C ⥤ C) (hH : H = MonoidalClosed.internalHom)
    (hT : T = curriedTensor C) (M : C₁) (N ω D : C₂) (hD : D = (ihom N).obj ω)
    (ev : N ⊗ D ⟶ ω) (hev : HEq ev ((ihom.ev N).app ω)) {B : C}
    (a : P.obj M ⊗ Q.obj ω ⟶ B)
    (κ : P.obj M ⊗ Q.obj D ≅ (H.obj (Opposite.op (Q.obj N))).obj B)
    (adj : T.obj (Q.obj N) ⊣ H.obj (Opposite.op (Q.obj N)))
    (hadj : HEq adj (ihom.adjunction (Q.obj N)))
    (x₁ : P.obj M ⊗ Q.obj D ⟶ P.obj ((ihom (𝟙_ C₁)).obj M) ⊗ Q.obj D)
    (x₂ : P.obj ((ihom (𝟙_ C₁)).obj M) ⊗ Q.obj D ⟶
      (H.obj (Opposite.op (P.obj (𝟙_ C₁) ⊗ Q.obj N))).obj (P.obj M ⊗ Q.obj ω))
    (x₃ : (H.obj (Opposite.op (P.obj (𝟙_ C₁) ⊗ Q.obj N))).obj (P.obj M ⊗ Q.obj ω) ⟶
      (H.obj (Opposite.op (Q.obj N))).obj (P.obj M ⊗ Q.obj ω))
    (x₄ : (H.obj (Opposite.op (Q.obj N))).obj (P.obj M ⊗ Q.obj ω) ⟶
      (H.obj (Opposite.op (Q.obj N))).obj B)
    (hκ : κ.hom = x₁ ≫ x₂ ≫ x₃ ≫ x₄)
    (h₁ : HEq x₁ (P.map (MonoidalClosed.unitNatIso.hom.app M) ▷ Q.obj D))
    (h₂ : HEq x₂ (MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) M N ω))
    (h₃ : HEq x₃ ((H.map (CategoryTheory.unitExternalMap P Q N).op).app (P.obj M ⊗ Q.obj ω)))
    (h₄ : HEq x₄ ((ihom (Q.obj N)).map a)) :
    HEq (Q.obj N ◁ κ.inv ≫ (α_ _ _ _).inv ≫ (β_ (Q.obj N) (P.obj M)).hom ▷ Q.obj D ≫
      (α_ _ _ _).hom ≫ P.obj M ◁ μ Q N D ≫ P.obj M ◁ Q.map ev ≫ a) (adj.counit.app B) := by
  subst hH hT hD
  obtain rfl : ev = (ihom.ev N).app ω := eq_of_heq hev
  obtain rfl : adj = ihom.adjunction (Q.obj N) := eq_of_heq hadj
  obtain rfl : x₁ = P.map (MonoidalClosed.unitNatIso.hom.app M) ▷ _ := eq_of_heq h₁
  obtain rfl : x₂ = MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) M N ω := eq_of_heq h₂
  obtain rfl : x₃ = (MonoidalClosed.pre (CategoryTheory.unitExternalMap P Q N)).app _ :=
    (eq_of_heq h₃).trans rfl
  obtain rfl : x₄ = (ihom (Q.obj N)).map a := eq_of_heq h₄
  have h₂' : MonoidalClosed.externalIhomMap P Q (𝟙_ C₁) M N ω =
      CategoryTheory.externalHomMap P Q (𝟙_ C₁) M N ω := by
    rw [CategoryTheory.externalHomMap, CategoryTheory.externalHomPairing,
      MonoidalClosed.externalIhomMap, tensorHom_comp_tensorHom]
  have hc := CategoryTheory.curry_eq_externalHomMap_comp P Q M N ω a
  rw [← h₂'] at hc
  simp only [Category.assoc] at hc
  have hc' := hc.trans hκ.symm
  rw [MonoidalClosed.curry_eq_iff, MonoidalClosed.uncurry_eq] at hc'
  refine heq_of_eq ((congrArg (fun t ↦ Q.obj N ◁ κ.inv ≫ t) hc').trans ?_)
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rfl

end CategoryTheory.MonoidalClosed
