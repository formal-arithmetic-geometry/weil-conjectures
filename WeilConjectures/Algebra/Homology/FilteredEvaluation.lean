/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Homology.FilteredInternalHom
public import WeilConjectures.Algebra.Homology.FilteredTensor

/-!
# The filtered evaluation on the graded piece of weight zero

Let `(K, F)` be a filtered cochain complex, `ω` a complex filtered in weight zero and
`𝔻_F K = iHom_F(K, ω)` the filtered dual. The evaluation `K ⊗ 𝔻_F K ⟶ ω` is filtered for the
convolution filtration of `K ⊗ 𝔻_F K`, so it induces a map `gr⁰(K ⊗ 𝔻_F K) ⟶ ω`
(`CategoryTheory.DecreasingFiltration.grZeroEvaluation`).

## Main results

* `CategoryTheory.DecreasingFiltration.grTensorπ_comp_grZeroEvaluation`: for a filtration which
  splits in each cochain degree, the restriction of `gr⁰(K ⊗ 𝔻_F K) ⟶ ω` to the summand
  `grᵃK ⊗ gr⁻ᵃ 𝔻_F K` is, under `gr⁻ᵃ 𝔻_F K ≅ iHom(grᵃK, ω)`, the evaluation of `grᵃK`.
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory
open MonoidalClosed hiding assoc id_comp comp_id

universe v u

namespace CategoryTheory.DecreasingFiltration

open CochainComplex

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalClosed C]
  [MonoidalPreadditive C] [HasCountableProducts C] [HasCountableCoproducts C]
  [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  {K : CochainComplex C ℤ} (F : DecreasingFiltration K) (ω : CochainComplex C ℤ)

/-- The evaluation `K ⊗ 𝔻_F K ⟶ ω` kills `F¹(K ⊗ 𝔻_F K)`: it is a filtered map into `ω`
filtered in weight zero. -/
lemma arrow_tensor_one_comp_counit_eq_zero :
    ((F.tensor (F.internalHom (trivial ω))).F 1).arrow ≫ (tensorHomAdjunction K).counit.app ω =
      0 := by
  rw [tensor_F, tensorLevel, ← cancel_epi (factorThruImageSubobject _), comp_zero]
  erw [imageSubobject_arrow_comp_assoc]
  refine Sigma.hom_ext _ _ fun a ↦ ?_
  erw [Sigma.ι_comp_desc_assoc]
  rw [comp_zero]
  exact F.tensorHom_arrow_comp_counit_eq_zero ω (by omega)

/-- The evaluation `gr⁰(K ⊗ 𝔻_F K) ⟶ ω` induced by the filtered evaluation `K ⊗ 𝔻_F K ⟶ ω`. -/
noncomputable def grZeroEvaluation : (F.tensor (F.internalHom (trivial ω))).gr 0 ⟶ ω :=
  cokernel.desc _
    (((F.tensor (F.internalHom (trivial ω))).F 0).arrow ≫ (tensorHomAdjunction K).counit.app ω)
    (by erw [Subobject.ofLE_arrow_assoc]; exact F.arrow_tensor_one_comp_counit_eq_zero ω)

@[reassoc (attr := simp)]
lemma gradedπ_grZeroEvaluation :
    (F.tensor (F.internalHom (trivial ω))).gradedπ 0 ≫ F.grZeroEvaluation ω =
      ((F.tensor (F.internalHom (trivial ω))).F 0).arrow ≫
        (tensorHomAdjunction K).counit.app ω :=
  cokernel.π_desc _ _ _

omit [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [HasCountableProducts C]
  [HasCountableCoproducts C] [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
private lemma gradedπ_comp_eqToHom {N : CochainComplex C ℤ} (G : DecreasingFiltration N)
    {b b' : ℤ} (h : b = b') :
    G.gradedπ b ≫ eqToHom (congrArg G.gr h) = eqToHom (by rw [h]) ≫ G.gradedπ b' := by
  subst h
  simp

omit [MonoidalCategory C] [MonoidalClosed C] [MonoidalPreadditive C] [HasCountableProducts C]
  [HasCountableCoproducts C] [∀ (X₁ X₂ : GradedObject ℤ C), X₁.HasTensor X₂]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄] in
private lemma eqToHom_comp_arrow {N : CochainComplex C ℤ} (G : DecreasingFiltration N)
    {b b' : ℤ} (h : b = b') :
    eqToHom (by rw [h]) ≫ (G.F b').arrow = (G.F b).arrow := by
  subst h
  simp

variable [BraidedCategory C]

/-- **The filtered evaluation on the summands of `gr⁰`.** For a finite filtration of `K` which
splits in each cochain degree, the restriction of the evaluation `gr⁰(K ⊗ 𝔻_F K) ⟶ ω` to the
summand `grᵃK ⊗ gr⁻ᵃ 𝔻_F K` is, under `gr⁻ᵃ 𝔻_F K ≅ iHom(grᵃK, ω)`, the evaluation
`grᵃK ⊗ iHom(grᵃK, ω) ⟶ ω`. -/
theorem grTensorπ_comp_grZeroEvaluation (hF : ∀ a n, IsSplitEpi ((F.gradedπ a).f n))
    {cF dF : ℤ} (hcF : F.F cF = ⊤) (hdF : F.F (dF + 1) = ⊥) (a : ℤ) :
    F.grTensorπ (F.internalHom (trivial ω)) 0 a ≫ F.grZeroEvaluation ω =
      (F.gr a ◁ (eqToHom (congrArg (F.internalHom (trivial ω)).gr (zero_sub a)) ≫
        (F.grInternalHomTrivialIso ω hF hcF hdF a).hom)) ≫
        (tensorHomAdjunction (F.gr a)).counit.app ω := by
  let G := F.internalHom (trivial ω)
  have e : ((G.F (0 - a) : CochainComplex C ℤ)) = G.F (-a) := by rw [zero_sub]
  have h : (F.gradedπ a ⊗ₘ G.gradedπ (0 - a)) ≫
      (F.gr a ◁ (eqToHom (congrArg G.gr (zero_sub a)) ≫
        (F.grInternalHomTrivialIso ω hF hcF hdF a).hom)) =
      ((F.F a : CochainComplex C ℤ) ◁ eqToHom e) ≫
        (F.gradedπ a ⊗ₘ (G.gradedπ (-a) ≫ (F.grInternalHomTrivialIso ω hF hcF hdF a).hom)) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, comp_id, ← assoc,
      gradedπ_comp_eqToHom G (zero_sub a), ← id_tensorHom, tensorHom_comp_tensorHom, id_comp,
      assoc]
  have h' : ((F.F a : CochainComplex C ℤ) ◁ eqToHom e) ≫
      ((F.F a).arrow ⊗ₘ (G.F (-a)).arrow) = (F.F a).arrow ⊗ₘ (G.F (0 - a)).arrow := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, id_comp, eqToHom_comp_arrow G (zero_sub a)]
  have key : ((F.F a).arrow ⊗ₘ (G.F (0 - a)).arrow) ≫ (tensorHomAdjunction K).counit.app ω =
      (F.gradedπ a ⊗ₘ G.gradedπ (0 - a)) ≫
        (F.gr a ◁ (eqToHom (congrArg G.gr (zero_sub a)) ≫
          (F.grInternalHomTrivialIso ω hF hcF hdF a).hom)) ≫
        (tensorHomAdjunction (F.gr a)).counit.app ω := by
    exact ((h' =≫ _).symm.trans (assoc _ _ _)).trans
      ((_ ≫= (F.tensorHom_gradedπ_comp_counit ω hF hcF hdF a).symm).trans
        ((assoc _ _ _).symm.trans ((h.symm =≫ _).trans (assoc _ _ _))))
  have := epi_tensorHom_cochainComplex (F.gradedπ a) (G.gradedπ (0 - a))
  rw [← cancel_epi (F.gradedπ a ⊗ₘ G.gradedπ (0 - a)),
    gradedπ_tensorHom_gradedπ_comp_grTensorπ_assoc]
  erw [gradedπ_grZeroEvaluation, tensorLevelLift_arrow_assoc]
  exact key

end CategoryTheory.DecreasingFiltration
