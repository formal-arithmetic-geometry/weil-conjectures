/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ExternalProductMap
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit
import WeilConjectures.TraceFormula.GrothendieckLefschetz.EvaluationPushforward

/-!
# Dinaturality of the evaluation kernel, finite coefficients

The evaluation kernel `e_K : K ⊠ 𝔻_X K ⟶ RΔ_* ω_X` (`AlgebraicGeometry.Etale.evaluationKernel`) is
dinatural in `K`: for `f : K₁ ⟶ K₂`, `e_{K₂} ∘ (f ⊠ 𝟙) = e_{K₁} ∘ (𝟙 ⊠ 𝔻 f)`
(`AlgebraicGeometry.Etale.externalProductMap_comp_evaluationKernel`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

section Evaluation

variable {X : Scheme.{u}} (a : X ⟶ Spec (.of Ω))

variable [HasCompactification a]

/-- The abstract form of `tensorHom_id_comp_verdierDualEvaluation`: the dinaturality of the
evaluation, with the duals, the evaluations and the dual map given as variables. -/
private lemma tensorHom_id_comp_ev_heq_aux {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]
    [MonoidalClosed 𝒞] {K₁ K₂ : 𝒞} (f : K₁ ⟶ K₂) (ω D₁ D₂ : 𝒞) (hD₁ : D₁ = (ihom K₁).obj ω)
    (hD₂ : D₂ = (ihom K₂).obj ω) (ev₁ : K₁ ⊗ D₁ ⟶ ω) (ev₂ : K₂ ⊗ D₂ ⟶ ω)
    (hev₁ : HEq ev₁ ((ihom.ev K₁).app ω)) (hev₂ : HEq ev₂ ((ihom.ev K₂).app ω)) (d : D₂ ⟶ D₁)
    (hd : HEq d ((MonoidalClosed.pre f).app ω)) :
    (f ⊗ₘ 𝟙 D₂) ≫ ev₂ = (𝟙 K₁ ⊗ₘ d) ≫ ev₁ := by
  subst hD₁ hD₂
  obtain rfl := eq_of_heq hev₁
  obtain rfl := eq_of_heq hev₂
  obtain rfl := eq_of_heq hd
  rw [MonoidalCategory.tensorHom_id, MonoidalCategory.id_tensorHom]
  exact (MonoidalClosed.id_tensor_pre_app_comp_ev f ω).symm

/-- The abstract form of `verdierDual_map_heq_pre`: for a functor `V = H(-, ω)` with `H` the
internal hom, `V f` is `MonoidalClosed.pre f` at `ω`. The functors are variables, so that the
lemma can be instantiated in the spelling of the derived categories of étale sheaves. -/
private lemma map_op_heq_pre_app_aux {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]
    [MonoidalClosed 𝒞] (H : 𝒞ᵒᵖ ⥤ 𝒞 ⥤ 𝒞) (hH : H = MonoidalClosed.internalHom) (ω : 𝒞)
    (V : 𝒞ᵒᵖ ⥤ 𝒞) (hV : V = H.flip.obj ω) {K₁ K₂ : 𝒞} (f : K₁ ⟶ K₂) :
    HEq (V.map f.op) ((MonoidalClosed.pre f).app ω) := by
  subst hV hH
  rfl

/-- The Verdier dual of a morphism `f` is `MonoidalClosed.pre f` at the dualizing complex. -/
lemma verdierDual_map_heq_pre
    {K₁ K₂ : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : K₁ ⟶ K₂) :
    HEq ((verdierDual Λ a).map f.op) ((MonoidalClosed.pre f).app (dualizingComplex Λ a)) :=
  map_op_heq_pre_app_aux RHom(X)[ModuleCat.{u + 1} Λ] (by rfl) _ (verdierDual Λ a) (by rfl) f

/-- The dinaturality of the evaluation `K ⊗ 𝔻 K ⟶ ω_X`: for `f : K₁ ⟶ K₂`,
`ev_{K₂} ∘ (f ⊗ 𝟙) = ev_{K₁} ∘ (𝟙 ⊗ 𝔻 f)`. -/
lemma tensorHom_id_comp_verdierDualEvaluation
    {K₁ K₂ : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : K₁ ⟶ K₂) :
    (f ⊗ₘ 𝟙 ((verdierDual Λ a).obj (op K₂))) ≫ verdierDualEvaluation Λ a K₂ =
      (𝟙 K₁ ⊗ₘ (verdierDual Λ a).map f.op) ≫ verdierDualEvaluation Λ a K₁ := by
  exact tensorHom_id_comp_ev_heq_aux f _ _ _ (verdierDual_obj_eq a K₁) (verdierDual_obj_eq a K₂)
    _ _ (verdierDualEvaluation_heq a K₁) (verdierDualEvaluation_heq a K₂) _
    (verdierDual_map_heq_pre a f)

/-- **Dinaturality of the evaluation kernel**: for `f : K₁ ⟶ K₂`,
`e_{K₂} ∘ (f ⊠ 𝟙) = e_{K₁} ∘ (𝟙 ⊠ 𝔻 f)` as morphisms `K₁ ⊠ 𝔻 K₂ ⟶ RΔ_* ω_X`. -/
lemma externalProductMap_comp_evaluationKernel
    {K₁ K₂ : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : K₁ ⟶ K₂) :
    externalProductMap (ModuleCat.{u + 1} Λ) a a f (𝟙 ((verdierDual Λ a).obj (op K₂))) ≫
        evaluationKernel a K₂ =
      externalProductMap (ModuleCat.{u + 1} Λ) a a (𝟙 K₁) ((verdierDual Λ a).map f.op) ≫
        evaluationKernel a K₁ := by
  rw [evaluationKernel, evaluationKernel, ← Adjunction.homEquiv_naturality_left,
    ← Adjunction.homEquiv_naturality_left, externalProductMap, externalProductMap,
    CohomologicalCorrespondence.diagonalUpperStarExternalProductIso_hom_naturality_assoc,
    CohomologicalCorrespondence.diagonalUpperStarExternalProductIso_hom_naturality_assoc]
  have h := tensorHom_id_comp_verdierDualEvaluation a f
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def, Category.assoc,
    Category.assoc] at h
  exact congrArg _ (congrArg (_ ≫ ·) h)

end Evaluation

end AlgebraicGeometry.Etale
