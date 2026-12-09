/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.ExternalProductMap
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass
import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierUnit
import WeilConjectures.Tactic.ExactByKernel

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

/-- The abstract form of `diagonalUpperStarExternalProductIso_hom_naturality`: for a functor `G`
and bifunctors `T₁`, `T₂` with a comparison `τ : G (T₁ A B) ≅ T₂ (G A) (G B)` natural in both
variables, the composite of `τ` with identifications `G A ≅ M`, `G B ≅ N` is natural. -/
private lemma map_comp_comparison_trans_hom_aux {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟]
    (G : 𝒞 ⥤ 𝒟) (T₁ : 𝒞 ⥤ 𝒞 ⥤ 𝒞) (T₂ : 𝒟 ⥤ 𝒟 ⥤ 𝒟)
    (τ : ∀ A B : 𝒞, G.obj ((T₁.obj A).obj B) ≅ (T₂.obj (G.obj A)).obj (G.obj B))
    (hτl : ∀ {A A' : 𝒞} (x : A ⟶ A') (B : 𝒞),
      G.map ((T₁.map x).app B) ≫ (τ A' B).hom = (τ A B).hom ≫ (T₂.map (G.map x)).app _)
    (hτr : ∀ (A : 𝒞) {B B' : 𝒞} (y : B ⟶ B'),
      G.map ((T₁.obj A).map y) ≫ (τ A B').hom = (τ A B).hom ≫ (T₂.obj _).map (G.map y))
    {A A' B B' : 𝒞} {M M' N N' : 𝒟} (x : A ⟶ A') (y : B ⟶ B') (f : M ⟶ M') (g : N ⟶ N')
    (eA : G.obj A ≅ M) (eA' : G.obj A' ≅ M') (eB : G.obj B ≅ N) (eB' : G.obj B' ≅ N')
    (hx : G.map x ≫ eA'.hom = eA.hom ≫ f) (hy : G.map y ≫ eB'.hom = eB.hom ≫ g) :
    G.map ((T₁.map x).app B ≫ (T₁.obj A').map y) ≫
        (τ A' B' ≪≫ (T₂.mapIso eA').app _ ≪≫ (T₂.obj M').mapIso eB').hom =
      (τ A B ≪≫ (T₂.mapIso eA).app _ ≪≫ (T₂.obj M).mapIso eB).hom ≫
        ((T₂.map f).app N ≫ (T₂.obj M').map g) := by
  simp only [Functor.map_comp, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% (hτr A' y), reassoc_of% (hτl x B)]
  have hx' : (T₂.map (G.map x)).app _ ≫ (T₂.map eA'.hom).app (G.obj B) =
      (T₂.map eA.hom).app _ ≫ (T₂.map f).app _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, hx, Functor.map_comp, NatTrans.comp_app]
  have hy' : (T₂.obj M').map (G.map y) ≫ (T₂.obj M').map eB'.hom =
      (T₂.obj M').map eB.hom ≫ (T₂.obj M').map g := by
    rw [← Functor.map_comp, hy, Functor.map_comp]
  rw [reassoc_of% ((T₂.map eA'.hom).naturality (G.map y)), reassoc_of% hx', hy',
    reassoc_of% ((T₂.map f).naturality eB.hom)]

omit [Finite Λ] in
/-- The identification `LΔ^* (M ⊠ N) ≅ M ⊗ N` is natural in `M` and `N`. -/
@[reassoc]
lemma diagonalUpperStarExternalProductIso_hom_naturality
    {M M' N N' : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
    (f : M ⟶ M') (g : N ⟶ N') :
    (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ])).map
        (externalProductMap (ModuleCat.{u + 1} Λ) a a f g) ≫
        (diagonalUpperStarExternalProductIso a M' N').hom =
      (diagonalUpperStarExternalProductIso a M N).hom ≫ (f ⊗ₘ g) := by
  have h₁ := ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal a)
    (pullback.fst a a) (𝟙 X) (by simp)).inv ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom).naturality f
  have h₂ := ((leftDerivedUpperStarComp (ModuleCat.{u + 1} Λ) (pullback.diagonal a)
    (pullback.snd a a) (𝟙 X) (by simp)).inv ≫
      (leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) X).hom).naturality g
  dsimp only [Functor.comp_map, Functor.id_map, NatTrans.comp_app] at h₁ h₂
  rw [MonoidalCategory.tensorHom_def]
  exact map_comp_comparison_trans_hom_aux (L((pullback.diagonal a)^*[ModuleCat.{u + 1} Λ]))
    (derivedTensor _ (pullback a a)) (derivedTensor _ X)
    (fun A B ↦ leftDerivedUpperStarTensorIso _ (pullback.diagonal a) A B)
    (fun x B ↦ leftDerivedUpperStarTensorIso_hom_naturality_left _ x B)
    (fun A _ _ y ↦ leftDerivedUpperStarTensorIso_hom_naturality_right _ A y)
    _ _ f g _ _ _ _ h₁ h₂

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

/-- The Verdier dual of a morphism `f` is `MonoidalClosed.pre f` at the dualizing complex. -/
lemma verdierDual_map_heq_pre
    {K₁ K₂ : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))} (f : K₁ ⟶ K₂) :
    HEq ((verdierDual Λ a).map f.op) ((MonoidalClosed.pre f).app (dualizingComplex Λ a)) := by
  exact_by_kernel HEq.refl ((verdierDual Λ a).map f.op)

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
    ← Adjunction.homEquiv_naturality_left, diagonalUpperStarExternalProductIso_hom_naturality_assoc,
    diagonalUpperStarExternalProductIso_hom_naturality_assoc]
  rw [tensorHom_id_comp_verdierDualEvaluation]

end Evaluation

end AlgebraicGeometry.Etale
