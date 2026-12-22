/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlatTensor
public import WeilConjectures.CategoryTheory.Monoidal.TensorIso
public import WeilConjectures.PoincareDuality.Biduality.TensorTransposeComp

/-!
# Tensor comparisons on flat objects placed in degree zero, with identifications

For an exact strong monoidal functor `F` preserving flat objects, the tensor comparison of `D(F)`
on flat objects placed in degree zero is the comonoidal structure of `F` placed in degree zero
(`CategoryTheory.Functor.mapDerivedCategoryTensorComparison_singleFunctor`). This file records
variants of this statement adapted to rewriting: through morphisms to objects placed in degree
zero (`CategoryTheory.Functor.mapDerivedCategory_map_comp_singleFunctor_comp_eq`), and for the lax
structure of `F`
(`CategoryTheory.Functor.mapDerivedCategory_map_singleFunctorObjTensorIsoOfFlat_comp_map`).
It also records a form of `CategoryTheory.Adjunction.tensorTranspose_comp_map_comp_eq` followed by
compatible morphisms (`CategoryTheory.Adjunction.tensorTranspose_comp_map_comp_eq_comp`).
-/

@[expose] public section

universe u u₁ u₂

open CategoryTheory Abelian Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor

open _root_.DerivedCategory

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Let `k ≫ h : M ⊗ᴸ N ⟶ R[0]` be, through `f : M ⟶ P[0]` and `g : N ⟶ Q[0]`, the morphism
`a : P ⊗ Q ⟶ R` placed in degree zero, and let `a` be compatible with `σ : y₁ ⊗ y₂ ⟶ y₁₂`
through identifications `F P ≅ y₁`, `F Q ≅ y₂`, `F R ≅ y₁₂` and the comonoidal structure of the
exact strong monoidal functor `F`. Then the image of `k ≫ h` under `D(F)`, read through
`D(F)(R[0]) ≅ (F R)[0] ≅ y₁₂[0]`, is the tensor comparison of `D(F)` followed by `σ` placed in
degree zero, through the images of `f` and `g`. -/
theorem mapDerivedCategory_map_comp_singleFunctor_comp_eq [F.PreservesFlat] [F.IsLeftAdjoint]
    [F.Monoidal] {M N L : DerivedCategory C} {P Q R : C} (hP : ObjectProperty.flat P)
    (hQ : ObjectProperty.flat Q) {y₁ y₂ y₁₂ : D} (hy₂ : ObjectProperty.flat y₂)
    (f : M ⟶ (singleFunctor C 0).obj P) (g : N ⟶ (singleFunctor C 0).obj Q) (k : M ⊗ N ⟶ L)
    (h : L ⟶ (singleFunctor C 0).obj R) (a : P ⊗ Q ⟶ R)
    (hk : k ≫ h = (f ⊗ₘ g) ≫ (singleFunctorObjTensorIsoOfFlat P Q hQ).hom ≫
      (singleFunctor C 0).map a)
    (r₁ : F.obj P ≅ y₁) (r₂ : F.obj Q ≅ y₂) (r₁₂ : F.obj R ≅ y₁₂) (σ : y₁ ⊗ y₂ ⟶ y₁₂)
    (hσ : F.map a ≫ r₁₂.hom = OplaxMonoidal.δ F P Q ≫ (r₁.hom ⊗ₘ r₂.hom) ≫ σ) :
    F.mapDerivedCategory.map k ≫ F.mapDerivedCategory.map h ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app R ≫ (singleFunctor D 0).map r₁₂.hom =
      (F.mapDerivedCategoryTensorComparison.app M).app N ≫
        ((F.mapDerivedCategory.map f ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app P ≫
            (singleFunctor D 0).map r₁.hom) ⊗ₘ
          (F.mapDerivedCategory.map g ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app Q ≫
            (singleFunctor D 0).map r₂.hom)) ≫
        (singleFunctorObjTensorIsoOfFlat y₁ y₂ hy₂).hom ≫ (singleFunctor D 0).map σ := by
  let := F.mapDerivedCategoryOplaxMonoidal
  rw [← Functor.map_comp_assoc, hk, Functor.map_comp, Category.assoc,
    mapDerivedCategory_map_singleFunctorObjTensorIsoOfFlat_comp F hP hQ hy₂ r₁ r₂ r₁₂ a σ hσ]
  have hn : F.mapDerivedCategory.map (f ⊗ₘ g) ≫
      (F.mapDerivedCategoryTensorComparison.app _).app _ =
      (F.mapDerivedCategoryTensorComparison.app M).app N ≫
        (F.mapDerivedCategory.map f ⊗ₘ F.mapDerivedCategory.map g) :=
    (OplaxMonoidal.δ_natural F.mapDerivedCategory f g).symm
  rw [reassoc_of% hn, tensorHom_comp_tensorHom_assoc]


/-- `mapDerivedCategory_map_comp_singleFunctor_comp_eq`, for a tensor isomorphism of `D(F)` whose
components are the tensor comparisons of `D(F)`. -/
theorem mapDerivedCategory_map_comp_singleFunctor_comp_eq' [F.PreservesFlat] [F.IsLeftAdjoint]
    [F.Monoidal] (τ : F.mapDerivedCategory.TensorIso)
    (hτ : ∀ K M, (τ.iso K M).hom = (F.mapDerivedCategoryTensorComparison.app K).app M)
    {M N L : DerivedCategory C} {P Q R : C} (hP : ObjectProperty.flat P)
    (hQ : ObjectProperty.flat Q) {y₁ y₂ y₁₂ : D} (hy₂ : ObjectProperty.flat y₂)
    (f : M ⟶ (singleFunctor C 0).obj P) (g : N ⟶ (singleFunctor C 0).obj Q) (k : M ⊗ N ⟶ L)
    (h : L ⟶ (singleFunctor C 0).obj R) (a : P ⊗ Q ⟶ R)
    (hk : k ≫ h = (f ⊗ₘ g) ≫ (singleFunctorObjTensorIsoOfFlat P Q hQ).hom ≫
      (singleFunctor C 0).map a)
    (r₁ : F.obj P ≅ y₁) (r₂ : F.obj Q ≅ y₂) (r₁₂ : F.obj R ≅ y₁₂) (σ : y₁ ⊗ y₂ ⟶ y₁₂)
    (hσ : F.map a ≫ r₁₂.hom = OplaxMonoidal.δ F P Q ≫ (r₁.hom ⊗ₘ r₂.hom) ≫ σ) :
    F.mapDerivedCategory.map k ≫ F.mapDerivedCategory.map h ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app R ≫ (singleFunctor D 0).map r₁₂.hom =
      (τ.iso M N).hom ≫
        ((F.mapDerivedCategory.map f ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app P ≫
            (singleFunctor D 0).map r₁.hom) ⊗ₘ
          (F.mapDerivedCategory.map g ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app Q ≫
            (singleFunctor D 0).map r₂.hom)) ≫
        (singleFunctorObjTensorIsoOfFlat y₁ y₂ hy₂).hom ≫ (singleFunctor D 0).map σ := by
  rw [hτ]
  exact F.mapDerivedCategory_map_comp_singleFunctor_comp_eq hP hQ hy₂ f g k h a hk r₁ r₂ r₁₂ σ hσ


/-- For an exact strong monoidal functor `F` preserving flat objects, `D(F)` of a morphism
`a : P ⊗ Q ⟶ R` placed in degree zero, precomposed with `P[0] ⊗ᴸ Q[0] ≅ (P ⊗ Q)[0]`, is the tensor
comparison of `D(F)` followed by `μ ≫ F a` placed in degree zero. -/
theorem mapDerivedCategory_map_singleFunctorObjTensorIsoOfFlat_comp_map [F.PreservesFlat]
    [F.IsLeftAdjoint] [F.Monoidal] {P Q R : C} (hP : ObjectProperty.flat P)
    (hQ : ObjectProperty.flat Q) (hFQ : ObjectProperty.flat (F.obj Q)) (a : P ⊗ Q ⟶ R) :
    F.mapDerivedCategory.map ((singleFunctorObjTensorIsoOfFlat P Q hQ).hom ≫
        (singleFunctor C 0).map a) ≫ (F.mapDerivedCategorySingleFunctor 0).hom.app R =
      (F.mapDerivedCategoryTensorComparison.app _).app _ ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app P ⊗ₘ
          (F.mapDerivedCategorySingleFunctor 0).hom.app Q) ≫
        (singleFunctorObjTensorIsoOfFlat (F.obj P) (F.obj Q) hFQ).hom ≫
        (singleFunctor D 0).map (LaxMonoidal.μ F P Q ≫ F.map a) := by
  have h := F.mapDerivedCategory_map_singleFunctorObjTensorIsoOfFlat_comp hP hQ hFQ
    (Iso.refl _) (Iso.refl _) (Iso.refl _) a (LaxMonoidal.μ F P Q ≫ F.map a)
    (by simp)
  simpa using h


/-- `mapDerivedCategory_map_singleFunctorObjTensorIsoOfFlat_comp_map`, for a tensor isomorphism
of `D(F)` whose components are the tensor comparisons, the identifications `D(F)(A[0]) ≅ (F A)[0]`
written as isomorphisms. -/
theorem mapDerivedCategory_map_singleFunctorObjTensorIsoOfFlat_comp_map' [F.PreservesFlat]
    [F.IsLeftAdjoint] [F.Monoidal] (τ : F.mapDerivedCategory.TensorIso)
    (hτ : ∀ K M, (τ.iso K M).hom = (F.mapDerivedCategoryTensorComparison.app K).app M)
    {P Q R : C} (hP : ObjectProperty.flat P)
    (hQ : ObjectProperty.flat Q) (hFQ : ObjectProperty.flat (F.obj Q)) (a : P ⊗ Q ⟶ R) :
    F.mapDerivedCategory.map ((singleFunctorObjTensorIsoOfFlat P Q hQ).hom ≫
        (singleFunctor C 0).map a) ≫ ((F.mapDerivedCategorySingleFunctor 0).app R).hom =
      (τ.iso _ _).hom ≫
        (((F.mapDerivedCategorySingleFunctor 0).app P).hom ⊗ₘ
          ((F.mapDerivedCategorySingleFunctor 0).app Q).hom) ≫
        ((singleFunctorObjTensorIsoOfFlat (F.obj P) (F.obj Q) hFQ).hom ≫
        (singleFunctor D 0).map (LaxMonoidal.μ F P Q ≫ F.map a)) := by
  rw [hτ]
  exact F.mapDerivedCategory_map_singleFunctorObjTensorIsoOfFlat_comp_map hP hQ hFQ a

end CategoryTheory.Functor

namespace CategoryTheory.Adjunction

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] [MonoidalCategory C]
  [MonoidalCategory D] [MonoidalCategory D']
  {L : C ⥤ D} {G : D ⥤ C} (adj : L ⊣ G) (δ : L.TensorIso)

/-- `tensorTranspose_comp_map_comp_eq`, followed by a compatible family of morphisms out of the
`sᵢ`. -/
lemma tensorTranspose_comp_map_comp_eq_comp (e : D' ≌ D) (τ : e.functor.TensorIso) {M N : D'}
    {s₁ s₂ s₁₂ : C} {y₁ y₂ y₁₂ : D} (u₁ : e.functor.obj M ≅ y₁) (u₂ : e.functor.obj N ≅ y₂)
    (v₁ : L.obj s₁ ≅ y₁) (v₂ : L.obj s₂ ≅ y₂) (v₁₂ : L.obj s₁₂ ≅ y₁₂)
    [IsIso (adj.unit.app s₁)] [IsIso (adj.unit.app s₂)] [IsIso (adj.unit.app s₁₂)]
    (σ : s₁ ⊗ s₂ ⟶ s₁₂) (σ' : y₁ ⊗ y₂ ⟶ y₁₂)
    (hσ : L.map σ ≫ v₁₂.hom = (δ.iso s₁ s₂).hom ≫ (v₁.hom ⊗ₘ v₂.hom) ≫ σ')
    {t₁ t₂ t₁₂ : C} (w₁ : s₁ ⟶ t₁) (w₂ : s₂ ⟶ t₂) (w₁₂ : s₁₂ ⟶ t₁₂) (w : t₁ ⊗ t₂ ⟶ t₁₂)
    (hw : σ ≫ w₁₂ = (w₁ ⊗ₘ w₂) ≫ w) :
    (adj.comp e.symm.toAdjunction).tensorTranspose (δ.comp (Functor.TensorIso.inverse e τ)) M N ≫
        G.map ((τ.iso M N).hom ≫ (u₁.hom ⊗ₘ u₂.hom) ≫ σ') ≫
        (G.map v₁₂.inv ≫ inv (adj.unit.app s₁₂)) ≫ w₁₂ =
      ((G.map u₁.hom ≫ (G.map v₁.inv ≫ inv (adj.unit.app s₁)) ≫ w₁) ⊗ₘ
        (G.map u₂.hom ≫ (G.map v₂.inv ≫ inv (adj.unit.app s₂)) ≫ w₂)) ≫ w := by
  have h := adj.tensorTranspose_comp_map_comp_eq δ e τ u₁ u₂ v₁ v₂ v₁₂ σ σ' hσ
  simp only [Category.assoc] at h ⊢
  rw [reassoc_of% h, hw, ← tensorHom_comp_tensorHom_assoc]
  simp only [Category.assoc, tensorHom_comp_tensorHom_assoc]

end CategoryTheory.Adjunction
