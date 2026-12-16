/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.CoefficientChangeUnitDerived
public import WeilConjectures.WeilSheaf.SmoothPuritySingleFlatNaturality

/-!
# Squares of left derived functors on objects placed in degree zero

Let `F₁ ⋙ G₁` and `F₂ ⋙ G₂` be two composites of additive functors, and
`α : L(F₁) ⋙ L(G₁) ⟶ L(F₂) ⋙ L(G₂)` a natural transformation of the composites of their total
left derived functors induced, through the counits, by a natural transformation
`e : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂`. Then on an object `P` placed in degree zero, `α` is `e` placed in
degree zero, through the comparisons `L(F)(P[0]) ⟶ (F P)[0]`
(`CategoryTheory.Functor.puritySingleComparison`)
(`CategoryTheory.Functor.app_singleFunctor_comp_puritySingleComparison`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Functor

variable {C : Type*} {D₁ : Type*} {D₂ : Type*} {E : Type*} [Category C] [Category D₁]
  [Category D₂] [Category E] [Abelian C] [Abelian D₁] [Abelian D₂] [Abelian E]
  [MonoidalCategory C] [MonoidalPreadditive C] [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [MonoidalCategory D₁] [MonoidalPreadditive D₁] [HasCountableCoproducts D₁]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D₁), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₁), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₁), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ D₁] [HasExactColimitsOfShape ℤ D₁]
  [∀ (X : D₁), PreservesColimitsOfShape ℤ ((curriedTensor D₁).obj X)]
  [∀ (X : D₁), PreservesColimitsOfShape ℤ ((curriedTensor D₁).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution D₁]
  [MonoidalCategory D₂] [MonoidalPreadditive D₂] [HasCountableCoproducts D₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D₂), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₂), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D₂), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ D₂] [HasExactColimitsOfShape ℤ D₂]
  [∀ (X : D₂), PreservesColimitsOfShape ℤ ((curriedTensor D₂).obj X)]
  [∀ (X : D₂), PreservesColimitsOfShape ℤ ((curriedTensor D₂).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution D₂]
  [HasDerivedCategory C] [HasDerivedCategory D₁] [HasDerivedCategory D₂] [HasDerivedCategory E]
  (F₁ : C ⥤ D₁) (G₁ : D₁ ⥤ E) (F₂ : C ⥤ D₂) (G₂ : D₂ ⥤ E)
  [F₁.Additive] [G₁.Additive] [F₂.Additive] [G₂.Additive]
  [F₁.PreservesKFlatQuasiIso] [G₁.PreservesKFlatQuasiIso] [F₂.PreservesKFlatQuasiIso]
  [G₂.PreservesKFlatQuasiIso]

/-- The comparison `L(F)(P[0]) ⟶ (F P)[0]` is the counit of `L(F)` at `P[0]`, up to the
identifications of `P[0]` and `(F P)[0]` with images of complexes. -/
lemma puritySingleComparison_app_eq {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [F.PreservesKFlatQuasiIso] (P : C) :
    F.puritySingleComparison.app P =
      F.leftDerivedFunctor.map ((DerivedCategory.quotientCompQhIso C).inv.app
          ((HomologicalComplex.single C (.up ℤ) 0).obj P)) ≫
        F.leftDerivedFunctorCounit.app ((HomotopyCategory.quotient C (.up ℤ)).obj
          ((HomologicalComplex.single C (.up ℤ) 0).obj P)) ≫
        (DerivedCategory.quotientCompQhIso D).hom.app _ ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app P) := by
  simp [puritySingleComparison, DerivedCategory.singleFunctorIsoCompQ,
    Functor.mapHomotopyCategoryFactors_hom_app]
  rfl

/-- The counit of `L(G)` is natural in the maps of complexes, read through the identifications
`Qh(K) ≅ Q(K)`. -/
@[reassoc]
lemma map_quotientCompQhIso_comp_leftDerivedFunctorCounit (G : C ⥤ E) [G.Additive]
    [G.PreservesKFlatQuasiIso]
    {M N : CochainComplex C ℤ} (s : M ⟶ N) :
    G.leftDerivedFunctor.map ((DerivedCategory.quotientCompQhIso C).hom.app M ≫
        DerivedCategory.Q.map s ≫ (DerivedCategory.quotientCompQhIso C).inv.app N) ≫
        G.leftDerivedFunctorCounit.app ((HomotopyCategory.quotient C (.up ℤ)).obj N) ≫
        (DerivedCategory.quotientCompQhIso E).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj N) =
      G.leftDerivedFunctorCounit.app ((HomotopyCategory.quotient C (.up ℤ)).obj M) ≫
        (DerivedCategory.quotientCompQhIso E).hom.app ((G.mapHomologicalComplex (.up ℤ)).obj M) ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex (.up ℤ)).map s) := by
  have hq := DerivedCategory.quotientCompQhIso_hom_naturality (C := C) s
  have hq' := DerivedCategory.quotientCompQhIso_hom_naturality (C := E)
    ((G.mapHomologicalComplex (.up ℤ)).map s)
  have hc := G.leftDerivedFunctorCounit.naturality ((HomotopyCategory.quotient C (.up ℤ)).map s)
  have h : (DerivedCategory.quotientCompQhIso C).hom.app M ≫ DerivedCategory.Q.map s ≫
      (DerivedCategory.quotientCompQhIso C).inv.app N =
      DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map s) := by
    rw [← reassoc_of% hq, Iso.hom_inv_id_app]
    exact Category.comp_id _
  rw [h]
  erw [reassoc_of% hc]
  exact congrArg (_ ≫ ·) hq'

/-- **A square of left derived functors on an object placed in degree zero.** If
`α : L(F₁) ⋙ L(G₁) ⟶ L(F₂) ⋙ L(G₂)` is induced, through the counits, by
`e : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂`, then on `P[0]` it is `(e P)[0]`, through the comparisons
`L(F)(P[0]) ⟶ (F P)[0]` (`CategoryTheory.Functor.puritySingleComparison`). -/
lemma app_singleFunctor_comp_puritySingleComparison
    (α : F₁.leftDerivedFunctor ⋙ G₁.leftDerivedFunctor ⟶
      F₂.leftDerivedFunctor ⋙ G₂.leftDerivedFunctor) (e : F₁ ⋙ G₁ ⟶ F₂ ⋙ G₂)
    (hα : ∀ K, α.app (DerivedCategory.Qh.obj K) ≫
        G₂.leftDerivedFunctor.map (F₂.leftDerivedFunctorCounit.app K) ≫
          G₂.leftDerivedFunctorCounit.app ((F₂.mapHomotopyCategory _).obj K) =
      G₁.leftDerivedFunctor.map (F₁.leftDerivedFunctorCounit.app K) ≫
        G₁.leftDerivedFunctorCounit.app ((F₁.mapHomotopyCategory _).obj K) ≫
          DerivedCategory.Qh.map ((NatTrans.mapHomotopyCategorySquare e _).app K))
    (P : C) :
    α.app ((DerivedCategory.singleFunctor C 0).obj P) ≫
        G₂.leftDerivedFunctor.map (F₂.puritySingleComparison.app P) ≫
          G₂.puritySingleComparison.app (F₂.obj P) =
      G₁.leftDerivedFunctor.map (F₁.puritySingleComparison.app P) ≫
        G₁.puritySingleComparison.app (F₁.obj P) ≫
          (DerivedCategory.singleFunctor E 0).map (e.app P) := by
  set K := (HomologicalComplex.single C (.up ℤ) 0).obj P
  have hn := α.naturality ((DerivedCategory.quotientCompQhIso C).inv.app K)
  have hE := NatTrans.mapHomotopyCategorySquare_app_quotient_obj e (.up ℤ) K
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  have a₁ := map_quotientCompQhIso_comp_leftDerivedFunctorCounit (C := D₁) G₁
    ((HomologicalComplex.singleMapHomologicalComplex F₁ (.up ℤ) 0).hom.app P)
  have a₂ := map_quotientCompQhIso_comp_leftDerivedFunctorCounit (C := D₂) G₂
    ((HomologicalComplex.singleMapHomologicalComplex F₂ (.up ℤ) 0).hom.app P)
  have key : (NatTrans.mapHomologicalComplex e (.up ℤ)).app K ≫
      (G₂.mapHomologicalComplex (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F₂ (.up ℤ) 0).hom.app P) ≫
      (HomologicalComplex.singleMapHomologicalComplex G₂ (.up ℤ) 0).hom.app (F₂.obj P) =
      (G₁.mapHomologicalComplex (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F₁ (.up ℤ) 0).hom.app P) ≫
      (HomologicalComplex.singleMapHomologicalComplex G₁ (.up ℤ) 0).hom.app (F₁.obj P) ≫
      (HomologicalComplex.single E (.up ℤ) 0).map (e.app P) := by
    apply HomologicalComplex.to_single_hom_ext
    have := e.naturality (HomologicalComplex.singleObjXSelf (.up ℤ) 0 P).hom
    simp only [Functor.comp_map] at this
    simp [K, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self, reassoc_of% this]
  have key' := congrArg DerivedCategory.Q.map key
  simp only [Functor.map_comp] at key'
  rw [puritySingleComparison_app_eq, puritySingleComparison_app_eq, puritySingleComparison_app_eq,
    puritySingleComparison_app_eq]
  simp only [Functor.map_comp, Category.assoc] at a₁ a₂ ⊢
  erw [reassoc_of% a₁, reassoc_of% a₂, ← reassoc_of% hn, reassoc_of% (hα _), hE,
    DerivedCategory.quotientCompQhIso_hom_naturality_assoc, key']
  rfl

end CategoryTheory.Functor
