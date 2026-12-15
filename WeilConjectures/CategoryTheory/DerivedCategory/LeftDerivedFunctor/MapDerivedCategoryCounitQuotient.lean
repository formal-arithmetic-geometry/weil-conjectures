/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryCounit

/-!
# The counit of the left derived functor of an exact functor on a complex

For an exact functor `F` and a cochain complex `K`, the isomorphism `L F ≅ D(F)`
(`Functor.leftDerivedFunctorIsoMapDerivedCategory`) at the image of `K`, followed by the
factorization `D(F) ∘ Q ≅ Q ∘ C(F)` and the image of a morphism `φ : F K ⟶ K'` of complexes, is
the counit of `L F` at `K` followed by `φ`
(`Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_mapDerivedCategoryFactors_hom_app`),
and similarly for the factorization `D(F) ∘ Qh ≅ Qh ∘ K(F)`
(`Functor.mapDerivedCategory_map_comp_mapDerivedCategoryFactors_hom_app`).
The unit comparisons `Lg^* Λ ≅ Λ` of the derived pullbacks of étale and pro-étale sheaves are
defined by such composites, with `K = Λ[0]`.
-/

@[expose] public section

universe wC wD vC vD uC uD

open CategoryTheory Limits

namespace CategoryTheory.Functor

open MonoidalCategory

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D] [Abelian C] [Abelian D]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]

section Exact

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- On the image of a complex `K`, the factorization `D(F) ∘ Q ≅ Q ∘ C(F)` followed by a morphism
`φ : F K ⟶ K'` is the factorization `D(F) ∘ Qh ≅ Qh ∘ K(F)` followed by `φ`. -/
lemma mapDerivedCategory_map_comp_mapDerivedCategoryFactors_hom_app (K : CochainComplex C ℤ)
    {K' : CochainComplex D ℤ} (φ : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ K') :
    F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
      F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map φ ≫
      (DerivedCategory.quotientCompQhIso D).inv.app K' =
    F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient C (.up ℤ)).obj K) ≫
      DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app K ≫
        (HomotopyCategory.quotient D (.up ℤ)).map φ) := by
  rw [F.mapDerivedCategoryFactorsh_hom_app K]
  simp only [Category.assoc, Functor.map_comp]
  congr 2
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact (DerivedCategory.quotientCompQhIso D).inv.naturality φ

end Exact

variable [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- On the image of a complex `K`, the isomorphism `L F ≅ D(F)` followed by the factorization
`D(F) ∘ Q ≅ Q ∘ C(F)` and a morphism `φ : F K ⟶ K'` is the counit of `L F` followed by `φ`. -/
lemma leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_mapDerivedCategoryFactors_hom_app
    (K : CochainComplex C ℤ) {K' : CochainComplex D ℤ}
    (φ : (F.mapHomologicalComplex (.up ℤ)).obj K ⟶ K') :
    F.leftDerivedFunctorIsoMapDerivedCategory.hom.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj K)) ≫
      F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C).hom.app K) ≫
      F.mapDerivedCategoryFactors.hom.app K ≫ DerivedCategory.Q.map φ ≫
      (DerivedCategory.quotientCompQhIso D).inv.app K' =
    F.leftDerivedFunctorCounit.app ((HomotopyCategory.quotient C (.up ℤ)).obj K) ≫
      DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (.up ℤ)).hom.app K ≫
        (HomotopyCategory.quotient D (.up ℤ)).map φ) := by
  rw [← F.leftDerivedFunctorIsoMapDerivedCategory_hom_app_Qh, Category.assoc,
    F.mapDerivedCategory_map_comp_mapDerivedCategoryFactors_hom_app]

end CategoryTheory.Functor
