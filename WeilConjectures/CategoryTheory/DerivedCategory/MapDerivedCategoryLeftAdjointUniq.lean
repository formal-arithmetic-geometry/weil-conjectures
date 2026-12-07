/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.LeftAdjointUniqOfNatIso
public import WeilConjectures.CategoryTheory.DerivedCategory.AdjunctionTrace
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate

/-!
# Uniqueness of adjoints for the levelwise derived adjunctions

For adjunctions of exact functors between abelian categories, the levelwise derived
adjunctions `D(f) ⊣ D(g)` (`CategoryTheory.Adjunction.mapDerivedCategoryAdjunction`) are
compatible with the uniqueness of left adjoints
(`CategoryTheory.Adjunction.mapDerivedCategoryNatIso_leftAdjointUniq`), and with mutually
inverse adjunctions `f ⊣ g`, `g ⊣ f`
(`CategoryTheory.Adjunction.mapDerivedCategoryAdjunction_unit_comp_counit`).
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory Abelian

namespace CategoryTheory

namespace Functor

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] {F G : C ⥤ D} [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- The isomorphism induced on derived categories by an isomorphism `e` of exact functors is the
natural transformation induced by `e.hom`. -/
lemma mapDerivedCategoryNatIso_hom_eq_mapDerivedCategoryNatTrans (e : F ≅ G) :
    (mapDerivedCategoryNatIso e).hom = mapDerivedCategoryNatTrans e.hom := by
  refine Localization.natTrans_ext DerivedCategory.Q
    (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)) fun K ↦ ?_
  rw [← cancel_mono (G.mapDerivedCategoryFactors.hom.app K), mapDerivedCategoryNatIso_fac,
    mapDerivedCategoryNatTrans_fac]

end Functor

namespace Adjunction

section Uniq

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [HasDerivedCategory C] [HasDerivedCategory D]
  [HasKInjectiveResolutions D]
  {f f' : C ⥤ D} {g : D ⥤ C} [f.Additive] [f'.Additive] [g.Additive]
  [PreservesFiniteLimits f] [PreservesFiniteColimits f]
  [PreservesFiniteLimits f'] [PreservesFiniteColimits f']
  [PreservesFiniteLimits g] [PreservesFiniteColimits g]

/-- The isomorphism induced on derived categories by the isomorphism `f ≅ f'` of left adjoints of
`g` is the isomorphism `D(f) ≅ D(f')` of left adjoints of `D(g)`. -/
lemma mapDerivedCategoryNatIso_leftAdjointUniq (adj₁ : f ⊣ g) (adj₂ : f' ⊣ g) :
    Functor.mapDerivedCategoryNatIso (leftAdjointUniq adj₁ adj₂) =
      leftAdjointUniq adj₁.mapDerivedCategoryAdjunction adj₂.mapDerivedCategoryAdjunction := by
  symm
  apply leftAdjointUniq_eq_of_unit
  rw [mapDerivedCategoryAdjunction_unit_eq, mapDerivedCategoryAdjunction_unit_eq, assoc, assoc,
    ← Functor.mapDerivedCategoryNatIso_isoWhiskerRight,
    Functor.mapDerivedCategoryNatIso_hom_eq_mapDerivedCategoryNatTrans,
    ← Functor.mapDerivedCategoryNatTrans_comp_assoc, Functor.isoWhiskerRight_hom,
    unit_leftAdjointUniq_hom]

end Uniq

section Inverse

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [MonoidalCategory D] [MonoidalPreadditive D]
  [HasCountableCoproducts D]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ D), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ D), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ D] [HasExactColimitsOfShape ℤ D]
  [∀ (X : D), PreservesColimitsOfShape ℤ ((curriedTensor D).obj X)]
  [∀ (X : D), PreservesColimitsOfShape ℤ ((curriedTensor D).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  [HasKInjectiveResolutions C] [HasKInjectiveResolutions D]
  {f : C ⥤ D} {g : D ⥤ C} [f.Additive] [g.Additive]
  [PreservesFiniteLimits f] [PreservesFiniteColimits f]
  [PreservesFiniteLimits g] [PreservesFiniteColimits g]

/-- For adjunctions `f ⊣ g` and `g ⊣ f` of exact functors such that the counit of the first is
inverse to the unit of the second, the same holds for the levelwise derived adjunctions
`D(f) ⊣ D(g)` and `D(g) ⊣ D(f)`. -/
lemma mapDerivedCategoryAdjunction_unit_comp_counit (adj : f ⊣ g) (adj' : g ⊣ f)
    (h : adj'.unit ≫ adj.counit = 𝟙 _) :
    adj'.mapDerivedCategoryAdjunction.unit ≫ adj.mapDerivedCategoryAdjunction.counit = 𝟙 _ := by
  have hh (X : HomotopyCategory D (ComplexShape.up ℤ)) :
      (adj'.mapHomotopyCategory (ComplexShape.up ℤ)).unit.app X ≫
        (adj.mapHomotopyCategory (ComplexShape.up ℤ)).counit.app X = 𝟙 _ := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
    rw [mapHomotopyCategory_unit_app_quotient, mapHomotopyCategory_counit_app_quotient]
    erw [← (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map_comp]
    have hK : (adj'.mapHomologicalComplex (ComplexShape.up ℤ)).unit.app K ≫
        (adj.mapHomologicalComplex (ComplexShape.up ℤ)).counit.app K = 𝟙 K := by
      ext n
      simpa using NatTrans.congr_app h (K.X n)
    rw [hK]
    exact (HomotopyCategory.quotient D (ComplexShape.up ℤ)).map_id K
  refine Localization.natTrans_ext DerivedCategory.Qh
    (HomotopyCategory.quasiIso D (ComplexShape.up ℤ)) fun X ↦ ?_
  rw [NatTrans.comp_app, NatTrans.id_app, mapDerivedCategoryAdjunction_counit_app_Qh_obj,
    mapDerivedCategoryAdjunction_unit_app_Qh_obj_assoc, ← Functor.map_comp, hh]
  exact DerivedCategory.Qh.map_id X

end Inverse

end Adjunction

end CategoryTheory
