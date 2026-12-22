/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryTensorSingle
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalStructure
public import WeilConjectures.CategoryTheory.Monoidal.DerivedSymmetric

/-!
# The tensor comparison of `D(F)`, the braiding and the shifts

Let `F : C ⥤ D` be an exact monoidal functor between braided abelian monoidal categories with
functorial flat resolutions, whose comonoidal structure is compatible with the braidings.

* `DerivedCategory.singleShiftTensorIso`: for a flat object `c`, the comparison
  `c[0]⟦n⟧ ⊗ᴸ N ≅ (D(- ⊗ c) N)⟦n⟧` (braiding, shift, and the identification of `- ⊗ᴸ c[0]` with
  `D(- ⊗ c)`).
* `CategoryTheory.Functor.mapDerivedCategory_map_braiding_hom_comp_tensorComparison`: the tensor
  comparison of `D(F)` is compatible with the derived braidings.
* `CategoryTheory.Functor.mapDerivedCategory_map_braiding_shift_tensorRightSingleFunctorIso`: for
  a flat object `c` with `F c` flat, `D(F)` carries `singleShiftTensorIso c` to
  `singleShiftTensorIso (F c)`, through the
  tensor comparison of `D(F)`, its commutation with the shift and with `single`, and the derived
  square of the monoidal structure `(- ⊗ c) ⋙ F ≅ F ⋙ (- ⊗ F c)`.
-/

@[expose] public section

universe u u₁ u₂

open CategoryTheory Abelian Limits MonoidalCategory

namespace DerivedCategory

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]

attribute [local instance] DerivedCategory.braidedCategory'

/-- For a flat object `c`, the comparison `c[0]⟦n⟧ ⊗ᴸ N ≅ (N ⊗ c)⟦n⟧` of the derived tensor
product with `c[0]⟦n⟧` with the shifted functor induced by `- ⊗ c`: the braiding, the commutation
of `N ⊗ᴸ -` with the shift and `DerivedCategory.tensorRightSingleFunctorIso`. -/
noncomputable def singleShiftTensorIso (c : C) (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    (N : DerivedCategory C) (n : ℤ) :
    ((singleFunctor C 0).obj c)⟦n⟧ ⊗ N ≅
      (((curriedTensor C).flip.obj c).mapDerivedCategory.obj N)⟦n⟧ :=
  β_ _ N ≪≫ (((curriedTensor _).obj N).commShiftIso n).app ((singleFunctor C 0).obj c) ≪≫
    (shiftFunctor _ n).mapIso ((tensorRightSingleFunctorIso c hc).app N)

lemma singleShiftTensorIso_hom (c : C) (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    (N : DerivedCategory C) (n : ℤ) :
    (singleShiftTensorIso c hc N n).hom = (β_ (((singleFunctor C 0).obj c)⟦n⟧) N).hom ≫
      (((curriedTensor _).obj N).commShiftIso n).hom.app ((singleFunctor C 0).obj c) ≫
      ((tensorRightSingleFunctorIso c hc).hom.app N)⟦n⟧' :=
  rfl


lemma singleShiftTensorIso_hom_eq {C : Type u₁} [Category.{u + 1} C] [Abelian C]
    [IsGrothendieckAbelian.{u + 1} C] [MonoidalCategory C] [MonoidalPreadditive C]
    [MonoidalClosed C] [SymmetricCategory C] [HasFunctorialFlatResolution C]
    (c : C) (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    (N : DerivedCategory C) (n : ℤ) :
    (singleShiftTensorIso c hc N n).hom = (β_ N (((singleFunctor C 0).obj c)⟦n⟧)).inv ≫
      (((curriedTensor _).obj N).commShiftIso n).hom.app ((singleFunctor C 0).obj c) ≫
      ((tensorRightSingleFunctorIso c hc).hom.app N)⟦n⟧' := by
  have hs : (β_ N (((singleFunctor C 0).obj c)⟦n⟧)).inv =
      (β_ (((singleFunctor C 0).obj c)⟦n⟧) N).hom := by
    rw [← cancel_epi (β_ N (((singleFunctor C 0).obj c)⟦n⟧)).hom, Iso.hom_inv_id]
    exact (braiding_hom_braiding_hom _ (fun _ _ ↦ SymmetricCategory.symmetry _ _) _ _).symm
  rw [hs]
  rfl

end DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesFlat] [F.IsLeftAdjoint] [F.Monoidal]

attribute [local instance] DerivedCategory.braidedCategory'

/-- The tensor comparison of `D(F)` is compatible with the derived braidings, provided the
comonoidal structure of `F` is. -/
theorem mapDerivedCategory_map_braiding_hom_comp_tensorComparison
    (hF : ∀ X Y : C, F.map (β_ X Y).hom ≫ OplaxMonoidal.δ F Y X =
      OplaxMonoidal.δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom) (K M : DerivedCategory C) :
    F.mapDerivedCategory.map (β_ K M).hom ≫ (F.mapDerivedCategoryTensorComparison.app M).app K =
      (F.mapDerivedCategoryTensorComparison.app K).app M ≫ (β_ _ _).hom := by
  have h := F.leftDerivedFunctor_map_braiding_hom_δ hF K M
  simp only [leftDerivedFunctorMonoidal_δ] at h
  rw [mapDerivedCategoryTensorComparison_app_app, mapDerivedCategoryTensorComparison_app_app,
    Category.assoc, Category.assoc]
  erw [F.leftDerivedFunctorIsoMapDerivedCategory.inv.naturality_assoc]
  rw [reassoc_of% h, BraidedCategory.braiding_naturality]

/-- **`D(F)` and the twist comparison with a flat object.** `D(F)` carries the composite of the
braiding `c[0]⟦n⟧ ⊗ᴸ N ≅ N ⊗ᴸ c[0]⟦n⟧`, the commutation of `N ⊗ᴸ -` with the shift and the
identification `N ⊗ᴸ c[0] ≅ D(- ⊗ c) N` to the same composite for `F c`, up to the tensor
comparison of `D(F)`, its commutations with the shift and with `single`, and the derived square of
`(- ⊗ c) ⋙ F ≅ F ⋙ (- ⊗ F c)`. -/
theorem mapDerivedCategory_map_braiding_shift_tensorRightSingleFunctorIso
    (hF : ∀ X Y : C, F.map (β_ X Y).hom ≫ OplaxMonoidal.δ F Y X =
      OplaxMonoidal.δ F X Y ≫ (β_ (F.obj X) (F.obj Y)).hom)
    (c : C) (hc : ObjectProperty.flat c) (hc' : ObjectProperty.flat (F.obj c))
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    [PreservesFiniteLimits (tensorRight (F.obj c))]
    [PreservesFiniteColimits (tensorRight (F.obj c))] (N : DerivedCategory C) (n : ℤ) :
    F.mapDerivedCategory.map (DerivedCategory.singleShiftTensorIso c hc N n).hom ≫
      (F.mapDerivedCategory.commShiftIso n).hom.app _ ≫
      ((mapDerivedCategorySquareIso (Monoidal.commTensorRight F c).symm).hom.app N)⟦n⟧' =
    (F.mapDerivedCategoryTensorComparison.app _).app N ≫
      (((F.mapDerivedCategory.commShiftIso n).hom.app _ ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app c)⟦n⟧') ▷ F.mapDerivedCategory.obj N) ≫
      (DerivedCategory.singleShiftTensorIso (F.obj c) hc' (F.mapDerivedCategory.obj N)
        n).hom := by
  rw [DerivedCategory.singleShiftTensorIso_hom, DerivedCategory.singleShiftTensorIso_hom]
  have h₄ := F.mapDerivedCategoryTensorComparison_app_app_singleFunctor c hc hc' N
  have h₃ := NatTrans.shift_app_comm (F.mapDerivedCategoryTensorComparisonApp N) n
    ((DerivedCategory.singleFunctor C 0).obj c)
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h₃
  have h₂ := F.mapDerivedCategory_map_braiding_hom_comp_tensorComparison hF
    (((DerivedCategory.singleFunctor C 0).obj c)⟦n⟧) N
  have hb := (((curriedTensor _).obj (F.mapDerivedCategory.obj N)).commShiftIso n).hom.naturality
    ((F.mapDerivedCategorySingleFunctor 0).hom.app c)
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
  erw [(F.mapDerivedCategory.commShiftIso n).hom.naturality_assoc]
  rw [Functor.comp_map, ← Functor.map_comp, ← h₄, Functor.map_comp, Functor.map_comp]
  erw [reassoc_of% h₃]
  dsimp only [Functor.comp_map, curriedTensor_obj_map] at hb ⊢
  erw [← reassoc_of% hb]
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [reassoc_of% h₂, ← BraidedCategory.braiding_naturality_left_assoc]

end CategoryTheory.Functor
