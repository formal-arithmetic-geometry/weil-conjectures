/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategorySquareCounit
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryUnit

/-!
# Squares of left derived functors of exact functors and the unit comparisons

Let `G : C₁ ⥤ C₃`, `N : C₁ ⥤ C₂`, `N' : C₃ ⥤ C₄` and `P : C₂ ⥤ C₄` be exact functors between
monoidal Grothendieck abelian categories, with an isomorphism `e : G ⋙ N' ≅ N ⋙ P` compatible with
morphisms `G 𝟙 ⟶ 𝟙`, `N' 𝟙 ⟶ 𝟙`, `N 𝟙 ⟶ 𝟙` and `P 𝟙 ⟶ 𝟙`. Then the isomorphism
`L(G) ⋙ D(N') ≅ D(N) ⋙ L(P)` induced by `e` is compatible with any morphisms `L(G) 𝟙 ⟶ 𝟙`, … of
the derived categories computed from them through the counits and the comparisons
`D(N) ∘ Qh ≅ Qh ∘ K(N)`
(`CategoryTheory.Functor.leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_unit_comp`).

The morphisms of the derived categories are given with equations rather than as composites, so
that a concrete application compares the units `𝟙_` of the derived categories directly instead
of unfolding the monoidal structures.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Functor

variable
  {C₁ : Type*} [Category.{u + 1} C₁] [Abelian C₁] [IsGrothendieckAbelian.{u + 1} C₁]
  [MonoidalCategory C₁] [MonoidalPreadditive C₁] [MonoidalClosed C₁] [BraidedCategory C₁]
  [Abelian.HasFunctorialFlatResolution C₁]
  {C₂ : Type*} [Category.{u + 1} C₂] [Abelian C₂] [IsGrothendieckAbelian.{u + 1} C₂]
  [MonoidalCategory C₂] [MonoidalPreadditive C₂] [MonoidalClosed C₂] [BraidedCategory C₂]
  [Abelian.HasFunctorialFlatResolution C₂]
  {C₃ : Type*} [Category.{u + 1} C₃] [Abelian C₃] [IsGrothendieckAbelian.{u + 1} C₃]
  [MonoidalCategory C₃] [MonoidalPreadditive C₃] [MonoidalClosed C₃] [BraidedCategory C₃]
  [Abelian.HasFunctorialFlatResolution C₃]
  {C₄ : Type*} [Category.{u + 1} C₄] [Abelian C₄] [IsGrothendieckAbelian.{u + 1} C₄]
  [MonoidalCategory C₄] [MonoidalPreadditive C₄] [MonoidalClosed C₄] [BraidedCategory C₄]
  [Abelian.HasFunctorialFlatResolution C₄]
  {G : C₁ ⥤ C₃} {N : C₁ ⥤ C₂} {N' : C₃ ⥤ C₄} {P : C₂ ⥤ C₄}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
  [N'.Additive] [PreservesFiniteLimits N'] [PreservesFiniteColimits N']
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

/-- For exact functors with `e : G ⋙ N' ≅ N ⋙ P` compatible with morphisms `εG : G 𝟙 ⟶ 𝟙`,
`uX : N' 𝟙 ⟶ 𝟙`, `uY : N 𝟙 ⟶ 𝟙` and `εP : P 𝟙 ⟶ 𝟙`, the isomorphism
`L(G) ⋙ D(N') ≅ D(N) ⋙ L(P)` induced by `e` is compatible with morphisms of the derived
categories computed from them through the counits and the comparisons `D(N) ∘ Qh ≅ Qh ∘ K(N)`. -/
theorem leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_unit_comp (e : G ⋙ N' ≅ N ⋙ P)
    (εG : G.obj (𝟙_ C₁) ⟶ 𝟙_ C₃) (uX : N'.obj (𝟙_ C₃) ⟶ 𝟙_ C₄) (uY : N.obj (𝟙_ C₁) ⟶ 𝟙_ C₂)
    (εP : P.obj (𝟙_ C₂) ⟶ 𝟙_ C₄) (h : e.hom.app _ ≫ P.map uY ≫ εP = N'.map εG ≫ uX)
    {εG' : G.leftDerivedFunctor.obj (𝟙_ _) ⟶ 𝟙_ _} {uX' : N'.mapDerivedCategory.obj (𝟙_ _) ⟶ 𝟙_ _}
    {uY' : N.mapDerivedCategory.obj (𝟙_ _) ⟶ 𝟙_ _} {εP' : P.leftDerivedFunctor.obj (𝟙_ _) ⟶ 𝟙_ _}
    (hεG : εG' = G.leftDerivedFunctorCounit.app _ ≫
      DerivedCategory.Qh.map (mapHomotopyCategorySingleHom G εG))
    (huX : uX' = N'.mapDerivedCategoryFactorsh.hom.app _ ≫
      DerivedCategory.Qh.map (mapHomotopyCategorySingleHom N' uX))
    (huY : uY' = N.mapDerivedCategoryFactorsh.hom.app _ ≫
      DerivedCategory.Qh.map (mapHomotopyCategorySingleHom N uY))
    (hεP : εP' = P.leftDerivedFunctorCounit.app _ ≫
      DerivedCategory.Qh.map (mapHomotopyCategorySingleHom P εP)) :
    (isoWhiskerRight G.leftDerivedFunctorIsoMapDerivedCategory N'.mapDerivedCategory ≪≫
        G.mapDerivedCategoryCompIso N' ≪≫ mapDerivedCategoryNatIso e ≪≫
        (N.mapDerivedCategoryCompIso P).symm ≪≫
        isoWhiskerLeft N.mapDerivedCategory P.leftDerivedFunctorIsoMapDerivedCategory.symm).hom.app
        (𝟙_ _) ≫ P.leftDerivedFunctor.map uY' ≫ εP' =
      N'.mapDerivedCategory.map εG' ≫ uX' := by
  subst hεG huX huY hεP
  exact leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_singleHom e εG uX uY εP h

end CategoryTheory.Functor
