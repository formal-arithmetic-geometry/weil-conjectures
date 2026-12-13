/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ExactDerivedAdjunctionSingleCounit
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareSingle

/-!
# Derived mates of exact squares on single complexes

Consider a square of exact functors between abelian categories
`Fv : C₁ ⥤ C₃`, `Fi : C₁ ⥤ C₂`, `Fi' : C₃ ⥤ C₄`, `Fw : C₂ ⥤ C₄` with an isomorphism
`e : Fv ⋙ Fi' ≅ Fi ⋙ Fw`, and exact right adjoints `Hi` of `Fi` and `Hi'` of `Fi'`.
The mate `Hi ⋙ Fv ⟶ Fw ⋙ Hi'` of `e` and the mate of the induced square on the unbounded
derived categories (for the derived adjunctions `D(Fi) ⊣ R Hi`, `D(Fi') ⊣ R Hi'`) agree on
complexes concentrated in degree zero, through the single-degree comparisons.

## Main statements

- `CategoryTheory.Adjunction.mateEquiv_mapDerivedCategory_app_singleFunctor`
-/

@[expose] public section

universe w₁ w₂ w₃ w₄ v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian

namespace CategoryTheory.Adjunction

attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {C₁ : Type u₁} {C₂ : Type u₂} {C₃ : Type u₃} {C₄ : Type u₄}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v₃} C₃] [Category.{v₄} C₄]
  [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
  [HasDerivedCategory.{w₁} C₁] [HasDerivedCategory.{w₂} C₂]
  [HasDerivedCategory.{w₃} C₃] [HasDerivedCategory.{w₄} C₄]

/-- The derived counit of an adjunction between exact functors on a complex concentrated in
degree zero, through the single-degree comparisons. -/
theorem mapDerivedCategoryRightDerivedAdjunction_counit_app_singleFunctor
    [HasKInjectiveResolutions C₁] [HasKInjectiveResolutions C₂]
    {Fi : C₁ ⥤ C₂} {Hi : C₂ ⥤ C₁} [Fi.Additive] [Hi.Additive]
    [PreservesFiniteLimits Fi] [PreservesFiniteColimits Fi]
    [PreservesFiniteLimits Hi] [PreservesFiniteColimits Hi]
    (adj : Fi ⊣ Hi) (M : C₂) :
    adj.mapDerivedCategoryRightDerivedAdjunction.counit.app
        ((DerivedCategory.singleFunctor C₂ 0).obj M) =
      Fi.mapDerivedCategory.map (Hi.singleFunctorCompRightDerivedFunctorIso.hom.app M) ≫
        (Fi.mapDerivedCategorySingleFunctor 0).hom.app (Hi.obj M) ≫
        (DerivedCategory.singleFunctor C₂ 0).map (adj.counit.app M) := by
  rw [← exact_derivedAdjunction_single_counit adj M, ← Functor.map_comp_assoc,
    Iso.hom_inv_id_app, Functor.map_id, Category.id_comp]

/-- The mate of an isomorphism `Fv ⋙ Fi' ≅ Fi ⋙ Fw` of composites of exact functors, for
adjunctions `Fi ⊣ Hi`, `Fi' ⊣ Hi'` with exact right adjoints, is compatible on complexes
concentrated in degree zero with the mate of the induced square of derived functors. -/
theorem mateEquiv_mapDerivedCategory_app_singleFunctor
    [HasKInjectiveResolutions C₁] [HasKInjectiveResolutions C₂]
    [HasKInjectiveResolutions C₃] [HasKInjectiveResolutions C₄]
    {Fv : C₁ ⥤ C₃} {Fi : C₁ ⥤ C₂} {Fi' : C₃ ⥤ C₄} {Fw : C₂ ⥤ C₄}
    {Hi : C₂ ⥤ C₁} {Hi' : C₄ ⥤ C₃}
    [Fv.Additive] [Fi.Additive] [Fi'.Additive] [Fw.Additive] [Hi.Additive] [Hi'.Additive]
    [PreservesFiniteLimits Fv] [PreservesFiniteColimits Fv]
    [PreservesFiniteLimits Fi] [PreservesFiniteColimits Fi]
    [PreservesFiniteLimits Fi'] [PreservesFiniteColimits Fi']
    [PreservesFiniteLimits Fw] [PreservesFiniteColimits Fw]
    [PreservesFiniteLimits Hi] [PreservesFiniteColimits Hi]
    [PreservesFiniteLimits Hi'] [PreservesFiniteColimits Hi']
    (adj : Fi ⊣ Hi) (adj' : Fi' ⊣ Hi') (e : Fv ⋙ Fi' ≅ Fi ⋙ Fw) (M : C₂) :
    (mateEquiv adj.mapDerivedCategoryRightDerivedAdjunction
        adj'.mapDerivedCategoryRightDerivedAdjunction
        (TwoSquare.mk _ _ _ _ (Functor.mapDerivedCategorySquareIso e).hom)).app
        ((DerivedCategory.singleFunctor C₂ 0).obj M) ≫
      Hi'.rightDerivedFunctor.map ((Fw.mapDerivedCategorySingleFunctor 0).hom.app M) ≫
      Hi'.singleFunctorCompRightDerivedFunctorIso.hom.app (Fw.obj M) =
    Fv.mapDerivedCategory.map (Hi.singleFunctorCompRightDerivedFunctorIso.hom.app M) ≫
      (Fv.mapDerivedCategorySingleFunctor 0).hom.app (Hi.obj M) ≫
      (DerivedCategory.singleFunctor C₃ 0).map
        ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).app M) := by
  rw [← cancel_mono (Hi'.singleFunctorCompRightDerivedFunctorIso.inv.app (Fw.obj M))]
  apply (adj'.mapDerivedCategoryRightDerivedAdjunction.homEquiv _ _).symm.injective
  simp only [Category.assoc, Iso.hom_inv_id_app, Functor.comp_obj, Category.comp_id,
    Adjunction.homEquiv_counit, Functor.map_comp]
  rw [exact_derivedAdjunction_single_counit, Adjunction.counit_naturality]
  rw [← Category.assoc, mateEquiv_counit, Category.assoc,
    mapDerivedCategoryRightDerivedAdjunction_counit_app_singleFunctor adj M]
  have hn := (Fi'.mapDerivedCategorySingleFunctor 0).hom.naturality
    ((mateEquiv adj adj' (TwoSquare.mk _ _ _ _ e.hom)).app M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [reassoc_of% hn, ← Functor.map_comp, mateEquiv_counit]
  have hsq := (Functor.mapDerivedCategorySquareIso e).hom.naturality
      (Hi.singleFunctorCompRightDerivedFunctorIso.hom.app M)
  have hσ := (Fw.mapDerivedCategorySingleFunctor 0).hom.naturality (adj.counit.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj] at hsq hσ
  simp only [TwoSquare.mk, Functor.map_comp, Category.assoc]
  rw [hσ, ← reassoc_of% hsq,
    reassoc_of% (Functor.mapDerivedCategorySquareIso_hom_app_singleFunctor e (Hi.obj M))]

end CategoryTheory.Adjunction
