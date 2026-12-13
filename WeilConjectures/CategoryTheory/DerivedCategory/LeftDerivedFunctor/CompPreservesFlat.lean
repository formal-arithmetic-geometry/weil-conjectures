/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Monoidal

/-!
# Left derived functors precomposed with an exact functor preserving flat objects

Let `F : C ⥤ D` be an exact functor between monoidal Grothendieck abelian categories with
functorial flat resolutions, which preserves flat objects and `ℤ`-indexed colimits, and let
`G : D ⥤ E` preserve quasi-isomorphisms between K-flat complexes. Then `D(F) ⋙ LG` is a left
derived functor of `F ⋙ G`
(`Functor.isLeftDerivedFunctor_mapDerivedCategory_comp_leftDerivedFunctor_of_preservesFlat`):
it is computed on the K-flat complexes whose image under `F` is K-flat, which form a left
derivability structure (`Functor.isLeftDerivabilityStructure_kFlatKFlatMap`). Unlike
`Functor.leftDerivedFunctorCompMapDerivedCategoryIso`, this does not need `F` to preserve K-flat
complexes.
-/

@[expose] public section

universe u u₁ u₂ u₃

open CategoryTheory Abelian Limits MonoidalCategory DerivedCategory

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D]
  {E : Type u₃} [Category.{u + 1} E] [Abelian E] [IsGrothendieckAbelian.{u + 1} E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ E) [G.Additive] [G.PreservesKFlatQuasiIso] {H : C ⥤ E} [H.Additive]
  (e : F ⋙ G ≅ H)

/-- The counit exhibiting `D(F) ⋙ LG` as a candidate left derived functor of
`H.mapHomotopyCategory ⋙ Qh`, for an exact functor `F` and an isomorphism `e : F ⋙ G ≅ H`: it is
assembled from the comparison `F.mapDerivedCategoryFactorsh`, the counit of `LG` and the
isomorphism `K(F) ⋙ K(G) ≅ K(H)` induced by `e`. -/
noncomputable def mapDerivedCategoryCompLeftDerivedFunctorCounit :
    Qh ⋙ (F.mapDerivedCategory ⋙ G.leftDerivedFunctor) ⟶
      H.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight F.mapDerivedCategoryFactorsh.hom G.leftDerivedFunctor ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ)) G.leftDerivedFunctorCounit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso e (ComplexShape.up ℤ)).hom Qh

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C] in
/-- The counit `mapDerivedCategoryCompLeftDerivedFunctorCounit` is an isomorphism on the
complexes whose image under `F` is K-flat. -/
lemma isIso_mapDerivedCategoryCompLeftDerivedFunctorCounit_app
    (X : HomotopyCategory C (.up ℤ)) (hX : F.kFlatMap X) :
    IsIso ((F.mapDerivedCategoryCompLeftDerivedFunctorCounit G e).app X) := by
  have := G.isIso_leftDerivedFunctorCounit_app_of_kFlat' _ hX
  simp only [mapDerivedCategoryCompLeftDerivedFunctorCounit, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
    Functor.associator_hom_app, Category.id_comp]
  infer_instance

variable [F.PreservesFlat] [PreservesColimitsOfShape ℤ F]

/-- **Left derived functors precomposed with an exact functor preserving flat objects**: for an
exact functor `F` preserving flat objects and `ℤ`-indexed colimits, `G` preserving K-flat
quasi-isomorphisms and `e : F ⋙ G ≅ H`, the functor `D(F) ⋙ LG` is a left derived functor of
`H`, with the counit `mapDerivedCategoryCompLeftDerivedFunctorCounit`. It is computed on the
K-flat complexes whose image under `F` is K-flat. -/
lemma isLeftDerivedFunctor_mapDerivedCategory_comp_leftDerivedFunctor_of_preservesFlat :
    (F.mapDerivedCategory ⋙ G.leftDerivedFunctor).IsLeftDerivedFunctor
      (F.mapDerivedCategoryCompLeftDerivedFunctorCounit G e)
      (HomotopyCategory.quasiIso C (.up ℤ)) := by
  have hα (X : F.kFlatKFlatMap.FullSubcategory) :
      IsIso ((F.mapDerivedCategoryCompLeftDerivedFunctorCounit G e).app
        ((HomotopyCategory.quasiIsoLocalizerMorphism F.kFlatKFlatMap).functor.obj X)) :=
    F.isIso_mapDerivedCategoryCompLeftDerivedFunctorCounit_app G e X.obj X.property.2
  have hD := LocalizerMorphism.Derives.of_isIso_app_functor_obj'
    (Φ := HomotopyCategory.quasiIsoLocalizerMorphism F.kFlatKFlatMap) _ hα
  exact hD.isLeftDerivedFunctor_of_isIso _ hα

end CategoryTheory.Functor
