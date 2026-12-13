/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.SupportedExtClassPrincipal
public import WeilConjectures.SixFunctors.Etale.Derived.DerivedEtaleLowerShriekAdjunctionEq
public import WeilConjectures.CategoryTheory.DerivedSingleUnitExact
public import WeilConjectures.AlgebraicGeometry.ExactDerivedAdjunctionSingleCounit

/-!
# The open–closed triangle of a sheaf placed in degree zero

Let `j : U ⟶ X` be an open immersion and `i : Z ⟶ X` the complementary closed immersion. For a
sheaf `P` of `Λ`-modules on `X_ét`, the open–closed triangle
`j_! j^* P[0] ⟶ P[0] ⟶ Ri_* i^* P[0] ⟶ (j_! j^* P[0])[1]` is the triangle of the open–closed
short exact sequence `0 → j_! j^* P → P → i_* i^* P → 0`
(`AlgebraicGeometry.Etale.openClosedTriangle_single_mem_distTriang`).

## Main statements

- `AlgebraicGeometry.Etale.openClosedTriangle_single_mem_distTriang`
- `AlgebraicGeometry.Etale.supportedDerivedUnit_eq_mapDerived_unit_comp`
-/

@[expose] public section

universe u

open CategoryTheory Limits Pretriangulated

open scoped CategoryTheory.Functor

namespace CategoryTheory.Adjunction

section Single

open MonoidalCategory Abelian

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

/-- The counit of the levelwise derived adjunction `D(f) ⊣ D(g)` of an adjunction of exact
functors, on a complex concentrated in degree zero, is the image of the counit of `f ⊣ g`
through the single-degree comparisons. -/
theorem mapDerivedCategoryAdjunction_counit_app_singleFunctor {f : C ⥤ D} {g : D ⥤ C}
    (adj : f ⊣ g) [f.Additive] [g.Additive]
    [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [PreservesFiniteLimits g] [PreservesFiniteColimits g] (X : D) :
    adj.mapDerivedCategoryAdjunction.counit.app ((DerivedCategory.singleFunctor D 0).obj X) =
      f.mapDerivedCategory.map ((g.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
        (f.mapDerivedCategorySingleFunctor 0).hom.app (g.obj X) ≫
        (DerivedCategory.singleFunctor D 0).map (adj.counit.app X) := by
  have hg : (g.mapDerivedCategorySingleFunctor 0).hom.app X =
      g.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single D (.up ℤ) 0).obj X) ≫
        DerivedCategory.Q.map ((g.mapCochainComplexSingleFunctor 0).hom.app X) := by
    rw [← g.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app,
      Iso.hom_inv_id_app_assoc]
  have hf : (f.mapDerivedCategorySingleFunctor 0).hom.app (g.obj X) =
      f.mapDerivedCategoryFactors.hom.app
          ((HomologicalComplex.single C (.up ℤ) 0).obj (g.obj X)) ≫
        DerivedCategory.Q.map ((f.mapCochainComplexSingleFunctor 0).hom.app (g.obj X)) := by
    rw [← f.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app,
      Iso.hom_inv_id_app_assoc]
  have hn := f.mapDerivedCategoryFactors.hom.naturality
    ((g.mapCochainComplexSingleFunctor 0).hom.app X)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  rw [adj.mapDerivedCategoryAdjunction_eq_localization]
  erw [Adjunction.localization_counit_app]
  rw [hg, hf]
  simp only [Functor.map_comp, Category.assoc]
  erw [reassoc_of% hn]
  dsimp only [CatCommSq.iso, Iso.symm_inv]
  congr 2
  erw [← Functor.map_comp, ← Functor.map_comp]
  congr 1
  ext n
  by_cases h0 : n = 0
  · subst h0
    simp [Functor.mapCochainComplexSingleFunctor, CochainComplex.singleFunctor,
      CochainComplex.singleFunctors, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self, mapHomologicalComplex_counit_app_f]
  · exact (HomologicalComplex.isZero_single_obj_X _ _ _ _ h0).eq_of_tgt _ _

end Single

section SingleRight

open Abelian

variable {A : Type*} {B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  [HasKInjectiveResolutions A] [HasKInjectiveResolutions B]

/-- The unit of the derived adjunction `D(T) ⊣ R H` of an adjunction of exact functors, on a
complex concentrated in degree zero, is the image of the unit of `T ⊣ H` through the
single-degree comparisons. -/
@[reassoc]
theorem mapDerivedCategoryRightDerivedAdjunction_unit_app_singleFunctor {T : A ⥤ B} {H : B ⥤ A}
    [T.Additive] [H.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (adj : T ⊣ H) (X : A) :
    adj.mapDerivedCategoryRightDerivedAdjunction.unit.app
        ((DerivedCategory.singleFunctor A 0).obj X) ≫
      H.rightDerivedFunctor.map ((T.mapDerivedCategorySingleFunctor 0).hom.app X) ≫
      H.singleFunctorCompRightDerivedFunctorIso.hom.app (T.obj X) =
    (DerivedCategory.singleFunctor A 0).map (adj.unit.app X) := by
  have h := exact_derivedAdjunction_single_homEquiv adj X (T.obj X) (𝟙 _)
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Functor.map_id, Functor.map_id] at h
  erw [Category.comp_id, Category.comp_id] at h
  rwa [Category.assoc] at h

end SingleRight

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ]

section Triangle

variable {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j] [IsClosedImmersion i]

/-- The first object `j_! j^* P[0]` of the open–closed triangle of a sheaf `P` placed in degree
zero is `(j_! j^* P)[0]`. -/
noncomputable def openClosedSingleIso₁ (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (D((j)_!open[ModuleCat.{u + 1} Λ])).obj ((D((j)^*[ModuleCat.{u + 1} Λ])).obj
      ((DerivedCategory.singleFunctor _ 0).obj P)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((j)_!open[ModuleCat.{u + 1} Λ].obj ((j)^*[ModuleCat.{u + 1} Λ].obj P)) :=
  (D((j)_!open[ModuleCat.{u + 1} Λ])).mapIso
      (((j)^*[ModuleCat.{u + 1} Λ]).mapDerivedCategorySingleFunctor 0 |>.app P) ≪≫
    (((j)_!open[ModuleCat.{u + 1} Λ]).mapDerivedCategorySingleFunctor 0).app _

/-- The third object `Ri_* i^* P[0]` of the open–closed triangle of a sheaf `P` placed in degree
zero is `(i_* i^* P)[0]`. -/
noncomputable def openClosedSingleIso₃ (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (R((i)_*[ModuleCat.{u + 1} Λ])).obj ((D((i)^*[ModuleCat.{u + 1} Λ])).obj
      ((DerivedCategory.singleFunctor _ 0).obj P)) ≅
      (DerivedCategory.singleFunctor _ 0).obj
        ((i)_*[ModuleCat.{u + 1} Λ].obj ((i)^*[ModuleCat.{u + 1} Λ].obj P)) :=
  (R((i)_*[ModuleCat.{u + 1} Λ])).mapIso
      (((i)^*[ModuleCat.{u + 1} Λ]).mapDerivedCategorySingleFunctor 0 |>.app P) ≪≫
    ((lowerStar (ModuleCat.{u + 1} Λ) i).singleFunctorCompRightDerivedFunctorIso.app _)

theorem openClosedSingleIso₁_hom_comp_singleFunctor_map_counit
    (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (openClosedSingleIso₁ Λ j P).hom ≫ (DerivedCategory.singleFunctor _ 0).map
        ((openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app P) =
      (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        ((DerivedCategory.singleFunctor _ 0).obj P) := by
  rw [derivedOpenImmersionLowerShriekUpperStarAdjunction,
    Adjunction.mapDerivedCategoryAdjunction_counit_app_singleFunctor, openClosedSingleIso₁,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Iso.app_hom, Category.assoc]

theorem mapDerivedUpperStarLowerStarAdjunction_unit_app_single_comp_openClosedSingleIso₃_hom
    (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app
        ((DerivedCategory.singleFunctor _ 0).obj P) ≫ (openClosedSingleIso₃ Λ i P).hom =
      (DerivedCategory.singleFunctor _ 0).map
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app P) := by
  rw [mapDerivedUpperStarLowerStarAdjunction, openClosedSingleIso₃, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.app_hom]
  exact Adjunction.mapDerivedCategoryRightDerivedAdjunction_unit_app_singleFunctor _ P

/-- The open–closed triangle of a sheaf placed in degree zero is the triangle of the open–closed
short exact sequence `0 → j_! j^* P → P → i_* i^* P → 0`. -/
theorem openClosedTriangle_single_mem_distTriang
    (hij : Set.range i.base = (Set.range j.base)ᶜ)
    (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    Triangle.mk
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app
        ((DerivedCategory.singleFunctor _ 0).obj P))
      ((mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app
        ((DerivedCategory.singleFunctor _ 0).obj P))
      ((openClosedSingleIso₃ Λ i P).hom ≫
        (Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) j i P hij).singleδ ≫
          (openClosedSingleIso₁ Λ j P).inv⟦(1 : ℤ)⟧') ∈ distTriang _ := by
  refine isomorphic_distinguished _
    (Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) j i P
      hij).singleTriangle_distinguished
    _ (Triangle.isoMk _ _ (openClosedSingleIso₁ Λ j P) (Iso.refl _) (openClosedSingleIso₃ Λ i P)
      ?_ ?_ ?_)
  · simp [openClosedSingleIso₁_hom_comp_singleFunctor_map_counit]
  · simp [mapDerivedUpperStarLowerStarAdjunction_unit_app_single_comp_openClosedSingleIso₃_hom]
  · simp [← Functor.map_comp]

/-- The unit `Λ_X ⟶ R i_* Λ_Z` through the open–closed triangle. -/
theorem supportedDerivedUnit_eq_mapDerived_unit_comp :
    supportedDerivedUnit Λ i =
      (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app
          ((DerivedCategory.singleFunctor _ 0).obj (ordinaryFiniteConstant Λ X)) ≫
        (openClosedSingleIso₃ Λ i (ordinaryFiniteConstant Λ X)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ((lowerStar (ModuleCat.{u + 1} Λ) i).map
          ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) i).hom.app (ModuleCat.of Λ Λ))) ≫
        ((lowerStar (ModuleCat.{u + 1} Λ) i).singleFunctorCompRightDerivedFunctorIso.app
          (ordinaryFiniteConstant Λ Z)).inv := by
  unfold supportedDerivedUnit
  rw [← cancel_mono
      ((lowerStar (ModuleCat.{u + 1} Λ) i).singleFunctorCompRightDerivedFunctorIso.hom.app
      (ordinaryFiniteConstant Λ Z)), Adjunction.derivedSingleUnit_comp_comparison]
  simp only [Category.assoc, Iso.app_inv, Iso.inv_hom_id_app]
  rw [reassoc_of%
    (mapDerivedUpperStarLowerStarAdjunction_unit_app_single_comp_openClosedSingleIso₃_hom
    Λ i (ordinaryFiniteConstant Λ X)), Adjunction.homEquiv_unit, Functor.map_comp]
  erw [Category.comp_id]

end Triangle

end AlgebraicGeometry.Etale
