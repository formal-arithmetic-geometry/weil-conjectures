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

/-- `CategoryTheory.Adjunction.mapDerivedCategoryAdjunction_counit_app_singleFunctor` with the two
single-degree comparisons composed into one isomorphism, in the shape of
`AlgebraicGeometry.Etale.openClosedSingleIso₁`. -/
theorem mapDerivedCategorySingleFunctor_trans_hom_comp_singleFunctor_map_counit
    {f : C ⥤ D} {g : D ⥤ C} (adj : f ⊣ g) [f.Additive] [g.Additive]
    [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [PreservesFiniteLimits g] [PreservesFiniteColimits g] (X : D) :
    (f.mapDerivedCategory.mapIso ((g.mapDerivedCategorySingleFunctor 0).app X) ≪≫
      (f.mapDerivedCategorySingleFunctor 0).app (g.obj X)).hom ≫
        (DerivedCategory.singleFunctor D 0).map (adj.counit.app X) =
      adj.mapDerivedCategoryAdjunction.counit.app ((DerivedCategory.singleFunctor D 0).obj X) := by
  rw [mapDerivedCategoryAdjunction_counit_app_singleFunctor]
  simp

/-- The derived unit `X[0] ⟶ R g (Y[0])` of an exact adjunction `f ⊣ g` along `c : f X ⟶ Y`
(`CategoryTheory.Adjunction.derivedSingleUnit`) through the unit of the derived adjunction
`D(f) ⊣ R g`, for an isomorphism `e : R g (D(f) X[0]) ≅ (g (f X))[0]` carrying that unit to the
image of the unit of `f ⊣ g`. -/
theorem mapDerivedCategoryRightDerivedAdjunction_unit_comp_eq_derivedSingleUnit
    [HasKInjectiveResolutions C] {f : C ⥤ D} {g : D ⥤ C} (adj : f ⊣ g) [f.Additive]
    [g.Additive] [PreservesFiniteLimits f] [PreservesFiniteColimits f]
    [PreservesFiniteLimits g] [PreservesFiniteColimits g] (X : C) (Y : D) (c : f.obj X ⟶ Y)
    (e : g.rightDerivedFunctor.obj (f.mapDerivedCategory.obj
      ((DerivedCategory.singleFunctor C 0).obj X)) ≅
        (DerivedCategory.singleFunctor C 0).obj (g.obj (f.obj X)))
    (he : adj.mapDerivedCategoryRightDerivedAdjunction.unit.app
        ((DerivedCategory.singleFunctor C 0).obj X) ≫ e.hom =
      (DerivedCategory.singleFunctor C 0).map (adj.unit.app X)) :
    adj.mapDerivedCategoryRightDerivedAdjunction.unit.app
        ((DerivedCategory.singleFunctor C 0).obj X) ≫ e.hom ≫
      (DerivedCategory.singleFunctor C 0).map (g.map c) ≫
      (g.singleFunctorCompRightDerivedFunctorIso.app Y).inv = derivedSingleUnit adj X Y c := by
  rw [← cancel_mono (g.singleFunctorCompRightDerivedFunctorIso.hom.app Y),
    derivedSingleUnit_comp_comparison, Adjunction.homEquiv_unit, Functor.map_comp,
    reassoc_of% he]
  simp only [Category.assoc, Iso.app_inv, Iso.inv_hom_id_app]
  erw [Category.comp_id]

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

/-- `CategoryTheory.Adjunction.mapDerivedCategoryRightDerivedAdjunction_unit_app_singleFunctor`
with the two single-degree comparisons composed into one isomorphism, in the shape of
`AlgebraicGeometry.Etale.openClosedSingleIso₃`. -/
theorem mapDerivedCategoryRightDerivedAdjunction_unit_app_singleFunctor_comp_trans_hom
    {T : A ⥤ B} {H : B ⥤ A} [T.Additive] [H.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H] (adj : T ⊣ H) (X : A) :
    adj.mapDerivedCategoryRightDerivedAdjunction.unit.app
        ((DerivedCategory.singleFunctor A 0).obj X) ≫
      (H.rightDerivedFunctor.mapIso ((T.mapDerivedCategorySingleFunctor 0).app X) ≪≫
        H.singleFunctorCompRightDerivedFunctorIso.app (T.obj X)).hom =
    (DerivedCategory.singleFunctor A 0).map (adj.unit.app X) := by
  simpa using mapDerivedCategoryRightDerivedAdjunction_unit_app_singleFunctor adj X

end SingleRight

end CategoryTheory.Adjunction

namespace AlgebraicGeometry.Etale

open Scheme

section Generic

open MonoidalCategory

variable (A : Type*) [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]
  {U Z X : Scheme.{u}} (j : U ⟶ X) (i : Z ⟶ X) [IsOpenImmersion j]

/-- The open–closed triangle of a sheaf `P` placed in degree zero, for any isomorphisms
`e₁ : j_! j^* P[0] ≅ (j_! j^* P)[0]` and `e₃ : Ri_* i^* P[0] ≅ (i_* i^* P)[0]` carrying the counit
and the unit of the derived adjunctions to the images of the counit of `j_! ⊣ j^*` and of the
unit of `i^* ⊣ i_*`, is distinguished. -/
theorem openClosedTriangle_single_mem_distTriang_of_comp
    (hji : Disjoint (Set.range j.base) (Set.range i.base)) (P : Sheaf X.smallEtaleTopology A)
    (hS : (Etale.openClosedShortComplex A j i hji P).ShortExact)
    (e₁ : (D((j)_!open[A])).obj ((D((j)^*[A])).obj ((DerivedCategory.singleFunctor _ 0).obj P)) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((j)_!open[A].obj ((j)^*[A].obj P)))
    (he₁ : e₁.hom ≫ (DerivedCategory.singleFunctor _ 0).map
        ((openImmersionLowerShriekUpperStarAdjunction A j).counit.app P) =
      (derivedOpenImmersionLowerShriekUpperStarAdjunction A j).counit.app
        ((DerivedCategory.singleFunctor _ 0).obj P))
    (e₃ : (R((i)_*[A])).obj ((D((i)^*[A])).obj ((DerivedCategory.singleFunctor _ 0).obj P)) ≅
      (DerivedCategory.singleFunctor _ 0).obj ((i)_*[A].obj ((i)^*[A].obj P)))
    (he₃ : (mapDerivedUpperStarLowerStarAdjunction A i).unit.app
        ((DerivedCategory.singleFunctor _ 0).obj P) ≫ e₃.hom =
      (DerivedCategory.singleFunctor _ 0).map ((upperStarLowerStarAdjunction A i).unit.app P)) :
    Triangle.mk
      ((derivedOpenImmersionLowerShriekUpperStarAdjunction A j).counit.app
        ((DerivedCategory.singleFunctor _ 0).obj P))
      ((mapDerivedUpperStarLowerStarAdjunction A i).unit.app
        ((DerivedCategory.singleFunctor _ 0).obj P))
      (e₃.hom ≫ hS.singleδ ≫ e₁.inv⟦(1 : ℤ)⟧') ∈ distTriang _ := by
  refine isomorphic_distinguished _ hS.singleTriangle_distinguished _
    (Triangle.isoMk _ _ e₁ (Iso.refl _) e₃ ?_ ?_ ?_)
  · rw [Iso.refl_hom, Category.comp_id]
    exact he₁.symm
  · rw [Iso.refl_hom, Category.id_comp]
    exact he₃
  · dsimp only [Triangle.mk_mor₃, ShortComplex.ShortExact.singleTriangle]
    simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]

end Generic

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
        ((DerivedCategory.singleFunctor _ 0).obj P) :=
  Adjunction.mapDerivedCategorySingleFunctor_trans_hom_comp_singleFunctor_map_counit _ P

theorem mapDerivedUpperStarLowerStarAdjunction_unit_app_single_comp_openClosedSingleIso₃_hom
    (P : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) :
    (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app
        ((DerivedCategory.singleFunctor _ 0).obj P) ≫ (openClosedSingleIso₃ Λ i P).hom =
      (DerivedCategory.singleFunctor _ 0).map
        ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app P) :=
  Adjunction.mapDerivedCategoryRightDerivedAdjunction_unit_app_singleFunctor_comp_trans_hom _ P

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
          (openClosedSingleIso₁ Λ j P).inv⟦(1 : ℤ)⟧') ∈ distTriang _ :=
  openClosedTriangle_single_mem_distTriang_of_comp _ j i _ P
    (Etale.shortExact_openClosedShortComplex (ModuleCat.{u + 1} Λ) j i P hij) _
    (openClosedSingleIso₁_hom_comp_singleFunctor_map_counit Λ j P) _
    (mapDerivedUpperStarLowerStarAdjunction_unit_app_single_comp_openClosedSingleIso₃_hom Λ i P)

omit [IsClosedImmersion i] in
attribute [local semireducible] supportedDerivedUnit in
/-- `AlgebraicGeometry.Etale.supportedDerivedUnit` is the derived unit of `i^* ⊣ i_*` along
`i^* Λ_X ≅ Λ_Z`. -/
lemma supportedDerivedUnit_eq_derivedSingleUnit :
    supportedDerivedUnit Λ i = Adjunction.derivedSingleUnit
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i)
      (ordinaryFiniteConstant Λ X) (ordinaryFiniteConstant Λ Z)
      ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) i).hom.app (ModuleCat.of Λ Λ)) :=
  rfl

/-- The derived unit of `i^* ⊣ i_*` along `i^* Λ_X ≅ Λ_Z`, through the open–closed triangle. -/
lemma mapDerivedUpperStarLowerStarAdjunction_unit_comp_eq_derivedSingleUnit :
    (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app
        ((DerivedCategory.singleFunctor _ 0).obj (ordinaryFiniteConstant Λ X)) ≫
      (openClosedSingleIso₃ Λ i (ordinaryFiniteConstant Λ X)).hom ≫
      (DerivedCategory.singleFunctor _ 0).map ((lowerStar (ModuleCat.{u + 1} Λ) i).map
        ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) i).hom.app (ModuleCat.of Λ Λ))) ≫
      ((lowerStar (ModuleCat.{u + 1} Λ) i).singleFunctorCompRightDerivedFunctorIso.app
        (ordinaryFiniteConstant Λ Z)).inv = Adjunction.derivedSingleUnit
      (upperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i)
      (ordinaryFiniteConstant Λ X) (ordinaryFiniteConstant Λ Z)
      ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) i).hom.app (ModuleCat.of Λ Λ)) :=
  Adjunction.mapDerivedCategoryRightDerivedAdjunction_unit_comp_eq_derivedSingleUnit _ _ _ _ _
    (mapDerivedUpperStarLowerStarAdjunction_unit_app_single_comp_openClosedSingleIso₃_hom Λ i _)

/-- The unit `Λ_X ⟶ R i_* Λ_Z` through the open–closed triangle. -/
theorem supportedDerivedUnit_eq_mapDerived_unit_comp :
    supportedDerivedUnit Λ i =
      (mapDerivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) i).unit.app
          ((DerivedCategory.singleFunctor _ 0).obj (ordinaryFiniteConstant Λ X)) ≫
        (openClosedSingleIso₃ Λ i (ordinaryFiniteConstant Λ X)).hom ≫
        (DerivedCategory.singleFunctor _ 0).map ((lowerStar (ModuleCat.{u + 1} Λ) i).map
          ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) i).hom.app (ModuleCat.of Λ Λ))) ≫
        ((lowerStar (ModuleCat.{u + 1} Λ) i).singleFunctorCompRightDerivedFunctorIso.app
          (ordinaryFiniteConstant Λ Z)).inv :=
  (supportedDerivedUnit_eq_derivedSingleUnit Λ i).trans
    (mapDerivedUpperStarLowerStarAdjunction_unit_comp_eq_derivedSingleUnit Λ i).symm

end Triangle

end AlgebraicGeometry.Etale
