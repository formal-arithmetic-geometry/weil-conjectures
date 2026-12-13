/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import WeilConjectures.CategoryTheory.DerivedCategory.FlatModel
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalIso

/-!
# Unit comparisons of functors induced on homotopy and derived categories

Let `F : C ⥤ D` be a monoidal functor between monoidal Grothendieck abelian categories.

* For `F` exact, the isomorphism `F(𝟙) ≅ 𝟙` on derived categories obtained from the unit
  comparison of `F` through `D(F)(𝟙[0]) ≅ (F 𝟙)[0]` is the composite
  `D(F)(𝟙) ⟶ D(F)(Qh 𝟙) ⟶ Qh(K(F) 𝟙) ⟶ Qh 𝟙 ≅ 𝟙` of the unit comparisons of `Qh` and of the
  functor `K(F)` induced on homotopy categories
  (`CategoryTheory.Functor.mapDerivedCategory_map_singleFunctorObjUnitIso_inv_comp`).
* A natural transformation `τ : F ⟶ F'` compatible with the unit comparisons is compatible with
  the unit comparisons of `K(F)` and `K(F')`
  (`CategoryTheory.Functor.natTransMapHomotopyCategory_app_unit_comp_η_of_unit`). Unlike
  `CategoryTheory.Functor.natTransMapHomotopyCategory_app_unit_comp_η`, this does not ask `τ` to
  be monoidal, which avoids comparing the lax monoidal structures found by instance search.
-/

@[expose] public section

universe u u₁ u₂

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
open _root_.DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [Abelian.HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [Abelian.HasFunctorialFlatResolution D]

section Exact

variable (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F]
  [Limits.PreservesFiniteColimits F]

/-- For an exact functor `F` and an isomorphism `e : F(𝟙) ≅ 𝟙`, the isomorphism `D(F)(𝟙) ≅ 𝟙` read
through `D(F)(𝟙[0]) ≅ (F 𝟙)[0]`. -/
noncomputable def mapDerivedCategoryObjUnitIso (e : F.obj (𝟙_ C) ≅ 𝟙_ D) :
    F.mapDerivedCategory.obj (𝟙_ _) ≅ 𝟙_ _ :=
  F.mapDerivedCategory.mapIso (singleFunctorObjUnitIso C).symm ≪≫
    (F.mapDerivedCategorySingleFunctor 0).app _ ≪≫ (singleFunctor D 0).mapIso e ≪≫
    singleFunctorObjUnitIso D

variable [F.IsLeftAdjoint] [F.Monoidal]

/-- For an exact monoidal functor `F`, the isomorphism `D(F)(𝟙) ≅ 𝟙` read through
`D(F)(𝟙[0]) ≅ (F 𝟙)[0]` and the unit comparison of `F` is the composite of the unit comparison of
`Qh`, the comparison `D(F) ∘ Qh ≅ Qh ∘ K(F)`, the unit comparison of `K(F)` and the inverse of the
unit comparison of `Qh`. -/
lemma mapDerivedCategory_map_singleFunctorObjUnitIso_inv_comp :
    haveI := isIso_ε_Qh C
    haveI := isIso_ε_Qh D
    F.mapDerivedCategory.map (singleFunctorObjUnitIso C).inv ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app (𝟙_ C) ≫
          (singleFunctor D 0).map (η F) ≫ (singleFunctorObjUnitIso D).hom =
      F.mapDerivedCategory.map (asIso (ε Qh)).hom ≫ F.mapDerivedCategoryFactorsh.hom.app (𝟙_ _) ≫
        Qh.map (η (F.mapHomotopyCategory (.up ℤ))) ≫ (asIso (ε Qh)).inv := by
  have := isIso_ε_Qh D
  rw [asIso_hom, asIso_inv]
  rw [← cancel_mono (ε DerivedCategory.Qh)]
  have hε : ε (HomotopyCategory.quotient C (.up ℤ)) = 𝟙 _ := rfl
  have hη : η (HomotopyCategory.quotient D (.up ℤ)) = 𝟙 _ := rfl
  have hf : (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app (𝟙_ _) = 𝟙 _ := rfl
  simp only [singleFunctorObjUnitIso, comp_obj, HomotopyCategory.quotient_obj_singleFunctors_obj,
    mapIso_symm, Iso.trans_inv, Iso.symm_inv, asIso_hom, mapIso_hom, Monoidal.εIso_hom,
    Iso.app_inv, Category.assoc, map_comp, mapDerivedCategorySingleFunctor_hom_app,
    Iso.trans_hom, Iso.app_hom, Iso.symm_hom, mapIso_inv, Monoidal.εIso_inv, asIso_inv,
    NatTrans.naturality_assoc, comp_map, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_map_assoc,
    IsIso.inv_hom_id, Category.comp_id, mapHomotopyCategory_obj]
  erw [Functor.mapDerivedCategoryFactorsh_hom_app]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [hε]
  erw [CategoryTheory.Functor.map_id DerivedCategory.Qh,
    CategoryTheory.Functor.map_id F.mapDerivedCategory]
  erw [Category.id_comp]
  rw [hη]
  erw [CategoryTheory.Functor.map_id DerivedCategory.Qh]
  erw [Category.comp_id]
  rw [hf]
  erw [CategoryTheory.Functor.map_id DerivedCategory.Qh]
  erw [Category.id_comp]
  simp only [Functor.mapHomotopyCategory_η, Functor.mapCochainComplex_η,
    Functor.mapCochainComplexεIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Functor.Monoidal.εIso_inv, Iso.app_hom, Functor.map_comp]
  rfl

/-- For an exact monoidal functor `F` and `e : F(𝟙) ≅ 𝟙` given by the unit comparison of `F`, the
isomorphism `D(F)(𝟙) ≅ 𝟙` is the composite of the unit comparison of `Qh`, the comparison
`D(F) ∘ Qh ≅ Qh ∘ K(F)`, the unit comparison of `K(F)` and the inverse of the unit comparison of
`Qh`. -/
lemma mapDerivedCategoryObjUnitIso_hom_eq (e : F.obj (𝟙_ C) ≅ 𝟙_ D) (he : e.hom = η F) :
    haveI := isIso_ε_Qh C
    haveI := isIso_ε_Qh D
    (F.mapDerivedCategoryObjUnitIso e).hom =
      F.mapDerivedCategory.map (asIso (ε Qh)).hom ≫ F.mapDerivedCategoryFactorsh.hom.app (𝟙_ _) ≫
        Qh.map (η (F.mapHomotopyCategory (.up ℤ))) ≫ (asIso (ε Qh)).inv := by
  rw [← F.mapDerivedCategory_map_singleFunctorObjUnitIso_inv_comp, ← he]
  rfl

end Exact

section NatTransUnit

variable {F F' : C ⥤ D} [F.Additive] [F.IsLeftAdjoint] [F.Monoidal]
  [F'.Additive] [F'.IsLeftAdjoint] [F'.Monoidal]

omit [Abelian.HasFunctorialFlatResolution C] [Abelian.HasFunctorialFlatResolution D] in
/-- A natural transformation `τ : F ⟶ F'` compatible with the unit comparisons `F(𝟙) ⟶ 𝟙` is
compatible with the unit comparisons of the induced functors on homotopy categories. -/
lemma natTransMapHomotopyCategory_app_unit_comp_η_of_unit (τ : F ⟶ F')
    (hτ : τ.app (𝟙_ C) ≫ η F' = η F) :
    (NatTrans.mapHomotopyCategory τ (.up ℤ)).app (𝟙_ _) ≫ η (F'.mapHomotopyCategory (.up ℤ)) =
      η (F.mapHomotopyCategory (.up ℤ)) := by
  have hε : ε F ≫ τ.app (𝟙_ C) = ε F' := by
    rw [← cancel_mono (η F'), Category.assoc, hτ, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  refine (?_ : (HomotopyCategory.quotient D (.up ℤ)).map
      ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (𝟙_ _)) ≫
        (HomotopyCategory.quotient D (.up ℤ)).map F'.mapCochainComplexεIso.inv =
      (HomotopyCategory.quotient D (.up ℤ)).map F.mapCochainComplexεIso.inv)
  rw [← Functor.map_comp]
  congr 1
  rw [← cancel_epi F.mapCochainComplexεIso.hom, Iso.hom_inv_id]
  have h : F.mapCochainComplexεIso.hom ≫ (NatTrans.mapHomologicalComplex τ (.up ℤ)).app (𝟙_ _) =
      F'.mapCochainComplexεIso.hom := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      mapCochainComplexεIso_hom_f_zero, Category.assoc]
    erw [τ.naturality]
    rw [reassoc_of% hε]
  rw [reassoc_of% h, Iso.hom_inv_id]

end NatTransUnit

section LeftDerived

variable (F : C ⥤ D) [F.Additive] [F.PreservesKFlatQuasiIso] [F.PreservesFlat] [F.IsLeftAdjoint]
  [F.Monoidal]

/-- The unit comparison of the oplax monoidal functor `LF`, through the counit of `LF`. -/
lemma leftDerivedFunctorOplaxMonoidal_η_eq :
    letI := F.leftDerivedFunctorOplaxMonoidal
    haveI := isIso_ε_Qh C
    haveI := isIso_ε_Qh D
    η F.leftDerivedFunctor = F.leftDerivedFunctor.map (asIso (ε Qh)).hom ≫
      F.leftDerivedFunctorCounit.app (𝟙_ _) ≫ Qh.map (η (F.mapHomotopyCategory (.up ℤ))) ≫
        (asIso (ε Qh)).inv :=
  rfl

/-- The unit comparison `LF(𝟙) ≅ 𝟙` of the oplax monoidal functor `LF`. -/
noncomputable def leftDerivedFunctorObjUnitIso : F.leftDerivedFunctor.obj (𝟙_ _) ≅ 𝟙_ _ :=
  letI := F.leftDerivedFunctorOplaxMonoidal
  haveI := F.isIso_leftDerivedFunctorOplaxMonoidal_η
  asIso (η F.leftDerivedFunctor)

lemma leftDerivedFunctorObjUnitIso_hom :
    letI := F.leftDerivedFunctorOplaxMonoidal
    F.leftDerivedFunctorObjUnitIso.hom = η F.leftDerivedFunctor :=
  rfl

/-- **The unit comparison of `LF` is computed in degree zero**: through the identifications
`𝟙[0] ≅ 𝟙` of the units, `LF(𝟙) ≅ 𝟙` is `LF(𝟙[0]) ≅ (F 𝟙)[0]` followed by the unit comparison
`F 𝟙 ≅ 𝟙` of `F` placed in degree zero. -/
lemma leftDerivedFunctorObjUnitIso_hom_eq :
    F.leftDerivedFunctorObjUnitIso.hom =
      F.leftDerivedFunctor.map (singleFunctorObjUnitIso C).inv ≫
        (F.leftDerivedFunctorSingleFunctorIsoOfFlat
          (ObjectProperty.flat_of_tensorIso (λ_ (𝟙_ C)))).hom ≫
        (singleFunctor D 0).map (η F) ≫ (singleFunctorObjUnitIso D).hom := by
  have := isIso_ε_Qh C
  have := isIso_ε_Qh D
  rw [leftDerivedFunctorObjUnitIso_hom, leftDerivedFunctorOplaxMonoidal_η_eq]
  simp only [singleFunctorObjUnitIso, leftDerivedFunctorSingleFunctorIsoOfFlat, Iso.trans_inv,
    Iso.trans_hom, Iso.symm_inv, Iso.symm_hom, Iso.app_inv, Iso.app_hom, mapIso_inv, mapIso_hom,
    asIso_hom, asIso_inv, Monoidal.εIso_hom, Monoidal.εIso_inv, Category.assoc, map_comp]
  have hε : ε (HomotopyCategory.quotient C (.up ℤ)) = 𝟙 _ := rfl
  have hη : η (HomotopyCategory.quotient D (.up ℤ)) = 𝟙 _ := rfl
  have hs : ∀ {P P' : D} (t : P ⟶ P'), (singleFunctorIsoCompQ D 0).inv.app P ≫
      (singleFunctor D 0).map t ≫ (singleFunctorIsoCompQ D 0).hom.app P' ≫
        (quotientCompQhIso D).inv.app ((CochainComplex.singleFunctor D 0).obj P') =
      (quotientCompQhIso D).inv.app ((CochainComplex.singleFunctor D 0).obj P) ≫
        Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
          ((CochainComplex.singleFunctor D 0).map t)) := by
    intro P P' t
    simp
  have hq : ∀ {X : HomotopyCategory D (.up ℤ)} {K K' : CochainComplex D ℤ}
      (g : X ⟶ (HomotopyCategory.quotient D (.up ℤ)).obj K) (f : K ⟶ K'),
      Qh.map g ≫ (quotientCompQhIso D).hom.app K ≫ Q.map f ≫ (quotientCompQhIso D).inv.app K' =
        Qh.map (g ≫ (HomotopyCategory.quotient D (.up ℤ)).map f) := by
    intro X K K' g f
    simp
  rw [hε, hη]
  simp only [map_id, Category.id_comp, ← map_comp_assoc, Iso.inv_hom_id_app_assoc,
    Iso.hom_inv_id_app, mapHomotopyCategory_η]
  rw [reassoc_of% hs]
  erw [reassoc_of% hq]
  simp only [← Functor.map_comp_assoc, Functor.mapCochainComplex_η, mapCochainComplexεIso,
    Iso.trans_inv, Iso.symm_inv, mapIso_inv, Monoidal.εIso_inv]
  rw [mapHomotopyCategoryFactors_hom_app]
  erw [Category.id_comp]
  erw [Category.comp_id]
  simp only [← Functor.map_comp]
  rfl

end LeftDerived

end CategoryTheory.Functor
