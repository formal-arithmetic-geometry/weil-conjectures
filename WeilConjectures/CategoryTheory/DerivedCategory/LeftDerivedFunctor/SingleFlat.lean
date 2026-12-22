/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.Defs
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategory
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The left derived functor on a flat object placed in degree zero

Let `F : C ⥤ D` be an additive functor from a monoidal abelian category with functorial flat
resolutions, preserving the quasi-isomorphisms between K-flat complexes, and `L(F)` its total
left derived functor (`CategoryTheory.Functor.leftDerivedFunctor`). A flat object `P` of `C`
placed in degree zero is K-flat (`CochainComplex.kFlat_single_obj_iff_flat`), so `L(F)` is
computed on it by applying `F`: `L(F)(P[0]) ≅ (F P)[0]`
(`CategoryTheory.Functor.leftDerivedFunctorSingleFunctorIsoOfFlat`). This identification is
induced by the counit of `L(F)` at the complex `P[0]`
(`CategoryTheory.Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp`) and is natural in `P`
(`CategoryTheory.Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_naturality`). For an exact `F`,
it is the identification `L(F) ≅ D(F)` followed by `D(F)(P[0]) ≅ (F P)[0]`
(`CategoryTheory.Functor.leftDerivedFunctorSingleFunctorIsoOfFlat_hom_eq_exact`).
-/

@[expose] public section

universe uC uD vC vD wC wD

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Functor

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive] [F.PreservesKFlatQuasiIso]

/-- On a flat object `P` placed in degree zero, the total left derived functor of `F` is computed
by applying `F`: `L(F)(P[0]) ≅ (F P)[0]`. The complex `P[0]` is K-flat, so the counit of `L(F)`
is invertible at it (`Functor.isIso_leftDerivedFunctorCounit_app_of_kFlat`), and `F` commutes
with placing objects in degree zero (`HomologicalComplex.singleMapHomologicalComplex`). -/
noncomputable def leftDerivedFunctorSingleFunctorIsoOfFlat {P : C} (hP : ObjectProperty.flat P) :
    L(F).obj ((DerivedCategory.singleFunctor C 0).obj P) ≅
      (DerivedCategory.singleFunctor D 0).obj (F.obj P) :=
  haveI := F.isIso_leftDerivedFunctorCounit_app_of_kFlat _
    ((CochainComplex.kFlat_single_obj_iff_flat P 0).2 hP)
  L(F).mapIso ((DerivedCategory.singleFunctorIsoCompQ C 0).app P ≪≫
      (DerivedCategory.quotientCompQhIso C).symm.app _) ≪≫
    asIso (F.leftDerivedFunctorCounit.app ((HomotopyCategory.quotient C (.up ℤ)).obj
      ((HomologicalComplex.single C (.up ℤ) 0).obj P))) ≪≫
    DerivedCategory.Qh.mapIso ((F.mapHomotopyCategoryFactors (.up ℤ)).app _) ≪≫
    (DerivedCategory.quotientCompQhIso D).app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).app P) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ D 0).symm.app _

open DerivedCategory in
/-- The identification `L(F)(P[0]) ≅ (F P)[0]` for a flat object `P` is the counit of `L(F)` at
the complex `P[0]`, followed by `F(P[0]) = (F P)[0]`. -/
@[reassoc]
lemma leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp {P : C} (hP : ObjectProperty.flat P) :
    (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫ (singleFunctorObjIsoQh (F.obj P)).hom =
      L(F).map (singleFunctorObjIsoQh P).hom ≫ F.leftDerivedFunctorCounit.app _ ≫
        Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app P)) := by
  simp only [leftDerivedFunctorSingleFunctorIsoOfFlat, singleFunctorObjIsoQh, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  congr 2
  rw [Iso.inv_hom_id_app_assoc, ← quotientCompQhIso_hom_naturality_assoc]
  erw [Iso.hom_inv_id_app, Category.comp_id]
  simp only [Functor.mapHomotopyCategoryFactors, CategoryTheory.Quotient.lift.isLift_hom]
  erw [Functor.map_id, Category.id_comp]

open DerivedCategory in
/-- Naturality of `leftDerivedFunctorSingleFunctorIsoOfFlat`. -/
@[reassoc]
lemma leftDerivedFunctorSingleFunctorIsoOfFlat_naturality {P P' : C} (hP : ObjectProperty.flat P)
    (hP' : ObjectProperty.flat P') (f : P ⟶ P') :
    L(F).map ((singleFunctor C 0).map f) ≫ (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP').hom =
      (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫ (singleFunctor D 0).map (F.map f) := by
  rw [← cancel_mono (singleFunctorObjIsoQh (F.obj P')).hom, Category.assoc, Category.assoc,
    leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp, singleFunctorObjIsoQh_hom_naturality,
    leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp_assoc, ← Functor.map_comp_assoc,
    singleFunctorObjIsoQh_hom_naturality, Functor.map_comp, Category.assoc]
  erw [F.leftDerivedFunctorCounit.naturality_assoc]
  have h := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.naturality f
  congr 2
  change Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map ((F.mapHomologicalComplex _).map
    ((HomologicalComplex.single C _ 0).map f))) ≫ _ = _
  simp only [← Functor.map_comp]
  exact congrArg (fun x ↦ Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map x)) h

section Exact

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

open DerivedCategory in
/-- On a flat object, the two canonical identifications for an exact functor coincide: the
identification `L(F)(P[0]) ≅ (F P)[0]` is the identification `L(F) ≅ D(F)` followed by
`D(F)(P[0]) ≅ (F P)[0]`. -/
lemma leftDerivedFunctorSingleFunctorIsoOfFlat_hom_eq_exact
    {P : C} (hP : ObjectProperty.flat P) :
    (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom =
      F.leftDerivedFunctorIsoMapDerivedCategory.hom.app
          ((DerivedCategory.singleFunctor C 0).obj P) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app P := by
  symm
  rw [← cancel_mono (singleFunctorObjIsoQh (F.obj P)).hom,
    leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp,
    ← F.leftDerivedFunctorIsoMapDerivedCategory_hom_fac]
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  simp only [Category.assoc]
  rw [NatTrans.naturality_assoc]
  congr 1
  simp only [Functor.comp_obj, singleFunctorObjIsoQh, Iso.trans_hom, Iso.app_hom,
    Iso.symm_hom, Functor.map_comp, Functor.mapHomotopyCategory_obj,
    Functor.mapDerivedCategoryFactorsh_hom_app, Category.assoc,
    Functor.mapDerivedCategorySingleFunctor,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_inv,
    NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp]
  congr 1
  erw [← Functor.map_comp_assoc, Iso.inv_hom_id_app, Functor.map_id]
  simp only [singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app, Category.id_comp]
  refine congrArg (F.mapDerivedCategoryFactors.hom.app _ ≫ ·) ?_
  simp only [Functor.mapHomotopyCategoryFactors, CategoryTheory.Quotient.lift.isLift_inv]
  erw [Functor.map_id, Category.id_comp]
  erw [Category.id_comp]
  exact (quotientCompQhIso D).inv.naturality _

end Exact

end CategoryTheory.Functor
