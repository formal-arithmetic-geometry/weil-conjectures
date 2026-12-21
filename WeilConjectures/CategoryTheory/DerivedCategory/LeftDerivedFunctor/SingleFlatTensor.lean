/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.EtaleSingleTensoratorPullback
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryMonoidal
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat

/-!
# The derived tensor comparison on flat objects placed in degree zero

Let `C` be a monoidal Grothendieck abelian category with functorial flat resolutions. For objects
`P`, `Q` of `C` with `Q` flat, the derived tensor product `P[0] ⊗ᴸ Q[0]` is `(P ⊗ Q)[0]`
(`DerivedCategory.singleFunctorObjTensorIsoOfFlat`): `Q[0]` is K-flat, so the derived tensor
product is computed by the tensor product of complexes `P[0] ⊗ Q[0] = (P ⊗ Q)[0]`.

For a strong monoidal functor `F : C ⥤ D` preserving flat objects, the tensor comparison
`LF(K ⊗ᴸ M) ≅ LF K ⊗ᴸ LF M` of the total left derived functor
(`CategoryTheory.Functor.leftDerivedTensorComparison`) is, on flat objects placed in degree zero,
the comonoidal structure `δ` of `F` placed in degree zero, through the identifications
`LF(P[0]) ≅ (F P)[0]` (`CategoryTheory.Functor.leftDerivedFunctorSingleFunctorIsoOfFlat`)
(`CategoryTheory.Functor.leftDerivedTensorComparison_singleFunctor`). For an exact `F`, the same
holds for the tensor comparison of `D(F)`
(`CategoryTheory.Functor.mapDerivedCategoryTensorComparison_singleFunctor`).
-/

@[expose] public section

universe u u₁ u₂

open CategoryTheory Abelian Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace DerivedCategory

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]

/-- An object `P` placed in degree zero is the image under `Qh : K(C) ⥤ D(C)` of the complex
`P[0]`. -/
noncomputable def singleFunctorObjIsoQhObj (P : C) :
    (singleFunctor C 0).obj P ≅
      Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj
        ((HomologicalComplex.single C (.up ℤ) 0).obj P)) :=
  (singleFunctorIsoCompQ C 0).app P ≪≫ (quotientCompQhIso C).symm.app _

/-- Naturality of `singleFunctorObjIsoQhObj`. -/
@[reassoc]
lemma singleFunctorObjIsoQhObj_hom_naturality {P P' : C} (f : P ⟶ P') :
    (singleFunctor C 0).map f ≫ (singleFunctorObjIsoQhObj P').hom =
      (singleFunctorObjIsoQhObj P).hom ≫
        Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map
          ((HomologicalComplex.single C (.up ℤ) 0).map f)) :=
  (singleFunctorIsoCompQ C 0 ≪≫
    Functor.isoWhiskerLeft _ (quotientCompQhIso C).symm).hom.naturality f

variable [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]

/-- The tensor product of the complexes `P[0]` and `Q[0]` is `(P ⊗ Q)[0]`. -/
noncomputable def singleTensorSingleIso (P Q : C) :
    (HomologicalComplex.single C (.up ℤ) 0).obj P ⊗
        (HomologicalComplex.single C (.up ℤ) 0).obj Q ≅
      (HomologicalComplex.single C (.up ℤ) 0).obj (P ⊗ Q) :=
  (CochainComplex.map₂HomologicalComplexObjSingleIso (curriedTensor _) P).app
      ((HomologicalComplex.single C (.up ℤ) 0).obj Q) ≪≫
    (HomologicalComplex.singleMapHomologicalComplex (tensorLeft P) (.up ℤ) 0).app Q

omit [HasFunctorialFlatResolution C] in
/-- The degree `0` component of the inverse of `singleTensorSingleIso`. -/
lemma singleTensorSingleIso_inv_f (P Q : C) :
    (singleTensorSingleIso P Q).inv.f 0 =
      HomologicalComplex.ιTensorObj
        ((HomologicalComplex.single _ (.up ℤ) 0).obj P)
        ((HomologicalComplex.single _ (.up ℤ) 0).obj Q) 0 0 0 rfl := by
  simp [singleTensorSingleIso, CochainComplex.mapBifunctorSingle₁Iso_inv_f,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
    HomologicalComplex.singleObjXSelf, HomologicalComplex.singleObjXIsoOfEq,
    HomologicalComplex.single, whiskerLeft_id]

omit [HasFunctorialFlatResolution C] in
/-- Naturality of `singleTensorSingleIso`. -/
@[reassoc]
lemma singleTensorSingleIso_hom_naturality {P P' Q Q' : C} (f : P ⟶ P') (g : Q ⟶ Q') :
    ((HomologicalComplex.single _ (.up ℤ) 0).map f ⊗ₘ
        (HomologicalComplex.single _ (.up ℤ) 0).map g) ≫ (singleTensorSingleIso P' Q').hom =
      (singleTensorSingleIso P Q).hom ≫ (HomologicalComplex.single _ (.up ℤ) 0).map (f ⊗ₘ g) := by
  apply (cancel_epi (singleTensorSingleIso P Q).inv).1
  simp only [Iso.inv_hom_id_assoc]
  apply (cancel_mono (singleTensorSingleIso P' Q').inv).1
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, singleTensorSingleIso_inv_f]
  simp only [tensorHom_def, HomologicalComplex.comp_f]
  erw [CochainComplex.Monoidal.ι_whiskerRight_assoc,
    CochainComplex.ιTensorObj_whiskerLeft_f]
  simp [HomologicalComplex.single, Category.assoc]

open Functor.LaxMonoidal in
/-- For a flat object `Q`, the derived tensor product of `P` and `Q` placed in degree zero is
their tensor product placed in degree zero: `Q[0]` is K-flat, so `P[0] ⊗ᴸ Q[0]` is computed by
the tensor product of complexes `P[0] ⊗ Q[0] = (P ⊗ Q)[0]`. -/
noncomputable def singleFunctorObjTensorIsoOfFlat (P Q : C) (hQ : ObjectProperty.flat Q) :
    (singleFunctor C 0).obj P ⊗ (singleFunctor C 0).obj Q ≅ (singleFunctor C 0).obj (P ⊗ Q) :=
  have := Functor.isIso_μNatTrans_Qh_app_app_of_kFlat
    ((HomotopyCategory.quotient C (.up ℤ)).obj ((HomologicalComplex.single C (.up ℤ) 0).obj P))
    ((HomotopyCategory.quotient C (.up ℤ)).obj ((HomologicalComplex.single C (.up ℤ) 0).obj Q))
    ((HomotopyCategory.kFlat_quotient_obj_iff _).2
      ((CochainComplex.kFlat_single_obj_iff_flat Q 0).2 hQ))
  tensorIso (singleFunctorObjIsoQhObj P) (singleFunctorObjIsoQhObj Q) ≪≫
    asIso (((μNatTrans (Qh (C := C))).app
      ((HomotopyCategory.quotient C (.up ℤ)).obj
        ((HomologicalComplex.single C (.up ℤ) 0).obj P))).app
      ((HomotopyCategory.quotient C (.up ℤ)).obj
        ((HomologicalComplex.single C (.up ℤ) 0).obj Q))) ≪≫
    Qh.mapIso (Functor.Monoidal.μIso (HomotopyCategory.quotient C (.up ℤ)) _ _) ≪≫
    Qh.mapIso ((HomotopyCategory.quotient C (.up ℤ)).mapIso (singleTensorSingleIso P Q)) ≪≫
    (singleFunctorObjIsoQhObj (P ⊗ Q)).symm

/-- `singleFunctorObjTensorIsoOfFlat` through the homotopy category: the lax monoidal structure
of `Qh` followed by the tensor product of complexes `P[0] ⊗ Q[0] ≅ (P ⊗ Q)[0]`. -/
lemma singleFunctorObjTensorIsoOfFlat_hom (P Q : C) (hQ : ObjectProperty.flat Q) :
    (singleFunctorObjTensorIsoOfFlat P Q hQ).hom =
      ((singleFunctorObjIsoQhObj P).hom ⊗ₘ (singleFunctorObjIsoQhObj Q).hom) ≫
        Functor.LaxMonoidal.μ Qh _ _ ≫
        Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map (singleTensorSingleIso P Q).hom) ≫
        (singleFunctorObjIsoQhObj (P ⊗ Q)).inv := by
  have h : Qh.map (Functor.LaxMonoidal.μ (HomotopyCategory.quotient C (.up ℤ))
      ((HomologicalComplex.single C (.up ℤ) 0).obj P)
      ((HomologicalComplex.single C (.up ℤ) 0).obj Q)) = 𝟙 _ := Qh.map_id _
  simp only [singleFunctorObjTensorIsoOfFlat, Iso.trans_hom, tensorIso_hom, asIso_hom,
    Functor.mapIso_hom, Functor.Monoidal.μIso_hom, h, Iso.symm_hom,
    Functor.LaxMonoidal.μNatTrans_app_app]
  erw [Category.id_comp]

/-- Naturality of `singleFunctorObjTensorIsoOfFlat`. -/
@[reassoc]
lemma singleFunctorObjTensorIsoOfFlat_hom_naturality {P P' Q Q' : C} (f : P ⟶ P') (g : Q ⟶ Q')
    (hQ : ObjectProperty.flat Q) (hQ' : ObjectProperty.flat Q') :
    ((singleFunctor C 0).map f ⊗ₘ (singleFunctor C 0).map g) ≫
        (singleFunctorObjTensorIsoOfFlat P' Q' hQ').hom =
      (singleFunctorObjTensorIsoOfFlat P Q hQ).hom ≫ (singleFunctor C 0).map (f ⊗ₘ g) := by
  rw [singleFunctorObjTensorIsoOfFlat_hom, singleFunctorObjTensorIsoOfFlat_hom,
    tensorHom_comp_tensorHom_assoc, singleFunctorObjIsoQhObj_hom_naturality,
    singleFunctorObjIsoQhObj_hom_naturality, ← tensorHom_comp_tensorHom_assoc,
    Functor.LaxMonoidal.μ_natural_assoc]
  rw [← cancel_mono (singleFunctorObjIsoQhObj (P' ⊗ Q')).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id,
    singleFunctorObjIsoQhObj_hom_naturality, Iso.inv_hom_id_assoc, ← Functor.map_comp]
  congr 3
  have h := Functor.Monoidal.map_tensor (HomotopyCategory.quotient C (.up ℤ))
    ((HomologicalComplex.single C (.up ℤ) 0).map f)
    ((HomologicalComplex.single C (.up ℤ) 0).map g)
  rw [show Functor.OplaxMonoidal.δ (HomotopyCategory.quotient C (.up ℤ)) _ _ = 𝟙 _ from rfl,
    show Functor.LaxMonoidal.μ (HomotopyCategory.quotient C (.up ℤ)) _ _ = 𝟙 _ from rfl,
    Category.id_comp, Category.comp_id] at h
  rw [← h, ← Functor.map_comp, singleTensorSingleIso_hom_naturality]

end DerivedCategory

namespace CategoryTheory.Functor

open _root_.DerivedCategory

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D]

section Single

variable (F : C ⥤ D) [F.Additive] [F.PreservesKFlatQuasiIso]

omit [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D] in
/-- The identification `LF(P[0]) ≅ (F P)[0]` for a flat object `P` is the counit of `LF` at
the complex `P[0]`, followed by `F(P[0]) = (F P)[0]`. -/
@[reassoc]
lemma leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp {P : C} (hP : ObjectProperty.flat P) :
    (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫
        (singleFunctorObjIsoQhObj (F.obj P)).hom =
      F.leftDerivedFunctor.map (singleFunctorObjIsoQhObj P).hom ≫
        F.leftDerivedFunctorCounit.app _ ≫
        Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app P)) := by
  simp only [leftDerivedFunctorSingleFunctorIsoOfFlat, singleFunctorObjIsoQhObj, Iso.trans_hom,
    Functor.mapIso_hom, Iso.app_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  congr 2
  rw [Iso.inv_hom_id_app_assoc, ← quotientCompQhIso_hom_naturality_assoc]
  erw [Iso.hom_inv_id_app, Category.comp_id]
  simp only [Functor.mapHomotopyCategoryFactors, CategoryTheory.Quotient.lift.isLift_hom]
  erw [Functor.map_id, Category.id_comp]

omit [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D] in
/-- Naturality of `leftDerivedFunctorSingleFunctorIsoOfFlat`. -/
@[reassoc]
lemma leftDerivedFunctorSingleFunctorIsoOfFlat_hom_naturality {P P' : C} (f : P ⟶ P')
    (hP : ObjectProperty.flat P) (hP' : ObjectProperty.flat P') :
    F.leftDerivedFunctor.map ((singleFunctor C 0).map f) ≫
        (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP').hom =
      (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫ (singleFunctor D 0).map (F.map f) := by
  rw [← cancel_mono (singleFunctorObjIsoQhObj (F.obj P')).hom, Category.assoc, Category.assoc,
    leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp, singleFunctorObjIsoQhObj_hom_naturality,
    leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp_assoc, ← Functor.map_comp_assoc,
    singleFunctorObjIsoQhObj_hom_naturality, Functor.map_comp, Category.assoc]
  erw [F.leftDerivedFunctorCounit.naturality_assoc]
  have h := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.naturality f
  congr 2
  change Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map ((F.mapHomologicalComplex _).map
    ((HomologicalComplex.single C _ 0).map f))) ≫ _ = _
  simp only [← Functor.map_comp]
  exact congrArg (fun x ↦ Qh.map ((HomotopyCategory.quotient D (.up ℤ)).map x)) h

end Single

omit [HasFunctorialFlatResolution C] [HasFunctorialFlatResolution D] in
/-- The comparison `F(P[0]) = (F P)[0]` is compatible with the tensor products of complexes
`P[0] ⊗ Q[0] ≅ (P ⊗ Q)[0]` and the comonoidal structures of `F` and `K(F)`. -/
lemma singleTensorSingleIso_mapHomotopyCategory (F : C ⥤ D) [F.Additive] [F.Monoidal]
    [F.IsLeftAdjoint] (P Q : C) :
    (F.mapHomotopyCategory (.up ℤ)).map
        ((HomotopyCategory.quotient C (.up ℤ)).map (singleTensorSingleIso P Q).hom) ≫
      (HomotopyCategory.quotient D (.up ℤ)).map
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app (P ⊗ Q)) ≫
      (HomotopyCategory.quotient D (.up ℤ)).map
        ((HomologicalComplex.single D (.up ℤ) 0).map (OplaxMonoidal.δ F P Q)) =
    OplaxMonoidal.δ (F.mapHomotopyCategory (.up ℤ))
        ((HomotopyCategory.quotient C (.up ℤ)).obj
          ((HomologicalComplex.single C (.up ℤ) 0).obj P))
        ((HomotopyCategory.quotient C (.up ℤ)).obj
          ((HomologicalComplex.single C (.up ℤ) 0).obj Q)) ≫
      ((HomotopyCategory.quotient D (.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app P) ⊗ₘ
        (HomotopyCategory.quotient D (.up ℤ)).map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app Q)) ≫
      (HomotopyCategory.quotient D (.up ℤ)).map
        (singleTensorSingleIso (F.obj P) (F.obj Q)).hom := by
  let T := F.mapHomologicalComplex (.up ℤ)
  let c := HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0
  have h₀ : T.map (singleTensorSingleIso P Q).hom ≫ c.hom.app (P ⊗ Q) ≫
      (HomologicalComplex.single D (.up ℤ) 0).map (OplaxMonoidal.δ F P Q) =
      OplaxMonoidal.δ T ((HomologicalComplex.single C (.up ℤ) 0).obj P)
          ((HomologicalComplex.single C (.up ℤ) 0).obj Q) ≫
        (c.hom.app P ⊗ₘ c.hom.app Q) ≫ (singleTensorSingleIso (F.obj P) (F.obj Q)).hom := by
    apply (cancel_epi (c.inv.app (P ⊗ Q) ≫ T.map (singleTensorSingleIso P Q).inv)).1
    apply (cancel_mono (singleTensorSingleIso (F.obj P) (F.obj Q)).inv).1
    dsimp only [T, c]
    simp only [Category.assoc, Iso.inv_hom_id_map_assoc,
      Iso.inv_hom_id_app_assoc, Iso.hom_inv_id, Category.comp_id]
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
      DerivedCategory.singleTensorSingleIso_inv_f]
    rw [Functor.mapCochainComplex_δ]
    simp only [Functor.OplaxMonoidal.mapHomologicalComplexδNatTrans_app_app,
      HomologicalComplex.mapBifunctorComparison_f]
    erw [HomologicalComplex.map_ιMapBifunctor_mapBifunctorComparisonX_assoc]
    simp [HomologicalComplex.singleMapHomologicalComplex_inv_app_self,
      HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single, HomologicalComplex.singleObjXSelf,
      HomologicalComplex.singleObjXIsoOfEq, tensorHom_def,
      CochainComplex.Monoidal.ι_whiskerRight_assoc,
      CochainComplex.ιTensorObj_whiskerLeft_f]
  have h := (HomotopyCategory.quotient D (.up ℤ)).congr_map h₀
  have hq {K₁ K₂ L₁ L₂ : CochainComplex D ℤ} (f : K₁ ⟶ K₂) (g : L₁ ⟶ L₂) :
      (HomotopyCategory.quotient D (.up ℤ)).map (f ⊗ₘ g) =
        ((HomotopyCategory.quotient D (.up ℤ)).map f ⊗ₘ
          (HomotopyCategory.quotient D (.up ℤ)).map g) := by
    have h := Functor.Monoidal.map_tensor (HomotopyCategory.quotient D (.up ℤ)) f g
    simpa only [show Functor.OplaxMonoidal.δ
        (HomotopyCategory.quotient D (.up ℤ)) K₁ L₁ = 𝟙 _ from rfl,
      show Functor.LaxMonoidal.μ
        (HomotopyCategory.quotient D (.up ℤ)) K₂ L₂ = 𝟙 _ from rfl,
      Category.id_comp, Category.comp_id] using h
  rw [Functor.mapHomotopyCategory_map, Functor.mapHomotopyCategory_δ,
    Functor.OplaxMonoidal.mapHomotopyCategoryδNatTrans_app_app]
  erw [← hq]
  simp only [Functor.map_comp] at h
  exact h

/-- **The derived tensor comparison on flat objects placed in degree zero.** For a strong
monoidal functor `F` preserving flat objects and flat objects `P`, `Q`, the comparison
`LF(P[0] ⊗ᴸ Q[0]) ≅ LF(P[0]) ⊗ᴸ LF(Q[0])` is the comonoidal structure `F(P ⊗ Q) ≅ F P ⊗ F Q`
placed in degree zero, through `LF(A[0]) ≅ (F A)[0]` and `A[0] ⊗ᴸ B[0] ≅ (A ⊗ B)[0]`. -/
theorem leftDerivedTensorComparison_singleFunctor (F : C ⥤ D) [F.Additive]
    [F.PreservesKFlatQuasiIso] [F.PreservesFlat] [F.IsLeftAdjoint] [F.Monoidal] {P Q : C}
    (hP : ObjectProperty.flat P) (hQ : ObjectProperty.flat Q) :
    F.leftDerivedFunctor.map (singleFunctorObjTensorIsoOfFlat P Q hQ).hom ≫
        (F.leftDerivedFunctorSingleFunctorIsoOfFlat
          (ObjectProperty.prop_tensor hP hQ)).hom ≫
        (singleFunctor D 0).map (OplaxMonoidal.δ F P Q) =
      ((F.leftDerivedTensorComparison.app _).app _) ≫
        ((F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ⊗ₘ
          (F.leftDerivedFunctorSingleFunctorIsoOfFlat hQ).hom) ≫
        (singleFunctorObjTensorIsoOfFlat (F.obj P) (F.obj Q)
          (PreservesFlat.flat_obj hQ)).hom := by
  let p := HomotopyCategory.quotient C (.up ℤ)
  let s := HomologicalComplex.single C (.up ℤ) 0
  let q := HomotopyCategory.quotient D (.up ℤ)
  let s' := HomologicalComplex.single D (.up ℤ) 0
  let c := HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0
  rw [singleFunctorObjTensorIsoOfFlat_hom, singleFunctorObjTensorIsoOfFlat_hom]
  refine AlgebraicGeometry.Etale.tensor_comparison_transport Qh Qh (F.mapHomotopyCategory (.up ℤ))
    F.leftDerivedFunctor F.leftDerivedTensorComparison F.leftDerivedFunctorCounit
    (p.obj (s.obj P)) (p.obj (s.obj Q)) (p.obj (s.obj (P ⊗ Q)))
    (q.obj (s'.obj (F.obj P))) (q.obj (s'.obj (F.obj Q))) (q.obj (s'.obj (F.obj P ⊗ F.obj Q)))
    (p.map (singleTensorSingleIso P Q).hom) (q.map (singleTensorSingleIso (F.obj P) (F.obj Q)).hom)
    (q.map (c.hom.app P)) (q.map (c.hom.app Q))
    (q.map (c.hom.app (P ⊗ Q)) ≫ q.map (s'.map (OplaxMonoidal.δ F P Q)))
    (singleTensorSingleIso_mapHomotopyCategory F P Q)
    ?_ _ _ _ _ _ _ _ _ _
    (leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp F hP)
    (leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp F hQ) ?_
  · rw [mapHomotopyCategory_δ]
    exact F.leftDerivedTensorComparison_app_app_comp_tensorHom _ _
  · rw [Category.assoc, singleFunctorObjIsoQhObj_hom_naturality,
      leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp_assoc, Functor.map_comp]

section Exact

variable (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D] in
/-- For an exact functor `F` and a flat object `P`, the identification `LF(P[0]) ≅ (F P)[0]` is
the identification `LF ≅ D(F)` followed by `D(F)(P[0]) ≅ (F P)[0]`. -/
lemma leftDerivedFunctorIsoMapDerivedCategory_hom_app_singleFunctor
    {P : C} (hP : ObjectProperty.flat P) :
    F.leftDerivedFunctorIsoMapDerivedCategory.hom.app ((singleFunctor C 0).obj P) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app P =
      (F.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom := by
  rw [← cancel_mono (singleFunctorObjIsoQhObj (F.obj P)).hom,
    leftDerivedFunctorSingleFunctorIsoOfFlat_hom_comp,
    ← F.leftDerivedFunctorIsoMapDerivedCategory_hom_fac]
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app]
  simp only [Category.assoc]
  rw [NatTrans.naturality_assoc]
  congr 1
  simp only [Functor.comp_obj, singleFunctorObjIsoQhObj, Iso.trans_hom, Iso.app_hom,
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

/-- **The tensor comparison of `D(F)` on flat objects placed in degree zero**, for an exact
strong monoidal functor `F` preserving flat objects: it is the comonoidal structure of `F` placed
in degree zero, through `D(F)(A[0]) ≅ (F A)[0]` and `A[0] ⊗ᴸ B[0] ≅ (A ⊗ B)[0]`. -/
theorem mapDerivedCategoryTensorComparison_singleFunctor [F.PreservesFlat] [F.IsLeftAdjoint]
    [F.Monoidal] {P Q : C} (hP : ObjectProperty.flat P) (hQ : ObjectProperty.flat Q) :
    F.mapDerivedCategory.map (singleFunctorObjTensorIsoOfFlat P Q hQ).hom ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app (P ⊗ Q) ≫
        (singleFunctor D 0).map (OplaxMonoidal.δ F P Q) =
      ((F.mapDerivedCategoryTensorComparison.app _).app _) ≫
        ((F.mapDerivedCategorySingleFunctor 0).hom.app P ⊗ₘ
          (F.mapDerivedCategorySingleFunctor 0).hom.app Q) ≫
        (singleFunctorObjTensorIsoOfFlat (F.obj P) (F.obj Q)
          (PreservesFlat.flat_obj hQ)).hom := by
  rw [mapDerivedCategoryTensorComparison_app_app, Category.assoc, Category.assoc,
    tensorHom_comp_tensorHom_assoc,
    leftDerivedFunctorIsoMapDerivedCategory_hom_app_singleFunctor F hP,
    leftDerivedFunctorIsoMapDerivedCategory_hom_app_singleFunctor F hQ,
    ← leftDerivedTensorComparison_singleFunctor F hP hQ,
    ← leftDerivedFunctorIsoMapDerivedCategory_hom_app_singleFunctor F
      (ObjectProperty.prop_tensor hP hQ)]
  have h := F.leftDerivedFunctorIsoMapDerivedCategory.hom.naturality
    (singleFunctorObjTensorIsoOfFlat P Q hQ).hom
  simp only [Category.assoc]
  rw [reassoc_of% h, Iso.inv_hom_id_app_assoc]

/-- Let `a : P ⊗ Q ⟶ R` and `σ : y₁ ⊗ y₂ ⟶ y₁₂` be compatible, through identifications
`F P ≅ y₁`, `F Q ≅ y₂`, `F R ≅ y₁₂` and the comonoidal structure of the exact strong monoidal
functor `F`. Then `D(F)` of `a` placed in degree zero, precomposed with
`P[0] ⊗ᴸ Q[0] ≅ (P ⊗ Q)[0]`, is the tensor comparison of `D(F)` followed by `σ` placed in
degree zero, through the identifications. -/
theorem mapDerivedCategory_map_singleFunctorObjTensorIsoOfFlat_comp [F.PreservesFlat]
    [F.IsLeftAdjoint] [F.Monoidal] {P Q R : C} (hP : ObjectProperty.flat P)
    (hQ : ObjectProperty.flat Q) {y₁ y₂ y₁₂ : D} (hy₂ : ObjectProperty.flat y₂)
    (r₁ : F.obj P ≅ y₁) (r₂ : F.obj Q ≅ y₂) (r₁₂ : F.obj R ≅ y₁₂) (a : P ⊗ Q ⟶ R)
    (σ : y₁ ⊗ y₂ ⟶ y₁₂)
    (h : F.map a ≫ r₁₂.hom = OplaxMonoidal.δ F P Q ≫ (r₁.hom ⊗ₘ r₂.hom) ≫ σ) :
    F.mapDerivedCategory.map ((singleFunctorObjTensorIsoOfFlat P Q hQ).hom ≫
        (singleFunctor C 0).map a) ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app R ≫ (singleFunctor D 0).map r₁₂.hom =
      ((F.mapDerivedCategoryTensorComparison.app _).app _) ≫
        (((F.mapDerivedCategorySingleFunctor 0).hom.app P ≫ (singleFunctor D 0).map r₁.hom) ⊗ₘ
          ((F.mapDerivedCategorySingleFunctor 0).hom.app Q ≫ (singleFunctor D 0).map r₂.hom)) ≫
        (singleFunctorObjTensorIsoOfFlat y₁ y₂ hy₂).hom ≫ (singleFunctor D 0).map σ := by
  rw [Functor.map_comp, Category.assoc]
  erw [(F.mapDerivedCategorySingleFunctor 0).hom.naturality_assoc]
  rw [Functor.comp_map, ← Functor.map_comp, h, Functor.map_comp,
    reassoc_of% (mapDerivedCategoryTensorComparison_singleFunctor F hP hQ), Functor.map_comp,
    ← singleFunctorObjTensorIsoOfFlat_hom_naturality_assoc _ _ _ hy₂,
    tensorHom_comp_tensorHom_assoc]

end Exact

end CategoryTheory.Functor
