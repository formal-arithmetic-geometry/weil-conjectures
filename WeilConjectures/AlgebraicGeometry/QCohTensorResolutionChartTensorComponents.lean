/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module
public import WeilConjectures.AlgebraicGeometry.QCohTensorResolutionChartModel
public import WeilConjectures.AlgebraicGeometry.QCohTensorResolutionTensorNaturality
public import WeilConjectures.AlgebraicGeometry.QCohTensorResolutionChartTensorTail

@[expose] public section
universe u v
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace AlgebraicGeometry
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable local instance TensorResolutionChartTensorComponents_localInst1 (X :
  Scheme.{u}) : MonoidalCategory X.Modules :=
  SheafOfModules.monoidalCategory X.sheaf
noncomputable local instance TensorResolutionChartTensorComponents_localInst2 (X :
  Scheme.{u}) : MonoidalPreadditive X.Modules :=
  (SheafOfModules.tensorClosed X.sheaf).1.some
local instance TensorResolutionChartTensorComponents_localInst3 (X : Scheme.{u}) :
  (curriedTensor X.Modules).PreservesZeroMorphisms :=
  SheafOfModules.preservesZeroMorphisms_curriedTensor X.sheaf
local instance TensorResolutionChartTensorComponents_localInst4 (X : Scheme.{u}) (M : X.Modules) :
    ((curriedTensor X.Modules).obj M).PreservesZeroMorphisms :=
  SheafOfModules.preservesZeroMorphisms_curriedTensor_obj X.sheaf M

-- Tensor-resolution comparisons require substantial definitional reduction.
/-- Components of the inverse mapping/extension comparison. -/
theorem tensorResolutionMapExtendIso_inv_f
    {C : Type u} {D : Type v} [Category C] [Category D]
    [HasZeroObject C] [HasZeroObject D] [HasZeroMorphisms C] [HasZeroMorphisms D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') (K : HomologicalComplex C c)
    {i : ι} {i' : ι'} (h : e.f i = i') :
    (tensorResolutionMapExtendIso F e K).inv.f i' =
      (((F.mapHomologicalComplex c).obj K).extendXIso e h).hom ≫
        F.map (K.extendXIso e h).inv := by
  let α := tensorResolutionMapExtendIso F e K
  have he : α.hom.f i' ≫ α.inv.f i' = 𝟙 _ := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.id_f] using
      congrArg (fun f ↦ f.f i') α.hom_inv_id
  apply (cancel_epi (α.hom.f i')).1
  rw [he, ← Category.assoc, tensorResolutionMapExtendIso_f,
    ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  rfl

/-- The chart tensor comparison as a composite of isomorphisms. -/
private theorem tensorResolutionChartTensorIso_eq {Y : Scheme.{u}}
    (N : Y.Modules) [N.IsQuasicoherent]
    (U : Y.affineOpens) (MA NA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (sN : NA ≃ₗ[Γ(Y, U.val)] N.val.obj (op U.val)) (P : ProjectiveResolution MA) :
    tensorResolutionChartTensorIso N U MA NA sN P =
      ((tilde.functor Γ(Y, U.val)).mapHomologicalComplex (.up ℤ)).mapIso
          (tensorResolutionMapExtendIso (tensorRight NA) ComplexShape.embeddingDownNat
            P.complex).symm ≪≫
        (Functor.mapHomologicalComplexCompIso
          (tensorResolutionTildeTensorRightIso (Γ(Y, U.val) : Type u) NA) (.up ℤ)).app
            (P.complex.extend ComplexShape.embeddingDownNat) ≪≫
        (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor (Spec Γ(Y, U.val)).Modules)
          (tilde NA) (tensorResolutionChartComplex U MA P)).symm ≪≫
        ((curriedTensor (Spec Γ(Y, U.val)).Modules).map₂CochainComplex.obj
            (tensorResolutionChartComplex U MA P)).mapIso
          ((CochainComplex.singleFunctor (Spec Γ(Y, U.val)).Modules 0).mapIso
              (tensorResolutionChartModel N U NA sN) ≪≫
            ((HomologicalComplex.singleMapHomologicalComplex
              (Scheme.Modules.restrictFunctor U.property.fromSpec) (.up ℤ) 0).app N).symm) :=
  rfl

/-- The components of the chart tensor comparison. -/
private theorem tensorResolutionChartTensorIso_hom_f {Y : Scheme.{u}}
    (N : Y.Modules) [N.IsQuasicoherent]
    (U : Y.affineOpens) (MA NA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (sN : NA ≃ₗ[Γ(Y, U.val)] N.val.obj (op U.val)) (P : ProjectiveResolution MA) (i : ℤ) :
    (tensorResolutionChartTensorIso N U MA NA sN P).hom.f i =
      (tilde.functor Γ(Y, U.val)).map
          ((tensorResolutionMapExtendIso (tensorRight NA) ComplexShape.embeddingDownNat
            P.complex).inv.f i) ≫
        ((Functor.mapHomologicalComplexCompIso
          (tensorResolutionTildeTensorRightIso (Γ(Y, U.val) : Type u) NA) (.up ℤ)).app
            (P.complex.extend ComplexShape.embeddingDownNat)).hom.f i ≫
        (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor (Spec Γ(Y, U.val)).Modules)
          (tilde NA) (tensorResolutionChartComplex U MA P)).inv.f i ≫
        (((curriedTensor (Spec Γ(Y, U.val)).Modules).map₂CochainComplex.obj
          (tensorResolutionChartComplex U MA P)).map
            ((CochainComplex.singleFunctor (Spec Γ(Y, U.val)).Modules 0).map
                (tensorResolutionChartModel N U NA sN).hom ≫
              ((HomologicalComplex.singleMapHomologicalComplex
                (Scheme.Modules.restrictFunctor U.property.fromSpec) (.up ℤ) 0).app N).inv)).f i :=
                    by
  rw [tensorResolutionChartTensorIso_eq]
  dsimp only [Iso.trans_hom, Iso.symm_hom,
    HomologicalComplex.comp_f, Functor.mapIso_hom, Functor.mapHomologicalComplex_map_f]

-- Tensor-resolution comparisons require substantial definitional reduction.
/-- The chart tensor comparison on an original degree of the projective resolution. -/
theorem tensorResolutionChartTensorIso_f {Y : Scheme.{u}}
    (N : Y.Modules) [N.IsQuasicoherent]
    (U : Y.affineOpens) (MA NA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (sN : NA ≃ₗ[Γ(Y, U.val)] N.val.obj (op U.val)) (P : ProjectiveResolution MA)
    (j : ℕ) :
    let i := -(j : ℤ)
    let L := ((tensorRight NA).mapHomologicalComplex (.down ℕ)).obj P.complex
    let E := tensorResolutionChartComplex U MA P
    let B := ((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up
        ℤ)).obj
      ((CochainComplex.singleFunctor Y.Modules 0).obj N)
    tilde.map (L.extendXIso ComplexShape.embeddingDownNat (i := j) (i' := i) rfl).inv ≫
        (tensorResolutionChartTensorIso N U MA NA sN P).hom.f i =
      tensorResolutionTildeTensorHom _ (P.complex.X j) NA ≫
        (tilde.map (P.complex.extendXIso ComplexShape.embeddingDownNat
            (i := j) (i' := i) rfl).inv ⊗ₘ
          ((tensorResolutionChartModel N U NA sN).hom ≫
            (Scheme.Modules.restrictFunctor U.property.fromSpec).map
              (HomologicalComplex.singleObjXSelf (.up ℤ) 0 N).inv)) ≫
        HomologicalComplex.ιMapBifunctor E B (curriedTensor _) (.up ℤ) i 0 i (by simp) := by
  dsimp only
  rw [tensorResolutionChartTensorIso_hom_f]
  change tilde.map _ ≫ tilde.map
      ((tensorResolutionMapExtendIso (tensorRight NA)
        ComplexShape.embeddingDownNat P.complex).inv.f (-(j : ℤ))) ≫
      tensorResolutionTildeTensorHom _
        ((P.complex.extend ComplexShape.embeddingDownNat).X (-(j : ℤ))) NA ≫ _ = _
  change (tilde.functor (CommRingCat.of (Γ(Y, U.val)))).map _ ≫
      (tilde.functor (CommRingCat.of (Γ(Y, U.val)))).map _ ≫ _ = _
  rw [← Functor.map_comp_assoc]
  rw [tensorResolutionMapExtendIso_inv_f (tensorRight NA)
    ComplexShape.embeddingDownNat P.complex (i := j) (i' := -(j : ℤ)) rfl]
  simp only [Iso.inv_hom_id_assoc]
  have ht := (tensorResolutionTildeTensorRightIso (Γ(Y, U.val) : Type u) NA).hom.naturality
    (P.complex.extendXIso ComplexShape.embeddingDownNat
      (i := j) (i' := -(j : ℤ)) rfl).inv
  change tilde.map _ ≫ tensorResolutionTildeTensorHom _ _ _ =
    tensorResolutionTildeTensorHom _ _ _ ≫ _ at ht
  change tilde.map ((tensorRight NA).map _) ≫ _ = _
  rw [reassoc_of% ht]
  exact tensorResolutionChartTensor_tail N U MA NA sN P j

end AlgebraicGeometry
