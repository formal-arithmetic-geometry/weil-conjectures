/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module
public import WeilConjectures.AlgebraicGeometry.QCohTensorResolutionChartComparisonIso
public import WeilConjectures.AlgebraicGeometry.QCohTensorResolutionHomologyCoherence

@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace AlgebraicGeometry
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable local instance TensorResolutionCoordinateSheafIso_localInst1 (X : Scheme.{u})
  : MonoidalCategory X.Modules :=
  SheafOfModules.monoidalCategory X.sheaf
local instance TensorResolutionCoordinateSheafIso_localInst2 (X : Scheme.{u}) :
  (curriedTensor X.Modules).PreservesZeroMorphisms :=
  SheafOfModules.preservesZeroMorphisms_curriedTensor X.sheaf
local instance TensorResolutionCoordinateSheafIso_localInst3 (X : Scheme.{u}) (M : X.Modules) :
    ((curriedTensor X.Modules).obj M).PreservesZeroMorphisms :=
  SheafOfModules.preservesZeroMorphisms_curriedTensor_obj X.sheaf M

/-! The chart-side and restricted tensor homologies get their own names so that the body of
`tensorResolutionCoordinateSheafIso` contains no abstracted proof of affineness. Comparing such
proofs with `U.2` inside restricted complexes makes the kernel unfold the restriction functor. -/

/-- The homology of the tensor product of the chart complex with the restriction of `N`. -/
noncomputable def tensorResolutionChartTensorHomology (Y : Scheme.{u}) (N : Y.Modules)
    (U : Y.affineOpens) (MA : ModuleCat.{u} (Γ(Y, U.val) : Type u)) (P : ProjectiveResolution MA)
    (i : ℤ) : (Spec Γ(Y, U.val)).Modules :=
  (CochainComplex.mapBifunctor (tensorResolutionChartComplex U MA P)
    (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj
      ((CochainComplex.singleFunctor Y.Modules 0).obj N))
    (curriedTensor (Spec Γ(Y, U.val)).Modules)).homology i

/-- The homology of the tensor product of the restrictions of `K` and `L` to an affine open. -/
noncomputable def tensorResolutionRestrictTensorHomology (Y : Scheme.{u}) (U : Y.affineOpens)
    (K L : CochainComplex Y.Modules ℤ) (i : ℤ) : (Spec Γ(Y, U.val)).Modules :=
  (CochainComplex.mapBifunctor
    (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj K)
    (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj L)
    (curriedTensor (Spec Γ(Y, U.val)).Modules)).homology i

/-- `tensorResolutionChartHomologyIso` with target `tensorResolutionChartTensorHomology`. -/
noncomputable def tensorResolutionCoordinateChartIso {Y : Scheme.{u}}
    (N : Y.Modules) [N.IsQuasicoherent]
    (U : Y.affineOpens) (MA NA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (sN : NA ≃ₗ[Γ(Y, U.val)] N.val.obj (op U.val)) (P : ProjectiveResolution MA) (n : ℕ) :
    tilde (R := Γ(Y, U.val))
        ((((tensorRight NA).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n) ≅
      tensorResolutionChartTensorHomology Y N U MA P (-(n : ℤ)) :=
  tensorResolutionChartHomologyIso N U MA NA sN P n

/-- `tensorResolutionChartComparisonIso`, restated with the instances of this file. -/
noncomputable def tensorResolutionAffineComparisonIso
    (Y : Scheme.{u}) (M N : Y.Modules) [M.IsQuasicoherent]
    (U : Y.affineOpens) (MA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (sM : MA ≃ₗ[Γ(Y, U.val)] M.val.obj (op U.val))
    (P : ProjectiveResolution MA) (K F : CochainComplex Y.Modules ℤ)
    (q : K ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj M)
    (s : F ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj N)
    (hK : CochainComplex.IsKFlatTensor (R := Y.sheaf) K)
    (hF : CochainComplex.IsKFlatTensor (R := Y.sheaf) F)
    (hq : QuasiIso q) (hs : QuasiIso s) (i : ℤ) :
    (CochainComplex.mapBifunctor (tensorResolutionChartComplex U MA P)
      (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj
        ((CochainComplex.singleFunctor Y.Modules 0).obj N))
      (curriedTensor (Spec Γ(Y, U.val)).Modules)).homology i ≅
    (CochainComplex.mapBifunctor
      (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj K)
      (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj
        ((CochainComplex.singleFunctor Y.Modules 0).obj N))
      (curriedTensor (Spec Γ(Y, U.val)).Modules)).homology i :=
  tensorResolutionChartComparisonIso Y M N U MA sM P K F q s hK hF hq hs i

/-- `tensorResolutionAffineComparisonIso` with target `tensorResolutionRestrictTensorHomology`. -/
noncomputable def tensorResolutionCoordinateComparisonIso
    (Y : Scheme.{u}) (M N : Y.Modules) [M.IsQuasicoherent]
    (U : Y.affineOpens) (MA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (sM : MA ≃ₗ[Γ(Y, U.val)] M.val.obj (op U.val))
    (P : ProjectiveResolution MA) (K F : CochainComplex Y.Modules ℤ)
    (q : K ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj M)
    (s : F ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj N)
    (hK : CochainComplex.IsKFlatTensor (R := Y.sheaf) K)
    (hF : CochainComplex.IsKFlatTensor (R := Y.sheaf) F)
    (hq : QuasiIso q) (hs : QuasiIso s) (i : ℤ) :
    (CochainComplex.mapBifunctor (tensorResolutionChartComplex U MA P)
      (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj
        ((CochainComplex.singleFunctor Y.Modules 0).obj N))
      (curriedTensor (Spec Γ(Y, U.val)).Modules)).homology i ≅
    tensorResolutionRestrictTensorHomology Y U K
      ((CochainComplex.singleFunctor Y.Modules 0).obj N) i :=
  tensorResolutionAffineComparisonIso Y M N U MA sM P K F q s hK hF hq hs i

/-- `tensorResolutionCoordinateComparisonIso` with source `tensorResolutionChartTensorHomology`. -/
noncomputable def tensorResolutionCoordinateComparisonIso'
    (Y : Scheme.{u}) (M N : Y.Modules) [M.IsQuasicoherent]
    (U : Y.affineOpens) (MA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (sM : MA ≃ₗ[Γ(Y, U.val)] M.val.obj (op U.val))
    (P : ProjectiveResolution MA) (K F : CochainComplex Y.Modules ℤ)
    (q : K ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj M)
    (s : F ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj N)
    (hK : CochainComplex.IsKFlatTensor (R := Y.sheaf) K)
    (hF : CochainComplex.IsKFlatTensor (R := Y.sheaf) F)
    (hq : QuasiIso q) (hs : QuasiIso s) (i : ℤ) :
    tensorResolutionChartTensorHomology Y N U MA P i ≅
      tensorResolutionRestrictTensorHomology Y U K
        ((CochainComplex.singleFunctor Y.Modules 0).obj N) i :=
  tensorResolutionCoordinateComparisonIso Y M N U MA sM P K F q s hK hF hq hs i

/-- `tensorResolutionNormalizedRestrictHomologyIso` for the inclusion of an affine open. -/
noncomputable def tensorResolutionAffineRestrictHomologyIso (Y : Scheme.{u}) (U : Y.affineOpens)
    (K L : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (Scheme.Modules.restrictFunctor U.property.fromSpec).obj
        ((CochainComplex.mapBifunctor K L (curriedTensor Y.Modules)).homology i) ≅
      (CochainComplex.mapBifunctor
        (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj K)
        (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj L)
        (curriedTensor (Spec Γ(Y, U.val)).Modules)).homology i :=
  tensorResolutionNormalizedRestrictHomologyIso U.property.fromSpec K L i

/-- `tensorResolutionAffineRestrictHomologyIso` with target
`tensorResolutionRestrictTensorHomology`. -/
noncomputable def tensorResolutionCoordinateRestrictIso (Y : Scheme.{u}) (U : Y.affineOpens)
    (K L : CochainComplex Y.Modules ℤ) (i : ℤ) :
    (Scheme.Modules.restrictFunctor U.property.fromSpec).obj
        ((CochainComplex.mapBifunctor K L (curriedTensor Y.Modules)).homology i) ≅
      tensorResolutionRestrictTensorHomology Y U K L i :=
  tensorResolutionAffineRestrictHomologyIso Y U K L i

/-- Affine ordinary tensor coordinates obtained through one global second resolution. -/
noncomputable def tensorResolutionCoordinateSheafIso
    (Y : Scheme.{u}) (M N : Y.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
    (U : Y.affineOpens) (MA NA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (sM : MA ≃ₗ[Γ(Y, U.val)] M.val.obj (op U.val))
    (sN : NA ≃ₗ[Γ(Y, U.val)] N.val.obj (op U.val))
    (P : ProjectiveResolution MA) (K F : CochainComplex Y.Modules ℤ)
    (q : K ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj M)
    (s : F ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj N)
    (hK : CochainComplex.IsKFlatTensor (R := Y.sheaf) K)
    (hF : CochainComplex.IsKFlatTensor (R := Y.sheaf) F)
    (hq : QuasiIso q) (hs : QuasiIso s) (n : ℕ) :
    tilde (R := Γ(Y, U.val))
        ((((tensorRight NA).mapHomologicalComplex (.down ℕ)).obj P.complex).homology n) ≅
      (Scheme.Modules.restrictFunctor U.property.fromSpec).obj
        ((CochainComplex.mapBifunctor K
          ((CochainComplex.singleFunctor Y.Modules 0).obj N)
          (curriedTensor Y.Modules)).homology (-(n : ℤ))) :=
  tensorResolutionCoordinateChartIso N U MA NA sN P n ≪≫
    tensorResolutionCoordinateComparisonIso' Y M N U MA sM P K F q s hK hF hq hs (-(n : ℤ)) ≪≫
    (tensorResolutionCoordinateRestrictIso Y U K
      ((CochainComplex.singleFunctor Y.Modules 0).obj N) (-(n : ℤ))).symm

end AlgebraicGeometry
