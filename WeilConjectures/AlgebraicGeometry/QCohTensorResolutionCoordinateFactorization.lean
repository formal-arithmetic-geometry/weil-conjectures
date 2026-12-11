/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module
public import WeilConjectures.AlgebraicGeometry.QCohTensorResolutionCoordinateSheafIso

/-! # Factorization of canonical affine tensor coordinates

## References

* [Stacks, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
-/

@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace AlgebraicGeometry
set_option synthInstance.maxSize 2048
noncomputable local instance QCohTensorResolutionCoordinateFactorization_monoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  SheafOfModules.monoidalCategory X.sheaf
local instance QCohTensorResolutionCoordinateFactorization_zero
    (X : Scheme.{u}) : (curriedTensor X.Modules).PreservesZeroMorphisms :=
  SheafOfModules.preservesZeroMorphisms_curriedTensor X.sheaf
local instance QCohTensorResolutionCoordinateFactorization_objZero
    (X : Scheme.{u}) (M : X.Modules) :
    ((curriedTensor X.Modules).obj M).PreservesZeroMorphisms :=
  SheafOfModules.preservesZeroMorphisms_curriedTensor_obj X.sheaf M

section

variable (Y : Scheme.{u}) (M N : Y.Modules) [M.IsQuasicoherent] [N.IsQuasicoherent]
  (U : Y.affineOpens) (MA NA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
  (sM : MA ≃ₗ[Γ(Y, U.val)] M.val.obj (op U.val))
  (sN : NA ≃ₗ[Γ(Y, U.val)] N.val.obj (op U.val))
  (P : ProjectiveResolution MA) (K F : CochainComplex Y.Modules ℤ)
  (q : K ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj M)
  (s : F ⟶ (CochainComplex.singleFunctor Y.Modules 0).obj N)
  (hK : CochainComplex.IsKFlatTensor (R := Y.sheaf) K)
  (hF : CochainComplex.IsKFlatTensor (R := Y.sheaf) F)
  (hq : QuasiIso q) (hs : QuasiIso s) (n : ℕ)

/- The factorization is proved in four `rfl` steps. Each step unfolds at most one of the named
homologies of `QCohTensorResolutionCoordinateSheafIso`, which keeps the kernel from unfolding the
restriction functor for two of them in one declaration. -/

private theorem tensorResolutionCoordinateSheafIso_eq_trans :
    tensorResolutionCoordinateSheafIso Y M N U MA NA sM sN P K F q s hK hF hq hs n =
      tensorResolutionCoordinateChartIso N U MA NA sN P n ≪≫
        tensorResolutionCoordinateComparisonIso' Y M N U MA sM P K F q s hK hF hq hs (-(n : ℤ)) ≪≫
        (tensorResolutionCoordinateRestrictIso Y U K
          ((CochainComplex.singleFunctor Y.Modules 0).obj N) (-(n : ℤ))).symm :=
  rfl

private theorem tensorResolutionCoordinateSheafIso_trans_chart :
    tensorResolutionCoordinateChartIso N U MA NA sN P n ≪≫
        tensorResolutionCoordinateComparisonIso' Y M N U MA sM P K F q s hK hF hq hs (-(n : ℤ)) ≪≫
        (tensorResolutionCoordinateRestrictIso Y U K
          ((CochainComplex.singleFunctor Y.Modules 0).obj N) (-(n : ℤ))).symm =
      tensorResolutionChartHomologyIso N U MA NA sN P n ≪≫
        tensorResolutionCoordinateComparisonIso Y M N U MA sM P K F q s hK hF hq hs (-(n : ℤ)) ≪≫
        (tensorResolutionCoordinateRestrictIso Y U K
          ((CochainComplex.singleFunctor Y.Modules 0).obj N) (-(n : ℤ))).symm :=
  rfl

private theorem tensorResolutionCoordinateSheafIso_trans_restrict :
    tensorResolutionChartHomologyIso N U MA NA sN P n ≪≫
        tensorResolutionCoordinateComparisonIso Y M N U MA sM P K F q s hK hF hq hs (-(n : ℤ)) ≪≫
        (tensorResolutionCoordinateRestrictIso Y U K
          ((CochainComplex.singleFunctor Y.Modules 0).obj N) (-(n : ℤ))).symm =
      tensorResolutionChartHomologyIso N U MA NA sN P n ≪≫
        tensorResolutionAffineComparisonIso Y M N U MA sM P K F q s hK hF hq hs (-(n : ℤ)) ≪≫
        (tensorResolutionAffineRestrictHomologyIso Y U K
          ((CochainComplex.singleFunctor Y.Modules 0).obj N) (-(n : ℤ))).symm :=
  rfl

private theorem tensorResolutionCoordinateSheafIso_trans_affine :
    tensorResolutionChartHomologyIso N U MA NA sN P n ≪≫
        tensorResolutionAffineComparisonIso Y M N U MA sM P K F q s hK hF hq hs (-(n : ℤ)) ≪≫
        (tensorResolutionAffineRestrictHomologyIso Y U K
          ((CochainComplex.singleFunctor Y.Modules 0).obj N) (-(n : ℤ))).symm =
      tensorResolutionChartHomologyIso N U MA NA sN P n ≪≫
        tensorResolutionChartComparisonIso Y M N U MA sM P K F q s hK hF hq hs (-(n : ℤ)) ≪≫
        (tensorResolutionNormalizedRestrictHomologyIso U.property.fromSpec K
          ((CochainComplex.singleFunctor Y.Modules 0).obj N) (-(n : ℤ))).symm :=
  rfl

end

/-- The canonical sheaf coordinates factor through the affine model and K-flat comparison. -/
theorem tensorResolutionCoordinateSheafIso_factors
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
    tensorResolutionCoordinateSheafIso Y M N U MA NA sM sN P K F q s hK hF hq hs n =
      (tensorResolutionChartHomologyIso N U MA NA sN P n ≪≫
        tensorResolutionChartComparisonIso Y M N U MA sM P K F q s hK hF hq hs (-(n : ℤ)) ≪≫
        (tensorResolutionNormalizedRestrictHomologyIso U.property.fromSpec K
          ((CochainComplex.singleFunctor Y.Modules 0).obj N) (-(n : ℤ))).symm) :=
  (tensorResolutionCoordinateSheafIso_eq_trans ..).trans
    ((tensorResolutionCoordinateSheafIso_trans_chart ..).trans
      ((tensorResolutionCoordinateSheafIso_trans_restrict ..).trans
        (tensorResolutionCoordinateSheafIso_trans_affine ..)))
end AlgebraicGeometry
