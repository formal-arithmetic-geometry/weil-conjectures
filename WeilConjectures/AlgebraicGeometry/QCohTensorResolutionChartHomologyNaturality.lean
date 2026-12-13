/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module
public import WeilConjectures.AlgebraicGeometry.QCohTensorResolutionChartModel
public import WeilConjectures.AlgebraicGeometry.QCohTensorResolutionTotalCoherence
public import
  WeilConjectures.AlgebraicGeometry.QCohTensorResolutionChartHomologyNaturalityFromSquare
import WeilConjectures.AlgebraicGeometry.Modules.AffineTildeTensor

/-! # Affine tensor-homology naturality

## References

* [Stacks, Tag 08DX](https://stacks.math.columbia.edu/tag/08DX)
* [Stacks, Tag 06YT](https://stacks.math.columbia.edu/tag/06YT)
* [Stacks, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open scoped TensorProduct
namespace AlgebraicGeometry
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable local instance QCohTensorResolutionChartHomologyNaturality_monoidal
    (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  SheafOfModules.monoidalCategory X.sheaf
local instance QCohTensorResolutionChartHomologyNaturality_zero
    (X : Scheme.{u}) : (curriedTensor X.Modules).PreservesZeroMorphisms :=
  SheafOfModules.preservesZeroMorphisms_curriedTensor X.sheaf
local instance QCohTensorResolutionChartHomologyNaturality_objZero
    (X : Scheme.{u}) (L : X.Modules) :
    ((curriedTensor X.Modules).obj L).PreservesZeroMorphisms :=
  SheafOfModules.preservesZeroMorphisms_curriedTensor_obj X.sheaf L

/-- Naturality of the affine tensor homology identification (Stacks, Tags 08DX, 08DV, 01I9).
This holds for `n = 0`, zero modules and the zero ring, and does not require the ring
restriction map to be flat. -/
theorem tensorResolutionChartHomologyIso_naturality
    (Y : Scheme.{u}) (N : Y.Modules) [N.IsQuasicoherent]
    (MA NA : ∀ U : Y.affineOpens, ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (sN : ∀ U : Y.affineOpens, NA U ≃ₗ[Γ(Y, U.val)] N.val.obj (op U.val))
    (P : ∀ U, ProjectiveResolution (MA U))
    (n : ℕ)
    (V U : Y.affineOpens) (h : V.val ≤ U.val)
    (b : NA U →ₛₗ[(Y.presheaf.map (homOfLE h).op).hom] NA V)
    (a : (P U).complex ⟶ ((ModuleCat.restrictScalars
      (Y.presheaf.map (homOfLE h).op).hom).mapHomologicalComplex (.down ℕ)).obj
        (P V).complex)
    (k : ((tensorRight (NA U)).mapHomologicalComplex (.down ℕ)).obj (P U).complex ⟶
      ((ModuleCat.restrictScalars (Y.presheaf.map (homOfLE h).op).hom).mapHomologicalComplex
        (.down ℕ)).obj
        (((tensorRight (NA V)).mapHomologicalComplex (.down ℕ)).obj (P V).complex))
    (hb : ∀ y : NA U,
      sN V (b y) = N.val.map (homOfLE h).op (sN U y))
    (hk : ∀ (j : ℕ) (x : (P U).complex.X j) (y : NA U),
      k.f j (x ⊗ₜ[Γ(Y, U.val)] y) =
        (show (P V).complex.X j from a.f j x) ⊗ₜ[Γ(Y, V.val)] (b y)) :
    let φ := Y.presheaf.map (homOfLE h).op
    let LB := ((tensorRight (NA V)).mapHomologicalComplex (.down ℕ)).obj (P V).complex
    let t := HomologicalComplex.homologyMap k n ≫
      ((LB.sc n).mapHomologyIso (ModuleCat.restrictScalars φ.hom)).hom
    (Scheme.Modules.restrictFunctor (Spec.map φ)).map
        (tensorResolutionChartHomologyIso N U (MA U) (NA U) (sN U) (P U) n).hom ≫
        (((CochainComplex.mapBifunctor (tensorResolutionChartComplex U (MA U) (P U))
          (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)).obj
            ((CochainComplex.singleFunctor Y.Modules 0).obj N))
          (curriedTensor (Spec Γ(Y, U.val)).Modules)).sc (-(n : ℤ))).mapHomologyIso
            (Scheme.Modules.restrictFunctor (Spec.map φ))).inv ≫
        HomologicalComplex.homologyMap
          (tensorResolutionRestrictionTensorMap (Spec.map φ)
            (tensorResolutionChartComplex U (MA U) (P U))
            (((Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up
                ℤ)).obj
              ((CochainComplex.singleFunctor Y.Modules 0).obj N))
            (tensorResolutionChartComplex V (MA V) (P V))
            (((Scheme.Modules.restrictFunctor V.property.fromSpec).mapHomologicalComplex (.up
                ℤ)).obj
              ((CochainComplex.singleFunctor Y.Modules 0).obj N))
            (tensorResolutionSemilinearComplexMap φ (.up ℤ)
              ((P U).complex.extend ComplexShape.embeddingDownNat)
              ((P V).complex.extend ComplexShape.embeddingDownNat)
              (tensorResolutionExtendSemilinear φ.hom ComplexShape.embeddingDownNat
                (P U).complex (P V).complex a))
            (tensorResolutionChartRestrictionComplexIso Y V U h
              ((CochainComplex.singleFunctor Y.Modules 0).obj N)).hom) (-(n : ℤ)) =
      tensorResolutionSemilinearMap φ t ≫
        (tensorResolutionChartHomologyIso N V (MA V) (NA V) (sN V) (P V) n).hom := by
  dsimp only
  let φ := Y.presheaf.map (homOfLE h).op
  let b' : (NA U) ⟶ (ModuleCat.restrictScalars φ.hom).obj (NA V) :=
    ModuleCat.ofHom (X := NA U) (Y := (ModuleCat.restrictScalars φ.hom).obj (NA V))
      { toFun := b
        map_add' := b.map_add'
        map_smul' := b.map_smul' }
  have hb' : ∀ y : NA U,
      sN V (b' y) = N.val.map (homOfLE h).op (sN U y) := by
    intro y
    exact hb y
  have hk' : ∀ (j : ℕ) (x : (P U).complex.X j) (y : NA U),
      k.f j (x ⊗ₜ[Γ(Y, U.val)] y) =
        (show (P V).complex.X j from a.f j x) ⊗ₜ[Γ(Y, V.val)] (show NA V from b' y) := by
    intro j x y
    exact hk j x y
  let EA := tensorResolutionChartComplex U (MA U) (P U)
  let EB := tensorResolutionChartComplex V (MA V) (P V)
  let N0 := (CochainComplex.singleFunctor Y.Modules 0).obj N
  let RU := (Scheme.Modules.restrictFunctor U.property.fromSpec).mapHomologicalComplex (.up ℤ)
  let RV := (Scheme.Modules.restrictFunctor V.property.fromSpec).mapHomologicalComplex (.up ℤ)
  let a' := tensorResolutionSemilinearComplexMap φ (.up ℤ)
    ((P U).complex.extend ComplexShape.embeddingDownNat)
    ((P V).complex.extend ComplexShape.embeddingDownNat)
    (tensorResolutionExtendSemilinear φ.hom ComplexShape.embeddingDownNat
      (P U).complex (P V).complex a)
  let l := tensorResolutionRestrictionTensorMap (Spec.map φ)
    EA (RU.obj N0) EB (RV.obj N0) a'
    (tensorResolutionChartRestrictionComplexIso Y V U h N0).hom
  have hl := tensorResolutionChartTensorIso_naturality_of_pure_tensors
    N V U h (MA U) (NA U) (MA V) (NA V) (sN U) (sN V)
    (P U) (P V) b' a k hb' hk'
  exact tensorResolutionChartHomologyIso_naturality_of_square
    Y N V U h (MA U) (NA U) (MA V) (NA V) (sN U) (sN V)
    (P U) (P V) n k l hl

end AlgebraicGeometry
