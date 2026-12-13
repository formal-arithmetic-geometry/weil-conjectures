/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.Basic
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteConstantUnitSquare
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionMonoidal

/-!
# The identification `Λ_X ≅ Λ ⊗ ℤ_X` on sheaves

The identification `AlgebraicGeometry.Etale.constantComplexIsoSingleFunctorExtendScalarsInt` of
the constant complex `Λ_X` with `Λ ⊗ ℤ_X` placed in degree zero is pulled back from the base
`Spec ℤ[1/n]`. Read from the constant sheaf `Λ` in degree zero, it is the image under the
degree-zero embedding of an explicit isomorphism of sheaves
(`AlgebraicGeometry.Etale.constantSheafIsoExtendScalarsInt`).
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u}) [HasInvertibleExponent Λ X]

/-- The sheaf-level form of the identification `Λ_X ≅ Λ ⊗ ℤ_X` of
`constantComplexIsoSingleFunctorExtendScalarsInt`, read from the constant sheaf `Λ` in degree
zero. -/
noncomputable def constantSheafIsoExtendScalarsInt :
    (constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (ModuleCat.of Λ Λ) ≅
      (extendScalars Λ X).obj X.constantSheafInt :=
  ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ)
      (toInvertibleExponentBase (Λ := Λ) X)).app (ModuleCat.of Λ Λ)).symm ≪≫
    (toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ].mapIso
      (extendScalarsConstantZModIso (invertibleExponentBase.{u} Λ) (n := 0) (by simp)).symm ≪≫
    upperStarExtendScalarsConstantSheafIntIso Λ (toInvertibleExponentBase (Λ := Λ) X)

/-- The identification `Λ_X ≅ Λ ⊗ ℤ_X` of `constantComplexIsoSingleFunctorExtendScalarsInt`, read
from the constant sheaf `Λ` in degree zero, is `constantSheafIsoExtendScalarsInt` in degree zero. -/
theorem singleFunctorObjUnitIso_hom_comp_constantComplexIsoSingleFunctorExtendScalarsInt_hom :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) X).hom ≫
        (constantComplexIsoSingleFunctorExtendScalarsInt X Λ).hom =
      (DerivedCategory.singleFunctor _ 0).map (constantSheafIsoExtendScalarsInt Λ X).hom := by
  simp only [constantComplexIsoSingleFunctorExtendScalarsInt,
    constantComplexIsoSingleFunctorExtendScalarsIntOfUnit, constantSheafIsoExtendScalarsInt,
    Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Iso.app_hom,
    Functor.map_comp, Category.assoc]
  set π := toInvertibleExponentBase (Λ := Λ) X
  have hη : leftDerivedUpperStarConstantComplexIso Λ π =
      leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) π :=
    Iso.ext (leftDerivedUpperStarOplaxMonoidal_η _ π)
  have key : (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) X).hom ≫
      (leftDerivedUpperStarConstantComplexIso Λ π).inv =
      (constantSinglePullbackIso (ModuleCat.{u + 1} Λ) π (ModuleCat.of Λ Λ)).inv ≫
        (L((π)^*[ModuleCat.{u + 1} Λ])).map
          (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) _).hom := by
    rw [hη, Iso.eq_inv_comp, ← Category.assoc,
      ordinaryFiniteConstantUnit_square, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hnat := (singleFunctorCompLeftDerivedUpperStarIso (ModuleCat.{u + 1} Λ) π).hom.naturality
    (extendScalarsConstantZModIso (invertibleExponentBase.{u} Λ) (n := 0) (by simp)).inv
  simp only [Functor.comp_map] at hnat
  rw [reassoc_of% key, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% hnat, Iso.inv_comp_eq, constantSinglePullbackIso_hom,
    Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp]

end AlgebraicGeometry.Etale
