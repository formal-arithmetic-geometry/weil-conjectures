/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.Basic
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.ConstantComplexIsoUnfold
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteConstantUnitSquare
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekProjectionMonoidal

/-!
# The identification `Λ_X ≅ Λ ⊗ ℤ_X` on sheaves

The identification `AlgebraicGeometry.Etale.constantComplexIsoSingleFunctorExtendScalarsInt` of
the constant complex `Λ_X` with `Λ ⊗ ℤ_X` placed in degree zero is pulled back from the base
`Spec ℤ[1/n]`. Read from the constant sheaf `Λ` in degree zero, it is the image under the
degree-zero embedding of an explicit isomorphism of sheaves
(`AlgebraicGeometry.Etale.constantSheafIsoExtendScalarsInt`).

## Implementation details

`AlgebraicGeometry.Etale.hom_comp_trans_hom_eq_map_constantSheafIsoExtendScalarsInt_hom` is
abstracted over the functors to the derived categories, so that its proof does not unfold them.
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

section
attribute [local instance high] SymmetricCategory.toBraidedCategory

/-- `singleFunctorObjUnitIso_hom_comp_constantComplexIsoSingleFunctorExtendScalarsInt_hom` for
arbitrary functors `G_S`, `G_X` in place of the degree-zero embeddings and `F` in place of the
derived pullback. -/
theorem hom_comp_trans_hom_eq_map_constantSheafIsoExtendScalarsInt_hom {D_S D_X : Type*}
    [Category* D_S] [Category* D_X]
    (G_S : Sheaf (invertibleExponentBase.{u} Λ).smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤ D_S)
    (G_X : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ) ⥤ D_X) (F : D_S ⥤ D_X)
    (c : G_S ⋙ F ≅ (toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ] ⋙ G_X)
    {oS : D_S} {oX : D_X} (uS : G_S.obj (𝟙_ _) ≅ oS) (uX : G_X.obj (𝟙_ _) ≅ oX)
    (η UI : F.obj oS ≅ oX) (hη : η = UI)
    (cSP : F.obj (G_S.obj ((constantSheaf (invertibleExponentBase.{u} Λ).smallEtaleTopology
        (ModuleCat.{u + 1} Λ)).obj (ModuleCat.of Λ Λ))) ≅
      G_X.obj ((constantSheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)).obj (ModuleCat.of Λ Λ)))
    (hcSP : cSP.hom = c.hom.app _ ≫ G_X.map ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ)
      (toInvertibleExponentBase (Λ := Λ) X)).hom.app (ModuleCat.of Λ Λ)))
    (hsq : cSP.hom ≫ uX.hom = F.map uS.hom ≫ UI.hom) :
    uX.hom ≫ (η.symm ≪≫ F.mapIso (uS.symm ≪≫ G_S.mapIso
        (extendScalarsConstantZModIso (invertibleExponentBase.{u} Λ) (n := 0) (by simp)).symm :
          oS ≅ G_S.obj ((extendScalars Λ _).obj (invertibleExponentBase.{u} Λ).constantSheafInt)) ≪≫
      c.app _ ≪≫ G_X.mapIso (upperStarExtendScalarsConstantSheafIntIso Λ
        (toInvertibleExponentBase (Λ := Λ) X))).hom =
      G_X.map (constantSheafIsoExtendScalarsInt Λ X).hom := by
  subst hη
  have key : uX.hom ≫ η.inv = cSP.inv ≫ F.map uS.hom := by
    rw [Iso.eq_inv_comp, ← Category.assoc, hsq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hnat := c.hom.naturality
    (extendScalarsConstantZModIso (invertibleExponentBase.{u} Λ) (n := 0) (by simp)).inv
  simp only [Functor.comp_map] at hnat
  simp only [constantSheafIsoExtendScalarsInt, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Iso.app_inv, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% key, ← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    Category.id_comp, reassoc_of% hnat, Iso.inv_comp_eq, hcSP, Category.assoc,
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app]
  simp

end

/-- The identification `Λ_X ≅ Λ ⊗ ℤ_X` of `constantComplexIsoSingleFunctorExtendScalarsInt`, read
from the constant sheaf `Λ` in degree zero, is `constantSheafIsoExtendScalarsInt` in degree zero. -/
theorem singleFunctorObjUnitIso_hom_comp_constantComplexIsoSingleFunctorExtendScalarsInt_hom :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) X).hom ≫
        (constantComplexIsoSingleFunctorExtendScalarsInt X Λ).hom =
      (DerivedCategory.singleFunctor _ 0).map (constantSheafIsoExtendScalarsInt Λ X).hom := by
  rw [constantComplexIsoSingleFunctorExtendScalarsInt_eq]
  exact hom_comp_trans_hom_eq_map_constantSheafIsoExtendScalarsInt_hom Λ X _ _ _
      (singleFunctorCompLeftDerivedUpperStarIso _ _) _ _ _ _
      (Iso.ext (leftDerivedUpperStarOplaxMonoidal_η _ _)) _
      (constantSinglePullbackIso_hom _ _ _)
      (ordinaryFiniteConstantUnit_square Λ (toInvertibleExponentBase (Λ := Λ) X))

end AlgebraicGeometry.Etale
