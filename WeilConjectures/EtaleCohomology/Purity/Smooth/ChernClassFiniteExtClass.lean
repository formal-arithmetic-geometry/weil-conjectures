/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteExtHomEquiv
public import WeilConjectures.EtaleCohomology.Purity.Smooth.IntegralGeneratorExtendScalars

/-!
# The cohomology class of the finite first Chern class

The Ext class `κ(L) ∈ Ext²(Λ, μₙ ⊗ Λ)` used to compare the two finite models of the first Chern
class (see `WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteComparison`) has
cohomology class (`AlgebraicGeometry.Etale.ordinaryFiniteClass`) the image of the Kummer boundary
of `L` under `AlgebraicGeometry.Etale.ordinaryFiniteRootMap`:
`AlgebraicGeometry.Etale.ordinaryFiniteClass_chernClassExt_hom`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (T : Scheme.{u}) [CompactSpace T]
  [QuasiSeparatedSpace T] [HasInvertibleExponent Λ T] [NeZero (ringChar Λ)]

omit [NeZero (ringChar Λ)] in
/-- The cohomology class (`ordinaryFiniteClass`) of the Ext class of
`singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_eq_hom` is the image of the
Kummer boundary of `L` under `ordinaryFiniteRootMap`. -/
theorem ordinaryFiniteClass_ordinaryFiniteExtHomEquiv_chernClassExt (L : T.Pic) :
    ordinaryFiniteClass Λ T (T.finiteEtaleTateLine (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2
      (ordinaryFiniteExtHomEquiv Λ T _ _ 2
        ((Abelian.Ext.mk₀ (constantSheafIsoExtendScalarsInt Λ T).hom).comp
          ((kummerCoefficientMap Λ T 2 (Pic.chernClassRootsOfUnity (ringChar Λ)
            (isUnit_ringChar_of_hasInvertibleExponent T) L)).comp
            (Abelian.Ext.mk₀ (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)
            (add_zero 2)) (zero_add 2))) =
      Sheaf.H.map (ordinaryFiniteRootMap Λ (ringChar Λ) ringChar.Nat.cast_ringChar T) 2
        (T.kummerδ₁ (ringChar Λ) (isUnit_ringChar_of_hasInvertibleExponent T)
          (Scheme.Pic.toCohomologicalPicardGroup T L)) := by
  set x := kummerCoefficientMap Λ T 2 (Pic.chernClassRootsOfUnity (ringChar Λ)
    (isUnit_ringChar_of_hasInvertibleExponent T) L)
  rw [ordinaryFiniteClass_extHomEquiv]
  unfold ordinaryFiniteExtClassCore
  rw [Abelian.Ext.mapExactFunctor_comp, Abelian.Ext.mapExactFunctor_comp,
    Abelian.Ext.mapExactFunctor_mk₀, Abelian.Ext.mapExactFunctor_mk₀,
    Abelian.Ext.mk₀_comp_mk₀_assoc,
    ordinaryFiniteIntegralGenerator_comp_constantSheafIsoExtendScalarsInt_hom,
    ← Abelian.Ext.comp_assoc _ _ _ (zero_add 2) (add_zero 2) (by omega)]
  have hx : (Abelian.Ext.mk₀ (unitIntToExtendScalars Λ T)).comp
      (x.mapExactFunctor (moduleAbelianForget Λ T)) (zero_add 2) =
      Sheaf.H.map ((extendScalarsAdjunction Λ T).unit.app _) 2
        (Pic.chernClassRootsOfUnity (ringChar Λ) (isUnit_ringChar_of_hasInvertibleExponent T) L) :=
    extExtendScalarsIntAddEquiv_kummerCoefficientMap Λ T 2 _
  rw [hx, ← Sheaf.H.map_apply]
  erw [← Sheaf.H.map_comp_apply,
    unit_comp_extendScalarsRootsOfUnityIsoFiniteEtaleTateLine_hom]
  rfl

omit [NeZero (ringChar Λ)] in
/-- The cohomology class of the morphism of
`singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_eq_hom` is the image of the
Kummer boundary of `L` under `ordinaryFiniteRootMap`. -/
theorem ordinaryFiniteClass_chernClassExt_hom (L : T.Pic) :
    ordinaryFiniteClass Λ T (T.finiteEtaleTateLine (ringChar Λ) Λ ringChar.Nat.cast_ringChar) 2
      ((Abelian.Ext.mk₀ (constantSheafIsoExtendScalarsInt Λ T).hom).comp
        ((kummerCoefficientMap Λ T 2 (Pic.chernClassRootsOfUnity (ringChar Λ)
          (isUnit_ringChar_of_hasInvertibleExponent T) L)).comp
          (Abelian.Ext.mk₀ (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)
          (add_zero 2)) (zero_add 2)).hom =
      Sheaf.H.map (ordinaryFiniteRootMap Λ (ringChar Λ) ringChar.Nat.cast_ringChar T) 2
        (T.kummerδ₁ (ringChar Λ) (isUnit_ringChar_of_hasInvertibleExponent T)
          (Scheme.Pic.toCohomologicalPicardGroup T L)) :=
  ordinaryFiniteClass_ordinaryFiniteExtHomEquiv_chernClassExt Λ T L

end AlgebraicGeometry.Etale
