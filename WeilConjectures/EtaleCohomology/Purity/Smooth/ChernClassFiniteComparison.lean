/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.IntegralGeneratorExtendScalars
public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineSheafIso
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteFirstChern
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ProjectiveLineDiagonalIntegrals
public import WeilConjectures.EtaleCohomology.TateTwist.Normalized

/-!
# Two models of the first Chern class with finite coefficients

Let `Λ` be a commutative ring of characteristic `n ≠ 0` and `X` a quasi-compact quasi-separated
scheme on which `n` is invertible. The first Chern class of a line bundle `L` on `X` is
constructed twice from the Kummer boundary `H¹(X, 𝔾ₘ) ⟶ H²(X, μₙ)`:

* `AlgebraicGeometry.Etale.chernClass`: `Λ_X ⟶ Λ_X(1)[2]` with `Λ_X(1)` the Tate twist datum;
* `AlgebraicGeometry.Etale.ordinaryFiniteFirstChern`: `Λ[0] ⟶ (μₙ ⊗ Λ)[2]`, with
  `μₙ ⊗ Λ = Scheme.finiteEtaleTateLine`.

They agree under the identifications `Λ[0] ≅ Λ_X` (`singleFunctorObjUnitIso`) and
`Λ_X(1) ≅ (μₙ ⊗ Λ)[0]` (`AlgebraicGeometry.Etale.tateObjectOneIsoFiniteEtaleTateLine`):
`AlgebraicGeometry.Etale.singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (T : Scheme.{u}) [CompactSpace T]
  [QuasiSeparatedSpace T] [HasInvertibleExponent Λ T] [NeZero (ringChar Λ)]

/-- The class `κ(L) ∈ Ext²(Λ, μₙ ⊗ Λ)` read through `Λ ≅ Λ ⊗ ℤ` and `Λ ⊗ μₙ ≅ μₙ ⊗ Λ`: the
first Chern class `AlgebraicGeometry.Etale.chernClass`, read from `Λ[0]` and into `(μₙ ⊗ Λ)[2]`,
is the morphism of this class. -/
theorem singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_eq_hom (L : T.Pic) :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).hom ≫ chernClass Λ T L ≫
      (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).hom⟦(2 : ℤ)⟧' =
      ((Abelian.Ext.mk₀ (constantSheafIsoExtendScalarsInt Λ T).hom).comp
        ((kummerCoefficientMap Λ T 2 (Pic.chernClassRootsOfUnity (ringChar Λ)
          (isUnit_ringChar_of_hasInvertibleExponent T) L)).comp
          (Abelian.Ext.mk₀ (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)
          (add_zero 2)) (zero_add 2)).hom := by
  rw [chernClass_eq, Abelian.Ext.comp_hom, Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom,
    Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp, ShiftedHom.comp_mk₀,
    ← singleFunctorObjUnitIso_hom_comp_constantComplexIsoSingleFunctorExtendScalarsInt_hom,
    ← tateTwistObjectOneIso_inv_comp_tateObjectOneIsoFiniteEtaleTateLine_hom]
  simp only [Category.assoc, Functor.map_comp, Abelian.Ext.homAddEquiv_apply]
  rfl

omit [NeZero (ringChar Λ)] in
/-- The morphism of an Ext class from the constant sheaf `Λ` is its image under the cached
equivalence `ordinaryFiniteExtHomEquiv`, stated for the Ext class of
`singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_eq_hom`. -/
theorem chernClassExt_hom_eq_ordinaryFiniteExtHomEquiv (L : T.Pic) :
    ((Abelian.Ext.mk₀ (constantSheafIsoExtendScalarsInt Λ T).hom).comp
        ((kummerCoefficientMap Λ T 2 (Pic.chernClassRootsOfUnity (ringChar Λ)
          (isUnit_ringChar_of_hasInvertibleExponent T) L)).comp
          (Abelian.Ext.mk₀ (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)
          (add_zero 2)) (zero_add 2)).hom =
      ordinaryFiniteExtHomEquiv Λ T _ _ 2
        ((Abelian.Ext.mk₀ (constantSheafIsoExtendScalarsInt Λ T).hom).comp
          ((kummerCoefficientMap Λ T 2 (Pic.chernClassRootsOfUnity (ringChar Λ)
            (isUnit_ringChar_of_hasInvertibleExponent T) L)).comp
            (Abelian.Ext.mk₀ (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)
            (add_zero 2)) (zero_add 2)) :=
  rfl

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
  (congrArg _ (chernClassExt_hom_eq_ordinaryFiniteExtHomEquiv Λ T L)).trans
    (ordinaryFiniteClass_ordinaryFiniteExtHomEquiv_chernClassExt Λ T L)

/-- **The two finite models of the first Chern class agree**: read from `Λ[0]` and into
`(μₙ ⊗ Λ)[2]`, the first Chern class `AlgebraicGeometry.Etale.chernClass` is the canonical
derived Chern arrow `AlgebraicGeometry.Etale.ordinaryFiniteFirstChern`. -/
theorem singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso (L : T.Pic) :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).hom ≫ chernClass Λ T L ≫
      (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).hom⟦(2 : ℤ)⟧' =
    ordinaryFiniteFirstChern Λ (ringChar Λ) (ringChar.Nat.cast_ringChar) T
      (isUnit_ringChar_of_hasInvertibleExponent T) L :=
  (singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_eq_hom Λ T L).trans
    (ordinaryFiniteFirstChern_unique _ _ _ _ _ _ _ (ordinaryFiniteClass_chernClassExt_hom Λ T L))

section CycleClass

variable [Finite Λ] {D : Scheme.{u}} (i : D ⟶ T) [IsRegularImmersion 1 i]

/-- **Reduction of the comparison of the two finite cycle classes to the first Chern class.** If
the cycle class `AlgebraicGeometry.Etale.cartierKummerCycleClass` of an effective Cartier divisor
`i : D ⟶ T` is the first Chern class of a line bundle `L` (for `L = 𝒪_T(D)`), then, read from
`Λ[0]` and into `(μₙ ⊗ Λ)[2]`, it is the canonical derived Chern arrow
`AlgebraicGeometry.Etale.ordinaryFiniteFirstChern` of `L`. -/
theorem singleFunctorObjUnitIso_hom_comp_cartierKummerCycleClass_comp_tateObjectOneIso
    (hP : SupportedTatePure Λ 1 i) (L : T.Pic)
    (h : cartierKummerCycleClass Λ i hP = chernClass Λ T L) :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).hom ≫ cartierKummerCycleClass Λ i hP ≫
      (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).hom⟦(2 : ℤ)⟧' =
    ordinaryFiniteFirstChern Λ (ringChar Λ) (ringChar.Nat.cast_ringChar) T
      (isUnit_ringChar_of_hasInvertibleExponent T) L := by
  rw [h]
  exact singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso Λ T L

end CycleClass

end AlgebraicGeometry.Etale
