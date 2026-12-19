/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.KummerCoefficientBaseChange
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteP1Kummer
public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.ConstantSheafExtendScalarsInt
public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineSheafIso
public import WeilConjectures.EtaleCohomology.Purity.Smooth.KummerChernClass

/-!
# The Ext class of the finite first Chern class through `ordinaryFiniteExtHomEquiv`

The morphism of the Ext class `κ(L) ∈ Ext²(Λ, μₙ ⊗ Λ)` used to compare the two finite models of the
first Chern class (see `WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteComparison`)
is its image under the cached equivalence `AlgebraicGeometry.Etale.ordinaryFiniteExtHomEquiv`:
`AlgebraicGeometry.Etale.chernClassExt_hom_eq_ordinaryFiniteExtHomEquiv`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (T : Scheme.{u}) [CompactSpace T]
  [QuasiSeparatedSpace T] [HasInvertibleExponent Λ T] [NeZero (ringChar Λ)]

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

end AlgebraicGeometry.Etale
