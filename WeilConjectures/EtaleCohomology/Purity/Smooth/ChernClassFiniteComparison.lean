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
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteExtClass
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteKummerExt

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

The ingredients live in separate files to keep elaboration memory small:
`WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteKummerExt` writes
`chernClass` as the morphism of an Ext class `κ(L)`, and
`WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteExtClass` computes the cohomology
class of `κ(L)` (with `WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteExtHomEquiv`
relating its morphism to `AlgebraicGeometry.Etale.ordinaryFiniteExtHomEquiv`).
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (T : Scheme.{u}) [CompactSpace T]
  [QuasiSeparatedSpace T] [HasInvertibleExponent Λ T] [NeZero (ringChar Λ)]

omit [NeZero (ringChar Λ)] in
/-- The morphism of the Ext class of
`singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_eq_hom` is the canonical
derived Chern arrow `AlgebraicGeometry.Etale.ordinaryFiniteFirstChern`. -/
theorem chernClassExt_hom_eq_ordinaryFiniteFirstChern (L : T.Pic) :
    ((Abelian.Ext.mk₀ (constantSheafIsoExtendScalarsInt Λ T).hom).comp
        ((kummerCoefficientMap Λ T 2 (Pic.chernClassRootsOfUnity (ringChar Λ)
          (isUnit_ringChar_of_hasInvertibleExponent T) L)).comp
          (Abelian.Ext.mk₀ (extendScalarsRootsOfUnityIsoFiniteEtaleTateLine Λ T).hom)
          (add_zero 2)) (zero_add 2)).hom =
    ordinaryFiniteFirstChern Λ (ringChar Λ) (ringChar.Nat.cast_ringChar) T
      (isUnit_ringChar_of_hasInvertibleExponent T) L :=
  ordinaryFiniteFirstChern_unique _ _ _ _ _ _ _ (ordinaryFiniteClass_chernClassExt_hom Λ T L)

/-- **The two finite models of the first Chern class agree**: read from `Λ[0]` and into
`(μₙ ⊗ Λ)[2]`, the first Chern class `AlgebraicGeometry.Etale.chernClass` is the canonical
derived Chern arrow `AlgebraicGeometry.Etale.ordinaryFiniteFirstChern`. -/
theorem singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso (L : T.Pic) :
    (singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) T).hom ≫ chernClass Λ T L ≫
      (tateObjectOneIsoFiniteEtaleTateLine Λ (ringChar Λ)).hom⟦(2 : ℤ)⟧' =
    ordinaryFiniteFirstChern Λ (ringChar Λ) (ringChar.Nat.cast_ringChar) T
      (isUnit_ringChar_of_hasInvertibleExponent T) L :=
  (singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_eq_hom Λ T L).trans
    (chernClassExt_hom_eq_ordinaryFiniteFirstChern Λ T L)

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
