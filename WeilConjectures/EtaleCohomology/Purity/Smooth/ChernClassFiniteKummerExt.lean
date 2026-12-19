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
# The finite first Chern class as the morphism of an Ext class

Read from `Λ[0]` and into `(μₙ ⊗ Λ)[2]`, the first Chern class `AlgebraicGeometry.Etale.chernClass`
is the morphism of the Ext class `κ(L) ∈ Ext²(Λ, μₙ ⊗ Λ)` obtained from the Kummer class of `L`
through `Λ ≅ Λ ⊗ ℤ` and `Λ ⊗ μₙ ≅ μₙ ⊗ Λ`:
`AlgebraicGeometry.Etale.singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_eq_hom`.
This is used in `WeilConjectures.EtaleCohomology.Purity.Smooth.ChernClassFiniteComparison`.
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

end AlgebraicGeometry.Etale
