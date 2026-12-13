/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.Purity.Smooth.ReductionTateTwist
public import WeilConjectures.SixFunctors.Etale.Derived.ExtendScalarsUnitSingle

/-!
# The transpose of the reduction of the Tate twists

Let `ρ : Λ →+* Λ'` be a surjective morphism of commutative rings of positive characteristics
with principal kernel, and `Ψ = - ⊗ᴸ_Λ Λ' ⊣ Res` the derived extension and restriction of scalars
of étale sheaves. The identification `Ψ Λ_X(d) ≅ Λ'_X(d)`
(`AlgebraicGeometry.Etale.derivedExtendScalarsTateObjectIso`) is determined by its transpose
`Λ_X(d) ⟶ Res Λ'_X(d)` under `Ψ ⊣ Res`. In degree zero, it is the morphism of sheaves
`Λ_X(1)^{⊗ d} ⟶ Res Λ'_X(1)^{⊗ d}` (`AlgebraicGeometry.Etale.tateSheafPowChangeMap`) transposed to
`Λ' ⊗_Λ Λ_X(d) ≅ Λ'_X(d)` (`AlgebraicGeometry.Etale.sheafExtendScalarsTateTwistSheafIso`)
(`AlgebraicGeometry.Etale.unit_app_comp_map_derivedExtendScalarsTateObjectIso_hom`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (ρ : Λ →+* Λ') (X : Scheme.{u})
  [NeZero (ringChar Λ)] [NeZero (ringChar Λ')] [HasInvertibleExponent Λ X]
  [HasInvertibleExponent Λ' X]

/-- The change of coefficients `Λ_X(1)^{⊗ d} ⟶ Res Λ'_X(1)^{⊗ d}` of the tensor powers of the
Tate sheaves: the transpose of `Λ' ⊗_Λ Λ_X(d) ≅ Λ'_X(d)`
(`AlgebraicGeometry.Etale.sheafExtendScalarsTateTwistSheafIso`) under the extension–restriction
adjunction. -/
noncomputable def tateSheafPowChangeMap (d : ℕ) :
    tateSheafPow Λ X d ⟶
      (Sheaf.restrictScalars X.smallEtaleTopology ρ).obj (tateSheafPow Λ' X d) :=
  (tateTwistSheafNatIso Λ X d).inv ≫
    (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ).unit.app (tateTwistSheaf Λ X d) ≫
    (Sheaf.restrictScalars X.smallEtaleTopology ρ).map
      ((sheafExtendScalarsTateTwistSheafIso ρ X d).hom ≫ (tateTwistSheafNatIso Λ' X d).hom)

variable {ρ} (hρ : Function.Surjective ρ) {a : Λ} (ha : RingHom.ker ρ = Ideal.span {a})

/-- **The transpose of `Ψ Λ_X(d) ≅ Λ'_X(d)`** under `Ψ ⊣ Res` is, in degree zero, the change of
coefficients `Λ_X(1)^{⊗ d} ⟶ Res Λ'_X(1)^{⊗ d}` (`tateSheafPowChangeMap`). -/
lemma unit_app_comp_map_derivedExtendScalarsTateObjectIso_hom (d : ℕ) :
    (tateObjectNatIsoSingleFunctor Λ X d).inv ≫
        (derivedExtendScalarsAdjunction hρ ha X).unit.app (tateObject Λ X d) ≫
        (Sheaf.derivedRestrictScalars X.smallEtaleTopology ρ).map
          (derivedExtendScalarsTateObjectIso hρ ha X d).hom =
      (DerivedCategory.singleFunctor _ 0).map (tateSheafPowChangeMap ρ X d) ≫
        ((Sheaf.restrictScalars X.smallEtaleTopology ρ).mapDerivedCategorySingleFunctor 0).inv.app
          (tateSheafPow Λ' X d) ≫
        (Sheaf.derivedRestrictScalars X.smallEtaleTopology ρ).map
          (tateObjectNatIsoSingleFunctor Λ' X d).inv := by
  have := preservesKFlatQuasiIso_extendScalars hρ ha X
  exact Adjunction.derivedAdjunction_ofNatIsoRight_unit_app_comp_map_singleFunctor_trans
    (Sheaf.extendScalarsAdjunction X.smallEtaleTopology ρ) (flat_tateTwistSheaf Λ X d)
    (tateTwistObjectIsoSingleFunctor Λ X d) (tateTwistSheafNatIso Λ X d)
    (sheafExtendScalarsTateTwistSheafIso ρ X d) (tateTwistObjectIsoSingleFunctor Λ' X d)
    (tateTwistSheafNatIso Λ' X d)

end AlgebraicGeometry.Etale
