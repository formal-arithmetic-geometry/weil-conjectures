/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.MapDerivedCategoryCompLeftDerivedUnit
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientComparison
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.HomComparison
public import WeilConjectures.SixFunctors.ProEtale.ScalarExtensionComparisonUpperStar

/-!
# The commutation of `ν^*` with the derived extension of scalars and the units

Let `φ : Λ →+* Λ'` be a surjective morphism of commutative rings with principal kernel and
`Ψ = - ⊗ᴸ_Λ Λ'` the derived extensions of scalars of étale and pro-étale sheaves. The
commutation `Ψ ν^* ≅ ν^* Ψ`
(`AlgebraicGeometry.ProEtale.comparisonUpperStarDerivedExtendScalarsIso`) is compatible with the
unit comparisons `Ψ Λ ≅ Λ'` of both sides and with the identifications `ν^* Λ ≅ Λ`
(`AlgebraicGeometry.ProEtale.DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso`):
```
Ψ Λ ──Ψ(ν^* Λ ≅ Λ)⁻¹──▶ Ψ ν^* Λ ──≅──▶ ν^* Ψ Λ ──ν^* η──▶ ν^* Λ' ──≅──▶ Λ'
```
is the unit comparison of the pro-étale `Ψ`
(`AlgebraicGeometry.ProEtale.map_mapDerivedCategoryComparisonUpperStarUnitIso_inv_comp`).

This is an instance of the general statement
`CategoryTheory.Functor.leftDerivedFunctor_map_mapDerivedCategoryObjUnitIso_inv_comp`, whose
hypothesis is that the isomorphism `ν^*(Λ' ⊗_Λ -) ≅ Λ' ⊗_Λ ν^*(-)` of sheaves is compatible
with the unit comparisons, being monoidal
(`AlgebraicGeometry.ProEtale.comparisonUpperStarCompExtendScalarsIso_inv_app_unit_comp_η`).

## Main definitions and statements

- `AlgebraicGeometry.ProEtale.derivedExtendScalarsUnitIso`: the unit comparison `Ψ Λ ≅ Λ'` of the
  pro-étale `Ψ`.
- `AlgebraicGeometry.ProEtale.map_mapDerivedCategoryComparisonUpperStarUnitIso_inv_comp`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
open _root_.DerivedCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

section Sheaf

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') (X : Scheme.{u})

/-- The isomorphism `ν^*(Λ' ⊗_Λ -) ≅ Λ' ⊗_Λ ν^*(-)` of sheaves is compatible with the unit
comparisons, being monoidal. -/
lemma comparisonUpperStarCompExtendScalarsIso_inv_app_unit_comp_η :
    (comparisonUpperStarCompExtendScalarsIso φ X).inv.app (𝟙_ _) ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).map (η ν^*(X)[ModuleCat.{u + 1} Λ]) ≫
          η (Sheaf.extendScalars (ProEt.topology X) φ) =
      ν^*(X)[ModuleCat.{u + 1} Λ'].map (η (Sheaf.extendScalars X.smallEtaleTopology φ)) ≫
        η ν^*(X)[ModuleCat.{u + 1} Λ'] := by
  let := φ.toAlgebra
  have h := (isMonoidal_sheafExtendScalarsCompComparisonUpperStarIso_hom Λ Λ' X).unit
  have h' : (sheafExtendScalarsCompComparisonUpperStarIso Λ Λ' X).hom.app (𝟙_ _) ≫
      η (ν^*(X)[ModuleCat.{u + 1} Λ] ⋙ sheafExtendScalars (algebraMap Λ Λ') X) =
      η (Etale.sheafExtendScalars (algebraMap Λ Λ') X ⋙ ν^*(X)[ModuleCat.{u + 1} Λ']) := by
    rw [← cancel_epi (ε (Etale.sheafExtendScalars (algebraMap Λ Λ') X ⋙
      ν^*(X)[ModuleCat.{u + 1} Λ'])), reassoc_of% h, Functor.Monoidal.ε_η,
      Functor.Monoidal.ε_η]
  rw [Functor.OplaxMonoidal.comp_η, Functor.OplaxMonoidal.comp_η] at h'
  exact h'

end Sheaf

section Unit

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {φ : Λ →+* Λ'}
  (hφ : Function.Surjective φ) {a : Λ} (ha : RingHom.ker φ = Ideal.span {a}) (X : Scheme.{u})

/-- The unit comparison of the derived extension of scalars of pro-étale sheaves,
`Ψ Λ_X ≅ Λ'_X`. -/
noncomputable def derivedExtendScalarsUnitIso :
    (derivedExtendScalars hφ ha X).obj (𝟙_ _) ≅ 𝟙_ _ :=
  haveI := preservesKFlatQuasiIso_extendScalars hφ ha X
  (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).leftDerivedFunctorObjUnitIso

/-- **The commutation of `ν^*` with the change of coefficients is compatible with the units.** The
composite `Ψ Λ ≅ Ψ ν^* Λ ≅ ν^* Ψ Λ ≅ ν^* Λ' ≅ Λ'` of the identification
`ν^* Λ ≅ Λ` (`DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso`), the commutation
`comparisonUpperStarDerivedExtendScalarsIso` and the unit comparison of the étale `Ψ` is the unit
comparison of the pro-étale `Ψ` (`derivedExtendScalarsUnitIso`). -/
theorem map_mapDerivedCategoryComparisonUpperStarUnitIso_inv_comp :
    haveI := Etale.preservesKFlatQuasiIso_extendScalars hφ ha X
    letI := (Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctorOplaxMonoidal
    (derivedExtendScalars hφ ha X).map
          (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ X).inv ≫
        (comparisonUpperStarDerivedExtendScalarsIso hφ ha X).hom.app (𝟙_ _) ≫
        D(ν^*(X)[ModuleCat.{u + 1} Λ']).map
          (η (Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctor) ≫
        (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ' X).hom =
      (derivedExtendScalarsUnitIso hφ ha X).hom := by
  have := preservesKFlatQuasiIso_extendScalars hφ ha X
  have := Etale.preservesKFlatQuasiIso_extendScalars hφ ha X
  have := Functor.isLeftDerivedFunctor_mapDerivedCategory_comp_leftDerivedFunctor_of_preservesFlat
    (ν^*(X)[ModuleCat.{u + 1} Λ]) (Sheaf.extendScalars (ProEt.topology X) φ)
    (comparisonUpperStarCompExtendScalarsIso φ X)
  exact Functor.leftDerivedFunctor_map_mapDerivedCategoryObjUnitIso_inv_comp
    (ν^*(X)[ModuleCat.{u + 1} Λ]) (ν^*(X)[ModuleCat.{u + 1} Λ'])
    (Sheaf.extendScalars X.smallEtaleTopology φ) (Sheaf.extendScalars (ProEt.topology X) φ)
    (comparisonUpperStarCompExtendScalarsIso φ X)
    (comparisonUpperStarCompExtendScalarsIso_inv_app_unit_comp_η φ X)
    (comparisonUpperStarUnitIso Λ X) rfl (comparisonUpperStarUnitIso Λ' X) rfl

end Unit

end AlgebraicGeometry.ProEtale
