/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TateTwist.ComparisonSingleInv
public import WeilConjectures.TateTwist.ComparisonSingleRestrictScalars
public import WeilConjectures.SixFunctors.Etale.ScalarExtension.Basic

/-!
# `Rν_* ν^* S ≅ S` commutes with the restriction of scalars

`ProEtale.derivedRestrictScalars_map_rightDerivedComparisonLowerStarSingleFunctorIso_hom`:
the instance of `CategoryTheory.map_iso_hom_eq_mateEquiv_app_comp`, through
`rightDerivedComparisonLowerStarSingleFunctorIso_inv`.

## Implementation details

The lemma has a file of its own because of its kernel cost. The file imports
`WeilConjectures.SixFunctors.Etale.ScalarExtension.Basic`, so that the additivity instance of the
étale restriction of scalars in the statement is the one of the étale lemmas it is combined with
(`AlgebraicGeometry.Etale.unit_app_comp_map_derivedExtendScalarsTateObjectIso_hom`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') (X : Scheme.{u})

/-- **`Rν_* ν^* S ≅ S` commutes with the restriction of scalars**: for a sheaf `S` of
`Λ'`-modules, the restriction of scalars of `Rν_* ν^* S ≅ S` is the base change map
`Res Rν_* ⟶ Rν_* Res`, followed by the commutations of `Res` with the inclusion in degree zero
and with `ν^*`, and `Rν_* ν^* Res S ≅ Res S`. -/
lemma derivedRestrictScalars_map_rightDerivedComparisonLowerStarSingleFunctorIso_hom
    (S : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ')) :
    (Sheaf.derivedRestrictScalars X.smallEtaleTopology φ).map
        (rightDerivedComparisonLowerStarSingleFunctorIso Λ' X S).hom =
      (derivedRestrictScalarsCompComparisonLowerStarMap φ X).app
          ((DerivedCategory.singleFunctor _ 0).obj (ν^*(X)[ModuleCat.{u + 1} Λ'].obj S)) ≫
        (R(ν_*(X)[ModuleCat.{u + 1} Λ])).map
          (((Sheaf.restrictScalars (Scheme.ProEt.topology X) φ).mapDerivedCategorySingleFunctor
              0).hom.app (ν^*(X)[ModuleCat.{u + 1} Λ'].obj S) ≫
            (DerivedCategory.singleFunctor _ 0).map
              ((asIso (restrictScalarsCompComparisonUpperStar φ X)).inv.app S)) ≫
        (rightDerivedComparisonLowerStarSingleFunctorIso Λ X
          ((Sheaf.restrictScalars X.smallEtaleTopology φ).obj S)).hom ≫
        ((Sheaf.restrictScalars X.smallEtaleTopology φ).mapDerivedCategorySingleFunctor
          0).inv.app S :=
  map_iso_hom_eq_mateEquiv_app_comp (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ') X)
    (derivedComparisonAdjunction (ModuleCat.{u + 1} Λ) X) _ _
    (derivedRestrictScalarsCompComparisonUpperStarIso φ X).hom _ _
    (((ν^*(X)[ModuleCat.{u + 1} Λ']).mapDerivedCategorySingleFunctor 0).hom.app S)
    (((ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategorySingleFunctor 0).hom.app
      ((Sheaf.restrictScalars X.smallEtaleTopology φ).obj S))
    (rightDerivedComparisonLowerStarSingleFunctorIso_inv Λ' X S)
    (rightDerivedComparisonLowerStarSingleFunctorIso_inv Λ X _)
    (((Sheaf.restrictScalars X.smallEtaleTopology φ).mapDerivedCategorySingleFunctor 0).app S) _
    (map_mapDerivedCategorySingleFunctor_hom_app_comp_restrictScalars φ X S)

end AlgebraicGeometry.ProEtale
