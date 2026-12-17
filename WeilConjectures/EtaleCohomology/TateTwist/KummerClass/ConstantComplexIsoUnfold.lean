/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.Basic

/-!
# Unfolding the identification `Λ_X ≅ Λ ⊗ ℤ_X`

`AlgebraicGeometry.Etale.constantComplexIsoSingleFunctorExtendScalarsInt_eq` spells out the
definition of `AlgebraicGeometry.Etale.constantComplexIsoSingleFunctorExtendScalarsInt` as a
statement, so that its instance arguments are the ones found by instance search rather than the
auxiliary proofs recorded in the body of the definition. Rewriting with it lets later proofs
match the identification syntactically, which keeps their kernel checks small.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u}) [HasInvertibleExponent Λ X]

/-- The definition of `constantComplexIsoSingleFunctorExtendScalarsInt`, unfolded. -/
theorem constantComplexIsoSingleFunctorExtendScalarsInt_eq :
    constantComplexIsoSingleFunctorExtendScalarsInt X Λ =
      (leftDerivedUpperStarConstantComplexIso Λ (toInvertibleExponentBase (Λ := Λ) X)).symm ≪≫
        L((toInvertibleExponentBase (Λ := Λ) X)^*[ModuleCat.{u + 1} Λ]).mapIso
          ((singleFunctorObjUnitIso (ModuleCat.{u + 1} Λ) (invertibleExponentBase.{u} Λ)).symm ≪≫
            (DerivedCategory.singleFunctor _ 0).mapIso
              (extendScalarsConstantZModIso (invertibleExponentBase.{u} Λ) (n := 0)
                (by simp)).symm :
            _ ≅ (DerivedCategory.singleFunctor _ 0).obj
              ((extendScalars Λ _).obj (invertibleExponentBase.{u} Λ).constantSheafInt)) ≪≫
        (singleFunctorCompLeftDerivedUpperStarIso _ (toInvertibleExponentBase (Λ := Λ) X)).app
          ((extendScalars Λ _).obj (invertibleExponentBase.{u} Λ).constantSheafInt) ≪≫
        (by
          exact (DerivedCategory.singleFunctor _ 0).mapIso
            (upperStarExtendScalarsConstantSheafIntIso Λ (toInvertibleExponentBase (Λ := Λ) X))) :=
  rfl

end AlgebraicGeometry.Etale
