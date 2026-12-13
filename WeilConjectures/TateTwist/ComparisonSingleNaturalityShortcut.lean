/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Mathlib.Algebra.Category.ModuleCat.AB
public import WeilConjectures.TateTwist.ComparisonSingleNaturality

/-!
# The naturality of `Rν_* ν^* S ≅ S`, with the shortcut instance

`AlgebraicGeometry.ProEtale.rightDerivedComparisonLowerStarSingleFunctorIso_hom_naturality`: the
statement of `rightDerivedComparisonLowerStarSingleFunctorIso_hom_comp_map` elaborated on the
shortcut instance `ModuleCat.isGrothendieckAbelian_of_commRing` found by instance search in the
presence of `WeilConjectures.Mathlib.Algebra.Category.ModuleCat.AB`.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] (X : Scheme.{u})

/-- The naturality of `Rν_* ν^* S ≅ S` (`rightDerivedComparisonLowerStarSingleFunctorIso`) in the
sheaf `S`. -/
lemma rightDerivedComparisonLowerStarSingleFunctorIso_hom_naturality
    {S T : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)} (g : S ⟶ T) :
    (rightDerivedComparisonLowerStarSingleFunctorIso Λ X S).hom ≫
        (DerivedCategory.singleFunctor _ 0).map g =
      (R(ν_*(X)[ModuleCat.{u + 1} Λ])).map
          ((DerivedCategory.singleFunctor _ 0).map (ν^*(X)[ModuleCat.{u + 1} Λ].map g)) ≫
        (rightDerivedComparisonLowerStarSingleFunctorIso Λ X T).hom := by
  -- `rightDerivedComparisonLowerStarSingleFunctorIso` is built on the Mathlib instance
  -- `IsGrothendieckAbelian (ModuleCat Λ)`, the statement on the shortcut
  -- `ModuleCat.isGrothendieckAbelian_of_commRing`: the shortcut is generalized first, since
  -- comparing them directly is costly in the kernel.
  generalize ModuleCat.isGrothendieckAbelian_of_commRing Λ = i
  obtain rfl := Subsingleton.elim i (@instIsGrothendieckAbelianModuleCat Λ _)
  exact rightDerivedComparisonLowerStarSingleFunctorIso_hom_comp_map X g

end AlgebraicGeometry.ProEtale
