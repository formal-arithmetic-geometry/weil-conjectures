/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.BoundaryDuality
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.TraceCounitLowerShriek
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIsoOfIsoUnit
public import WeilConjectures.SixFunctors.Etale.Derived.DerivedTensorBraidingSymmetry
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Braided
import WeilConjectures.CategoryTheory.NatIso.HomApp
import WeilConjectures.Tactic.ExactModProofs

/-!
# The exchange of `Re^!` with internal homs along an isomorphism

For an isomorphism of schemes `e : S ≅ P`, the isomorphism
`Re^! RHom(M, N) ≅ RHom(Le^* M, Re^! N)`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedHomIso`) is, through `Re^! ≅ Le^*`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekIsoOfIso`), the closed structure of the monoidal
functor `Le^*`: its inverse, followed by `Re^! ≅ Le^*`, is transposed by the monoidal structure of
`Le^*` and the evaluation to the evaluation
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekDerivedHomIso_inv_comp_counit_of_isProper`,
stated for any `Re^! ≅ Le^*` compatible with the units and counits).

## Implementation details

The computation is done in two abstract lemmas over plain morphisms of monoidal categories, fed
with the concrete facts: the transpose of the inverse of the exchange isomorphism, the
compatibility of `Re^! ≅ Le^*` with the units and counits, the braiding of `Le^*`, and the
projection formula of `Re_!` read through `Re_! ≅ Re_*`
(`AlgebraicGeometry.Etale.projectionMap_comp_rightDerivedLowerShriekIsoRightDerivedLowerStar_eq_`
`monoidalProjection`).

That lemma finds the braiding of `ModuleCat Λ` through its symmetric structure and writes `⊗ᴸ` as
a bifunctor. The kernel compares the components of `Rg_! ≅ Rg_*` at the two spellings of the
tensor product by unfolding the isomorphism, which times out; written with
`CategoryTheory.Iso.homApp`, the components are compared argument by argument.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal

-- As in `WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClassTransportExchange`.
attribute [local instance high] SymmetricCategory.toBraidedCategory
attribute [local instance 20000] Etale.sheafBraidedCategory
attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize
variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {S P : Scheme.{u}} (g : S ⟶ P)
set_option pp.explicit true
set_option pp.proofs true
set_option pp.maxSteps 100000000
set_option pp.deepTerms true
#check (L((g)^*[ModuleCat.{u + 1} Λ]))
#check (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) g)
end AlgebraicGeometry.Etale
