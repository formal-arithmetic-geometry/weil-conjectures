/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModuleIntrinsicComparison
public import WeilConjectures.SixFunctors.Etale.Derived.Tensor
public import WeilConjectures.ConstructibleSheaf.LisseRankOne
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses

/-!
# The étale to pro-étale comparison and tensor products with lines

Let `A` be a finite ring and `L` a lisse sheaf of rank one of `A`-modules on the small étale site
of `T`. The comparison from étale to pro-étale constant coefficients carries the derived tensor
product with `L` to the tensor product with the comparison `M` of `L`, which is exact since `M`
is locally free of rank one.

## Main statements

* `AlgebraicGeometry.ProEtale.nonempty_finiteCoefficientIntrinsicDerivedComparison_tensorIso`

## Implementation details

The statement is still open (`sorry`). The intended proof: since `L` is flat, the derived tensor
product with `L` is the termwise tensor product
(`Functor.leftDerivedFunctorIsoMapDerivedCategory` for an exact functor); the comparison `ν^*`
is strong monoidal (`AlgebraicGeometry.ProEtale.monoidal_comparisonUpperStar`), and the intrinsic
realization intertwines the tensor products by a fixed object
(`AlgebraicGeometry.ProEtale.proEtale_intrinsic_tensorRight_comparison`). All three functors
are exact, so the resulting isomorphism of exact functors descends termwise to derived
categories (`Functor.mapDerivedCategoryNatIso`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.ProEtale

open Scheme

/-- The comparison from étale to pro-étale constant coefficients intertwines the derived tensor
product with a lisse sheaf `L` of rank one with the tensor product with an exact comparison
`M` of `L`. -/
theorem nonempty_finiteCoefficientIntrinsicDerivedComparison_tensorIso (T : Scheme.{u})
    (A : Type u) [CommRing A] [Finite A]
    (L : Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} (ULift.{u + 1, u} A)))
    (hL : Scheme.IsLisseRankOneSheaf L) (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    (e : (finiteCoefficientIntrinsicComparison T A).obj L ≅ M) :
    Nonempty ((Etale.derivedTensor (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) T).flip.obj
        ((DerivedCategory.singleFunctor _ 0).obj L) ⋙
          finiteCoefficientIntrinsicDerivedComparison T A ≅
      finiteCoefficientIntrinsicDerivedComparison T A ⋙
        (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
          (A := proEtaleConstantRing T A) M).mapDerivedCategory) := by
  sorry

end AlgebraicGeometry.ProEtale
