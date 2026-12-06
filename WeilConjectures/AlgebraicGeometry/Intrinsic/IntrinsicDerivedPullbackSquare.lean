/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicConjugateComparisonTransport
public import WeilConjectures.AlgebraicGeometry.Sf.SfOpenExceptionalBaseChange
public import WeilConjectures.Algebra.Homology.OpenTensorNormalization.ExactDerivedAdjunctionSupplement
import all WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicConjugateComparisonTransport

/-!
# The intrinsic derived pullback square and the finite adjunctions

For a morphism `g : T ⟶ S` of schemes and a finite ring `A`, the exact pro-étale inverse image
on fixed-scalar sheaves and the finite intrinsic pullback are related by the square
`sfIntrinsicDerivedPullbackSquare A g` through the intrinsic realization equivalences. Its mates
for the finite adjunctions are the intrinsic comparisons of the right and left adjoints.

## Main definitions

* `AlgebraicGeometry.Scheme.sfIntrinsicDerivedPullbackSquare`: the square
  `D(g^*) ⋙ ι_T ≅ ι_S ⋙ D(g^*)ⁱⁿᵗ` of derived inverse images.

## Main statements

* `AlgebraicGeometry.Scheme.sfIntrinsicDerivedDirectImageComparison_mate`: the mate of the inverse
  of the square, for the derived direct-image adjunctions, is the inverse of the intrinsic
  derived direct-image comparison.
* `AlgebraicGeometry.Scheme.sfIntrinsicDerivedOpenComparison_mate`: for an open immersion, the
  mate of the intrinsic open-extension comparison, for the derived open adjunctions, is the
  square.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
universe u

open CategoryTheory AlgebraicGeometry.ProEtale

namespace AlgebraicGeometry.Scheme

/-- The derived inverse image on fixed-scalar sheaves and the finite intrinsic derived pullback
agree through the intrinsic realization equivalences. -/
def sfIntrinsicDerivedPullbackSquare (A : Type u) [CommRing A] [Finite A] {T S : Scheme.{u}}
    (g : T ⟶ S) :
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) g).mapDerivedCategory ⋙
        (sfIntrinsicDerivedEquivalence T A).functor ≅
      (sfIntrinsicDerivedEquivalence S A).functor ⋙ sfIntrinsicDerivedPullback A g :=
  Functor.mapDerivedCategorySquareIso ((sfIntrinsicModuleEquivalence S A).funInvIdAssoc
    (upperStar (ModuleCat.{u + 1} (ULift.{u + 1} A)) g ⋙
      (sfIntrinsicModuleEquivalence T A).functor)).symm

/-- The mate of the inverse of `sfIntrinsicDerivedPullbackSquare`, for the fixed-scalar and the
intrinsic derived direct-image adjunctions, is the inverse of the intrinsic derived direct-image
comparison. -/
theorem sfIntrinsicDerivedDirectImageComparison_mate (A : Type u) [CommRing A] [Finite A]
    {T S : Scheme.{u}} (g : T ⟶ S) :
    mateEquiv
        (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A))
          g).mapDerivedCategoryRightDerivedAdjunction
        (sfIntrinsicConstantModuleAdjunction g A).mapDerivedCategoryRightDerivedAdjunction
        (TwoSquare.mk _ _ _ _ (sfIntrinsicDerivedPullbackSquare A g).inv) =
      (sfIntrinsicDerivedDirectImageComparison g A).inv :=
  derived_realization_mate A g

/-- For an open immersion `j`, the mate of the intrinsic open-extension comparison, for the
fixed-scalar and the intrinsic derived open adjunctions, is `sfIntrinsicDerivedPullbackSquare`. -/
theorem sfIntrinsicDerivedOpenComparison_mate (A : Type u) [CommRing A] [Finite A]
    {U T : Scheme.{u}} (j : U ⟶ T) [IsOpenImmersion j] :
    mateEquiv (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
        (openImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} A)) j))
      (SheafOfModules.OpenTensorNormalization.exactDerivedAdjunction
        (sfIntrinsicOpenAdjunction A j))
      (Functor.mapDerivedCategorySquareIso (sfIntrinsicOpenExtensionComparison A j)).hom =
    (sfIntrinsicDerivedPullbackSquare A j).hom := by
  sorry

end AlgebraicGeometry.Scheme
