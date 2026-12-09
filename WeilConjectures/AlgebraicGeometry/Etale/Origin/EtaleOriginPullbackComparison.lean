/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteModuleIntrinsicComparison
public import WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantOpenSquareExchange
public import WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicDerivedPullbackSquare
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStar

/-!
# The étale to pro-étale comparison and derived pullback

The comparison from étale to pro-étale constant finite coefficients intertwines the étale derived
pullback with the pro-étale constant-ring derived pullback.

## Main definitions

* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicDerivedComparisonPullbackIso`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u) [CommRing A] [Finite A]

/-- The comparison from étale to pro-étale constant coefficients intertwines the étale derived
pullback with the pro-étale constant-ring derived pullback. -/
def finiteCoefficientIntrinsicDerivedComparisonPullbackIso {Z Y : Scheme.{u}} (g : Z ⟶ Y) :
    L(Etale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g) ⋙
        finiteCoefficientIntrinsicDerivedComparison Z A ≅
      finiteCoefficientIntrinsicDerivedComparison Y A ⋙ proEtaleConstantRingDerivedPullback A g :=
  Functor.isoWhiskerLeft _ (Functor.mapDerivedCategoryCompIso _ _).symm ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (derivedComparisonUpperStarUpperStarIso (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g).symm
        _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
        (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} (ULift.{u + 1, u} A)) g)
          _ ≪≫
      sfIntrinsicDerivedPullbackSquare A g) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.mapDerivedCategoryCompIso _ _) _ ≪≫
    Functor.isoWhiskerLeft _ (openSquareDerivedPullbackModel A g).symm

end AlgebraicGeometry.ProEtale
