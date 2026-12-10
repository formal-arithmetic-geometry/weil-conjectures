/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelEvaluationEssSurj
public import WeilConjectures.AlgebraicGeometry.Intrinsic.IntrinsicDerivedPullbackSquare
public import WeilConjectures.AlgebraicGeometry.ProEtale.Constant.ProEtaleConstantOpenSquareExchange

/-!
# Data for the compatibility of level tensor products with pro-étale ones

The level `n` equivalences `D(T_proét, O_E/ℓ^{n+1}) ≌ proEtaleDerivedCategory T (R l E n)` carry
the derived pro-étale pullback to the level pullback `proEtaleConstantRingDerivedPullback`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerProjection.levelPullbackSquare`
-/

@[expose] public noncomputable section

set_option autoImplicit false

attribute [local instance 2000] CommRing.toRing

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerProjection

open SpTowerShriek Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

open Functor in
/-- The level `n` equivalences carry the derived pro-étale pullback `L f^*` to the level pullback:
`N_Y ⋙ f^*_n ≅ L f^* ⋙ N_X`. It is the derived image of the unit-preserving identification
`proEtaleConstantRingPullback ≅ sfIntrinsicPullback`, followed by the intrinsic derived pullback
square. -/
def levelPullbackSquare {X Y : Scheme.{u}} (f : X ⟶ Y) (n : ℕ) :
    (levelEquivalence l E Y n).functor ⋙ proEtaleConstantRingDerivedPullback (R l E n) f ≅
      L(ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n))) f) ⋙
        (levelEquivalence l E X n).functor :=
  Functor.isoWhiskerLeft (levelEquivalence l E Y n).functor
      (Functor.mapDerivedCategoryNatIso
        (openSquarePullbackModel_existsUnique (R l E n) f).exists.choose) ≪≫
    (sfIntrinsicDerivedPullbackSquare (R l E n) f).symm ≪≫
    Functor.isoWhiskerRight
      (ProEtale.upperStar (ModuleCat.{u + 1} (ULift.{u + 1} (R l E n)))
        f).leftDerivedFunctorIsoMapDerivedCategory.symm
      (levelEquivalence l E X n).functor

end AlgebraicGeometry.ProEtale.SpTowerProjection
