/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwist
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerRealizationShift
public import WeilConjectures.Algebra.Homology.Ringed.CoefficientTensorModelsSingle

/-!
# The twisted pullback as a tensor product with the Tate line

The twisted pullback `f^*(-)(1)[2]` of coefficient towers (`twistedPullback`) is defined through
the realization of towers as strict systems, by the inverse image and the tensor/Hom twisting by
the Tate line. We read it in strict systems, and compare the twist with the derived tensor product
by the Tate line.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistedPullbackRealizationIso`: the realization of
  `f^* K (1)[2]` is the twisted inverse image of the realization of `K`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistShiftIsoTensor`: the twist followed by the
  shift by two is the derived tensor product with the Tate line shifted by two.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.tensorUnitIso`: the derived tensor product with the
  coefficient unit is the identity.

## Implementation details

The twist is the termwise tensor product with the Tate line. Since this is exact, the Tate line
shifted by two is K-flat, and the derived tensor product with it is computed on K-flat complexes
by the total tensor product, which is the termwise twist followed by the shift
(`WeilConjectures.CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor`). The K-flat
complexes present the derived category, so this extends to all objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The realization of the twisted pullback `f^* K (1)[2]` of a tower `K` is the inverse image of
the realization of `K`, followed by the twist and the shift by two. -/
def twistedPullbackRealizationIso (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b) (q : Coordinates l E b) {X Y : Scheme.{u}} (f : X ⟶ Y)
    {c : Chern l E X} (t : Twisting l E c) :
    twistedPullback l E b o q f t ⋙ (realization l E b X (q.abelian X)).functor ≅
      (realization l E b Y (q.abelian Y)).functor ⋙
        (SpTowerShriek.pull l E b (o.geometry f) ⋙ t.T l E ⋙ shiftFunctor _ (2 : ℤ)) :=
  let RX := realization l E b X (q.abelian X)
  let RY := realization l E b Y (q.abelian Y)
  let pull := SpTowerShriek.pull l E b (o.geometry f)
  let e : (RY.functor ⋙ pull ⋙ RX.inverse ⋙ RX.functor ⋙ t.T l E ⋙ RX.inverse) ⋙ RX.functor ≅
      RY.functor ⋙ pull ⋙ t.T l E :=
    Functor.isoWhiskerLeft (RY.functor ⋙ pull ⋙ RX.inverse ⋙ RX.functor ⋙ t.T l E)
        RX.counitIso ≪≫
      Functor.isoWhiskerLeft (RY.functor ⋙ pull) (Functor.isoWhiskerRight RX.counitIso (t.T l E))
  (Functor.isoWhiskerLeft (etalePullback l E b o q f ⋙ towerTwist l E b q t)
      (RX.functor.commShiftIso (2 : ℤ)) :) ≪≫
    Functor.isoWhiskerRight e (shiftFunctor _ (2 : ℤ))

/-- The Tate twist of strict systems followed by the shift by two is the derived tensor product
with the Tate line shifted by two. The twist is the termwise tensor product with the Tate line,
which computes the derived tensor product on K-flat complexes. -/
def twistShiftIsoTensor (b : SpTowerShriek.Base l E) {X : Scheme.{u}} (c : Chern l E X)
    (t : Twisting l E c) :
    t.T l E ⋙ shiftFunctor _ (2 : ℤ) ≅
      (Functor.curry.obj (SpTowerShriek.tensor l E b X)).obj ((line l E c)⟦(2 : ℤ)⟧) :=
  letI := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
    (WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology X))
  letI := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1}
    (WeilConjectures.coefficientSequenceTopology (Scheme.ProEt.topology X))
  let M := (b.tensorNormalization X).some
  let T : WeilConjectures.CoefficientTensorModels.{u + 1, u + 1, u, u + 2} _ _
      (b.calculus X).closed := M.2 ▸ M.1.models
  T.mapDerivedCategoryShiftIsoTensor _ _ (lineModule l E c) t.equivalence.functor
    (eqToIso t.forward ≪≫
      SheafOfModules.siteSheafTensorRightIso (systemRing l E X) (lineModule l E c)) 2
    (hF := t.additive) (hFl := t.limits) (hFc := t.colimits)

/-- The derived tensor product of strict systems with the coefficient unit is the identity. -/
def tensorUnitIso (b : SpTowerShriek.Base l E) (S : Scheme.{u}) :
    (Functor.curry.obj (SpTowerShriek.tensor l E b S)).obj (unit S (Arings l E S)) ≅ 𝟭 _ :=
  let M := (b.tensorNormalization S).some
  letI := M.1.closed.monoidal
  (M.2 ▸ ((Functor.curry.obj (MonoidalCategory.tensor _)).mapIso
      ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _ ≪≫
        (RingedSiteDualityModel.unitIso.{u + 1, u, u + 1, u + 2} M.1).symm) ≪≫
      NatIso.ofComponents (fun K ↦ MonoidalCategoryStruct.leftUnitor K) fun f ↦ by simp) :
    (Functor.curry.obj (b.calculus S).closed.tensor).obj (unit S (Arings l E S)) ≅ 𝟭 _)

end AlgebraicGeometry.ProEtale.SpTowerCalculus
