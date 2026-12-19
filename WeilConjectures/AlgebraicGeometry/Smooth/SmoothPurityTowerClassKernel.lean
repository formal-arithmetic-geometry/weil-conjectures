/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnit
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistTensor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerClosedProjection
public import WeilConjectures.CategoryTheory.SixFunctors.MateIsoAlongEquivalences

/-!
# The diagonal kernel of a tower class

Let `e : X ⟶ Y` have a compactification `c`, let `W = Z ×_Y X` with projection `a : W ⟶ X`, and
let `Δ : X ⟶ W` be the graph of the open immersion (`Compactification.selfGraph`), assumed to be
a closed immersion into a noetherian scheme. A class `δ : Δ_* O_X ⟶ L_W[2]` on towers, where
`L_W` is the Tate line of Chern data on `W`, defines a diagonal kernel
`κ_N : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on all towers `N` on `W`:
```
a_* Δ_* Δ^* N ≅ a_* Δ_*(O ⊗ Δ^* N) ≅ a_*(Δ_* O ⊗ N) --δ ⊗ 1--> a_*(L_W[2] ⊗ N)
  ≅ a_*(N(1)[2]) ≅ (a_* N)(1)[2]
```
The second isomorphism is the inverse of the projection map along the closed immersion `Δ`,
which is invertible on all towers
(`SpTowerProjection.isIso_projectionNatTrans_of_isClosedImmersion`).
The last one is the inverse of the comparison of the Tate twists with the direct image along `a`,
the mate of a pullback `PositivePullback` of the twistings, which is invertible since the twists
are equivalences.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerClassKernelD`: the kernel on strict systems.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.towerClassKernel`: the kernel as a diagonal kernel
  `towerKernelSource ⟶ towerKernelTarget` on towers.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {X Y : Scheme.{u}} {e : X ⟶ Y} (c : Compactification e)
  (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)

/-- The comparison `t_W ⋙ a_* ≅ a_* ⋙ t_X` of the Tate twists with the direct image along a
morphism `a`, for a pullback `v` of the twistings: the inverse of the mate of `t_X ⋙ a^* ≅
a^* ⋙ t_W`. -/
def twistPushIso {W : Scheme.{u}} {a : W ⟶ X} {cX : Chern l E X} {cW : Chern l E W}
    {tX : Twisting l E cX} {tW : Twisting l E cW}
    {p : LinePullback l E a (o.geometry a) cX cW}
    (v : PositivePullback l E a (o.geometry a) tX tW p) :
    tW.T l E ⋙ SpTowerShriek.push l E b (o.geometry a) ≅
      SpTowerShriek.push l E b (o.geometry a) ⋙ tX.T l E :=
  haveI := isIso_mateEquiv_of_isEquivalence_of_fullyFaithful
    (SpTowerShriek.adjunction l E b (o.geometry a)) (SpTowerShriek.adjunction l E b (o.geometry a))
    (tX.T l E) (tW.T l E) (v.derivedIso l E)
  (asIso (mateEquiv (SpTowerShriek.adjunction l E b (o.geometry a))
    (SpTowerShriek.adjunction l E b (o.geometry a)) (v.derivedIso l E).hom)).symm

variable [IsClosedImmersion c.selfGraph] [IsNoetherian (pullback c.g e)]

/-- The kernel `Δ_* Δ^* N ⟶ N(1)[2]` on strict systems on `W` of a class
`δ : Δ_* O ⟶ L_W[2]`: `Δ_* Δ^* N ≅ Δ_*(O ⊗ Δ^* N) ≅ Δ_* O ⊗ N ⟶ L_W[2] ⊗ N ≅ N(1)[2]`. -/
def towerClassKernelW {cW : Chern l E (pullback c.g e)} (tW : Twisting l E cW)
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) :
    SpTowerShriek.pull l E b (o.geometry c.selfGraph) ⋙
        SpTowerShriek.push l E b (o.geometry c.selfGraph) ⟶
      tW.T l E ⋙ shiftFunctor _ (2 : ℤ) :=
  haveI := SpTowerProjection.isIso_projectionNatTrans_of_isClosedImmersion l E b o c.selfGraph
    (unit X (Arings l E X))
  Functor.whiskerLeft (SpTowerShriek.pull l E b (o.geometry c.selfGraph))
      (Functor.whiskerRight (tensorUnitIso l E b X).inv
        (SpTowerShriek.push l E b (o.geometry c.selfGraph))) ≫
    inv (SpTowerProjection.projectionNatTrans l E b (o.geometry c.selfGraph)
      (unit X (Arings l E X))) ≫
    (Functor.curry.obj (SpTowerShriek.tensor l E b (pullback c.g e))).map δ ≫
    (twistShiftIsoTensor l E b cW tW).inv

/-- The diagonal kernel `a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on strict systems of a class
`δ : Δ_* O ⟶ L_W[2]`: the direct image along `a` of `towerClassKernelW`, followed by the
comparisons of the direct image with the shift and the Tate twists. -/
def towerClassKernelD {cX : Chern l E X} {cW : Chern l E (pullback c.g e)}
    {tX : Twisting l E cX} (tW : Twisting l E cW)
    {p : LinePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) cX cW}
    (v : PositivePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) tX tW p)
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) :
    SpTowerShriek.pull l E b (o.geometry c.selfGraph) ⋙
        SpTowerShriek.push l E b (o.geometry c.selfGraph) ⋙
        SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)) ⟶
      SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e)) ⋙ tX.T l E ⋙
        shiftFunctor _ (2 : ℤ) :=
  Functor.whiskerRight (towerClassKernelW l E c b o tW δ)
      (SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))) ≫
    Functor.whiskerLeft (tW.T l E)
      ((SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))).commShiftIso (2 : ℤ)).hom ≫
    Functor.whiskerRight (twistPushIso l E b o v).hom (shiftFunctor _ (2 : ℤ))
variable (q : Coordinates l E b)

/-- **The diagonal kernel of a tower class.** The diagonal kernel
`κ_N : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers on `W` of a class `δ : Δ_* O ⟶ L_W[2]`:
`towerClassKernelD` read through the realizations of towers. -/
def towerClassKernel {cX : Chern l E X} {cW : Chern l E (pullback c.g e)}
    {tX : Twisting l E cX} (tW : Twisting l E cW)
    {p : LinePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) cX cW}
    (v : PositivePullback l E (pullback.snd c.g e) (o.geometry (pullback.snd c.g e)) tX tW p)
    (δ : (SpTowerShriek.push l E b (o.geometry c.selfGraph)).obj (unit X (Arings l E X)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧) :
    towerKernelSource l E c b o q ⟶ towerKernelTarget l E c b o q tX :=
  let RW := realization l E b (pullback c.g e) (q.abelian (pullback c.g e))
  let RX := realization l E b X (q.abelian X)
  let push := SpTowerShriek.push l E b (o.geometry (pullback.snd c.g e))
  Functor.whiskerLeft RW.functor
      (Functor.whiskerRight (towerClassKernelD l E c b o tW v δ) RX.inverse) ≫
    Functor.whiskerLeft (RW.functor ⋙ push ⋙ tX.T l E)
      (RX.inverse.commShiftIso (2 : ℤ)).hom ≫
    Functor.whiskerLeft (RW.functor ⋙ push) (Functor.whiskerRight
      (Functor.isoWhiskerRight RX.counitIso (tX.T l E ⋙ RX.inverse)).inv (shiftFunctor _ (2 : ℤ)))

end AlgebraicGeometry.ProEtale.SpTowerCalculus
