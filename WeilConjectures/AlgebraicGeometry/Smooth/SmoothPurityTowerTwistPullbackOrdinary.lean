/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistPushLevels
public import WeilConjectures.SmoothPurity.IntegralCoherence.SitePullbackMonoidal

/-!
# The level twist-pullback comparison of sheaves

Let `g` be a geometry of `f : X ⟶ Y` on strict towers and `p` a pullback of the Tate lines along
it. At level `n`, the pullback `f^*` of module sheaves over the constant rings is monoidal for the
pure-tensor normalized comparison `f^*(M ⊗ N) ≅ f^* M ⊗ f^* N`
(`WeilConjectures.SitePullbackMonoidal.monoidal`), and `p` gives an identification
`f^* L_{Y,n} ≅ L_{X,n}` of the level `n` Tate lines (`levelLinePullIso`). Together they give the
comparison `levelTwistPullbackIso : f^*(M ⊗ L_{Y,n}) ≅ f^* M ⊗ L_{X,n}` of the level `n` twists of
sheaves with the pullback.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelLinePullIso`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistPullbackIso`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The pullback of module sheaves over the constant rings along `f` is monoidal, for the
pure-tensor normalized tensor comparison. -/
@[instance_reducible]
def proEtaleConstantRingPullbackMonoidal (A : Type u) [CommRing A] {X Y : Scheme.{u}}
    (f : X ⟶ Y) :
    letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing Y A)
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing Y A)
    letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing X A)
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing X A)
    (proEtaleConstantRingPullback A f).Monoidal :=
  letI : RepresentablyFlat (proEtaleBaseChange f) := flat_of_preservesFiniteLimits _
  @WeilConjectures.SitePullbackMonoidal.monoidal.{u + 1, u, u + 1} _ _ _ _ _
    (SpTowerShriek.small Y) (SpTowerShriek.small X) (ProEt.topology Y) (ProEt.topology X)
    (proEtaleBaseChange f) _ _ (proEtaleConstantRing Y A) (proEtaleConstantRing X A)
    (proEtaleRingDirectImageMap f _ _ (proEtaleConstantRingComparison f A))
    (proEtaleConstantRingPullback A f) _ (proEtaleConstantRingAdjunction A f)

variable {b : SpTowerShriek.Base l E} {X Y : Scheme.{u}} {f : X ⟶ Y}
  (g : SpTowerShriek.Geometry l E b f) {cY : Chern l E Y} {cX : Chern l E X}

/-- The identification `f^* L_{Y,n} ≅ L_{X,n}` of the level `n` Tate lines given by a pullback
`p` of the Tate lines: the inverse of the evaluation of the inverse image, followed by
`p`. -/
def levelLinePullIso (p : LinePullback l E f g cY cX) (n : ℕ) :
    (proEtaleConstantRingPullback (SpTowerShriek.R l E n) f).obj
        ((SpTowerShriek.ev l E Y n).obj (lineModule l E cY)) ≅
      (SpTowerShriek.ev l E X n).obj (lineModule l E cX) :=
  ((g.ordinaryPullEvaluation n).app (lineModule l E cY)).symm ≪≫
    (SpTowerShriek.ev l E X n).mapIso p.iso

/-- **The level twist-pullback comparison of sheaves.** The comparison
`f^*(M ⊗ L_{Y,n}) ≅ f^* M ⊗ L_{X,n}`: the identification of the site tensor product with the
monoidal one, the monoidal structure of `f^*` and `levelLinePullIso`. -/
def levelTwistPullbackIso (p : LinePullback l E f g cY cX) (n : ℕ) :
    levelTwist l E cY n ⋙ proEtaleConstantRingPullback (SpTowerShriek.R l E n) f ≅
      proEtaleConstantRingPullback (SpTowerShriek.R l E n) f ⋙ levelTwist l E cX n :=
  letI := SheafOfModules.isMonoidal_W_independentCoefficients
    (proEtaleConstantRing Y (SpTowerShriek.R l E n))
  letI := SheafOfModules.monoidalCategory (proEtaleConstantRing Y (SpTowerShriek.R l E n))
  letI := SheafOfModules.isMonoidal_W_independentCoefficients
    (proEtaleConstantRing X (SpTowerShriek.R l E n))
  letI := SheafOfModules.monoidalCategory (proEtaleConstantRing X (SpTowerShriek.R l E n))
  letI := proEtaleConstantRingPullbackMonoidal (SpTowerShriek.R l E n) f
  Functor.isoWhiskerRight (SheafOfModules.siteSheafTensorRightIso _ _) _ ≪≫
    (Functor.Monoidal.commTensorRight _ _).symm ≪≫
    Functor.isoWhiskerLeft _ ((curriedTensor _).flip.mapIso (levelLinePullIso l E g p n) ≪≫
      (SheafOfModules.siteSheafTensorRightIso _ _).symm)

end AlgebraicGeometry.ProEtale.SpTowerCalculus
