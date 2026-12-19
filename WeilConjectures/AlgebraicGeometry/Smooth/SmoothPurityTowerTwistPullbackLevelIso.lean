/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistPullbackSections
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareLocalization
public import WeilConjectures.AlgebraicGeometry.SpTowerCalculus.CoefficientTowerOpenLevels

/-!
# The level twist comparison along a morphism is induced by a comparison of sheaves

Let `v` be a pullback of the twistings of towers along a geometry `g` of `f : X ⟶ Y`. The level `n`
twist comparison `levelPositivePullbackIso v : (- ⊗ L_{Y,n}) ⋙ Lf^* ≅ Lf^* ⋙ (- ⊗ L_{X,n})` is the
isomorphism induced on derived categories by the comparison `levelTwistPullbackIso` of the level
`n` twists of sheaves with the pullback (`levelPositivePullbackIso_eq_mapDerivedCategorySquareIso`).

## Main statements

* `SpTowerCalculus.levelPositivePullbackIso_eq_mapDerivedCategorySquareIso`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {b : SpTowerShriek.Base l E} {X Y : Scheme.{u}} {f : X ⟶ Y}
  {g : SpTowerShriek.Geometry l E b f} {cY : Chern l E Y} {cX : Chern l E X}
  {tY : Twisting l E cY} {tX : Twisting l E cX} {p : LinePullback l E f g cY cX}

/-- **The level twist comparison along a morphism is induced by sheaves.** The level `n` twist
comparison `levelPositivePullbackIso v` is the isomorphism induced on derived categories by the
comparison `levelTwistPullbackIso : f^*(M ⊗ L_{Y,n}) ≅ f^* M ⊗ L_{X,n}` of sheaves. -/
theorem levelPositivePullbackIso_eq_mapDerivedCategorySquareIso
    (v : PositivePullback l E f g tY tX p) (hY : IsUnit (l : Γ(Y, ⊤)))
    (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E Y}
    (adj : L ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj.unit] :
    letI := (levelTwist_exact l E hY cY n).1
    letI := (levelTwist_exact l E hY cY n).2.1
    letI := (levelTwist_exact l E hY cY n).2.2
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    levelPositivePullbackIso l E v hY hX n adj =
      Functor.mapDerivedCategorySquareIso (levelTwistPullbackIso l E g p n) := by
  let := (levelTwist_exact l E hY cY n).1
  let := (levelTwist_exact l E hY cY n).2.1
  let := (levelTwist_exact l E hY cY n).2.2
  let := (levelTwist_exact l E hX cX n).1
  let := (levelTwist_exact l E hX cX n).2.1
  let := (levelTwist_exact l E hX cX n).2.2
  refine Iso.ext (Adjunction.natTrans_ext_of_app_obj adj fun M ↦ ?_)
  rw [levelPositivePullbackIso_hom_app_ev]
  let := g.pullAdditive
  let := g.pullLimits
  let := g.pullColimits
  refine Eq.trans ?_ (Functor.mapDerivedCategorySquareIso_hom_app_obj_eq
    (twistEvaluationIso l E tY n) (twistEvaluationIso l E tX n) (g.ordinaryPullEvaluation n) v.iso
    (levelTwistPullbackIso l E g p n) (levelTwistPullbackIso_hom_app_ev l E v n) M).symm
  simp only [evaluatedPositivePullbackIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Category.id_comp, Category.comp_id, Category.assoc,
    pullEvaluation_eq_mapDerivedCategorySquareIso, derivedTwistEvaluationIso,
    PositivePullback.derivedIso]

end AlgebraicGeometry.ProEtale.SpTowerCalculus
