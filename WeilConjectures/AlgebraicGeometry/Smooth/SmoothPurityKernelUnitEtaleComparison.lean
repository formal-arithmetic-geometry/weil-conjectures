/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineKernelUnitLevels
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginDiagonalUnitComparison

/-!
# Level kernel units and the étale diagonal unit

Let `e : X ⟶ Y` have a compactification `c = (X ⟶[j] Z ⟶[p] Y)`, with `W = Z ×_Y X`, projections
`b : W ⟶ Z`, `a : W ⟶ X` and graph `Δ : X ⟶ W` of `j`. The level `n` kernel pre-unit of a level
`n` diagonal kernel `κ` is `K ⟶ j^* j_! K` followed by the level `n` diagonal unit
`j^* V ⟶ a_* a^* j^* V ⟶ a_* Δ_* Δ^* a^* j^* V ≅ a_* Δ_* Δ^* b^* V` at `V = j_! K` and by `κ`. We
show that the comparison `C` from étale to pro-étale constant coefficients `O_E/ℓ^{n+1}` carries
the étale diagonal unit to the level `n` diagonal unit.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelKernelPreUnit_eq`: the level `n` kernel pre-unit
  is the open unit followed by the level `n` diagonal unit and the kernel.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.map_etaleDiagonalUnit_comp_levelDiagonalUnitTail`:
  the comparison `C` carries the étale diagonal unit to the level `n` diagonal unit.
-/

@[expose] public noncomputable section

set_option autoImplicit false

-- Reuse the inherited coefficient-universe sheafification, as `levelDiagonalUnitTail` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u

open CategoryTheory CategoryTheory.Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]
  {X Y : Scheme.{u}} {e : X ⟶ Y} (c : Compactification e)

/-- The level `n` kernel pre-unit is the open unit `K ⟶ j^* j_! K`, followed by the level `n`
diagonal unit at `j_! K` and by the kernel. -/
theorem levelKernelPreUnit_eq (b : SpTowerShriek.Base l E) (hX : IsUnit (l : Γ(X, ⊤)))
    (ch : SpTowerClasses.Chern l E X) (n : ℕ)
    (κ : levelKernelSource l E c n ⟶ levelKernelTarget l E c hX ch n)
    (K : proEtaleDerivedCategory X (SpTowerShriek.R l E n)) :
    levelKernelPreUnit l E c b hX ch n κ K =
      (SpTowerShriek.comparisonLevelOpenAdjunction l E b c.i n).unit.app K ≫
        (levelDiagonalUnitTail l E c n).app ((levelOpen l E c b n).obj K) ≫
        κ.app ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
          (pullback.fst c.g e)).obj ((levelOpen l E c b n).obj K)) := by
  have h := levelDiagonalUnitTail_app l E c n ((levelOpen l E c b n).obj K)
  rw [h]
  unfold levelKernelPreUnit
  rw [levelDiagonalUnit_eq]
  simp only [NatTrans.comp_app, Category.assoc]
  transport_rfl

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌" n => ModuleCat.{u + 1} (ULift.{u + 1, u} (SpTowerShriek.R l E n))

/-- The comparison `C` from étale to pro-étale constant coefficients `O_E/ℓ^{n+1}` carries the
étale diagonal unit `j^* V ⟶ a_* a^* j^* V ⟶ a_* Δ_* Δ^* a^* j^* V ≅ a_* Δ_* Δ^* b^* V` to the
level `n` diagonal unit, through the commutations of `C` with derived pullbacks and direct
images. -/
theorem map_etaleDiagonalUnit_comp_levelDiagonalUnitTail (b : SpTowerShriek.Base l E) (n : ℕ)
    (V : FiniteCoefficientEtaleDerivedCategory c.Z (ULift.{u + 1, u} (SpTowerShriek.R l E n))) :
    letI := b.finite n
    (finiteCoefficientIntrinsicDerivedComparison X (SpTowerShriek.R l E n)).map
        ((Etale.derivedUpperStarLowerStarAdjunction (𝐌 n) (pullback.snd c.g e)).unit.app
            ((L(Etale.upperStar (𝐌 n) c.i)).obj V) ≫
          (Etale.lowerStar (𝐌 n) (pullback.snd c.g e)).rightDerivedFunctor.map
            ((Etale.derivedUpperStarLowerStarAdjunction (𝐌 n) c.selfGraph).unit.app
              ((L(Etale.upperStar (𝐌 n) (pullback.snd c.g e))).obj
                ((L(Etale.upperStar (𝐌 n) c.i)).obj V))) ≫
          (Etale.lowerStar (𝐌 n) (pullback.snd c.g e)).rightDerivedFunctor.map
            ((Etale.lowerStar (𝐌 n) c.selfGraph).rightDerivedFunctor.map
              ((etaleDiagonalPullbackIso (SpTowerShriek.R l E n) c.selfGraph (pullback.snd c.g e)
                c.i (pullback.fst c.g e) (selfGraph_snd_comp_eq_selfGraph_fst c)).hom.app V))) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).app
        ((Etale.lowerStar (𝐌 n) c.selfGraph).rightDerivedFunctor.obj
          ((L(Etale.upperStar (𝐌 n) c.selfGraph)).obj
            ((L(Etale.upperStar (𝐌 n) (pullback.fst c.g e))).obj V))) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
            c.selfGraph).app
          ((L(Etale.upperStar (𝐌 n) c.selfGraph)).obj
            ((L(Etale.upperStar (𝐌 n) (pullback.fst c.g e))).obj V))) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd c.g e)).rightDerivedFunctor.map
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            c.selfGraph).rightDerivedFunctor.map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              c.selfGraph).hom.app ((L(Etale.upperStar (𝐌 n) (pullback.fst c.g e))).obj V) ≫
            (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) c.selfGraph).map
              ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
                (pullback.fst c.g e)).hom.app V))) =
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) c.i).hom.app
        V ≫
      (levelDiagonalUnitTail l E c n).app
        ((finiteCoefficientIntrinsicDerivedComparison c.Z (SpTowerShriek.R l E n)).obj V) := by
  have := b.finite n
  have key := map_etaleDiagonalUnit_comp_pushforward (SpTowerShriek.R l E n) c.selfGraph
    (pullback.snd c.g e) c.i (pullback.fst c.g e) (selfGraph_snd_comp_eq_selfGraph_fst c) V
  simp only [levelDiagonalUnitTail_app]
  transport_exact key


end AlgebraicGeometry.ProEtale.SpTowerCalculus
