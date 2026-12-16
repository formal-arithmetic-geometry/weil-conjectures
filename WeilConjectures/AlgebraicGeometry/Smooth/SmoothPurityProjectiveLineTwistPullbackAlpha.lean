/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackCanonicalInv
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackSplitting
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTermwiseCanonical
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTermwiseDerivedTensor
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTwistPullbackTensorLine

/-!
# The twist-pullback compatibility on the projective line

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P` and
`N = q^* Λ(1)[2]`. For a positive pullback `v` along `a`, the comparisons
`projectiveLineLevelTensorTwistComparison` and `projectiveLinePullbackLevelTensorTwistComparison`
satisfy the compatibility hypothesis of `levelKernelTargetComparison_app_eq_of_positivePullback`
(`map_δ_eq_of_projectiveLineLevelTensorTwistComparison`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.map_δ_eq_of_projectiveLineLevelTensorTwistComparison`
-/
@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] AlgebraicGeometry.Etale.leftDerivedUpperStarMonoidal
  _root_.DerivedCategory.braidedCategory'

-- As in `SmoothPurityProjectiveLineDiagonalUnitEtale`.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (S : Scheme.{u})

set_option hygiene false in
/-- The projective line `P = ℙ¹_S`. -/
local notation "𝐏" => ℙ(Option (ULift.{u} (Fin 1)); S)

set_option hygiene false in
/-- The compactification `(𝟙, ℙ¹_S ⟶ S)` of the projective line. -/
local notation "𝐜" => projectiveLineCompactification S

set_option hygiene false in
/-- The fibre product `W = P ×_S P` of the projective line. -/
local notation "𝐖" => pullback (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

set_option hygiene false in
/-- The projection `a : W ⟶ P`. -/
local notation "𝐚" => pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]
  (hP : IsUnit (l : Γ(𝐏, ⊤))) (ch : SpTowerClasses.Chern l E 𝐏)

set_option hygiene false in
/-- The object `q^* Λ(1)[2]` on `P`. -/
local notation "𝐍" => (L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)

set_option hygiene false in
/-- The object `a^* q^* Λ(1)[2]` on `W`. -/
local notation "𝐊" => (L(Etale.upperStar 𝐌ₙ 𝐚)).obj 𝐍

omit [NeZero (ringChar 𝚲)] in
/-- The termwise hypothesis `hΨ` of `map_δ_eq_of_levelTensorTwistComparison` for the canonical
comparisons and `Ψ = leftDerivedUpperStarTensorShiftMap`, the map given by the monoidal structure
of the étale `La^*` (`leftDerivedUpperStar_δ_comp_tensorLeftIsoShift_hom_app`). -/
theorem map_leftDerivedUpperStarTensorShiftMap_eq_of_canonical
    {b : SpTowerShriek.Base l E} {o : SpTowerShriek.Operations l E b}
    {cW : Chern l E 𝐖} (hW : IsUnit (l : Γ(𝐖, ⊤))) {t : Twisting l E ch} {tW : Twisting l E cW}
    {p : LinePullback l E 𝐚 (o.geometry 𝐚) ch cW}
    (v : PositivePullback l E 𝐚 (o.geometry 𝐚) t tW p)
    {L : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adj : L ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adj.unit]
    (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ) (hLP : ObjectProperty.flat LP)
    (eLP : (finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n)).obj LP ≅
      (SpTowerShriek.ev l E 𝐏 n).obj (lineModule l E ch))
    (X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
        (Etale.leftDerivedUpperStarTensorShiftMap 𝐌ₙ 𝐚 LP 2 X) =
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) 𝐚).hom.app
          ((Etale.derivedTensorRight 𝐌ₙ 𝐏 ((DerivedCategory.singleFunctor _ 0).obj LP)).obj
            X⟦(2 : ℤ)⟧) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) 𝐚).map
          ((levelTensorShiftComparison l E n hP ch LP hLP
            (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐏
              (SpTowerShriek.R l E n) LP _ eLP)).hom.app X) ≫
        (levelTwistShiftPullback l E v hP hW n adj).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj X) ≫
        (levelTwistShift l E hW cW n).map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
            𝐚).inv.app X) ≫
        (levelTensorShiftComparison l E n hW cW _ (Functor.PreservesFlat.flat_obj hLP)
          (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐖
            (SpTowerShriek.R l E n) _ _
            (levelLineComparisonPullIso l E (o.geometry 𝐚) p n LP eLP))).inv.app
          ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X) :=
  (congrArg (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
    (termwiseTensorPullback_eq l E S n LP hLP (Functor.PreservesFlat.flat_obj hLP) X).symm).trans
      (map_termwiseTensorPullback_eq_of_canonical l E S n hP ch hW v adj LP hLP _ eLP X)


/-- **The twist-pullback compatibility on the projective line.** For a positive pullback `v`
along `a : W ⟶ P`, the comparisons `ζP = projectiveLineLevelTensorTwistComparison` and
`ζW = projectiveLinePullbackLevelTensorTwistComparison` satisfy the hypothesis `hα` of
`levelKernelTargetComparison_app_eq_of_positivePullback`: the level comparison
`levelTwistShiftPullback v` corresponds through `ζP` and `ζW` to the monoidal structure of the
étale `La^*`. -/
theorem map_δ_eq_of_projectiveLineLevelTensorTwistComparison
    {b : SpTowerShriek.Base l E} {o : SpTowerShriek.Operations l E b}
    {cW : Chern l E 𝐖} (hW : IsUnit (l : Γ(𝐖, ⊤))) {t : Twisting l E ch} {tW : Twisting l E cW}
    {p : LinePullback l E 𝐚 (o.geometry 𝐚) ch cW}
    (v : PositivePullback l E 𝐚 (o.geometry 𝐚) t tW p)
    {L : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adj : L ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adj.unit]
    (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ) (hLP : ObjectProperty.flat LP)
    (eP : 𝐍 ≅ ((DerivedCategory.singleFunctor _ 0).obj LP)⟦(2 : ℤ)⟧)
    (eLP : (finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n)).obj LP ≅
      (SpTowerShriek.ev l E 𝐏 n).obj (lineModule l E ch))
    (X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 𝐚
    (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
        (Functor.OplaxMonoidal.δ (L(Etale.upperStar 𝐌ₙ 𝐚)) 𝐍 X) =
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
          𝐚).hom.app (𝐍 ⊗ X) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) 𝐚).map
          ((projectiveLineLevelTensorTwistComparison l E S n hP ch LP hLP eP eLP).hom.app X) ≫
        (levelTwistShiftPullback l E v hP hW n adj).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj X) ≫
        (levelTwistShift l E hW cW n).map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
            𝐚).inv.app X) ≫
        (projectiveLinePullbackLevelTensorTwistComparison l E S n ch o hW p LP hLP eP
          eLP).inv.app ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X) := by
  rw [projectiveLineLevelTensorTwistComparison_hom_app,
    projectiveLinePullbackLevelTensorTwistComparison_inv_app]
  exact map_δ_eq_of_levelTensorTwistComparison l E S n hP ch hW cW
    (levelTwistShiftPullback l E v hP hW n adj) LP hLP eP
    (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐏 (SpTowerShriek.R l E n) LP _
      eLP)
    ((Etale.upperStar 𝐌ₙ 𝐚).obj LP) (Functor.PreservesFlat.flat_obj hLP)
    (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ 𝐚 eP)
    (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐖 (SpTowerShriek.R l E n) _ _
      (levelLineComparisonPullIso l E (o.geometry 𝐚) p n LP eLP))
    (fun X ↦ Etale.leftDerivedUpperStarTensorShiftMap 𝐌ₙ 𝐚 LP 2 X)
    (fun X ↦ leftDerivedUpperStar_δ_comp_tensorLeftIsoShift_hom_app l E n 𝐚 𝐍 LP eP X)
    (map_leftDerivedUpperStarTensorShiftMap_eq_of_canonical l E S n hP ch hW v adj LP hLP eLP) X

end AlgebraicGeometry.ProEtale.SpTowerCalculus
