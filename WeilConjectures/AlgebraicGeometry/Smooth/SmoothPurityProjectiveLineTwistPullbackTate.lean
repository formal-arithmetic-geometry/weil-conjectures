/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackAlpha
public import WeilConjectures.AlgebraicGeometry.SpTowerP1.FiniteP1CoefficientExistence
public import WeilConjectures.AlgebraicGeometry.SpTowerShriek.TowerClassCoefficientsChar
public import WeilConjectures.AlgebraicGeometry.Finite.FiniteP1AdjunctionOfIntegrals
public import WeilConjectures.AlgebraicGeometry.EtaleLineFlatBraiding
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ProjectiveLineCohomologyChartBoundary
public import WeilConjectures.EtaleCohomology.TateTwist.FiniteEtaleTateLineIso

/-!
# The twist-pullback compatibility on the projective line for the Tate line

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P` and
`N = q^* Λ(1)[2]`. Taking for `L_P` the finite étale Tate line `μ_{ℓ^{n+1}} ⊗ Λ` on `P`, with
`N ≅ L_P[2]` given by `Λ(1) ≅ μ_{ℓ^{n+1}} ⊗ Λ` (`projectiveLineTateLineShiftIso`) and
`Φ_P L_P ≅ L_{P,n}` given by the coefficient coordinates, we obtain comparisons `ζP`, `ζW` of the
tensor products with `N` and `a^* N` with the level twists satisfying the hypotheses of
`levelKernelTargetComparison_app_eq_of_positivePullback`
(`exists_levelTensorTwistComparison_projectiveLine`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_levelTensorTwistComparison_projectiveLine`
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

/-- The identification `q^* Λ(1)[2] ≅ L_P[2]` of the object `N` on the projective line with the
shifted finite étale Tate line `L_P = μ_{ℓ^{n+1}} ⊗ Λ`. -/
def projectiveLineTateLineShiftIso [HasInvertibleExponent 𝚲 S] [HasInvertibleExponent 𝚲 𝐏] :
    𝐍 ≅ ((DerivedCategory.singleFunctor _ 0).obj
      (𝐏.finiteEtaleTateLine (l ^ (n + 1)) 𝚲 (CharP.cast_eq_zero 𝚲 (l ^ (n + 1)))))⟦(2 : ℤ)⟧ :=
  Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S) ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1)))

omit [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)] in
/-- The finite étale Tate line `L_P = μ_{ℓ^{n+1}} ⊗ Λ` on the projective line is flat. -/
theorem flat_projectiveLineFiniteEtaleTateLine (hPN : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))) :
    ObjectProperty.flat
      (𝐏.finiteEtaleTateLine (l ^ (n + 1)) 𝚲 (CharP.cast_eq_zero 𝚲 (l ^ (n + 1)))) :=
  (Etale.CoordinateTrace.etaleLineFlatAndBraiding _ _
    (Etale.isLisseRankOneSheaf_finiteEtaleTateLine 𝚲 (l ^ (n + 1))
      (pow_pos (Fact.out : l.Prime).pos _) (CharP.cast_eq_zero 𝚲 (l ^ (n + 1))) 𝐏
      hPN)).1

/-- The identification `Φ_P L_P ≅ L_{P,n}` of the comparison of the finite étale Tate line on
the projective line with the level `n` evaluation of the line module, given by the coefficient
coordinates `SpTowerP1.finiteP1CoefficientCoordinates`. -/
def projectiveLineTateLineCoordinateIso (hPN : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))) :
    (finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n)).obj
        (𝐏.finiteEtaleTateLine (l ^ (n + 1)) 𝚲 (CharP.cast_eq_zero 𝚲 (l ^ (n + 1)))) ≅
      (SpTowerShriek.ev l E 𝐏 n).obj (lineModule l E ch) :=
  (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐏 hPN).line ≪≫
    (lineEvaluation l E ch n).symm

/-- **The twist-pullback compatibility on the projective line.** For a positive pullback `v`
along `a : W ⟶ P`, there are comparisons `ζP`, `ζW` of the tensor products with `N = q^* Λ(1)[2]`
and `a^* N` with the level twists satisfying the hypotheses of
`levelKernelTargetComparison_app_eq_of_positivePullback`: the level comparison
`levelTwistShiftPullback v` corresponds through `ζP` and `ζW` to the monoidal structure of the
étale `La^*`, and the level mates `levelTwistPushMate v` are invertible. -/
theorem exists_levelTensorTwistComparison_projectiveLine [HasInvertibleExponent 𝚲 S]
    [HasInvertibleExponent 𝚲 𝐏] {b : SpTowerShriek.Base l E} {o : SpTowerShriek.Operations l E b}
    {cW : Chern l E 𝐖} (hW : IsUnit (l : Γ(𝐖, ⊤))) {t : Twisting l E ch} {tW : Twisting l E cW}
    {p : LinePullback l E 𝐚 (o.geometry 𝐚) ch cW}
    (v : PositivePullback l E 𝐚 (o.geometry 𝐚) t tW p)
    {L : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adj : L ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adj.unit]
    {LW : proEtaleDerivedCategory 𝐖 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐖}
    (adjW : LW ⊣ SpTowerShriek.Ev l E 𝐖 n) [IsIso adjW.unit] :
    ∃ (ζP : tensorLeft 𝐍 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ≅
        finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
          levelTwistShift l E hP ch n)
      (ζW : tensorLeft 𝐊 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ≅
        finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ⋙
          levelTwistShift l E hW cW n),
      (letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 𝐚
      ∀ X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲,
        (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
            (Functor.OplaxMonoidal.δ (L(Etale.upperStar 𝐌ₙ 𝐚)) 𝐍 X) =
          (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              𝐚).hom.app (𝐍 ⊗ X) ≫
            (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) 𝐚).map (ζP.hom.app X) ≫
            (levelTwistShiftPullback l E v hP hW n adj).app
              ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj X) ≫
            (levelTwistShift l E hW cW n).map
              ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
                𝐚).inv.app X) ≫
            ζW.inv.app ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X)) ∧
      ∀ Y : FiniteCoefficientEtaleDerivedCategory 𝐖 𝚲,
        IsIso ((levelTwistPushMate l E v hP hW n adj).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj Y)) := by
  have hPN : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤)) := by simpa using hP.pow (n + 1)
  exact ⟨_, _, map_δ_eq_of_projectiveLineLevelTensorTwistComparison l E S n hP ch hW v adj _
    (flat_projectiveLineFiniteEtaleTateLine l E S n hPN)
    (projectiveLineTateLineShiftIso l E S n) (projectiveLineTateLineCoordinateIso l E S n ch hPN),
    fun Y ↦ isIso_levelTwistPushMate_app l E o v hP hW n adj adjW _⟩

end AlgebraicGeometry.ProEtale.SpTowerCalculus
