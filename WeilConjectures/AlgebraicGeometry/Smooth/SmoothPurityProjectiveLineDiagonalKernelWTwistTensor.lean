/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalKernelWTwist
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalKernelWTwistPull
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackCanonical
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTate

/-!
# The twist comparison on `W` through the tensor isomorphism of the comparison

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P` and
`K = a^* q^* Λ(1)[2]`. The twist comparison `ζW = projectiveLinePullbackLevelTensorTwistComparison`
at `N` is the tensor isomorphism `m_W(K, N)` of the comparison, followed by `θ ⊗ 1` for
`θ = comparisonTateTwoCoordinateIso` and the inverse of the level twist-shift constraint
(`projectiveLinePullbackLevelTensorTwistComparison_hom_app_eq`), as soon as `ζW` at `N` is
`m_W(K, N)` followed by `comparisonShiftSingleIso ⊗ 1` for the data of `ζW` and the same constraint.

## Implementation notes

The identifications are split into several declarations, each comparing two of the composites:
the kernel checks of comparisons between terms elaborated in different files are expensive, and
a single declaration would exceed the memory budget.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- As in `WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineKernelAssembly`.
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] AlgebraicGeometry.Etale.leftDerivedUpperStarMonoidal
  _root_.DerivedCategory.braidedCategory'

-- Reuse the inherited coefficient-universe sheafification, as `levelDiagonalUnitTail` does.
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses DiagonalTrace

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

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)] [HasInvertibleExponent 𝚲 S]
  [HasInvertibleExponent 𝚲 𝐏] [HasInvertibleExponent 𝚲 𝐖]

set_option hygiene false in
/-- The object `a^* q^* Λ(1)[2]` on `W`. -/
local notation "𝐊" => (L(Etale.upperStar 𝐌ₙ 𝐚)).obj
  ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))

set_option hygiene false in
/-- `comparisonShiftSingleIso` for `K ≅ Λ_W(1)[2] ≅ L_W[2]` and the coefficient coordinates of
`W`. -/
local notation "𝐂" => comparisonShiftSingleIso l E n 𝐊
  (𝐖.finiteEtaleTateLine (l ^ (n + 1)) 𝚲 (CharP.cast_eq_zero 𝚲 (l ^ (n + 1))))
  (((L(Etale.upperStar 𝐌ₙ 𝐚)).mapIso (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)) ≪≫
      Etale.leftDerivedUpperStarTateTwoIso 𝚲 𝐚) ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso (Etale.tateObjectOneIsoFiniteEtaleTateLine 𝚲 (l ^ (n + 1))))
  ((SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn).line ≪≫ (lineEvaluation l E cW n).symm)

/-- `comparisonShiftSingleIso` for the data of `ζW` is the one for the Tate line of `W`. -/
theorem comparisonShiftSingleIso_projectiveLineTateLine_eq_aux {b : SpTowerShriek.Base l E}
    (o : SpTowerShriek.Operations l E b) (c : Chern l E 𝐏) {cW : Chern l E 𝐖}
    (p : LinePullback l E 𝐚 (o.geometry 𝐚) c cW)
    (hPn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))) (hWn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤))) :
    comparisonShiftSingleIso l E n 𝐊 _
        (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ 𝐚
          (projectiveLineTateLineShiftIso l E S n))
        (levelLineComparisonPullIso l E (o.geometry 𝐚) p n _
          (projectiveLineTateLineCoordinateIso l E S n c hPn)) = 𝐂 :=
  comparisonShiftSingleIso_levelLineComparisonPullIso_eq l E n 𝐚 (𝐏 ↘ S) (o.geometry 𝐚) p
    (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐏 hPn)
    (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn)

/-- `comparisonTateTwoCoordinateIso` on `W` is `comparisonShiftSingleIso` for the Tate line
of `W`. -/
theorem comparisonTateTwoCoordinateIso_projectiveLine_eq (cW : Chern l E 𝐖)
    (hWn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤))) :
    comparisonTateTwoCoordinateIso l E n 𝐚 (𝐏 ↘ S) cW
      (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn) = 𝐂 :=
  comparisonTateTwoCoordinateIso_eq_comparisonShiftSingleIso l E n 𝐚 (𝐏 ↘ S) cW
    (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn)

/-- The identification `C K ≅ L_{W,n}[2]` given by the pulled-back Tate line of `P` and
`levelLineComparisonPullIso` is `comparisonTateTwoCoordinateIso`. -/
theorem comparisonShiftSingleIso_projectiveLineTateLine_eq {b : SpTowerShriek.Base l E}
    (o : SpTowerShriek.Operations l E b) (c : Chern l E 𝐏) {cW : Chern l E 𝐖}
    (p : LinePullback l E 𝐚 (o.geometry 𝐚) c cW)
    (hPn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))) (hWn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤))) :
    comparisonShiftSingleIso l E n 𝐊 _
        (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ 𝐚
          (projectiveLineTateLineShiftIso l E S n))
        (levelLineComparisonPullIso l E (o.geometry 𝐚) p n _
          (projectiveLineTateLineCoordinateIso l E S n c hPn)) =
      comparisonTateTwoCoordinateIso l E n 𝐚 (𝐏 ↘ S) cW
        (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn) :=
  (comparisonShiftSingleIso_projectiveLineTateLine_eq_aux l E S n o c p hPn hWn).trans
    (comparisonTateTwoCoordinateIso_projectiveLine_eq l E S n cW hWn).symm

/-- **The twist comparison on `W` through the tensor isomorphism of the comparison.** -/
theorem projectiveLinePullbackLevelTensorTwistComparison_hom_app_eq
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b) (c : Chern l E 𝐏)
    {cW : Chern l E 𝐖} (hW : IsUnit (l : Γ(𝐖, ⊤))) (p : LinePullback l E 𝐚 (o.geometry 𝐚) c cW)
    (hPn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))) (hWn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤)))
    {aW : _} (_haW : RealizationTensorNormalized 𝐖 (SpTowerShriek.R l E n)
      ((b.calculus 𝐖).levelClosed n)
        ((b.calculus 𝐖).levelTensorModels n) aW)
    (N : FiniteCoefficientEtaleDerivedCategory 𝐖 𝚲)
    (hG : (projectiveLinePullbackLevelTensorTwistComparison l E S n c o hW p _
        (flat_projectiveLineFiniteEtaleTateLine l E S n hPn)
        (projectiveLineTateLineShiftIso l E S n)
        (projectiveLineTateLineCoordinateIso l E S n c hPn)).hom.app N =
        ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) 𝐖
            (curriedIsoOfUncurried aW)).hom.app 𝐊).app N ≫
          ((Functor.curry.obj ((b.calculus 𝐖).levelClosed n).tensor).map
            (comparisonShiftSingleIso l E n 𝐊 _
              (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ 𝐚
                (projectiveLineTateLineShiftIso l E S n))
              (levelLineComparisonPullIso l E (o.geometry 𝐚) p n _
                (projectiveLineTateLineCoordinateIso l E S n c hPn))).hom).app
            ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N) ≫
          (levelTwistShiftIsoTensor l E b hW cW n).inv.app
            ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N)) :
    (projectiveLinePullbackLevelTensorTwistComparison l E S n c o hW p _
      (flat_projectiveLineFiniteEtaleTateLine l E S n hPn)
      (projectiveLineTateLineShiftIso l E S n)
      (projectiveLineTateLineCoordinateIso l E S n c hPn)).hom.app N =
      ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) 𝐖
          (curriedIsoOfUncurried aW)).hom.app 𝐊).app N ≫
        ((Functor.curry.obj ((b.calculus 𝐖).levelClosed n).tensor).map
          (comparisonTateTwoCoordinateIso l E n 𝐚 (𝐏 ↘ S) cW
            (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn)).hom).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N) ≫
        (levelTwistShiftIsoTensor l E b hW cW n).inv.app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N) := by
  rw [hG,
    comparisonShiftSingleIso_projectiveLineTateLine_eq l E S n o c p hPn hWn]

end AlgebraicGeometry.ProEtale.SpTowerCalculus
