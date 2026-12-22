/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTensorTwistComparisonCurried
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackCanonical
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTate

/-!
# The twist comparison on `W` as a level tensor twist comparison

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P` and
`K = a^* q^* Λ(1)[2]`. The twist comparison `ζW = projectiveLinePullbackLevelTensorTwistComparison`
is `levelTensorTwistComparison` for its data
(`projectiveLinePullbackLevelTensorTwistComparison_eq_levelTensorTwistComparison`), stated with the
instances of a file with few imports.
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
  [HasInvertibleExponent 𝚲 𝐏]

set_option hygiene false in
/-- The object `a^* q^* Λ(1)[2]` on `W`. -/
local notation "𝐊" => (L(Etale.upperStar 𝐌ₙ 𝐚)).obj
  ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))


/-- `ζW` is `levelTensorTwistComparison` for its data. -/
theorem projectiveLinePullbackLevelTensorTwistComparison_eq_levelTensorTwistComparison
    {b : SpTowerShriek.Base l E} (o : SpTowerShriek.Operations l E b) (c : Chern l E 𝐏)
    {cW : Chern l E 𝐖} (hW : IsUnit (l : Γ(𝐖, ⊤))) (p : LinePullback l E 𝐚 (o.geometry 𝐚) c cW)
    (hPn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))) :
    projectiveLinePullbackLevelTensorTwistComparison l E S n c o hW p _
        (flat_projectiveLineFiniteEtaleTateLine l E S n hPn)
        (projectiveLineTateLineShiftIso l E S n)
        (projectiveLineTateLineCoordinateIso l E S n c hPn) =
      levelTensorTwistComparison l E n hW cW 𝐊 _
        (Functor.PreservesFlat.flat_obj (flat_projectiveLineFiniteEtaleTateLine l E S n hPn))
        (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ 𝐚
          (projectiveLineTateLineShiftIso l E S n))
        (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐖 (SpTowerShriek.R l E n) _ _
          (levelLineComparisonPullIso l E (o.geometry 𝐚) p n _
            (projectiveLineTateLineCoordinateIso l E S n c hPn))) :=
  rfl

end AlgebraicGeometry.ProEtale.SpTowerCalculus
