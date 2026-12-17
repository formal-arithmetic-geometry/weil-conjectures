/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTate
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityLineComparisonPullCoordinates

/-!
# The twist comparison on `W` and the coefficient coordinates of `W`

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P` and
`L_P` the finite étale Tate line on `P`, identified with the level `n` Tate line by the coefficient
coordinates of `P` (`projectiveLineTateLineCoordinateIso`). The comparison `ζW` of the tensor
product with `a^* q^* Λ(1)[2]` with the level twist
(`projectiveLinePullbackLevelTensorTwistComparison`) is built from the identification
`levelLineComparisonPullIso` of `Φ_W(a^* L_P)` with the level `n` Tate line of `W`; this
identification is the one given by the coefficient coordinates `finiteP1CoefficientCoordinates` of
`W`, transported along a normalized comparison `a^* L_P ≅ L_W` of finite étale Tate lines.

## Main statements

* `SpTowerCalculus.levelLineComparisonPullIso_projectiveLineTateLineCoordinateIso`
* `SpTowerCalculus.projectiveLinePullbackLevelTensorTwistComparison_eq_coefficientCoordinates`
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

set_option hygiene false in
/-- The object `q^* Λ(1)[2]` on `P`. -/
local notation "𝐍" => (L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]
  (ch : SpTowerClasses.Chern l E 𝐏)

omit [NeZero (ringChar 𝚲)] in
/-- **The pulled-back Tate line identification on `W` and the coefficient coordinates of `W`.**
For the finite étale Tate line `L_P` on the projective line, identified with the level `n` Tate
line by the coefficient coordinates of `P`, `levelLineComparisonPullIso` along `a : W ⟶ P` is the
identification by the coefficient coordinates of `W`, transported along a comparison
`τ : a^* L_P ≅ L_W` sending `1 ⊗ z` to `1 ⊗ a^* z`. -/
theorem levelLineComparisonPullIso_projectiveLineTateLineCoordinateIso
    {b : SpTowerShriek.Base l E} (o : SpTowerShriek.Operations l E b) {cW : Chern l E 𝐖}
    (p : LinePullback l E 𝐚 (o.geometry 𝐚) ch cW) (hPN : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤)))
    (hWN : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤)))
    (τ : (Etale.upperStar 𝐌ₙ 𝐚).obj (𝐏.finiteEtaleTateLine (l ^ (n + 1))
        (SpTowerP1.levelRing l E n) (SpTowerP1.levelAnnihilates l E n)) ≅
      𝐖.finiteEtaleTateLine (l ^ (n + 1)) (SpTowerP1.levelRing l E n)
        (SpTowerP1.levelAnnihilates l E n))
    (hτ : ∀ (U : 𝐏.Etaleᵒᵖ) (z : (𝐏.rootsOfUnitySheaf (l ^ (n + 1))).obj.obj U),
      ((Etale.upperStarLowerStarAdjunction 𝐌ₙ 𝐚).homEquiv _ _ τ.hom).hom.app U
          (finiteEtaleTateOneGenerator (SpTowerP1.levelRing l E n) (l ^ (n + 1)) 𝐏
            (SpTowerP1.levelAnnihilates l E n) U 1 z) =
        finiteEtaleTateOneGenerator (SpTowerP1.levelRing l E n) (l ^ (n + 1)) 𝐖
          (SpTowerP1.levelAnnihilates l E n)
          ((MorphismProperty.Over.pullback @Etale ⊤ 𝐚).op.obj U) 1
          (((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} 𝐚).homEquiv _ _
            (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (l ^ (n + 1)) 𝐚)).hom.app U z)) :
    levelLineComparisonPullIso l E (o.geometry 𝐚) p n _
        (projectiveLineTateLineCoordinateIso l E S n ch hPN) =
      (finiteCoefficientIntrinsicComparison 𝐖 (SpTowerShriek.R l E n)).mapIso τ ≪≫
        (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWN).line ≪≫
        (lineEvaluation l E cW n).symm :=
  levelLineComparisonPullIso_eq_coefficientCoordinates l E (o.geometry 𝐚) p n _ _ τ hτ

/-- **The twist comparison on `W` through the coefficient coordinates of `W`.** For the finite
étale Tate line `L_P` on the projective line with the coordinate identification of `P`, the
comparison `ζW` is `levelTensorTwistComparison` for the canonical underived comparison given by
the coefficient coordinates of `W`, transported along a normalized comparison
`τ : a^* L_P ≅ L_W`. -/
theorem projectiveLinePullbackLevelTensorTwistComparison_eq_coefficientCoordinates
    {b : SpTowerShriek.Base l E} (o : SpTowerShriek.Operations l E b) {cW : Chern l E 𝐖}
    (hW : IsUnit (l : Γ(𝐖, ⊤))) (p : LinePullback l E 𝐚 (o.geometry 𝐚) ch cW)
    (hPN : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))) (hWN : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤)))
    (hLP : ObjectProperty.flat (𝐏.finiteEtaleTateLine (l ^ (n + 1))
      (SpTowerP1.levelRing l E n) (SpTowerP1.levelAnnihilates l E n)))
    (eP : 𝐍 ≅ ((DerivedCategory.singleFunctor _ 0).obj (𝐏.finiteEtaleTateLine (l ^ (n + 1))
      (SpTowerP1.levelRing l E n) (SpTowerP1.levelAnnihilates l E n)))⟦(2 : ℤ)⟧)
    (τ : (Etale.upperStar 𝐌ₙ 𝐚).obj (𝐏.finiteEtaleTateLine (l ^ (n + 1))
        (SpTowerP1.levelRing l E n) (SpTowerP1.levelAnnihilates l E n)) ≅
      𝐖.finiteEtaleTateLine (l ^ (n + 1)) (SpTowerP1.levelRing l E n)
        (SpTowerP1.levelAnnihilates l E n))
    (hτ : ∀ (U : 𝐏.Etaleᵒᵖ) (z : (𝐏.rootsOfUnitySheaf (l ^ (n + 1))).obj.obj U),
      ((Etale.upperStarLowerStarAdjunction 𝐌ₙ 𝐚).homEquiv _ _ τ.hom).hom.app U
          (finiteEtaleTateOneGenerator (SpTowerP1.levelRing l E n) (l ^ (n + 1)) 𝐏
            (SpTowerP1.levelAnnihilates l E n) U 1 z) =
        finiteEtaleTateOneGenerator (SpTowerP1.levelRing l E n) (l ^ (n + 1)) 𝐖
          (SpTowerP1.levelAnnihilates l E n)
          ((MorphismProperty.Over.pullback @Etale ⊤ 𝐚).op.obj U) 1
          (((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} 𝐚).homEquiv _ _
            (upperStarRootsOfUnitySheafToRootsOfUnitySheaf (l ^ (n + 1)) 𝐚)).hom.app U z)) :
    projectiveLinePullbackLevelTensorTwistComparison l E S n ch o hW p _ hLP eP
        (projectiveLineTateLineCoordinateIso l E S n ch hPN) =
      levelTensorTwistComparison l E n hW cW _ _ (Functor.PreservesFlat.flat_obj hLP)
        (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ 𝐚 eP)
        (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐖 (SpTowerShriek.R l E n) _ _
          ((finiteCoefficientIntrinsicComparison 𝐖 (SpTowerShriek.R l E n)).mapIso τ ≪≫
            (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWN).line ≪≫
            (lineEvaluation l E cW n).symm)) :=
  congrArg (fun e ↦ levelTensorTwistComparison l E n hW cW _ _ (Functor.PreservesFlat.flat_obj hLP)
    (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ 𝐚 eP)
    (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐖 (SpTowerShriek.R l E n) _ _ e))
    (levelLineComparisonPullIso_projectiveLineTateLineCoordinateIso l E S n ch o p hPN hWN τ hτ)

end AlgebraicGeometry.ProEtale.SpTowerCalculus
