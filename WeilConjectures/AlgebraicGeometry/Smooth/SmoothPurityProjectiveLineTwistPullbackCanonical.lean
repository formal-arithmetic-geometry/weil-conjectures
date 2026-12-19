/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackComparison
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTwistPullbackTermwiseSheaves
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.PullbackTensorLineShift

/-!
# The canonical twist comparisons on the projective line

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P`,
`N = q^* Λ(1)[2]` and `K = a^* N`. Given a flat sheaf `L_P` on `P` with `e_P : N ≅ L_P[2]` and
`e_{L_P} : Φ_P L_P ≅ L_{P,n}`, we define the comparisons `ζP`, `ζW` of the tensor products with
`N` and `K` with the level twists (`projectiveLineLevelTensorTwistComparison`,
`projectiveLinePullbackLevelTensorTwistComparison`), using `L_W = a^* L_P` and the canonical
underived comparisons `finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso`.

## Main definitions

* `projectiveLineLevelTensorTwistComparison`
* `projectiveLinePullbackLevelTensorTwistComparison`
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

/-- The comparison `C(N ⊗ M) ≅ C(M)(1)[2]` on the projective line given by a flat sheaf `L_P`
with `e_P : N ≅ L_P[2]` and `e_{L_P} : Φ_P L_P ≅ L_{P,n}`: `levelTensorTwistComparison` for the
canonical underived comparison `finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso`. -/
def projectiveLineLevelTensorTwistComparison (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ)
    (hLP : ObjectProperty.flat LP)
    (eP : 𝐍 ≅ ((DerivedCategory.singleFunctor _ 0).obj LP)⟦(2 : ℤ)⟧)
    (eLP : (finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n)).obj LP ≅
      (SpTowerShriek.ev l E 𝐏 n).obj (lineModule l E ch)) :
    tensorLeft 𝐍 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n :=
  levelTensorTwistComparison l E n hP ch 𝐍 LP hLP eP
    (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐏 (SpTowerShriek.R l E n) LP _
      eLP)

/-- The comparison `C(K ⊗ M) ≅ C(M)(1)[2]` on `W = P ×_S P` given by a flat sheaf `L_P` on `P`
with `e_P : N ≅ L_P[2]` and `e_{L_P} : Φ_P L_P ≅ L_{P,n}`: `levelTensorTwistComparison` for
`L_W = a^* L_P`, the identification `K ≅ L_W[2]` induced by `e_P` and the canonical underived
comparison given by `levelLineComparisonPullIso`. -/
def projectiveLinePullbackLevelTensorTwistComparison {b : SpTowerShriek.Base l E}
    (o : SpTowerShriek.Operations l E b) {cW : Chern l E 𝐖} (hW : IsUnit (l : Γ(𝐖, ⊤)))
    (p : LinePullback l E 𝐚 (o.geometry 𝐚) ch cW) (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ)
    (hLP : ObjectProperty.flat LP)
    (eP : 𝐍 ≅ ((DerivedCategory.singleFunctor _ 0).obj LP)⟦(2 : ℤ)⟧)
    (eLP : (finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n)).obj LP ≅
      (SpTowerShriek.ev l E 𝐏 n).obj (lineModule l E ch)) :
    tensorLeft 𝐊 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hW cW n :=
  levelTensorTwistComparison l E n hW cW 𝐊 ((Etale.upperStar 𝐌ₙ 𝐚).obj LP)
    (Functor.PreservesFlat.flat_obj hLP) (Etale.leftDerivedUpperStarMapShiftSingleIso 𝐌ₙ 𝐚 eP)
    (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐖 (SpTowerShriek.R l E n) _ _
      (levelLineComparisonPullIso l E (o.geometry 𝐚) p n LP eLP))

/-- The components of `projectiveLineLevelTensorTwistComparison` are those of
`levelTensorTwistComparison`. -/
theorem projectiveLineLevelTensorTwistComparison_hom_app (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ)
    (hLP : ObjectProperty.flat LP)
    (eP : 𝐍 ≅ ((DerivedCategory.singleFunctor _ 0).obj LP)⟦(2 : ℤ)⟧)
    (eLP : (finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n)).obj LP ≅
      (SpTowerShriek.ev l E 𝐏 n).obj (lineModule l E ch))
    (X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    (projectiveLineLevelTensorTwistComparison l E S n hP ch LP hLP eP eLP).hom.app X =
      (levelTensorTwistComparison l E n hP ch 𝐍 LP hLP eP
        (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐏 (SpTowerShriek.R l E n) LP _
          eLP)).hom.app X :=
  rfl

end AlgebraicGeometry.ProEtale.SpTowerCalculus
