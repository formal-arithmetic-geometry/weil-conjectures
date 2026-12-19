/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackComparison

/-!
# Splitting the twist-pullback compatibility on the projective line

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P`,
`N = q^* Λ(1)[2]` and `K = a^* N`. For the comparisons `ζP`, `ζW` of the tensor products with `N`
and `K` with the level twists given by `levelTensorTwistComparison`, the compatibility hypothesis
of `levelKernelTargetComparison_app_eq_of_positivePullback` splits into a statement about the
étale `La^*` alone and a statement about termwise functors
(`map_δ_eq_of_levelTensorTwistComparison`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.map_δ_eq_of_levelTensorTwistComparison`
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

/-- **Splitting of the twist-pullback compatibility.** Let `ζP` and `ζW` be the comparisons
`levelTensorTwistComparison` on `P` and `W` given by `eP : N ≅ L_P[2]`, `eW : K ≅ L_W[2]` and
underived comparisons `iP`, `iW`. Then the compatibility of a level twist-pullback comparison
`α` with the monoidal structure `δ` of the étale `La^*` through `ζP`, `ζW` (the hypothesis of
`levelKernelTargetComparison_app_eq_of_comparison`) follows from:
* `hδ`: through `eP` and `eW`, `δ` is a map `Ψ : a^*((M ⊗ L_P)[2]) ⟶ (a^* M ⊗ L_W)[2]`;
* `hΨ`: the comparison of `Ψ` is given by the termwise comparisons
  `levelTensorShiftComparison` of `iP`, `iW`, by `α` and by the commutation of `C` with `La^*`. -/
theorem map_δ_eq_of_levelTensorTwistComparison (hW : IsUnit (l : Γ(𝐖, ⊤)))
    (cW : Chern l E 𝐖)
    (α : levelTwistShift l E hP ch n ⋙ proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        𝐚 ⟶ proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) 𝐚 ⋙
          levelTwistShift l E hW cW n)
    (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ) (hLP : ObjectProperty.flat LP)
    (eP : 𝐍 ≅ ((DerivedCategory.singleFunctor _ 0).obj LP)⟦(2 : ℤ)⟧)
    (iP : tensorRight LP ⋙ finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n) ⋙ levelTwist l E ch n)
    (LW : Sheaf 𝐖.smallEtaleTopology 𝐌ₙ) (hLW : ObjectProperty.flat LW)
    (eW : 𝐊 ≅ ((DerivedCategory.singleFunctor _ 0).obj LW)⟦(2 : ℤ)⟧)
    (iW : tensorRight LW ⋙ finiteCoefficientIntrinsicComparison 𝐖 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicComparison 𝐖 (SpTowerShriek.R l E n) ⋙ levelTwist l E cW n)
    (Ψ : ∀ X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲,
      (L(Etale.upperStar 𝐌ₙ 𝐚)).obj
          ((Etale.derivedTensorRight 𝐌ₙ 𝐏 ((DerivedCategory.singleFunctor _ 0).obj LP)).obj
            X⟦(2 : ℤ)⟧) ⟶
        ((Etale.derivedTensorRight 𝐌ₙ 𝐖 ((DerivedCategory.singleFunctor _ 0).obj LW)).obj
          ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X))⟦(2 : ℤ)⟧)
    (hδ :
      letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 𝐚
      ∀ X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲,
        Functor.OplaxMonoidal.δ (L(Etale.upperStar 𝐌ₙ 𝐚)) 𝐍 X ≫
            (tensorLeftIsoShift l E n 𝐊 LW eW).hom.app ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X) =
          (L(Etale.upperStar 𝐌ₙ 𝐚)).map ((tensorLeftIsoShift l E n 𝐍 LP eP).hom.app X) ≫ Ψ X)
    (hΨ : ∀ X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲,
      (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map (Ψ X) =
        (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) 𝐚).hom.app
            ((Etale.derivedTensorRight 𝐌ₙ 𝐏 ((DerivedCategory.singleFunctor _ 0).obj LP)).obj
              X⟦(2 : ℤ)⟧) ≫
          (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) 𝐚).map
            ((levelTensorShiftComparison l E n hP ch LP hLP iP).hom.app X) ≫
          α.app ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj X) ≫
          (levelTwistShift l E hW cW n).map
            ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              𝐚).inv.app X) ≫
          (levelTensorShiftComparison l E n hW cW LW hLW iW).inv.app
            ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X))
    (X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 𝐚
    (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
        (Functor.OplaxMonoidal.δ (L(Etale.upperStar 𝐌ₙ 𝐚)) 𝐍 X) =
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
          𝐚).hom.app (𝐍 ⊗ X) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) 𝐚).map
          ((levelTensorTwistComparison l E n hP ch 𝐍 LP hLP eP iP).hom.app X) ≫
        α.app ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj X) ≫
        (levelTwistShift l E hW cW n).map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
            𝐚).inv.app X) ≫
        (levelTensorTwistComparison l E n hW cW 𝐊 LW hLW eW iW).inv.app
          ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X) :=
  letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 𝐚
  Functor.map_eq_of_comparison_of_factor
    (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) 𝐚)
    (tensorLeftIsoShift l E n 𝐍 LP eP) (tensorLeftIsoShift l E n 𝐊 LW eW)
    (levelTensorShiftComparison l E n hP ch LP hLP iP)
    (levelTensorShiftComparison l E n hW cW LW hLW iW) _ _
    (levelTensorTwistComparison_hom_app l E n hP ch 𝐍 LP hLP eP iP)
    (levelTensorTwistComparison_inv_app l E n hW cW 𝐊 LW hLW eW iW) α
    (fun X ↦ Functor.OplaxMonoidal.δ (L(Etale.upperStar 𝐌ₙ 𝐚)) 𝐍 X) Ψ hδ hΨ X

end AlgebraicGeometry.ProEtale.SpTowerCalculus
