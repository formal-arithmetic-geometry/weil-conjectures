/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTermwiseReduction
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTwistPullbackTermwiseSheaves

/-!
# The termwise hypothesis on the projective line for the canonical comparisons

For the canonical comparisons `iP`, `iW` of the tensor products with `L_P` and `L_W = a^* L_P` with
the level twists (`finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso`, with the
identification `levelLineComparisonPullIso` on `W`), the termwise hypothesis `hΨ` of
`map_δ_eq_of_levelTensorTwistComparison` holds for `Ψ = termwiseTensorPullback`
(`map_termwiseTensorPullback_eq_of_canonical`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.map_termwiseTensorPullback_eq_of_canonical`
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

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)]

/-- **The termwise hypothesis `hΨ` for the canonical comparisons.** For a flat sheaf `L_P` on `P`
with `e_P : Φ_P L_P ≅ L_{P,n}`, the canonical comparisons `iP`, `iW` of the tensor products with
`L_P` and `a^* L_P` with the level twists (given by `e_P` and `levelLineComparisonPullIso`) satisfy
the termwise hypothesis `hΨ` of `map_δ_eq_of_levelTensorTwistComparison` for
`Ψ = termwiseTensorPullback` and the level comparison `levelTwistShiftPullback v`. -/
theorem map_termwiseTensorPullback_eq_of_canonical (hP : IsUnit (l : Γ(𝐏, ⊤)))
    (ch : Chern l E 𝐏) {b : SpTowerShriek.Base l E} {o : SpTowerShriek.Operations l E b}
    {cW : Chern l E 𝐖} (hW : IsUnit (l : Γ(𝐖, ⊤))) {t : Twisting l E ch} {tW : Twisting l E cW}
    {p : LinePullback l E 𝐚 (o.geometry 𝐚) ch cW}
    (v : PositivePullback l E 𝐚 (o.geometry 𝐚) t tW p)
    {L : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adj : L ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adj.unit]
    (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ) (hLP : ObjectProperty.flat LP)
    (hLW : ObjectProperty.flat ((Etale.upperStar 𝐌ₙ 𝐚).obj LP))
    (eLP : (finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n)).obj LP ≅
      (SpTowerShriek.ev l E 𝐏 n).obj (lineModule l E ch))
    (X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
        (termwiseTensorPullback l E S n LP hLP hLW X) =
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
        (levelTensorShiftComparison l E n hW cW _ hLW
          (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso 𝐖
            (SpTowerShriek.R l E n) _ _
            (levelLineComparisonPullIso l E (o.geometry 𝐚) p n LP eLP))).inv.app
          ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X) :=
  map_termwiseTensorPullback_eq l E S n hP ch hW v adj LP hLP hLW _ _
    (map_commTensorRight_inv_comp_canonicalIso_hom_app l E (o.geometry 𝐚) p n LP eLP) X

end AlgebraicGeometry.ProEtale.SpTowerCalculus
