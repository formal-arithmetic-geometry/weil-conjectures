/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTermwiseUnfold
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistPullbackLevelIso

/-!
# The termwise hypothesis on the projective line from an underived compatibility

The termwise hypothesis `hΨ` of `map_δ_eq_of_levelTensorTwistComparison` holds for
`Ψ = termwiseTensorPullback` as soon as the underived comparisons `iP`, `iW` of the tensor products
with `L_P`, `L_W = a^* L_P` with the level twists are compatible with the monoidal structure `δ₀`
of the étale pullback, the commutation `β₀` of the comparison `Φ` with the pullbacks and the level
twist-pullback comparison `τ₀ = levelTwistPullbackIso` of sheaves
(`map_termwiseTensorPullback_eq`): the derived comparisons are derived squares of the underived
ones, the shifts are handled by the commutation of derived squares with the shifts, and the
remaining identity is a commutative cube of underived squares
(`CategoryTheory.Functor.map_twistPullbackTermwise_eq`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.map_termwiseTensorPullback_eq`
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

/-- **The termwise hypothesis `hΨ` from an underived compatibility.** Let `iP`, `iW` be
comparisons of the tensor products with `L_P` and `L_W = a^* L_P` with the level twists, such
that, on sheaves, the monoidal structure `δ₀` of the étale pullback corresponds through `iP`, `iW`
to the level twist-pullback comparison `τ₀ = levelTwistPullbackIso` and the commutation `β₀` of
the comparison `Φ` with the pullbacks (`hU`). Then the termwise hypothesis `hΨ` of
`map_δ_eq_of_levelTensorTwistComparison` holds for `Ψ = termwiseTensorPullback` and the level
comparison `levelTwistShiftPullback v`. -/
theorem map_termwiseTensorPullback_eq (hP : IsUnit (l : Γ(𝐏, ⊤))) (ch : Chern l E 𝐏)
    {b : SpTowerShriek.Base l E} {o : SpTowerShriek.Operations l E b}
    {cW : Chern l E 𝐖} (hW : IsUnit (l : Γ(𝐖, ⊤))) {t : Twisting l E ch} {tW : Twisting l E cW}
    {p : LinePullback l E 𝐚 (o.geometry 𝐚) ch cW}
    (v : PositivePullback l E 𝐚 (o.geometry 𝐚) t tW p)
    {L : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adj : L ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adj.unit]
    (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ) (hLP : ObjectProperty.flat LP)
    (hLW : ObjectProperty.flat ((Etale.upperStar 𝐌ₙ 𝐚).obj LP))
    (iP : tensorRight LP ⋙ finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n) ⋙ levelTwist l E ch n)
    (iW : tensorRight ((Etale.upperStar 𝐌ₙ 𝐚).obj LP) ⋙
        finiteCoefficientIntrinsicComparison 𝐖 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicComparison 𝐖 (SpTowerShriek.R l E n) ⋙ levelTwist l E cW n)
    (hU : ∀ M : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ,
      (finiteCoefficientIntrinsicComparison 𝐖 (SpTowerShriek.R l E n)).map
          ((Functor.Monoidal.commTensorRight (Etale.upperStar 𝐌ₙ 𝐚) LP).inv.app M) ≫
        iW.hom.app ((Etale.upperStar 𝐌ₙ 𝐚).obj M) =
      (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) 𝐚).hom.app
          (M ⊗ LP) ≫
        (proEtaleConstantRingPullback (SpTowerShriek.R l E n) 𝐚).map (iP.hom.app M) ≫
        (levelTwistPullbackIso l E (o.geometry 𝐚) p n).hom.app
          ((finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n)).obj M) ≫
        (levelTwist l E cW n).map
          ((finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) 𝐚).inv.app M))
    (X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
        (termwiseTensorPullback l E S n LP hLP hLW X) =
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) 𝐚).hom.app
          ((Etale.derivedTensorRight 𝐌ₙ 𝐏 ((DerivedCategory.singleFunctor _ 0).obj LP)).obj
            X⟦(2 : ℤ)⟧) ≫
        (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) 𝐚).map
          ((levelTensorShiftComparison l E n hP ch LP hLP iP).hom.app X) ≫
        (levelTwistShiftPullback l E v hP hW n adj).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj X) ≫
        (levelTwistShift l E hW cW n).map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
            𝐚).inv.app X) ≫
        (levelTensorShiftComparison l E n hW cW _ hLW iW).inv.app
          ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X) := by
  let := (levelTwist_exact l E hP ch n).1
  let := (levelTwist_exact l E hP ch n).2.1
  let := (levelTwist_exact l E hP ch n).2.2
  let := (levelTwist_exact l E hW cW n).1
  let := (levelTwist_exact l E hW cW n).2.1
  let := (levelTwist_exact l E hW cW n).2.2
  have : PreservesFiniteLimits (tensorRight LP) := hLP.2.1
  have : PreservesFiniteColimits (tensorRight LP) := hLP.2.2
  have : PreservesFiniteLimits (tensorRight ((Etale.upperStar 𝐌ₙ 𝐚).obj LP)) := hLW.2.1
  have : PreservesFiniteColimits (tensorRight ((Etale.upperStar 𝐌ₙ 𝐚).obj LP)) := hLW.2.2
  have hβ (K : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n) 𝐚).hom.app
          K =
        (finiteCoefficientIntrinsicComparison 𝐖 (SpTowerShriek.R l E n)).mapDerivedCategory.map
            ((Etale.leftDerivedUpperStarIsoMapDerivedCategory 𝐌ₙ 𝐚).hom.app K) ≫
          (Functor.mapDerivedCategorySquareIso
            (finiteCoefficientIntrinsicComparisonPullbackIso (SpTowerShriek.R l E n) 𝐚)).hom.app
              K :=
    Functor.derivedPastedSquareIso_hom_app _ _ _ _ _ _ _ K
  have hρP := levelTensorShiftComparison_hom_app_eq l E n hP ch LP hLP iP X
  have hρW := levelTensorShiftComparison_inv_app_eq l E n hW cW _ hLW iW
    ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X)
  have hτ (K : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n)) :
      (levelTwistShiftPullback l E v hP hW n adj).app K =
        ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) 𝐚).commShiftIso
            (2 : ℤ)).hom.app ((levelTwist l E ch n).mapDerivedCategory.obj K) ≫
          ((Functor.mapDerivedCategorySquareIso
            (levelTwistPullbackIso l E (o.geometry 𝐚) p n)).hom.app K)⟦(2 : ℤ)⟧' := by
    rw [← levelPositivePullbackIso_eq_mapDerivedCategorySquareIso l E v hP hW n adj]
    exact TwoSquare.hComp_app_eq_comp _ _ K
  rw [hρP, hτ, hρW, termwiseTensorPullback_eq_comp]
  exact Functor.map_twistPullbackTermwise_eq
    (Functor.Monoidal.commTensorRight (Etale.upperStar 𝐌ₙ 𝐚) LP).symm _ iP iW _ hU
    (Etale.leftDerivedUpperStarIsoMapDerivedCategory 𝐌ₙ 𝐚)
    (derivedTensorRightSingleIso l E n LP hLP)
    (derivedTensorRightSingleIso l E n _ hLW) _ hβ X

end AlgebraicGeometry.ProEtale.SpTowerCalculus
