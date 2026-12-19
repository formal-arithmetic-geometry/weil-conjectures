/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTwistPullbackTermwiseShiftComparison

/-!
# The termwise part of the twist-pullback compatibility on the projective line

Let `a : W ⟶ P` be the projection of `W = P ×_S P` to the projective line, `L_P` a flat sheaf on
`P` and `L_W = a^* L_P`. The étale pullback `a^*` is monoidal, which gives the comparison
`δ₀ : a^*(M ⊗ L_P) ≅ a^* M ⊗ L_W` of sheaves, and hence a map
`Ψ : La^*((M ⊗ᴸ L_P)[2]) ⟶ (La^* M ⊗ᴸ L_W)[2]` of étale complexes
(`termwiseTensorPullback`). It is the map `Ψ` of the termwise hypothesis `hΨ` of
`map_δ_eq_of_levelTensorTwistComparison`, see
`WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTermwiseReduction`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.termwiseTensorPullback`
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

/-- The comparison `Ψ : La^*((M ⊗ᴸ L_P)[2]) ⟶ (La^* M ⊗ᴸ a^* L_P)[2]` given by the monoidal
structure `δ₀ : a^*(- ⊗ L_P) ≅ a^* - ⊗ a^* L_P` of the étale pullback: the identification of `La^*`
with the functor `D(a^*)` induced by the exact pullback, the commutation of `D(a^*)` with the shift,
and the derived square of `δ₀`, read through the identifications of the derived tensor products
with the flat sheaves `L_P` and `a^* L_P` with the termwise tensor products. -/
def termwiseTensorPullback (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ) (hLP : ObjectProperty.flat LP)
    (hLW : ObjectProperty.flat ((Etale.upperStar 𝐌ₙ 𝐚).obj LP))
    (X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    (L(Etale.upperStar 𝐌ₙ 𝐚)).obj
        ((Etale.derivedTensorRight 𝐌ₙ 𝐏 ((DerivedCategory.singleFunctor _ 0).obj LP)).obj
          X⟦(2 : ℤ)⟧) ⟶
      ((Etale.derivedTensorRight 𝐌ₙ 𝐖
        ((DerivedCategory.singleFunctor _ 0).obj ((Etale.upperStar 𝐌ₙ 𝐚).obj LP))).obj
          ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X))⟦(2 : ℤ)⟧ :=
  have : PreservesFiniteLimits (tensorRight LP) := hLP.2.1
  have : PreservesFiniteColimits (tensorRight LP) := hLP.2.2
  have : PreservesFiniteLimits (tensorRight ((Etale.upperStar 𝐌ₙ 𝐚).obj LP)) := hLW.2.1
  have : PreservesFiniteColimits (tensorRight ((Etale.upperStar 𝐌ₙ 𝐚).obj LP)) := hLW.2.2
  (Etale.leftDerivedUpperStarIsoMapDerivedCategory 𝐌ₙ 𝐚).hom.app _ ≫
    ((Etale.upperStar 𝐌ₙ 𝐚).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
    ((Etale.upperStar 𝐌ₙ 𝐚).mapDerivedCategory.map
        ((derivedTensorRightSingleIso l E n LP hLP).hom.app X) ≫
      (Functor.mapDerivedCategorySquareIso
        (Functor.Monoidal.commTensorRight (Etale.upperStar 𝐌ₙ 𝐚) LP).symm).hom.app X ≫
      (derivedTensorRightSingleIso l E n _ hLW).inv.app _ ≫
      (Etale.derivedTensorRight 𝐌ₙ 𝐖 ((DerivedCategory.singleFunctor _ 0).obj
        ((Etale.upperStar 𝐌ₙ 𝐚).obj LP))).map
          ((Etale.leftDerivedUpperStarIsoMapDerivedCategory 𝐌ₙ 𝐚).inv.app X))⟦(2 : ℤ)⟧'


end AlgebraicGeometry.ProEtale.SpTowerCalculus
