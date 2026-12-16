/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTermwiseUnfold
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.TensorShiftIso
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.TermwiseDerivedTensor

/-!
# The termwise comparison `Ψ` through the tensor comparison of the derived pullback

The map `termwiseTensorPullback : La^*((M ⊗ᴸ L_P)[2]) ⟶ (La^* M ⊗ᴸ a^* L_P)[2]`, defined from the
derived square of the monoidal structure of the étale pullback of sheaves, is the map given by the
commutation of `La^*` with the shift and the tensor comparison `La^*(M ⊗ᴸ L_P) ⟶ La^* M ⊗ᴸ La^* L_P`
of the monoidal derived pullback (`termwiseTensorPullback_eq`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.termwiseTensorPullback_eq`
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

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)]

omit [Finite (SpTowerShriek.R l E n)] in
/-- **`Ψ` through the tensor comparison of the derived pullback.** The map
`termwiseTensorPullback` is the commutation of `La^*` with the shift followed by the tensor
comparison `La^*(M ⊗ᴸ L_P[0]) ⟶ La^* M ⊗ᴸ La^*(L_P[0])` and the identification
`La^*(L_P[0]) ≅ (a^* L_P)[0]`. -/
theorem termwiseTensorPullback_eq (LP : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ)
    (hLP : ObjectProperty.flat LP)
    (hLW : ObjectProperty.flat ((Etale.upperStar 𝐌ₙ 𝐚).obj LP))
    (X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    termwiseTensorPullback l E S n LP hLP hLW X =
      ((L(Etale.upperStar 𝐌ₙ 𝐚)).commShiftIso (2 : ℤ)).hom.app _ ≫
        (((Etale.leftDerivedUpperStarTensorComparison 𝐌ₙ 𝐚).app X).app
            ((DerivedCategory.singleFunctor _ 0).obj LP) ≫
          ((Etale.derivedTensor 𝐌ₙ 𝐖).obj ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X)).map
            ((Etale.singleFunctorCompLeftDerivedUpperStarIso 𝐌ₙ 𝐚).hom.app LP))⟦(2 : ℤ)⟧' := by
  have : PreservesFiniteLimits (tensorRight LP) := hLP.2.1
  have : PreservesFiniteColimits (tensorRight LP) := hLP.2.2
  have : PreservesFiniteLimits (tensorRight ((Etale.upperStar 𝐌ₙ 𝐚).obj LP)) := hLW.2.1
  have : PreservesFiniteColimits (tensorRight ((Etale.upperStar 𝐌ₙ 𝐚).obj LP)) := hLW.2.2
  rw [termwiseTensorPullback_eq_comp]
  exact Etale.leftDerivedUpperStarIsoMapDerivedCategory_hom_app_comp_shift_map_eq 𝐚 LP hLP hLW X

end AlgebraicGeometry.ProEtale.SpTowerCalculus
