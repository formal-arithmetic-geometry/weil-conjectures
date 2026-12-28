/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTensorTwistComparisonSides
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTwistShiftHomComparison

/-!
# The level twist comparison through the tensor isomorphism of the comparison

Let `C` be the comparison from étale complexes with coefficients `Λ = O_E/ℓ^{n+1}` on a scheme `T`
to the level `n` derived category, `L` a flat étale sheaf with `j : Φ L ≅ L_{T,n}` (the level `n`
Tate line) and `eK : K ≅ L[2]`. The twist comparison `levelTensorTwistComparison` at `N` is the
tensor isomorphism `m(K, N)` of `C`, followed by `comparisonShiftSingleIso ⊗ 1` and the inverse of
the level twist-shift constraint, provided the realization satisfies
`AlgebraicGeometry.ProEtale.RealizationTwistCompatible` for `ν^* L` and `j`
(`SpTowerCalculus.levelTensorTwistComparison_hom_app_eq_curriedTensorIso`). This is the
specialization of
`AlgebraicGeometry.ProEtale.comparison_tensorTwist_eq_curriedTensorIso_of_realization` to the
level `n` coefficients.

## Main statements

* `SpTowerCalculus.levelTensorTwistComparison_hom_app_eq_curriedTensorIso`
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

attribute [local instance] _root_.DerivedCategory.braidedCategory'

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] {T : Scheme.{u}}

/-- The level twist comparison followed by the level twist-shift constraint is the generic twist
comparison `comparisonTwistShiftHom₁ ≫ comparisonTwistShiftHom₂` at the coefficients
`O_E/ℓ^{n+1}`. -/
theorem levelTensorTwistComparison_hom_app_comp_levelTwistShiftIsoTensor_hom_app
    (b : SpTowerShriek.Base l E) (hT : IsUnit (l : Γ(T, ⊤))) (cT : Chern l E T)
    (K : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (hL : ObjectProperty.flat Lsh)
    (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    (j : (finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n)).obj Lsh ≅
      (SpTowerShriek.ev l E T n).obj (lineModule l E cT))
    (N : FiniteCoefficientEtaleDerivedCategory T 𝚲) :
    letI := (levelTwist_exact l E hT cT n).1
    letI := (levelTwist_exact l E hT cT n).2.1
    letI := (levelTwist_exact l E hT cT n).2.2
    letI : PreservesFiniteLimits (tensorRight Lsh) := hL.2.1
    letI : PreservesFiniteColimits (tensorRight Lsh) := hL.2.2
    (levelTensorTwistComparison l E n hT cT K Lsh hL eK
        (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T (SpTowerShriek.R l E n)
          Lsh _ j)).hom.app N ≫
      (levelTwistShiftIsoTensor l E b hT cT n).hom.app
        ((finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).obj N) =
    comparisonTwistShiftHom₁ T (SpTowerShriek.R l E n) Lsh K eK N ≫
      comparisonTwistShiftHom₂ T (SpTowerShriek.R l E n) ((b.calculus T).levelClosed n)
        ((b.calculus T).levelTensorModels n) Lsh hL
        ((SpTowerShriek.ev l E T n).obj (lineModule l E cT)) j N := by
  rw [levelTensorTwistComparison_hom_app, Category.assoc,
    levelTensorShiftComparison_hom_app_comp_levelTwistShiftIsoTensor_hom_app,
    comparison_map_tensorLeftIsoShift_hom_app, comparisonTwistShiftHom₁]
  simp only [Category.assoc]

/-- The right-hand side `comparisonTensorShiftHom` of the generic twist comparison at the
coefficients `O_E/ℓ^{n+1}` is `m(K, N) ≫ (comparisonShiftSingleIso ⊗ 1)`. -/
theorem comparisonTensorShiftHom_eq (b : SpTowerShriek.Base l E) (cT : Chern l E T)
    (K : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    (j : (finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n)).obj Lsh ≅
      (SpTowerShriek.ev l E T n).obj (lineModule l E cT)) (a : _)
    (N : FiniteCoefficientEtaleDerivedCategory T 𝚲) :
    comparisonTensorShiftHom T (SpTowerShriek.R l E n) ((b.calculus T).levelClosed n) a Lsh _ j
        K eK N =
      ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) T
          (curriedIsoOfUncurried a)).hom.app K).app N ≫
        ((Functor.curry.obj ((b.calculus T).levelClosed n).tensor).map
          (comparisonShiftSingleIso l E n K Lsh eK j).hom).app
          ((finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).obj N) := by
  rw [comparisonTensorShiftHom, Functor.curry_obj_map_app, comparisonShiftSingleIso_hom_eq]

/-- **The level twist comparison through the tensor isomorphism of the comparison.** If the
realization satisfies `RealizationTwistCompatible` for `ν^* L` and `j`, the level twist comparison
at `N` is the tensor isomorphism `m(K, N)` of `C`, followed by `comparisonShiftSingleIso ⊗ 1` and
the inverse of the level twist-shift constraint. -/
theorem levelTensorTwistComparison_hom_app_eq_curriedTensorIso (b : SpTowerShriek.Base l E)
    (hT : IsUnit (l : Γ(T, ⊤))) (cT : Chern l E T)
    (K : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (hL : ObjectProperty.flat Lsh)
    (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    (j : (finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n)).obj Lsh ≅
      (SpTowerShriek.ev l E T n).obj (lineModule l E cT))
    {a : _} (hR : letI := (levelTwist_exact l E hT cT n).1
      letI := (levelTwist_exact l E hT cT n).2.1
      letI := (levelTwist_exact l E hT cT n).2.2
      letI : PreservesFiniteLimits (tensorRight ((comparisonUpperStar 𝐌ₙ T).obj Lsh)) :=
        (ProEtale.flat_comparisonUpperStar_obj hL).2.1
      letI : PreservesFiniteColimits (tensorRight ((comparisonUpperStar 𝐌ₙ T).obj Lsh)) :=
        (ProEtale.flat_comparisonUpperStar_obj hL).2.2
      RealizationTwistCompatible T (SpTowerShriek.R l E n) ((b.calculus T).levelClosed n)
        ((b.calculus T).levelTensorModels n) a ((comparisonUpperStar 𝐌ₙ T).obj Lsh)
        (ProEtale.flat_comparisonUpperStar_obj hL)
        ((SpTowerShriek.ev l E T n).obj (lineModule l E cT))
        j)
    (N : FiniteCoefficientEtaleDerivedCategory T 𝚲) :
    (levelTensorTwistComparison l E n hT cT K Lsh hL eK
        (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T (SpTowerShriek.R l E n)
          Lsh _ j)).hom.app N =
      ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) T
          (curriedIsoOfUncurried a)).hom.app K).app N ≫
        ((Functor.curry.obj ((b.calculus T).levelClosed n).tensor).map
          (comparisonShiftSingleIso l E n K Lsh eK j).hom).app
          ((finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).obj N) ≫
        (levelTwistShiftIsoTensor l E b hT cT n).inv.app
          ((finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).obj N) := by
  have : PreservesFiniteLimits (tensorRight Lsh) := hL.2.1
  have : PreservesFiniteColimits (tensorRight Lsh) := hL.2.2
  have : PreservesFiniteLimits (tensorRight ((comparisonUpperStar 𝐌ₙ T).obj Lsh)) :=
    (ProEtale.flat_comparisonUpperStar_obj hL).2.1
  have : PreservesFiniteColimits (tensorRight ((comparisonUpperStar 𝐌ₙ T).obj Lsh)) :=
    (ProEtale.flat_comparisonUpperStar_obj hL).2.2
  have := (levelTwist_exact l E hT cT n).1
  have := (levelTwist_exact l E hT cT n).2.1
  have := (levelTwist_exact l E hT cT n).2.2
  refine eq_comp_comp_inv_app_of (levelTwistShiftIsoTensor l E b hT cT n) _ _ _ ?_
  rw [levelTensorTwistComparison_hom_app_comp_levelTwistShiftIsoTensor_hom_app,
    ← comparisonTensorShiftHom_eq]
  exact comparisonTwistShiftHom_eq_comparisonTensorShiftHom T (SpTowerShriek.R l E n)
    ((b.calculus T).levelClosed n) ((b.calculus T).levelTensorModels n) a Lsh hL _ j hR K eK N

end AlgebraicGeometry.ProEtale.SpTowerCalculus
