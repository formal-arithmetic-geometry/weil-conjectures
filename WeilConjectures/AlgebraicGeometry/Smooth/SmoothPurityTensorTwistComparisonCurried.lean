/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Functor.MapIsoCommShift
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackComparison
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTensorRightCanonical
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginProjectionComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitor

/-!
# The twist comparison through the tensor isomorphism of the comparison

Let `C` be the comparison from étale complexes with coefficients `Λ = O_E/ℓ^{n+1}` on a scheme `T`
to the level `n` derived category, `L` a flat étale sheaf with `j : Φ L ≅ L_{T,n}` (the level `n`
Tate line) and `eK : K ≅ L[2]`. The comparison `ζ : C(K ⊗ N) ≅ C(N)(1)[2]` of
`levelTensorTwistComparison`, built from the braiding, the shift and the canonical underived
comparison of `j`, should be the tensor isomorphism `m(K, N) : C(K ⊗ N) ≅ C K ⊗ C N` of `C` (for a
normalized identification of the realized pro-étale tensor product), followed by
`comparisonShiftSingleIso ⊗ 1 : C K ⊗ C N ≅ L_{T,n}[2] ⊗ C N` and the level twist-shift
constraint (`levelTensorTwistComparison_hom_app_eq_curriedTensorIso`).

## Main definitions

* `SpTowerCalculus.comparisonShiftSingleIso`: `C K ≅ L_{T,n}[2]`.

## Main statements

* `SpTowerCalculus.levelTensorTwistComparison_hom_app_eq_curriedTensorIso`

## TODO

`levelTensorTwistComparison_hom_app_eq_curriedTensorIso` is not proved yet: it is the last
`sorry` of the project, used through `projectiveLinePullbackLevelTensorTwistComparison_hom_app_eq`
by the kernel assembly of the projective line. By naturality of `m` in its first variable it
reduces to `K = L[2]`, `eK = 𝟙`; both sides are then natural in `N`, and on `N = Q X` they are
localizations of chain maps `Φ(L[2] ⊗ X) ⟶ (Φ X ⊗ L_{T,n})[2]`, to be compared on pure tensors
(through a realization representative resolution of `ν^* X` for `m`). The kernel checks of such
chain-level arguments are much cheaper for a general finite coefficient ring, closed structure and
models than for the tower rings, so the statement should be proved in that generality first.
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
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] {T : Scheme.{u}}

/-- The comparison `C K ≅ M[2]` given by `eK : K ≅ L[2]` and `j : Φ L ≅ M`: the commutation of `C`
with the shift and with the functor `single`. -/
def comparisonShiftSingleIso (K : FiniteCoefficientEtaleDerivedCategory T 𝚲)
    (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    {M : proEtaleRingModules T (proEtaleConstantRing T (SpTowerShriek.R l E n))}
    (j : (finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n)).obj Lsh ≅ M) :
    (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).obj K ≅
      ((DerivedCategory.singleFunctor _ 0).obj M)⟦(2 : ℤ)⟧ :=
  (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n)).mapIso eK ≪≫
    ((finiteCoefficientIntrinsicComparison T
      (SpTowerShriek.R l E n)).mapDerivedCategory.commShiftIso (2 : ℤ)).app _ ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso (((finiteCoefficientIntrinsicComparison T
      (SpTowerShriek.R l E n)).mapDerivedCategorySingleFunctor 0).app Lsh ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso j)


omit [Finite (SpTowerShriek.R l E n)] in
/-- `comparisonShiftSingleIso` is invariant under transporting the sheaf `L` along `τ : L ≅ L'`. -/
theorem comparisonShiftSingleIso_trans_mapIso (K : FiniteCoefficientEtaleDerivedCategory T 𝚲)
    {Lsh Lsh' : Sheaf T.smallEtaleTopology 𝐌ₙ}
    (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧) (τ : Lsh ≅ Lsh')
    {M : proEtaleRingModules T (proEtaleConstantRing T (SpTowerShriek.R l E n))}
    (j : (finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n)).obj Lsh' ≅ M) :
    comparisonShiftSingleIso l E n K Lsh eK
        ((finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n)).mapIso τ ≪≫ j) =
      comparisonShiftSingleIso l E n K Lsh'
        (eK ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctor _ 0).mapIso τ)) j :=
  Functor.mapIso_commShift_mapIso_trans_eq
    (finiteCoefficientIntrinsicDerivedComparison T (SpTowerShriek.R l E n))
    (shiftFunctor _ (2 : ℤ)) (shiftFunctor _ (2 : ℤ)) (DerivedCategory.singleFunctor _ 0)
    (DerivedCategory.singleFunctor _ 0)
    (finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n))
    ((finiteCoefficientIntrinsicComparison T
      (SpTowerShriek.R l E n)).mapDerivedCategory.commShiftIso (2 : ℤ))
    ((finiteCoefficientIntrinsicComparison T
      (SpTowerShriek.R l E n)).mapDerivedCategorySingleFunctor 0) eK τ j

/-- **The twist comparison through the tensor isomorphism of the comparison.** For a flat étale
sheaf `L` with `j : Φ L ≅ L_{T,n}` and `eK : K ≅ L[2]`, the comparison
`ζ : C(K ⊗ N) ≅ C(N)(1)[2]` of `levelTensorTwistComparison` (with the canonical underived
comparison of `j`) is the tensor isomorphism `m(K, N)` of `C` for a normalized identification `a`
of the realized pro-étale tensor product, followed by `comparisonShiftSingleIso ⊗ 1` and the
inverse of the level twist-shift constraint `levelTwistShiftIsoTensor`. -/
theorem levelTensorTwistComparison_hom_app_eq_curriedTensorIso (b : SpTowerShriek.Base l E)
    (hT : IsUnit (l : Γ(T, ⊤))) (cT : Chern l E T)
    (K : FiniteCoefficientEtaleDerivedCategory T 𝚲) (Lsh : Sheaf T.smallEtaleTopology 𝐌ₙ)
    (hL : ObjectProperty.flat Lsh)
    (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    (j : (finiteCoefficientIntrinsicComparison T (SpTowerShriek.R l E n)).obj Lsh ≅
      (SpTowerShriek.ev l E T n).obj (lineModule l E cT))
    {a : _} (ha : RealizationTensorNormalized T (SpTowerShriek.R l E n)
      ((b.calculus T).levelClosed n)
        ((b.calculus T).levelTensorModels n) a)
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
  sorry

end AlgebraicGeometry.ProEtale.SpTowerCalculus
