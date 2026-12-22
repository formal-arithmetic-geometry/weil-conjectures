/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnitEtale
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalEtaleClass
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalKernelReduction
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackTate
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerClassKernelTowerLevels
public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekLevelExtensionReduction
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassTensorGeometryExistence
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalKernelWClass
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelTensorCompatible
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelPureModel

/-!
# The diagonal kernel of the projective line on towers through étale diagonal classes

Let `q : P = ℙ¹_S ⟶ S` be the projective line and `W = P ×_S P`. We assemble a diagonal kernel
`κ : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers whose levels are given by étale diagonal classes:
`κ` is the diagonal kernel `towerClassKernel` of the tower class `δ` of
`exists_towerClassData_isProjectiveLineDiagonalClass`, its level `n` is the level diagonal kernel
`levelClassKernel` of `δ` (`ev_map_towerClassKernel_app`), and the latter is given by the étale
diagonal class of `exists_towerClassData_isProjectiveLineDiagonalClass` at level `n`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_towerDiagonalKernel_etaleClass_projectiveLine`:
  there is a diagonal kernel on towers whose levels are given by étale diagonal classes.
* `SpTowerCalculus.exists_towerDiagonalKernel_forall_etaleClass_projectiveLine`: every level `n`
  kernel realizing the kernel above is given by an étale diagonal class.

## TODO

The second conjunct of `exists_towerDiagonalKernel_etaleClass_projectiveLine` is reduced by
`isEtaleClassLevelKernel_levelClassKernel_of_comparison` to an identity on `W`, which is open: for
every étale complex `N` on `W`, `levelClassKernelW` at `C N`, preceded by the commutations of `C`
with `RΔ_*` and `LΔ^*`, is the comparison of the kernel of the étale class `cl` at `N` followed by
the twist comparison `ζW` (`projectiveLinePullbackLevelTensorTwistComparison`). Missing:
* the comparison `C` of the kernel of `cl` with `levelClassKernelW` through the tensor
  isomorphism `m_W` of `C` and an identification `θ : C K ≅ L_{W,n}[2]`;
* the twist comparison `ζW` in terms of `m_W`, `θ` and `levelTwistShiftIsoTensor`.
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

/-- **The diagonal kernel of the projective line on towers, through étale diagonal classes.**
There is a diagonal kernel `κ : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers on `W = P ×_S P` which at
every level `n` is realized by a level `n` diagonal kernel `κn` given by an étale diagonal class
(`IsEtaleClassLevelKernel`). -/
theorem exists_towerDiagonalKernel_etaleClass_projectiveLine (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(𝐏, ⊤))) (c : SpTowerClasses.Chern l E 𝐏) (hc : c.Normalized l E)
    (t : SpTowerClasses.Twisting l E c) :
    ∃ κ : towerKernelSource l E 𝐜 b o q ⟶ towerKernelTarget l E 𝐜 b o q t,
      ∀ n : ℕ, ∃ κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP c n,
        (∀ N, (spDerivedCoefficientEvaluation l E 𝐏 (q.abelian 𝐏) n).map (κ.app N) ≫
            (towerKernelTargetEvaluationIso l E 𝐜 b o q hP t n).hom.app N =
          (towerKernelSourceEvaluationIso l E 𝐜 b o q n).hom.app N ≫ κn.app _) ∧
        letI := b.finite n
        haveI : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
        haveI : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
        haveI : HasInvertibleExponent 𝚲 𝐏 := .of_hom (𝐏 ↘ S)
        IsEtaleClassLevelKernel l E S n hP c κn := by
  obtain ⟨cW, -, -, tW, p, v, hδ⟩ :=
    exists_towerClassData_isProjectiveLineDiagonalClass l E S k b o hP c hc t
  obtain ⟨θ⟩ := nonempty_coefficientPullback l E (o.geometry (𝐜).selfGraph)
  obtain ⟨δ, -, hcl⟩ := hδ θ
  have : IsNoetherian 𝐖 :=
    isNoetherian_of_locallyOfFiniteType
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ 𝐏 ↘ S ≫ S ↘ Spec (.of k))
  have hW : IsUnit (l : Γ(𝐖, ⊤)) := by
    simpa only [map_natCast] using hP.map (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)).appTop.hom
  refine ⟨towerClassKernel l E 𝐜 b o q tW v δ, fun n ↦ ?_⟩
  have := isIso_realizationLevelAdjunction_unit l E b q 𝐏
    (spDerivedCoefficientLevelAdjunction l E 𝐏 (q.abelian 𝐏) n)
  have := isIso_realizationLevelAdjunction_unit l E b q 𝐖
    (spDerivedCoefficientLevelAdjunction l E 𝐖 (q.abelian 𝐖) n)
  let adjP := realizationLevelAdjunction l E b q 𝐏
    (spDerivedCoefficientLevelAdjunction l E 𝐏 (q.abelian 𝐏) n)
  let adjW := realizationLevelAdjunction l E b q 𝐖
    (spDerivedCoefficientLevelAdjunction l E 𝐖 (q.abelian 𝐖) n)
  refine ⟨levelClassKernel l E 𝐜 b o hP hW v δ n adjP adjW,
    fun N ↦ ev_map_towerClassKernel_app l E 𝐜 b o q hP hW tW v δ n adjP adjW N, ?_⟩
  let := b.finite n
  have : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
  have : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
  have : HasInvertibleExponent 𝚲 𝐏 := .of_hom (𝐏 ↘ S)
  have : HasInvertibleExponent 𝚲 𝐖 := .of_hom (𝐖 ↘ Spec (.of k))
  have hPn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤)) := by
    rw [Nat.cast_pow]
    exact hP.pow _
  have hWn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤)) := by
    rw [Nat.cast_pow]
    exact hW.pow _
  obtain ⟨cl, hcl, hclδ⟩ := hcl n hPn hWn
  refine isEtaleClassLevelKernel_levelClassKernel_of_comparison l E S n b o hP hW v δ adjP adjW cl
    hcl _ _ (map_δ_eq_of_projectiveLineLevelTensorTwistComparison l E S n hP c hW v adjP _
      (flat_projectiveLineFiniteEtaleTateLine l E S n hPn)
      (projectiveLineTateLineShiftIso l E S n) (projectiveLineTateLineCoordinateIso l E S n c hPn))
    fun N ↦ ?_
  obtain ⟨aP, haP⟩ := exists_realizationTensorNormalized 𝐏 (SpTowerShriek.R l E n)
    ((b.calculus 𝐏).levelClosed n) ((b.calculus 𝐏).levelTensorModels n)
  obtain ⟨aW, haW⟩ := exists_realizationTensorNormalized 𝐖 (SpTowerShriek.R l E n)
    ((b.calculus 𝐖).levelClosed n) ((b.calculus 𝐖).levelTensorModels n)
  obtain ⟨M₀, hM₀⟩ := SpTowerProjection.exists_levelTensorPullbackIso_unitPureModel l E b
    (o.geometry (𝐜).selfGraph) n
  have H := SpTowerProjection.comparisonCompatible_realizationPullbackSquare
    (SpTowerShriek.R l E n) (𝐜).selfGraph _ _ _ _ _ M₀ hM₀ aW haW aP haP
  have h3 := map_kernelOfClass_app_comp_tensorIso_eq l E S n o cW δ
    (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐏 hPn)
    (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn) cl hclδ adjP adjW aP haP aW H N
  have h4 : (projectiveLinePullbackLevelTensorTwistComparison l E S n c o hW p _
      (flat_projectiveLineFiniteEtaleTateLine l E S n hPn) (projectiveLineTateLineShiftIso l E S n)
      (projectiveLineTateLineCoordinateIso l E S n c hPn)).hom.app N =
      ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) 𝐖
          (curriedIsoOfUncurried aW)).hom.app _).app N ≫
        ((Functor.curry.obj ((b.calculus 𝐖).levelClosed n).tensor).map
          (comparisonTateTwoCoordinateIso l E n 𝐚 (𝐏 ↘ S) cW
            (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn)).hom).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N) ≫
        (levelTwistShiftIsoTensor l E b hW cW n).inv.app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N) := by
    sorry
  rw [levelClassKernelW_app, h4, reassoc_of% h3]

/-- Every level `n` diagonal kernel realizing the diagonal kernel of
`exists_towerDiagonalKernel_etaleClass_projectiveLine` is given by an étale diagonal class. -/
theorem exists_towerDiagonalKernel_forall_etaleClass_projectiveLine (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    (q : Coordinates l E b) [S.Over (Spec (.of k))] [IsSeparated (S ↘ Spec (.of k))]
    [LocallyOfFiniteType (S ↘ Spec (.of k))] [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(𝐏, ⊤))) (c : SpTowerClasses.Chern l E 𝐏) (hc : c.Normalized l E)
    (t : SpTowerClasses.Twisting l E c) :
    ∃ κ : towerKernelSource l E 𝐜 b o q ⟶ towerKernelTarget l E 𝐜 b o q t,
      ∀ (n : ℕ) (κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP c n),
        (∀ N, (spDerivedCoefficientEvaluation l E 𝐏 (q.abelian 𝐏) n).map (κ.app N) ≫
            (towerKernelTargetEvaluationIso l E 𝐜 b o q hP t n).hom.app N =
          (towerKernelSourceEvaluationIso l E 𝐜 b o q n).hom.app N ≫ κn.app _) →
        letI := b.finite n
        haveI : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
        haveI : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
        haveI : HasInvertibleExponent 𝚲 𝐏 := .of_hom (𝐏 ↘ S)
        IsEtaleClassLevelKernel l E S n hP c κn := by
  obtain ⟨κ, hκ⟩ := exists_towerDiagonalKernel_etaleClass_projectiveLine l E S k b o q hP c hc t
  refine ⟨κ, fun n κn hκn ↦ ?_⟩
  obtain ⟨κn', hκn', h⟩ := hκ n
  rwa [levelKernel_eq_of_realizes l E S b o q hP t κ n hκn hκn']

end AlgebraicGeometry.ProEtale.SpTowerCalculus
