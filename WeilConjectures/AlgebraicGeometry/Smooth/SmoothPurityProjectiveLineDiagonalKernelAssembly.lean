/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnitEtale
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalEtaleClass
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerClassKernelTowerLevels
public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekLevelExtensionReduction
public import WeilConjectures.AlgebraicGeometry.SpTowerClasses.Class.TowerClassTensorGeometryExistence

/-!
# The diagonal kernel of the projective line on towers through étale diagonal classes

Let `q : P = ℙ¹_S ⟶ S` be the projective line and `W = P ×_S P`. We assemble a diagonal kernel
`κ : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers whose levels are given by étale diagonal classes:
`κ` is the diagonal kernel `towerClassKernel` of the tower class `δ` of
`exists_towerClassData_isProjectiveLineDiagonalClass`, its level `n` is the level diagonal kernel
`levelClassKernel` of `δ` (`ev_map_towerClassKernel_app`), and the latter is given by the étale
diagonal class of `exists_towerClassData_isProjectiveLineDiagonalClass` at level `n`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.isEtaleClassLevelKernel_levelClassKernel`: the level
  diagonal kernel of a tower class `δ` is given by an étale diagonal class whose comparison is
  level `n` of `δ`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_towerDiagonalKernel_etaleClass_projectiveLine`:
  there is a diagonal kernel on towers whose levels are given by étale diagonal classes.
* `SpTowerCalculus.exists_towerDiagonalKernel_forall_etaleClass_projectiveLine`: every level `n`
  kernel realizing the kernel above is given by an étale diagonal class.

## TODO

Prove `isEtaleClassLevelKernel_levelClassKernel`. Missing:
* level `n` formulas for `twistShiftIsoTensor` and for the unitor of `tensorUnitIso` (the level
  closed structure has no fixed unit), and the comparison `C` of the left unitor in coefficient
  coordinates;
* a choice `ζ := twistComparisonOfTensor ζP` and the compatibility `hα` of
  `levelKernelTargetComparison_app_eq_of_positivePullback`, which reduces the étale condition to
  an identity on `W` before the direct image along `a`.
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

/-- **The level diagonal kernel of a tower class is given by an étale diagonal class.** Let
`δ : Δ_* O ⟶ L_W[2]` be a tower class on `W = P ×_S P` and `cl : RΔ_* Λ ⟶ a^* q^* Λ(1)[2]` an
étale diagonal class whose comparison is level `n` of `δ` (`levelTowerClassImage`), followed by
`Λ_W(1)[2] ≅ a^* q^* Λ(1)[2]`. Then the level `n` diagonal kernel `levelClassKernel` of `δ` is
given by `cl`. -/
theorem isEtaleClassLevelKernel_levelClassKernel (n : ℕ) [Finite (SpTowerShriek.R l E n)]
    [NeZero (ringChar 𝚲)] [HasInvertibleExponent 𝚲 S] [HasInvertibleExponent 𝚲 𝐏]
    [HasInvertibleExponent 𝚲 𝐖] [IsNoetherian 𝐖] (b : SpTowerShriek.Base l E)
    (o : SpTowerShriek.Operations l E b)
    (hP : IsUnit (l : Γ(𝐏, ⊤))) (hW : IsUnit (l : Γ(𝐖, ⊤))) {c : Chern l E 𝐏}
    {cW : Chern l E 𝐖} {t : Twisting l E c} {tW : Twisting l E cW}
    {p : LinePullback l E (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
      (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) c cW}
    (v : PositivePullback l E (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
      (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) t tW p)
    (δ : (SpTowerShriek.push l E b (o.geometry (𝐜).selfGraph)).obj (unit 𝐏 (Arings l E 𝐏)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧)
    {LP : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adjP : LP ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adjP.unit]
    {LW : proEtaleDerivedCategory 𝐖 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐖}
    (adjW : LW ⊣ SpTowerShriek.Ev l E 𝐖 n) [IsIso adjW.unit]
    (hPn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))) (hWn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤)))
    (cl : (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj (𝟙_ _) ⟶
      (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)))
    (hcl : Etale.IsProjectiveLineDiagonalClass 𝚲 S (isPullback_projectiveLine S) (𝐜).selfGraph cl)
    (hclδ : (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map cl =
      levelTowerClassImage l E n (o.geometry (𝐜).selfGraph) cW
          (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐏 hPn)
          (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn) δ ≫
        (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
          ((Etale.leftDerivedUpperStarTateTwoIso 𝚲
              (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).inv ≫
            (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).map
              (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).inv)) :
    IsEtaleClassLevelKernel l E S n hP c (levelClassKernel l E 𝐜 b o hP hW v δ n adjP adjW) := by
  sorry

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
  exact isEtaleClassLevelKernel_levelClassKernel l E S n b o hP hW v δ adjP adjW hPn hWn cl hcl
    hclδ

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
