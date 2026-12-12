/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityKernelUnitEtaleComparison
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginFiniteTorComparison
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.ProjectiveLineDiagonalClass
public import WeilConjectures.CategoryTheory.Adjunction.LeftAdjointUnitTransfer
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginBaseChangeComparison

/-!
# Level kernel units of the projective line from étale diagonal classes

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projections `a, b : W ⟶ P` and
diagonal `Δ`. Let `κn` be a level `n` diagonal kernel of `P`, and suppose that it is the
comparison `C` from étale to pro-étale constant coefficients of the kernel of an étale diagonal
class `c : Δ_* Λ ⟶ a^* q^* Λ(1)[2]` (`AlgebraicGeometry.Etale.IsProjectiveLineDiagonalClass`):
the two agree through the comparison of the targets `a_*(a^* q^* Λ(1)[2] ⊗ N) ≅ (a_* N)(1)[2]`
given by the projection formula and a comparison of the Tate twists. Then the level `n` kernel
units of `κn` are universal arrows: they are the comparisons of the units of the étale adjunction
`Rq_! ⊣ Lq^*(1)[2]` given by `c`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelKernelTargetComparison`: the comparison
  `C (a_*(a^* q^* Λ(1)[2] ⊗ N)) ⟶ (a_* C N)(1)[2]`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.bijective_levelKernelPreUnit_of_isDiagonalClass`:
  the level `n` kernel unit of a level kernel which is the comparison of the kernel of an étale
  diagonal class is a universal arrow.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_towerDiagonalKernel_etaleClass_projectiveLine`:
  there is a diagonal kernel on towers whose levels are comparisons of kernels of étale diagonal
  classes.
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

open Scheme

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

/-- The fibre product `W = P ×_S P` of the projective line is a fibre square of `q` with
itself. -/
theorem isPullback_projectiveLine :
    IsPullback (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
      (𝐏 ↘ S) (𝐏 ↘ S) :=
  (congrArg (IsPullback (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)) (Category.id_comp _)).mp
      (IsPullback.of_hasPullback _ _)

section Level

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]
  [HasInvertibleExponent 𝚲 S] [HasInvertibleExponent 𝚲 𝐏]
  (hP : IsUnit (l : Γ(𝐏, ⊤))) (ch : SpTowerClasses.Chern l E 𝐏)

set_option hygiene false in
/-- The object `a^* q^* Λ(1)[2]` on `W`. -/
local notation "𝐊" => (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj
  ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))

/-- The comparison `C (a_*(a^* q^* Λ(1)[2] ⊗ N)) ⟶ (a_* C N)(1)[2]` of the targets of an étale
and a level `n` diagonal kernel: the inverse of the projection formula along `a`, the
identification `q^* Λ(1)[2] ≅ Λ(1)[2]`, a comparison `ζ` of the Tate twists and the comparison of
the direct images along `a`. -/
def levelKernelTargetComparison
    (ζ : Etale.twistShift 𝚲 𝐏 1 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏
        (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n) :
    tensorLeft 𝐊 ⋙ (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor ⋙
        finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⟶
      finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ⋙
        levelKernelTarget l E 𝐜 hP ch n :=
  letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
  haveI : IsIso ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeftNatTrans
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))) :=
    haveI : ∀ Y, IsIso (((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeftNatTrans
          ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj
            ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))).app Y) := fun _ ↦ by
      rw [Adjunction.monoidalProjectionLeftNatTrans_app]
      infer_instance
    NatIso.isIso_of_isIso_app _
  Functor.whiskerRight (inv ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeftNatTrans
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))))
      (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)) ≫
    Functor.whiskerRight (Functor.whiskerLeft
      (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor
      ((Etale.derivedTensor 𝐌ₙ 𝐏).map (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).hom ≫
        (Etale.twistShiftOneIsoTensor 𝚲 𝐏).inv))
      (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)) ≫
    Functor.whiskerLeft
      (Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor ζ.hom ≫
    Functor.whiskerRight (finiteCoefficientIntrinsicDerivedComparisonPushforward
      (SpTowerShriek.R l E n) (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) (levelTwistShift l E hP ch n)

/-- Proper base change along `a : W ⟶ P` for the kernel adjunction of the projective line. -/
instance isIso_kernelBaseChange_projectiveLine_snd
    (M : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    IsIso (Adjunction.kernelBaseChange
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐏 ↘ S))
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
      (Etale.leftDerivedUpperStarCompSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ (𝐏 ↘ S)) (isPullback_projectiveLine S).w rfl) M) :=
  Etale.isIso_kernelBaseChange_of_isPullback 𝚲 (isPullback_projectiveLine S) _ _ _ M

/-- Proper base change along `b : W ⟶ P` for the kernel adjunction of the projective line. -/
instance isIso_kernelBaseChange_projectiveLine_fst
    (M : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲) :
    IsIso (Adjunction.kernelBaseChange
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐏 ↘ S))
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
      (Etale.leftDerivedUpperStarCompSquareIso 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) (𝐏 ↘ S)
        (pullback.fst (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ (𝐏 ↘ S)) (isPullback_projectiveLine S).w
          rfl).symm M) := by
  rw [Etale.leftDerivedUpperStarCompSquareIso_symm]
  exact Etale.isIso_kernelBaseChange_of_isPullback 𝚲 (isPullback_projectiveLine S).flip _ _ _ M

/-- A level `n` diagonal kernel `κn` of the projective line is *given by an étale diagonal class*
if there are an étale diagonal class `c : Δ_* Λ ⟶ a^* q^* Λ(1)[2]` with coefficients
`Λ = O_E/ℓ^{n+1}` and a comparison `ζ` of the Tate twists such that, through the commutations of
the comparison `C` with `a_*`, `Δ_*` and `Δ^*`, `κn` at `C N` is the comparison of the kernel of
`c` at `N`, followed by `levelKernelTargetComparison ζ`. -/
def IsEtaleClassLevelKernel (κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP ch n) :
    Prop :=
  ∃ (c : ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor).obj (𝟙_ _) ⟶
      (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)))
    (ζ : Etale.twistShift 𝚲 𝐏 1 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏
        (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n),
    Etale.IsProjectiveLineDiagonalClass 𝚲 S (isPullback_projectiveLine S) (𝐜).selfGraph c ∧
    ∀ N, (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).app ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj
            ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
          ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
            (𝐜).selfGraph).app ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N)) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
          ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
            (𝐜).selfGraph).rightDerivedFunctor.map
            ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              (𝐜).selfGraph).hom.app N)) ≫
        κn.app ((finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).obj N) =
      (finiteCoefficientIntrinsicDerivedComparison _ (SpTowerShriek.R l E n)).map
          ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g _)).rightDerivedFunctor.map
            ((Adjunction.kernelOfClass
              (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) c).app N)) ≫
        (levelKernelTargetComparison l E S n hP ch ζ).app N

end Level

section KernelUnit

/-- **Level kernel units from étale diagonal classes.** Let `κn` be a level `n` diagonal kernel of
the projective line given by an étale diagonal class (`IsEtaleClassLevelKernel`). Then for every
constructible complex `K` of finite Tor dimension on `P` and every such complex `N` on `S`, the
map `β ↦ u_K ≫ G_n β` from `Rq_* K ⟶ N` to `K ⟶ G_n N` is bijective, where `u_K` is the level `n`
kernel pre-unit of `κn` at `K` followed by the inverse of base change. -/
theorem bijective_levelKernelPreUnit_of_isEtaleClassLevelKernel (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) [S.Over (Spec (.of k))]
    [IsSeparated (S ↘ Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))]
    [QuasiCompact (S ↘ Spec (.of k))] (hP : IsUnit (l : Γ(𝐏, ⊤)))
    (ch : SpTowerClasses.Chern l E 𝐏) (n : ℕ)
    (κn : levelKernelSource l E 𝐜 n ⟶ levelKernelTarget l E 𝐜 hP ch n)
    (h : letI := b.finite n
      haveI : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
      haveI : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
      haveI : HasInvertibleExponent 𝚲 𝐏 := .of_hom (𝐏 ↘ S)
      IsEtaleClassLevelKernel l E S n hP ch κn)
    (K : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n))
    (hK : spFiniteConstructibleTor 𝐏 (SpTowerShriek.R l E n) K)
    (N : proEtaleDerivedCategory S (SpTowerShriek.R l E n))
    (hN : spFiniteConstructibleTor S (SpTowerShriek.R l E n) N)
    [IsIso ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj K))] :
    Function.Bijective fun β : (SpTowerShriek.finiteF l E b 𝐜 n).obj K ⟶ N ↦
      levelKernelPreUnit l E 𝐜 b hP ch n κn K ≫
        inv ((eqToHom (congrArg (fun f ↦ levelTwistedPullback l E f hP ch n)
            (Category.id_comp (𝐏 ↘ S)).symm)).app _ ≫
          (levelTwistShift l E hP ch n).map
            ((levelBaseChange l E _ 𝐜 n).app ((levelOpen l E 𝐜 b n).obj K))) ≫
        (levelTwistedPullback l E (𝐏 ↘ S) hP ch n).map β := by
  sorry

end KernelUnit

section Tower

/-- **The diagonal kernel of the projective line on towers, through étale diagonal classes.**
There is a diagonal kernel `κ : a_* Δ_* Δ^* N ⟶ (a_* N)(1)[2]` on towers on `W = P ×_S P` such
that every level `n` diagonal kernel `κn` realizing `κ` at level `n` is given by an étale diagonal
class (`IsEtaleClassLevelKernel`). -/
theorem exists_towerDiagonalKernel_etaleClass_projectiveLine (k : Type u) [Field k]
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
  sorry

end Tower

end AlgebraicGeometry.ProEtale.SpTowerCalculus
