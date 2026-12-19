/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnitEtale
public import WeilConjectures.CategoryTheory.Adjunction.MonoidalProjectionTransport
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistPushLevels
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitShift
public import WeilConjectures.CategoryTheory.Shift.AdjunctionMateCommShift
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginLineTensorComparison

/-!
# The target comparison of a level diagonal kernel through a twist-pullback comparison

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P`, and
`K = a^* q^* Λ(1)[2]`. The comparison `levelKernelTargetComparison ζ` of the targets of an étale
and a level `n` diagonal kernel depends on a comparison `ζ` of the étale twist `(1)[2]` on `P`
with the level twist `levelTwistShift`. We build such a `ζ` from any comparison `ζP` of the
tensor product with `q^* Λ(1)[2]` with the level twist (`twistComparisonOfTensor`), for instance
the concrete one given by a lisse line (`tensorTwistComparison`), and show that then
`levelKernelTargetComparison ζ` is the comparison of the direct images along `a`, followed by
a comparison `ζW` of the tensor product with `K` on `W` with a level twist `H'` and by the inverse
of the mate of a level twist-pullback comparison `α : levelTwistShift ⋙ La^* ⟶ La^* ⋙ H'`,
provided `α` corresponds to the monoidal structure of the étale `La^*` through `ζP` and `ζW`
(`levelKernelTargetComparison_app_eq_of_comparison`).

For a pullback `v` of the twistings of towers along `a`, the level comparison
`levelTwistShiftPullback v` (`levelPositivePullbackIso` followed by the commutation of `La^*`
with the shift) has as mate the level twist-push mate `levelTwistPushMate v`, shifted by two, up to
the commutation of `Ra_*` with the shift. Hence `levelKernelTargetComparison ζ` is the comparison
of the direct images, `ζW`, the commutation of `Ra_*` with the shift and the inverse of
`levelTwistPushMate v` shifted by two (`levelKernelTargetComparison_app_eq_of_positivePullback`),
which is the level form of the last step of `towerClassKernelD` (`ev_map_twistPushIso_hom_app`).
The remaining hypothesis is the compatibility of `levelTwistShiftPullback v` with the monoidal
structure of the étale `La^*` through `ζP` and `ζW`.

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistShiftIsoTensorPullback`: the identification
  `M(1)[2] ≅ q^* Λ(1)[2] ⊗ M` on `P`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.twistComparisonOfTensor`: the comparison `ζ` of the
  twists given by a comparison of the tensor product with `q^* Λ(1)[2]`.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.tensorTwistComparison`: a comparison of the tensor
  product with `q^* Λ(1)[2]` with the level twist, from a lisse line.
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTwistShiftPullback`: the level comparison of
  the twists followed by the shift with the derived pullback.

## Main statements

* `SpTowerCalculus.levelKernelTargetComparison_twistComparisonOfTensor_app`
* `SpTowerCalculus.levelKernelTargetComparison_app_eq_of_comparison`
* `SpTowerCalculus.mateEquiv_levelTwistShiftPullback_app`
* `SpTowerCalculus.levelKernelTargetComparison_app_eq_of_positivePullback`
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

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]
  [HasInvertibleExponent 𝚲 S] [HasInvertibleExponent 𝚲 𝐏]
  (hP : IsUnit (l : Γ(𝐏, ⊤))) (ch : SpTowerClasses.Chern l E 𝐏)

set_option hygiene false in
/-- The object `q^* Λ(1)[2]` on `P`. -/
local notation "𝐍" => (L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)

/-- The identification `M(1)[2] ≅ q^* Λ(1)[2] ⊗ M` on the projective line: the identification
`M(1)[2] ≅ Λ(1)[2] ⊗ M` and the identification `q^* Λ(1)[2] ≅ Λ(1)[2]`. -/
def twistShiftIsoTensorPullback : Etale.twistShift 𝚲 𝐏 1 ≅ tensorLeft 𝐍 :=
  Etale.twistShiftOneIsoTensor 𝚲 𝐏 ≪≫
    (Etale.derivedTensor 𝐌ₙ 𝐏).mapIso (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).symm

/-- The comparison `ζ : C(M(1)[2]) ≅ C(M)(1)[2]` of the étale and level `n` twists on the
projective line given by a comparison `ζP : C(q^* Λ(1)[2] ⊗ M) ≅ C(M)(1)[2]` of the tensor
product with `q^* Λ(1)[2]`. -/
def twistComparisonOfTensor
    (ζP : tensorLeft 𝐍 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n) :
    Etale.twistShift 𝚲 𝐏 1 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏
        (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n :=
  Functor.isoWhiskerRight (twistShiftIsoTensorPullback l E S n) _ ≪≫ ζP

/-- A concrete comparison `ζP : C(q^* Λ(1)[2] ⊗ M) ≅ C(M)(1)[2]` of the tensor product with
`q^* Λ(1)[2]` with the level twist, given an identification `eN : q^* Λ(1)[2] ≅ L[2]` with a lisse
sheaf `L` of rank one and an identification `eL` of the comparison of `L` with the level `n` Tate
line: the braiding, the commutation of the tensor product and of `C` with the shift, and the
comparison `finiteCoefficientIntrinsicDerivedComparisonTensorIso` of the tensor products with
`L`. -/
def tensorTwistComparison
    (Lsh : Sheaf 𝐏.smallEtaleTopology 𝐌ₙ) (hL : Scheme.IsLisseRankOneSheaf Lsh)
    (eN : 𝐍 ≅ ((DerivedCategory.singleFunctor _ 0).obj Lsh)⟦(2 : ℤ)⟧)
    (eL : (finiteCoefficientIntrinsicComparison 𝐏 (SpTowerShriek.R l E n)).obj Lsh ≅
      (SpTowerShriek.ev l E 𝐏 n).obj (SpTowerClasses.lineModule l E ch)) :
    tensorLeft 𝐍 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n :=
  letI := (SpTowerClasses.levelTwist_exact l E hP ch n).1
  letI := (SpTowerClasses.levelTwist_exact l E hP ch n).2.1
  letI := (SpTowerClasses.levelTwist_exact l E hP ch n).2.2
  Functor.isoWhiskerRight ((Etale.derivedTensor 𝐌ₙ 𝐏).mapIso eN ≪≫
      (Etale.derivedTensorRightIsoObj 𝚲 𝐏 _).symm ≪≫
      Etale.derivedTensorRightShiftIso 𝐌ₙ _ (2 : ℤ)) _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _
      ((finiteCoefficientIntrinsicComparison 𝐏
        (SpTowerShriek.R l E n)).mapDerivedCategory.commShiftIso (2 : ℤ)) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (finiteCoefficientIntrinsicDerivedComparisonTensorIso 𝐏
      (SpTowerShriek.R l E n) Lsh hL _ eL) _ ≪≫
    Functor.associator _ _ _

/-- `levelKernelTargetComparison` of `twistComparisonOfTensor ζP` is the comparison of the
inverse of the projection formula along `a`, followed by `ζP` and the comparison of the direct
images along `a`. -/
theorem levelKernelTargetComparison_twistComparisonOfTensor_app
    (ζP : tensorLeft 𝐍 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n)
    (Y : FiniteCoefficientEtaleDerivedCategory 𝐖 𝚲) :
    letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    (levelKernelTargetComparison l E S n hP ch
        (twistComparisonOfTensor l E S n hP ch ζP)).app Y =
      (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).map
        (inv ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
            (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft 𝐍 Y)) ≫
      ζP.hom.app
        ((Etale.lowerStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.obj Y) ≫
      (levelTwistShift l E hP ch n).map
        ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).app Y) := by
  have hτ := levelKernelTargetComparison_app l E S n hP ch
    (twistComparisonOfTensor l E S n hP ch ζP) Y
  have h := Functor.map_comp_inv_app_comp_isoWhiskerRight_trans_hom_app
    (twistShiftIsoTensorPullback l E S n) ζP
    (letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
     inv ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft 𝐍 Y))
    ((levelTwistShift l E hP ch n).map
      ((finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).app Y))
  exact hτ.trans (by transport_exact h)
set_option hygiene false in
/-- The object `a^* q^* Λ(1)[2]` on `W`. -/
local notation "𝐊" => (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj 𝐍

/-- **The target comparison through a twist-pullback comparison.** Let `ζP` compare the tensor
product with `q^* Λ(1)[2]` on `P` with the level twist `levelTwistShift`, `ζW` compare the tensor
product with `K = a^* q^* Λ(1)[2]` on `W` with a level twist `H'`, and let
`α : levelTwistShift ⋙ La^* ⟶ La^* ⋙ H'` correspond, through `ζP`, `ζW` and the commutation of
the comparison `C` with `La^*`, to the monoidal structure `a^*(q^* Λ(1)[2] ⊗ M) ≅ K ⊗ a^* M` of
the étale `La^*`. Then `levelKernelTargetComparison (twistComparisonOfTensor ζP)` at `Y` is the
comparison of the direct images along `a`, followed by `ζW` and by the inverse of the mate
`(Ra_* N)(1)[2] ⟶ Ra_* H' N` of `α`. -/
theorem levelKernelTargetComparison_app_eq_of_comparison
    (ζP : tensorLeft 𝐍 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n)
    {H' : proEtaleDerivedCategory 𝐖 (SpTowerShriek.R l E n) ⥤
      proEtaleDerivedCategory 𝐖 (SpTowerShriek.R l E n)}
    (ζW : tensorLeft 𝐊 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ⋙ H')
    (α : levelTwistShift l E hP ch n ⋙ proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) ⟶
      proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)) ⋙ H')
    (hα :
      letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
      ∀ X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲,
        (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
            (Functor.OplaxMonoidal.δ (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))))
              𝐍 X) =
          (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).hom.app (𝐍 ⊗ X) ≫
            (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
              (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).map (ζP.hom.app X) ≫
            α.app ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj X) ≫
            H'.map ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).inv.app X) ≫
            ζW.inv.app ((L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj X))
    (Y : FiniteCoefficientEtaleDerivedCategory 𝐖 𝚲)
    [IsIso ((mateEquiv
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).mapDerivedCategoryRightDerivedAdjunction
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).mapDerivedCategoryRightDerivedAdjunction α).app
      ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj Y))] :
    (levelKernelTargetComparison l E S n hP ch
        (twistComparisonOfTensor l E S n hP ch ζP)).app Y =
      (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).app (𝐊 ⊗ Y) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.map (ζW.hom.app Y) ≫
        inv ((mateEquiv
          (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
            (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).mapDerivedCategoryRightDerivedAdjunction
          (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
            (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).mapDerivedCategoryRightDerivedAdjunction α).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj Y)) := by
  have hτ := levelKernelTargetComparison_twistComparisonOfTensor_app l E S n hP ch ζP Y
  have : IsIso
      (letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
       (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).monoidalProjectionLeft 𝐍 Y) := by
    let := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    infer_instance
  have h :=
    letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
    Adjunction.map_inv_monoidalProjectionLeft_comp_eq
      (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).mapDerivedCategoryRightDerivedAdjunction
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) ζP ζW α hα Y
  exact hτ.trans (by transport_exact h)
section Shift

open SpTowerClasses

variable {b : SpTowerShriek.Base l E} {X Y : Scheme.{u}} {f : X ⟶ Y}
  {g : SpTowerShriek.Geometry l E b f} {cY : Chern l E Y} {cX : Chern l E X}
  {tY : Twisting l E cY} {tX : Twisting l E cX} {p : LinePullback l E f g cY cX}

/-- The level `n` comparison `Lf^*(M(1)[2]) ≅ (Lf^* M)(1)[2]` of the twists followed by the shift
by two with the derived pullback: `levelPositivePullbackIso` composed with the commutation of
`Lf^*` with the shift. -/
def levelTwistShiftPullback (v : PositivePullback l E f g tY tX p)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E Y}
    (adj : L ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj.unit] :
    TwoSquare (levelTwistShift l E hY cY n)
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f)
      (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f)
      (levelTwistShift l E hX cX n) :=
  letI := (levelTwist_exact l E hY cY n).1
  letI := (levelTwist_exact l E hY cY n).2.1
  letI := (levelTwist_exact l E hY cY n).2.2
  letI := (levelTwist_exact l E hX cX n).1
  letI := (levelTwist_exact l E hX cX n).2.1
  letI := (levelTwist_exact l E hX cX n).2.2
  TwoSquare.hComp (levelPositivePullbackIso l E v hY hX n adj).hom
    ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).commShiftIso (2 : ℤ)).hom

/-- The mate of `levelTwistShiftPullback` is the level mate `levelTwistPushMate`, shifted by two,
followed by the commutation of `Rf_*` with the shift. -/
theorem mateEquiv_levelTwistShiftPullback_app (v : PositivePullback l E f g tY tX p)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hX : IsUnit (l : Γ(X, ⊤))) (n : ℕ)
    {L : proEtaleDerivedCategory Y (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E Y}
    (adj : L ⊣ SpTowerShriek.Ev l E Y n) [IsIso adj.unit]
    (N : proEtaleDerivedCategory X (SpTowerShriek.R l E n)) :
    letI := (levelTwist_exact l E hY cY n).1
    letI := (levelTwist_exact l E hY cY n).2.1
    letI := (levelTwist_exact l E hY cY n).2.2
    letI := (levelTwist_exact l E hX cX n).1
    letI := (levelTwist_exact l E hX cX n).2.1
    letI := (levelTwist_exact l E hX cX n).2.2
    (mateEquiv
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
        f).mapDerivedCategoryRightDerivedAdjunction
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
        f).mapDerivedCategoryRightDerivedAdjunction
      (levelTwistShiftPullback l E v hY hX n adj)).app N =
      ((levelTwistPushMate l E v hY hX n adj).app N)⟦(2 : ℤ)⟧' ≫
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          f).rightDerivedFunctor.commShiftIso
          (2 : ℤ)).inv.app ((levelTwist l E cX n).mapDerivedCategory.obj N) := by
  have h := NatTrans.congr_app (mateEquiv_vcomp
    (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
      f).mapDerivedCategoryRightDerivedAdjunction
    (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
      f).mapDerivedCategoryRightDerivedAdjunction
    (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
      f).mapDerivedCategoryRightDerivedAdjunction
    (levelPositivePullbackIso l E v hY hX n adj).hom
    ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) f).commShiftIso (2 : ℤ)).hom) N
  rw [Adjunction.mateEquiv_commShiftIso_hom] at h
  simp only [TwoSquare.vComp_app] at h
  exact h

end Shift
section ProjectiveLine

open SpTowerClasses


/-- **The target comparison through the level twist-push mate.** Let `v` be a pullback along
`a : W ⟶ P` of twistings `t` on `P` and `tW` on `W`, `ζP` a comparison of the tensor product with
`q^* Λ(1)[2]` on `P` with the level twist, and `ζW` a comparison of the tensor product with
`K = a^* q^* Λ(1)[2]` on `W` with the level twist of `W`. If the level comparison
`levelTwistShiftPullback v` of the twists with `La^*` corresponds through `ζP` and `ζW` to the
monoidal structure `a^*(q^* Λ(1)[2] ⊗ M) ≅ K ⊗ a^* M` of the étale `La^*`, then
`levelKernelTargetComparison (twistComparisonOfTensor ζP)` at `Y` is the comparison of the direct
images along `a`, followed by `ζW`, the commutation of `Ra_*` with the shift and the inverse of
the level mate `levelTwistPushMate v`, shifted by two. -/
theorem levelKernelTargetComparison_app_eq_of_positivePullback
    {b : SpTowerShriek.Base l E} {o : SpTowerShriek.Operations l E b}
    {cW : Chern l E 𝐖} (hW : IsUnit (l : Γ(𝐖, ⊤))) {t : Twisting l E ch} {tW : Twisting l E cW}
    {p : LinePullback l E (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
      (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) ch cW}
    (v : PositivePullback l E (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
      (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) t tW p)
    {L : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adj : L ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adj.unit]
    (ζP : tensorLeft 𝐍 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n)
    (ζW : tensorLeft 𝐊 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hW cW n)
    (hα :
      letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
      ∀ X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲,
        (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
            (Functor.OplaxMonoidal.δ (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))))
              𝐍 X) =
          (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).hom.app (𝐍 ⊗ X) ≫
            (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n)
              (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).map (ζP.hom.app X) ≫
            (levelTwistShiftPullback l E v hP hW n adj).app
              ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj X) ≫
            (levelTwistShift l E hW cW n).map
              ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
                (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).inv.app X) ≫
            ζW.inv.app ((L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj X))
    (Y : FiniteCoefficientEtaleDerivedCategory 𝐖 𝚲)
    [IsIso ((levelTwistPushMate l E v hP hW n adj).app
      ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj Y))] :
    letI := (levelTwist_exact l E hW cW n).1
    letI := (levelTwist_exact l E hW cW n).2.1
    letI := (levelTwist_exact l E hW cW n).2.2
    (levelKernelTargetComparison l E S n hP ch
        (twistComparisonOfTensor l E S n hP ch ζP)).app Y =
      (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).app (𝐊 ⊗ Y) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.map (ζW.hom.app Y) ≫
        ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.commShiftIso (2 : ℤ)).hom.app
          ((levelTwist l E cW n).mapDerivedCategory.obj
            ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj Y)) ≫
        (inv ((levelTwistPushMate l E v hP hW n adj).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐖
            (SpTowerShriek.R l E n)).obj Y)))⟦(2 : ℤ)⟧' := by
  have hm := mateEquiv_levelTwistShiftPullback_app l E v hP hW n adj
    ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj Y)
  have : IsIso ((mateEquiv
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).mapDerivedCategoryRightDerivedAdjunction
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
        (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).mapDerivedCategoryRightDerivedAdjunction
      (levelTwistShiftPullback l E v hP hW n adj)).app
      ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj Y)) := by
    rw [hm]
    infer_instance
  have h := levelKernelTargetComparison_app_eq_of_comparison l E S n hP ch ζP ζW
    (levelTwistShiftPullback l E v hP hW n adj) hα Y
  have h' := eq_comp_comp_hom_comp_map_inv_of_eq (shiftFunctor _ (2 : ℤ))
    (a := (levelTwistPushMate l E v hP hW n adj).app
      ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj Y))
    (c := ((proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).rightDerivedFunctor.commShiftIso (2 : ℤ)).app _)
    h (by transport_exact hm)
  transport_exact h'

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
