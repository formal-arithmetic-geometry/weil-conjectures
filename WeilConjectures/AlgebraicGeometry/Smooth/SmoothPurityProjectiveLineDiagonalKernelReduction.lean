/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnitEtale
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistComparison
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerClassKernelLevels

/-!
# Reduction of the étale class level kernel to the fibre product

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P` and
diagonal `Δ`. The level `n` diagonal kernel `levelClassKernel` of a tower class `δ` is the direct
image along `a` of the kernel `levelClassKernelW` on `W`, followed by the inverse of the level
twist-push mate. We show that it is given by an étale diagonal class `cl`
(`IsEtaleClassLevelKernel`) as soon as, on `W`, `levelClassKernelW` at `C N` is the comparison of
the kernel of `cl` at `N` followed by a comparison `ζW` of the twists: the target comparison is
then computed by `levelKernelTargetComparison_app_eq_of_positivePullback`, and the identity on `W`
is pushed along `a_*` through the naturality of the comparison of the direct images.

## Main statements

* `CategoryTheory.NatTrans.app_comp_map_comp_map_comp_eq_of_eq`: the abstract diagram chase.
* `SpTowerCalculus.isEtaleClassLevelKernel_levelClassKernel_of_comparison`: the level kernel
  `levelClassKernel` is given by an étale diagonal class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace CategoryTheory.NatTrans

variable {𝒜 ℬ 𝒜' ℬ' : Type*} [Category* 𝒜] [Category* ℬ] [Category* 𝒜'] [Category* ℬ']

/-- Pushing an identity along a functor compared with another one. Let
`π : F ⋙ G ⟶ H ⋙ F'` and suppose `x ≫ y ≫ z = H k ≫ w` in the target of `H`. If `κ = F' z ≫ t`
and `τ = π_B ≫ F' w ≫ t`, then `π_A ≫ F' x ≫ F' y ≫ κ = G (F k) ≫ τ`. -/
lemma app_comp_map_comp_map_comp_eq_of_eq {F : 𝒜 ⥤ ℬ} {G : ℬ ⥤ ℬ'} {H : 𝒜 ⥤ 𝒜'}
    {F' : 𝒜' ⥤ ℬ'} (π : F ⋙ G ⟶ H ⋙ F') {A B : 𝒜} (k : A ⟶ B) {X Z T : 𝒜'} {U : ℬ'}
    (x : H.obj A ⟶ X) (y : X ⟶ Z) (z : Z ⟶ T) (w : H.obj B ⟶ T) (t : F'.obj T ⟶ U)
    (κ : F'.obj Z ⟶ U) (τ : G.obj (F.obj B) ⟶ U) (h : x ≫ y ≫ z = H.map k ≫ w)
    (hκ : κ = F'.map z ≫ t) (hτ : τ = π.app B ≫ F'.map w ≫ t) :
    π.app A ≫ F'.map x ≫ F'.map y ≫ κ = G.map (F.map k) ≫ τ := by
  have hπ := π.naturality k
  dsimp at hπ
  rw [hκ, hτ, reassoc_of% hπ, ← F'.map_comp_assoc (H.map k), ← h]
  simp

end CategoryTheory.NatTrans

-- As in `SmoothPurityProjectiveLineDiagonalUnitEtale`.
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

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]
  [HasInvertibleExponent 𝚲 S] [HasInvertibleExponent 𝚲 𝐏]

set_option hygiene false in
/-- The object `q^* Λ(1)[2]` on `P`. -/
local notation "𝐍" => (L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)

set_option hygiene false in
/-- The object `a^* q^* Λ(1)[2]` on `W`. -/
local notation "𝐊" => (L(Etale.upperStar 𝐌ₙ 𝐚)).obj 𝐍

/-- **The level kernel of a tower class is given by an étale diagonal class.** Let `cl` be an
étale diagonal class of the projective line, and `ζP`, `ζW` comparisons of the tensor products
with `q^* Λ(1)[2]` and `a^* q^* Λ(1)[2]` with the level twists, compatible with the level
twist-pullback comparison of `v` (`hα`). If, on `W`, the kernel `levelClassKernelW` of `δ` at `C N`
is the comparison of the kernel of `cl` at `N` followed by `ζW`, then the level kernel
`levelClassKernel` of `δ` is given by the étale diagonal class `cl`. -/
theorem isEtaleClassLevelKernel_levelClassKernel_of_comparison
    (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b) [IsNoetherian 𝐖]
    (hP : IsUnit (l : Γ(𝐏, ⊤))) (hW : IsUnit (l : Γ(𝐖, ⊤))) {ch : Chern l E 𝐏}
    {cW : Chern l E 𝐖} {t : Twisting l E ch} {tW : Twisting l E cW}
    {p : LinePullback l E 𝐚 (o.geometry 𝐚) ch cW}
    (v : PositivePullback l E 𝐚 (o.geometry 𝐚) t tW p)
    (δ : (SpTowerShriek.push l E b (o.geometry (𝐜).selfGraph)).obj (unit 𝐏 (Arings l E 𝐏)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧)
    {LP : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adjP : LP ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adjP.unit]
    {LW : proEtaleDerivedCategory 𝐖 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐖}
    (adjW : LW ⊣ SpTowerShriek.Ev l E 𝐖 n) [IsIso adjW.unit]
    (cl : ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor).obj (𝟙_ _) ⟶ 𝐊)
    (hcl : Etale.IsProjectiveLineDiagonalClass 𝚲 S (isPullback_projectiveLine S) (𝐜).selfGraph cl)
    (ζP : tensorLeft 𝐍 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hP ch n)
    (ζW : tensorLeft 𝐊 ⋙ finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ≅
      finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n) ⋙
        levelTwistShift l E hW cW n)
    (hα :
      letI := Etale.leftDerivedUpperStarBraidedModuleCat 𝚲 𝐚
      ∀ X : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲,
        (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
            (Functor.OplaxMonoidal.δ (L(Etale.upperStar 𝐌ₙ 𝐚)) 𝐍 X) =
          (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
              𝐚).hom.app (𝐍 ⊗ X) ≫
            (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) 𝐚).map (ζP.hom.app X) ≫
            (levelTwistShiftPullback l E v hP hW n adjP).app
              ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj X) ≫
            (levelTwistShift l E hW cW n).map
              ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
                𝐚).inv.app X) ≫
            ζW.inv.app ((L(Etale.upperStar 𝐌ₙ 𝐚)).obj X))
    (h : ∀ N : FiniteCoefficientEtaleDerivedCategory 𝐖 𝚲,
      (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (𝐜).selfGraph).app ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (𝐜).selfGraph).rightDerivedFunctor.map
          ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
            (𝐜).selfGraph).hom.app N) ≫
        (levelClassKernelW l E 𝐜 b o hW δ n adjP adjW).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N) =
      (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
          ((Adjunction.kernelOfClass
            (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) cl).app N) ≫
        ζW.hom.app N) :
    IsEtaleClassLevelKernel l E S n hP ch (levelClassKernel l E 𝐜 b o hP hW v δ n adjP adjW) := by
  refine ⟨cl, twistComparisonOfTensor l E S n hP ch ζP, hcl, fun N ↦ ?_⟩
  have := isIso_levelTwistPushMate l E o v hP hW n adjP adjW
  have hτ := levelKernelTargetComparison_app_eq_of_positivePullback l E S n hP ch hW v adjP ζP ζW
    hα N
  have hκ := levelClassKernel_app l E 𝐜 b o hP hW v δ n adjP adjW
    ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N)
  rw [NatIso.isIso_inv_app] at hκ
  exact NatTrans.app_comp_map_comp_map_comp_eq_of_eq _ _ _ _ _ _ _ _ _ (h N) hκ hτ

end AlgebraicGeometry.ProEtale.SpTowerCalculus
