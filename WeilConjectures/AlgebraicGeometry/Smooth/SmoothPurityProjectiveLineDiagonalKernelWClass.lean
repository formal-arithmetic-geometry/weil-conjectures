/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalKernelWTheta
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginUnitorComparison
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapKernelClass
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMateUnitor

/-!
# The comparison of the kernel of an étale diagonal class on the fibre product

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P` and
diagonal `Δ`, `Λ = O_E/ℓ^{n+1}` and `C` the comparison from étale to pro-étale constant
coefficients. Let `cl : RΔ_* Λ ⟶ K = a^* q^* Λ(1)[2]` be an étale diagonal class whose comparison
is level `n` of a tower class `δ`. Through the tensor isomorphism `m_W` of `C` and the
identification `θ : C K ≅ L_{W,n}[2]` (`comparisonTateTwoCoordinateIso`), `C` carries the kernel
`RΔ_* LΔ^* N ⟶ K ⊗ N` of `cl` to the level kernel
`RΔ_* LΔ^* M ≅ RΔ_*(O_n ⊗ LΔ^* M) ≅ RΔ_* O_n ⊗ M ⟶ L_{W,n}[2] ⊗ M` of `δ` at `M = C N`, up to
the commutations of `C` with `RΔ_*` and `LΔ^*`. The level kernel `levelClassKernelW δ` is this
map followed by the inverse level twist-shift constraint (`levelClassKernelW_app`).

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.map_kernelOfClass_app_comp_tensorIso_eq`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.levelClassKernelW_app`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- As in `SmoothPurityProjectiveLineDiagonalUnitEtale`.
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] AlgebraicGeometry.Etale.leftDerivedUpperStarMonoidal
  _root_.DerivedCategory.braidedCategory'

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

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]

omit [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)] in
/-- The components of the level kernel `levelClassKernelW δ`: at `M`, it is
`RΔ_* LΔ^* M ≅ RΔ_*(O_n ⊗ LΔ^* M) ≅ RΔ_* O_n ⊗ M ⟶ L_{W,n}[2] ⊗ M`, followed by the inverse level
twist-shift constraint. -/
theorem levelClassKernelW_app [IsNoetherian 𝐖] {b : SpTowerShriek.Base l E}
    (o : SpTowerShriek.Operations l E b) (hW : IsUnit (l : Γ(𝐖, ⊤))) {cW : Chern l E 𝐖}
    (δ : (SpTowerShriek.push l E b (o.geometry (𝐜).selfGraph)).obj (unit 𝐏 (Arings l E 𝐏)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧)
    {LP : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adjP : LP ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adjP.unit]
    {LW : proEtaleDerivedCategory 𝐖 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐖}
    (adjW : LW ⊣ SpTowerShriek.Ev l E 𝐖 n) [IsIso adjW.unit]
    (M : proEtaleDerivedCategory 𝐖 (SpTowerShriek.R l E n)) :
    letI := (levelTwist_exact l E hW cW n).1
    letI := (levelTwist_exact l E hW cW n).2.1
    letI := (levelTwist_exact l E hW cW n).2.2
    haveI := SpTowerProjection.isIso_levelProjectionNatTrans_ev l E b (o.geometry (𝐜).selfGraph) n
      adjW (unit 𝐏 (Arings l E 𝐏))
    (levelClassKernelW l E 𝐜 b o hW δ n adjP adjW).app M =
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (𝐜).selfGraph).rightDerivedFunctor.map
        ((levelTensorUnitIso l E b 𝐏 n adjP).inv.app
          ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝐜).selfGraph).obj M)) ≫
      inv ((SpTowerProjection.levelProjectionNatTrans l E b (o.geometry (𝐜).selfGraph) n
        ((SpTowerShriek.Ev l E 𝐏 n).obj (unit 𝐏 (Arings l E 𝐏)))).app M) ≫
      ((Functor.curry.obj ((b.calculus 𝐖).levelClosed n).tensor).map
        (levelClassImage l E 𝐜 b o δ n)).app M ≫
      (levelTwistShiftIsoTensor l E b hW cW n).inv.app M := by
  simp only [levelClassKernelW, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, NatIso.isIso_inv_app]

/-- **The comparison of the kernel of an étale diagonal class.** Let `cl : RΔ_* Λ ⟶ K` be an
étale diagonal class whose comparison is level `n` of a tower class `δ` through coefficient
coordinates, `a_P` a normalized identification of the realized pro-étale tensor product on `P`
and `a_W` one on `W`, compatible with the level tensor/pullback comparison along `Δ` (`H`). Then
the comparison of the kernel `RΔ_* LΔ^* N ⟶ K ⊗ N` of `cl`, followed by the tensor isomorphism
`m_W` of `C` and `θ ⊗ 1`, is the level kernel
`RΔ_* LΔ^* M ≅ RΔ_*(O_n ⊗ LΔ^* M) ≅ RΔ_* O_n ⊗ M ⟶ L_{W,n}[2] ⊗ M` of `δ` at `M = C N`, preceded
by the commutations of `C` with `RΔ_*` and `LΔ^*`. -/
theorem map_kernelOfClass_app_comp_tensorIso_eq [HasInvertibleExponent 𝚲 S]
    [HasInvertibleExponent 𝚲 𝐏] [HasInvertibleExponent 𝚲 𝐖] [IsNoetherian 𝐖]
    {b : SpTowerShriek.Base l E} (o : SpTowerShriek.Operations l E b)
    (cW : Chern l E 𝐖)
    (δ : (SpTowerShriek.push l E b (o.geometry (𝐜).selfGraph)).obj (unit 𝐏 (Arings l E 𝐏)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧)
    {hP : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))} (ccP : SpTowerP1.CoefficientCoordinates l E n 𝐏 hP)
    {hWn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤))}
    (ccW : SpTowerP1.CoefficientCoordinates l E n 𝐖 hWn)
    (cl : (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj (𝟙_ _) ⟶
      (L(Etale.upperStar 𝐌ₙ 𝐚)).obj
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)))
    (hcl : (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map cl =
      levelTowerClassImage l E n (o.geometry (𝐜).selfGraph) cW ccP ccW δ ≫
        (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
          ((Etale.leftDerivedUpperStarTateTwoIso 𝚲 𝐚).inv ≫
            (L(Etale.upperStar 𝐌ₙ 𝐚)).map (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).inv))
    {LP : proEtaleDerivedCategory 𝐏 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐏}
    (adjP : LP ⊣ SpTowerShriek.Ev l E 𝐏 n) [IsIso adjP.unit]
    {LW : proEtaleDerivedCategory 𝐖 (SpTowerShriek.R l E n) ⥤ SpTowerShriek.D l E 𝐖}
    (adjW : LW ⊣ SpTowerShriek.Ev l E 𝐖 n) [IsIso adjW.unit]
    (aP : Functor.uncurry.obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} 𝚲) 𝐏) ⋙
        (sfIntrinsicModuleEquivalence 𝐏 (SpTowerShriek.R l E n)).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence 𝐏 (SpTowerShriek.R l E n)).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence 𝐏 (SpTowerShriek.R l E n)).functor.mapDerivedCategory) ⋙
          ((b.calculus 𝐏).levelClosed n).tensor)
    (haP : RealizationTensorNormalized 𝐏 (SpTowerShriek.R l E n) ((b.calculus 𝐏).levelClosed n)
        ((b.calculus 𝐏).levelTensorModels n) aP)
    (aW : Functor.uncurry.obj
          (ProEtale.derivedTensor (ModuleCat.{u + 1} 𝚲) 𝐖) ⋙
        (sfIntrinsicModuleEquivalence 𝐖 (SpTowerShriek.R l E n)).functor.mapDerivedCategory ≅
      ((sfIntrinsicModuleEquivalence 𝐖 (SpTowerShriek.R l E n)).functor.mapDerivedCategory.prod
        (sfIntrinsicModuleEquivalence 𝐖 (SpTowerShriek.R l E n)).functor.mapDerivedCategory) ⋙
          ((b.calculus 𝐖).levelClosed n).tensor)
    (H : Adjunction.ComparisonCompatible
      (SpTowerProjection.realizationPullbackSquare (SpTowerShriek.R l E n) (𝐜).selfGraph)
      (ProEtale.leftDerivedUpperStarTensorComparison 𝐌ₙ (𝐜).selfGraph)
      (Functor.curriedComparison
        (SpTowerProjection.levelTensorPullbackIso l E b (o.geometry (𝐜).selfGraph) n).hom)
      (curriedIsoOfUncurried aP) (curriedIsoOfUncurried aW))
    [hproj : ∀ Y, IsIso ((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (𝐜).selfGraph).monoidalProjection (𝟙_ _) Y)]
    (N : FiniteCoefficientEtaleDerivedCategory 𝐖 𝚲) :
    haveI := SpTowerProjection.isIso_levelProjectionNatTrans_ev l E b (o.geometry (𝐜).selfGraph) n
      adjW (unit 𝐏 (Arings l E 𝐏))
    (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
        ((Adjunction.kernelOfClass
          (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) cl).app N) ≫
      ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) 𝐖
          (curriedIsoOfUncurried aW)).hom.app _).app N ≫
      ((Functor.curry.obj ((b.calculus 𝐖).levelClosed n).tensor).map
        (comparisonTateTwoCoordinateIso l E n 𝐚 (𝐏 ↘ S) cW ccW).hom).app
        ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N) =
    (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
        (𝐜).selfGraph).app ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
        (𝐜).selfGraph).rightDerivedFunctor.map
        ((finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
          (𝐜).selfGraph).hom.app N) ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (𝐜).selfGraph).rightDerivedFunctor.map
        ((levelTensorUnitIso l E b 𝐏 n adjP).inv.app
          ((proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) (𝐜).selfGraph).obj
            ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N))) ≫
      inv ((SpTowerProjection.levelProjectionNatTrans l E b (o.geometry (𝐜).selfGraph) n
        ((SpTowerShriek.Ev l E 𝐏 n).obj (unit 𝐏 (Arings l E 𝐏)))).app
        ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N)) ≫
      ((Functor.curry.obj ((b.calculus 𝐖).levelClosed n).tensor).map
        (levelClassImage l E 𝐜 b o δ n)).app
        ((finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).obj N) := by
  have := SpTowerProjection.isIso_levelProjectionNatTrans_ev l E b (o.geometry (𝐜).selfGraph) n
    adjW (unit 𝐏 (Arings l E 𝐏))
  have : IsIso (((SpTowerProjection.levelAdjunction l E (𝐜).selfGraph n).rightAdjointProjectionMap
      (Functor.curriedComparison
        (SpTowerProjection.levelTensorPullbackIso l E b (o.geometry (𝐜).selfGraph) n).hom)).app
      ((SpTowerShriek.Ev l E 𝐏 n).obj (unit 𝐏 (Arings l E 𝐏)))) := this
  have : IsIso ((((Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ
      (𝐜).selfGraph).rightAdjointProjectionMap
      (Etale.leftDerivedUpperStarTensorComparison 𝐌ₙ (𝐜).selfGraph)).app (𝟙_ _)).app N) :=
    hproj N
  -- The compatibility, the unit constraint and the projection maps are stated with
  -- `curriedTensor` rather than `Etale.derivedTensor`: the kernel compares the objects of the two
  -- forms only at great cost.
  have hH : Adjunction.ComparisonCompatible
      (T_C := curriedTensor (FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲))
      (T_D := curriedTensor (FiniteCoefficientEtaleDerivedCategory 𝐖 𝚲))
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
        (𝐜).selfGraph).symm (Etale.leftDerivedUpperStarTensorComparison 𝐌ₙ (𝐜).selfGraph)
      (Functor.curriedComparison
        (SpTowerProjection.levelTensorPullbackIso l E b (o.geometry (𝐜).selfGraph) n).hom)
      (finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) 𝐏
        (curriedIsoOfUncurried aP))
      (finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) 𝐖
        (curriedIsoOfUncurried aW)) :=
    comparisonCompatible_finiteCoefficientIntrinsicDerivedComparisonPullbackIso
      (SpTowerShriek.R l E n) (𝐜).selfGraph H
  have hU₀ : ∀ M : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲,
      (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).map (λ_ M).hom =
        ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) 𝐏
          (curriedIsoOfUncurried aP)).hom.app (𝟙_ _)).app M ≫
        ((b.calculus 𝐏).levelClosed n).tensor.map
          (Prod.mkHom (SpTowerProjection.comparisonUnitIso l E 𝐏 n).hom (𝟙 _)) ≫
        (levelTensorUnitIso l E b 𝐏 n adjP).hom.app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M) :=
    SpTowerProjection.map_leftUnitor_hom_finiteCoefficientIntrinsicDerivedComparison l E b 𝐏 n
      adjP aP haP
  have hU : ∀ M : FiniteCoefficientEtaleDerivedCategory 𝐏 𝚲,
      (finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).map
        ((MonoidalCategory.leftUnitorNatIso _).hom.app M) =
        ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso (SpTowerShriek.R l E n) 𝐏
          (curriedIsoOfUncurried aP)).hom.app (𝟙_ _)).app M ≫
        ((Functor.curry.obj ((b.calculus 𝐏).levelClosed n).tensor).map
          (SpTowerProjection.comparisonUnitIso l E 𝐏 n).hom).app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M) ≫
        (levelTensorUnitIso l E b 𝐏 n adjP).hom.app
          ((finiteCoefficientIntrinsicDerivedComparison 𝐏 (SpTowerShriek.R l E n)).obj M) :=
    hU₀
  have key := Adjunction.map_unitorProjectionInv_comp_whisker_comp_mateEquiv
    (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph)
    (SpTowerProjection.levelAdjunction l E (𝐜).selfGraph n) hH
    (MonoidalCategory.leftUnitorNatIso _) (levelTensorUnitIso l E b 𝐏 n adjP)
    (SpTowerProjection.comparisonUnitIso l E 𝐏 n)
    hU N cl (comparisonTateTwoCoordinateIso l E n 𝐚 (𝐏 ↘ S) cW ccW).hom
    (levelClassImage l E 𝐜 b o δ n)
    (map_comp_comparisonTateTwoCoordinateIso_hom_eq l E n S o cW δ ccP ccW cl hcl)
  have e1 := Adjunction.kernelOfClass_app_eq_rightAdjointProjectionMap
    (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph) cl
    (Etale.leftDerivedUpperStarTensorComparison 𝐌ₙ (𝐜).selfGraph) (fun _ ↦ rfl) N
  rw [e1]
  have hmate : (mateEquiv (Etale.derivedUpperStarLowerStarAdjunction 𝐌ₙ (𝐜).selfGraph)
      (SpTowerProjection.levelAdjunction l E (𝐜).selfGraph n)
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
        (𝐜).selfGraph).symm.hom).app ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N) =
      (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
        (𝐜).selfGraph).app ((L(Etale.upperStar 𝐌ₙ (𝐜).selfGraph)).obj N) := rfl
  have hα : (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
        (𝐜).selfGraph).symm.inv.app N =
      (finiteCoefficientIntrinsicDerivedComparisonPullbackIso (SpTowerShriek.R l E n)
        (𝐜).selfGraph).hom.app N := rfl
  rw [hmate, hα] at key
  exact key

end AlgebraicGeometry.ProEtale.SpTowerCalculus
