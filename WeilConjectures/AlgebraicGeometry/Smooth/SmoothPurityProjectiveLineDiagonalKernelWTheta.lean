/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalEtaleClass
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalKernelWUnit
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerClassKernelLevels

/-!
# The comparison of the twisted target of the diagonal class with the level Tate line

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projection `a : W ⟶ P` and
diagonal `Δ`, `Λ = O_E/ℓ^{n+1}` and `C` the comparison from étale to pro-étale constant
coefficients. Through coefficient coordinates on `W`, the comparison of the target
`K = a^* q^* Λ(1)[2]` of an étale diagonal class is the shifted level Tate line `L_{W,n}[2]`
(`SpTowerCalculus.comparisonTateTwoCoordinateIso`). Through it, the comparison of an étale
diagonal class `cl` whose comparison is level `n` of a tower class `δ` (as in
`exists_towerClassData_isProjectiveLineDiagonalClass`) is the comparison of the direct images,
followed by `comparisonUnitIso` and the level `n` image `levelClassImage δ`
(`SpTowerCalculus.map_comp_comparisonTateTwoCoordinateIso_hom_eq`).

## Main definitions

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.comparisonTateTwoCoordinateIso`:
  `C(a^* q^* Λ(1)[2]) ≅ L_{W,n}[2]`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.map_comp_comparisonTateTwoCoordinateIso_hom_eq`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {ℰ 𝒟 : Type*} [Category* ℰ] [Category* 𝒟]

/-- The abstract cancellation behind
`AlgebraicGeometry.ProEtale.SpTowerCalculus.map_comp_comparisonTateTwoCoordinateIso_hom_eq`. -/
lemma map_comp_mapIso_trans_hom_eq (C : ℰ ⥤ 𝒟) (S : 𝒟 ⥤ 𝒟) {K T : ℰ}
    {A B B' M₁ M₂ Z E₀ U L : 𝒟}
    (t : K ≅ T) (σ : C.obj T ≅ S.obj U) (x : U ≅ L) (y : E₀ ≅ L) (c : A ⟶ C.obj K)
    (p : A ⟶ B) (w w' : B ⟶ B') (k₁ : B' ⟶ M₁) (k₂ : M₁ ⟶ M₂) (k₃ : M₂ ⟶ S.obj Z) (e : Z ⟶ E₀)
    (h : c = (p ≫ w ≫ (k₁ ≫ k₂ ≫ k₃ ≫ S.map (e ≫ y.hom)) ≫ S.map x.inv ≫ σ.inv) ≫ C.map t.inv)
    (hw : w' = w) :
    c ≫ (C.mapIso t ≪≫ σ ≪≫ S.mapIso (x ≪≫ y.symm)).hom = p ≫ w' ≫ k₁ ≫ k₂ ≫ k₃ ≫ S.map e := by
  subst h hw
  simp

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.SpTowerCalculus

open Scheme SpTowerClasses DiagonalTrace

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

set_option hygiene false in
/-- The étale coefficient category of finite `O_E/ℓ^{n+1}`-modules. -/
local notation "𝐌ₙ" => ModuleCat.{u + 1} 𝚲

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]

/-- The comparison `C(La^* Lq^* Λ(1)[2]) ≅ L_{W,n}[2]` of the pullback of the shifted Tate object
along `a : W ⟶ Y` and `q : Y ⟶ S` with the shifted level `n` Tate line of Chern data `cW` on `W`:
`La^* Lq^* Λ(1)[2] ≅ Λ_W(1)[2]`, the shift compatibility of `C`, coefficient coordinates of the
Tate object (`levelTateCoordinateIso`) and the level `n` evaluation of the Tate line. -/
def comparisonTateTwoCoordinateIso {W Y S : Scheme.{u}} [HasInvertibleExponent 𝚲 W]
    [HasInvertibleExponent 𝚲 Y] [HasInvertibleExponent 𝚲 S] (a : W ⟶ Y) (q : Y ⟶ S)
    (cW : Chern l E W) {hW : IsUnit ((l ^ (n + 1) : ℕ) : Γ(W, ⊤))}
    (ccW : SpTowerP1.CoefficientCoordinates l E n W hW) :
    (finiteCoefficientIntrinsicDerivedComparison W (SpTowerShriek.R l E n)).obj
        ((L(Etale.upperStar 𝐌ₙ a)).obj
          ((L(Etale.upperStar 𝐌ₙ q)).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧))) ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        ((SpTowerShriek.ev l E W n).obj (lineModule l E cW)))⟦(2 : ℤ)⟧ :=
  (finiteCoefficientIntrinsicDerivedComparison W (SpTowerShriek.R l E n)).mapIso
      ((L(Etale.upperStar 𝐌ₙ a)).mapIso (Etale.leftDerivedUpperStarTateTwoIso 𝚲 q) ≪≫
        Etale.leftDerivedUpperStarTateTwoIso 𝚲 a) ≪≫
    ((finiteCoefficientIntrinsicComparison W
      (SpTowerShriek.R l E n)).mapDerivedCategory.commShiftIso
      (2 : ℤ)).app _ ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso (levelTateCoordinateIso l E n W ccW ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso (lineEvaluation l E cW n).symm)

section ProjectiveLine

variable (S : Scheme.{u})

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
/-- The projection `a : W ⟶ P`. -/
local notation "𝐚" => pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)

/-- **The comparison of an étale diagonal class given by a tower class.** If the comparison of an
étale class `cl : RΔ_* Λ ⟶ a^* q^* Λ(1)[2]` is level `n` of a tower class `δ`, read through
coefficient coordinates (as in `exists_towerClassData_isProjectiveLineDiagonalClass`), then through
`comparisonTateTwoCoordinateIso` it is the comparison of the direct images followed by
`comparisonUnitIso` and the level `n` image `levelClassImage δ`. -/
theorem map_comp_comparisonTateTwoCoordinateIso_hom_eq [HasInvertibleExponent 𝚲 S]
    [HasInvertibleExponent 𝚲 𝐏] [HasInvertibleExponent 𝚲 𝐖] [IsNoetherian 𝐖]
    {b : SpTowerShriek.Base l E} (o : SpTowerShriek.Operations l E b) (cW : Chern l E 𝐖)
    (δ : (SpTowerShriek.push l E b (o.geometry (𝐜).selfGraph)).obj (unit 𝐏 (Arings l E 𝐏)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧)
    {hP : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))} (ccP : SpTowerP1.CoefficientCoordinates l E n 𝐏 hP)
    {hW : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤))} (ccW : SpTowerP1.CoefficientCoordinates l E n 𝐖 hW)
    (cl : (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj (𝟙_ _) ⟶
      (L(Etale.upperStar 𝐌ₙ 𝐚)).obj
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)))
    (hcl : (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map cl =
      levelTowerClassImage l E n (o.geometry (𝐜).selfGraph) cW ccP ccW δ ≫
        (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
          ((Etale.leftDerivedUpperStarTateTwoIso 𝚲 𝐚).inv ≫
            (L(Etale.upperStar 𝐌ₙ 𝐚)).map (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).inv)) :
    (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map cl ≫
        (comparisonTateTwoCoordinateIso l E n 𝐚 (𝐏 ↘ S) cW ccW).hom =
      (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n)
          (𝐜).selfGraph).app (𝟙_ _) ≫
        (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
          (𝐜).selfGraph).rightDerivedFunctor.map
          (SpTowerProjection.comparisonUnitIso l E 𝐏 n).hom ≫
        levelClassImage l E 𝐜 b o δ n := by
  rw [levelTowerClassImage, levelTowerClassTail] at hcl
  exact Functor.map_comp_mapIso_trans_hom_eq
    (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n))
    (shiftFunctor _ (2 : ℤ))
    ((L(Etale.upperStar 𝐌ₙ 𝐚)).mapIso (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)) ≪≫
      Etale.leftDerivedUpperStarTateTwoIso 𝚲 𝐚)
    (((finiteCoefficientIntrinsicComparison 𝐖
      (SpTowerShriek.R l E n)).mapDerivedCategory.commShiftIso (2 : ℤ)).app _)
    (levelTateCoordinateIso l E n 𝐖 ccW)
    ((DerivedCategory.singleFunctor _ 0).mapIso (lineEvaluation l E cW n)) _ _ _ _ _ _ _ _ hcl
    (congrArg (proEtaleConstantRingPushforward (SpTowerShriek.R l E n)
      (𝐜).selfGraph).rightDerivedFunctor.map
      (SpTowerProjection.comparisonUnitIso_hom_eq l E 𝐏 n ccP))

end ProjectiveLine

end AlgebraicGeometry.ProEtale.SpTowerCalculus
