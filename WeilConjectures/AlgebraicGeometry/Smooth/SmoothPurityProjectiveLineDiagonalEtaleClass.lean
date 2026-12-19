/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleCycleClass
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalPic
public import WeilConjectures.AlgebraicGeometry.SpTowerP1.FiniteP1CoefficientExistence

/-!
# The étale diagonal class of the projective line given by a tower class

Let `q : P = ℙ¹_S ⟶ S` be the projective line, `W = P ×_S P` with projections `a, b : W ⟶ P` and
diagonal `Δ`, and `Λ = O_E/ℓ^{n+1}`. Let `δ : Δ_* O ⟶ L_W[2]` be a tower class whose composite
with the unit `O_W ⟶ Δ_* O` is the first Chern class of `𝒪_W(Δ)`, for Chern data on `W` with the
finite Kummer normalization (`exists_towerClassData_projectiveLine`). Then there is an étale
diagonal class `c : RΔ_* Λ ⟶ a^* q^* Λ(1)[2]`
(`AlgebraicGeometry.Etale.IsProjectiveLineDiagonalClass`)
whose comparison with pro-étale coefficients is level `n` of `δ`, read through coefficient
coordinates and `Λ_W(1)[2] ≅ a^* q^* Λ(1)[2]`.

## Main statements

* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_isProjectiveLineDiagonalClass_map_eq`
* `AlgebraicGeometry.ProEtale.SpTowerCalculus.exists_towerClassData_isProjectiveLineDiagonalClass`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

-- As in `WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineDiagonalUnitEtale`.
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] AlgebraicGeometry.Etale.leftDerivedUpperStarMonoidal
  _root_.DerivedCategory.braidedCategory'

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

/-- **The étale diagonal class given by a tower class.** Let `δ : Δ_* O ⟶ L_W[2]` be a tower
class on `W = P ×_S P` whose composite with the unit of a coefficient pullback `θ` along `Δ` is
the first Chern class of `𝒪_W(Δ)` (the pullback of `𝒪(Δ)` on `ℙ¹_P` along the chart
`W ≅ ℙ¹_P`), for Chern data with the finite Kummer normalization. If `RΔ_* Λ` is constructible of
finite Tor dimension, there is an étale diagonal class `c : RΔ_* Λ ⟶ a^* q^* Λ(1)[2]` whose
comparison is level `n` of `δ` (`levelTowerClassImage`), followed by
`Λ_W(1)[2] ≅ a^* q^* Λ(1)[2]`. -/
theorem exists_isProjectiveLineDiagonalClass_map_eq (n : ℕ) [Finite (SpTowerShriek.R l E n)]
    [NeZero (ringChar 𝚲)] [HasInvertibleExponent 𝚲 S] [HasInvertibleExponent 𝚲 𝐖]
    [CompactSpace ↥𝐖] [QuasiSeparatedSpace ↥𝐖] {b : SpTowerShriek.Base l E}
    (o : SpTowerShriek.Operations l E b) (cW : Chern l E 𝐖) (hc : FiniteChernNormalization l E cW)
    (θ : CoefficientPullback l E b (𝐜).selfGraph (o.geometry (𝐜).selfGraph))
    (δ : (SpTowerShriek.push l E b (o.geometry (𝐜).selfGraph)).obj (unit 𝐏 (Arings l E 𝐏)) ⟶
      (line l E cW)⟦(2 : ℤ)⟧)
    (hδ : unitArrow l E θ ≫ δ =
      firstChern l E cW (Pic.map (projectiveLineFibreSquareChart S).hom
        (projectiveLineDiagonalPic S)))
    {hP' : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤))}
    (ccP : SpTowerP1.CoefficientCoordinates l E n 𝐏 hP')
    {hW' : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤))}
    (ccW : SpTowerP1.CoefficientCoordinates l E n 𝐖 hW')
    (hR : Etale.DerivedCategory.constructibleFiniteTor 𝐌ₙ 𝐖
      ((Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj (𝟙_ _))) :
    ∃ c : (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj (𝟙_ _) ⟶
      (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj
        ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)),
      Etale.IsProjectiveLineDiagonalClass 𝚲 S (isPullback_projectiveLine S) (𝐜).selfGraph c ∧
      (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map c =
        levelTowerClassImage l E n (o.geometry (𝐜).selfGraph) cW ccP ccW δ ≫
          (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
            ((Etale.leftDerivedUpperStarTateTwoIso 𝚲
                (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).inv ≫
              (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).map
                (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).inv) := by
  obtain ⟨c, h₁, h₂⟩ := exists_map_eq_levelTowerClassImage l E n (o.geometry (𝐜).selfGraph) cW
    ccP ccW hR θ hc _ δ hδ
  refine ⟨_, isProjectiveLineDiagonalClass_of_chernClass l E S n _ ?_, by
    rw [Functor.map_comp, h₁]⟩
  rw [← h₂]
  simp only [Category.assoc]


/-- **Tower data on `W` with étale diagonal classes at every level.** Let `c` be normalized Chern
data with a twisting `t` on `P = ℙ¹_S`. There are normalized Chern data `cW` with the finite Kummer
normalization and a twisting `tW` on `W = P ×_S P`, pullbacks `p` and `v` of the Tate lines and of
the twistings along `a : W ⟶ P`, and for every coefficient pullback `θ` along `Δ` a class
`δ : Δ_* O ⟶ L_W[2]` whose composite with the unit of `θ` is the first Chern class of `𝒪_W(Δ)`,
such that at every level `n` there is an étale diagonal class whose comparison is level `n` of
`δ`, read through the coefficient coordinates `finiteP1CoefficientCoordinates`. -/
theorem exists_towerClassData_isProjectiveLineDiagonalClass (k : Type u) [Field k]
    [NeZero (l : k)] (b : SpTowerShriek.Base l E) (o : SpTowerShriek.Operations l E b)
    [S.Over (Spec (.of k))] [LocallyOfFiniteType (S ↘ Spec (.of k))]
    [QuasiCompact (S ↘ Spec (.of k))]
    (hP : IsUnit (l : Γ(𝐏, ⊤))) (c : Chern l E 𝐏) (hc : c.Normalized l E)
    (t : Twisting l E c) :
    ∃ (cW : Chern l E 𝐖) (_ : cW.Normalized l E) (_ : FiniteChernNormalization l E cW)
      (tW : Twisting l E cW)
      (p : LinePullback l E (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) c cW)
      (_ : PositivePullback l E (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
        (o.geometry (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))) t tW p),
      ∀ θ : CoefficientPullback l E b (𝐜).selfGraph (o.geometry (𝐜).selfGraph),
      ∃ δ : (SpTowerShriek.push l E b (o.geometry (𝐜).selfGraph)).obj (unit 𝐏 (Arings l E 𝐏)) ⟶
        (line l E cW)⟦(2 : ℤ)⟧,
      unitArrow l E θ ≫ δ =
        firstChern l E cW (Pic.map (projectiveLineFibreSquareChart S).hom
          (projectiveLineDiagonalPic S)) ∧
      ∀ (n : ℕ) (hPn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐏, ⊤)))
        (hWn : IsUnit ((l ^ (n + 1) : ℕ) : Γ(𝐖, ⊤))),
        letI := b.finite n
        haveI : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
        haveI : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
        haveI : HasInvertibleExponent 𝚲 𝐖 := .of_hom (𝐖 ↘ Spec (.of k))
        ∃ cl : (Etale.lowerStar 𝐌ₙ (𝐜).selfGraph).rightDerivedFunctor.obj (𝟙_ _) ⟶
          (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).obj
            ((L(Etale.upperStar 𝐌ₙ (𝐏 ↘ S))).obj ((Etale.tateObject 𝚲 S 1)⟦(2 : ℤ)⟧)),
          Etale.IsProjectiveLineDiagonalClass 𝚲 S (isPullback_projectiveLine S) (𝐜).selfGraph cl ∧
          (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map cl =
            levelTowerClassImage l E n (o.geometry (𝐜).selfGraph) cW
                (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐏 hPn)
                (SpTowerP1.finiteP1CoefficientCoordinates l E n 𝐖 hWn) δ ≫
              (finiteCoefficientIntrinsicDerivedComparison 𝐖 (SpTowerShriek.R l E n)).map
                ((Etale.leftDerivedUpperStarTateTwoIso 𝚲
                    (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))).inv ≫
                  (L(Etale.upperStar 𝐌ₙ (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S)))).map
                    (Etale.leftDerivedUpperStarTateTwoIso 𝚲 (𝐏 ↘ S)).inv) := by
  obtain ⟨cW, hcW, hfW, tW, p, v, ψ, hψ, hδ⟩ :=
    exists_towerClassData_projectiveLine S l E k b o hP c hc t
  refine ⟨cW, hcW, hfW, tW, p, v, fun θ ↦ ?_⟩
  obtain ⟨δ, hδ⟩ := hδ θ
  rw [ofIsInvertible_pullback_diagonalLine_eq_map_projectiveLineDiagonalPic] at hδ
  refine ⟨δ, hδ, fun n hPn hWn ↦ ?_⟩
  let := b.finite n
  have : NeZero (ringChar 𝚲) := ⟨CharP.ringChar_ne_zero_of_finite 𝚲⟩
  have : HasInvertibleExponent 𝚲 S := .of_hom (S ↘ Spec (.of k))
  have : HasInvertibleExponent 𝚲 𝐖 := .of_hom (𝐖 ↘ Spec (.of k))
  have : IsNoetherian S := isNoetherian_of_locallyOfFiniteType (S ↘ Spec (.of k))
  have : IsNoetherian 𝐏 := isNoetherian_of_locallyOfFiniteType (𝐏 ↘ S)
  have : IsNoetherian 𝐖 :=
    isNoetherian_of_locallyOfFiniteType (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S))
  have hR : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} 𝚲) 𝐖
      ((Etale.lowerStar (ModuleCat.{u + 1} 𝚲) (𝐜).selfGraph).rightDerivedFunctor.obj (𝟙_ _)) :=
    Etale.constructibleFiniteTor_rightDerivedLowerStar_of_isClosedImmersion (k := k) 𝚲
      (pullback.snd (𝐜).g (𝟙 𝐏 ≫ 𝐏 ↘ S) ≫ 𝐏 ↘ S ≫ S ↘ Spec (.of k)) (𝐜).selfGraph
      (Etale.constructibleFiniteTor_unit 𝚲)
  exact exists_isProjectiveLineDiagonalClass_map_eq l E S n o cW hfW θ δ hδ _ _ hR

end AlgebraicGeometry.ProEtale.SpTowerCalculus
