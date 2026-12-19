/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleChernLevelRing
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleCoordinateArrowComparison
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.Finite.Ordinary.FiniteOrdinaryEtaleUnitCoordinateComparison
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginFiniteTorComparison
public import WeilConjectures.SixFunctors.Etale.Derived.WeilComplexDual

/-!
# Étale classes of closed subschemes from tower classes

Let `i : X ⟶ W` carry a coefficient pullback `θ`, and let `δ : i_* O_X ⟶ L_W[2]` be a tower class
whose composite with the unit `O_W ⟶ i_* O_X` of `θ` is the first Chern class of a line bundle
`L`, for Chern data with the finite Kummer normalization. Let `Λ = O_E/ℓ^{n+1}` and let `C` be the
comparison from étale to pro-étale constant coefficients. Reading level `n` of `δ` through
coefficient coordinates gives an arrow `C(Ri_* Λ_X) ⟶ C(Λ_W(1)[2])`
(`AlgebraicGeometry.ProEtale.DiagonalTrace.levelTowerClassImage`). Every étale class
`c : Ri_* Λ_X ⟶ Λ_W(1)[2]` with this comparison has cycle class `c₁(L)`, and such a class exists
when `Ri_* Λ_X` is constructible of finite Tor dimension.

## Main definitions

* `AlgebraicGeometry.ProEtale.DiagonalTrace.levelTowerClassImage`: the level `n` image of `δ`.

## Main statements

* `AlgebraicGeometry.ProEtale.DiagonalTrace.unit_comp_map_η_comp_eq_chernClass`: the cycle class
  `Λ_W ⟶ Ri_* Li^* Λ_W ⟶ Ri_* Λ_X ⟶ Λ_W(1)[2]` of an étale class with comparison
  `levelTowerClassImage δ` is the first Chern class of `L`.
* `AlgebraicGeometry.ProEtale.DiagonalTrace.exists_map_eq_levelTowerClassImage`: such an étale
  class exists.

## Implementation details

The diagram chase is proved for abstract functors (`unit_comp_map_comp_eq_of_eq`) and
instantiated with `exact`: rewriting in the concrete categories fails, because the coefficient
systems appear there under two definitionally equal but syntactically different names.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.DiagonalTrace

open Scheme SpTowerClasses

/-- `unit_comp_map_η_comp_eq_chernClass` for abstract functors `R` and `Lf`. -/
private theorem unit_comp_map_comp_eq_of_eq {𝒟 𝒳 : Type*} [Category 𝒟] [Category 𝒳]
    (R : 𝒳 ⥤ 𝒟) (Lf : 𝒟 ⥤ 𝒳) {A₀ A₁ A₂ T T' U V : 𝒟} {X₀ X₁ X₂ X₃ : 𝒳}
    (Cu : A₀ ⟶ A₁) (CRη : A₁ ⟶ A₂) (p : A₂ ⟶ R.obj X₀) (p' : A₁ ⟶ R.obj X₁)
    (Cη : X₁ ⟶ X₀) (v : A₀ ⟶ R.obj (Lf.obj A₀)) (π : Lf.obj A₀ ⟶ X₁)
    (lW : A₀ ≅ U) (lX : X₀ ⟶ X₂) (sX : X₂ ⟶ X₃) (sX' : X₃ ⟶ X₂) (sW : U ⟶ V)
    (lp : Lf.obj V ⟶ X₃) (v' : V ⟶ R.obj (Lf.obj V)) (Xt : R.obj X₃ ⟶ T')
    (Cch : A₀ ⟶ T) (k : T ⟶ T') (k' : T' ⟶ T)
    (e1 : CRη ≫ p = p' ≫ R.map Cη) (e2 : Cu ≫ p' = v ≫ R.map π)
    (eU : Lf.map lW.inv ≫ π ≫ Cη ≫ lX = Lf.map sW ≫ lp ≫ sX') (hs : sX' ≫ sX = 𝟙 _)
    (nat : (lW.hom ≫ sW) ≫ v' = v ≫ R.map (Lf.map (lW.hom ≫ sW)))
    (eB : lW.inv ≫ Cch ≫ k = sW ≫ v' ≫ R.map lp ≫ Xt) (hk : k ≫ k' = 𝟙 _) :
    Cu ≫ CRη ≫ p ≫ R.map (lX ≫ sX) ≫ Xt ≫ k' = Cch := by
  have eU' : π ≫ Cη ≫ lX ≫ sX = Lf.map (lW.hom ≫ sW) ≫ lp := by
    have := Lf.map lW.hom ≫= eU =≫ sX
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.assoc, hs, Category.comp_id] at this
    simpa only [Functor.map_comp, Category.assoc] using this
  have eB' := lW.hom ≫= eB =≫ k'
  simp only [Iso.hom_inv_id_assoc, Category.assoc, hk, Category.comp_id] at eB'
  rw [reassoc_of% e1, reassoc_of% e2, ← R.map_comp_assoc, ← R.map_comp_assoc, Category.assoc, eU',
    R.map_comp_assoc, ← reassoc_of% nat, eB']

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

set_option hygiene false in
/-- The étale coefficient ring `O_E/ℓ^{n+1}`. -/
local notation "𝚲" => ULift.{u + 1, u} (SpTowerShriek.R l E n)

variable (n : ℕ) [Finite (SpTowerShriek.R l E n)] [NeZero (ringChar 𝚲)]
  {b : SpTowerShriek.Base l E} {X W : Scheme.{u}} [HasInvertibleExponent 𝚲 W]
  {i : X ⟶ W} (g : SpTowerShriek.Geometry l E b i) (cW : Chern l E W)
  {hX : IsUnit ((l ^ (n + 1) : ℕ) : Γ(X, ⊤))} (ccX : SpTowerP1.CoefficientCoordinates l E n X hX)
  {hW : IsUnit ((l ^ (n + 1) : ℕ) : Γ(W, ⊤))} (ccW : SpTowerP1.CoefficientCoordinates l E n W hW)

/-- The tail of `levelTowerClassImage`. -/
def levelTowerClassTail
    (δ : (SpTowerShriek.push l E b g).obj (unit X (Arings l E X)) ⟶ (line l E cW)⟦(2 : ℤ)⟧) :
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) i).rightDerivedFunctor.obj
        ((SpTowerShriek.Ev l E X n).obj (unit X (Arings l E X))) ⟶
      (finiteCoefficientIntrinsicDerivedComparison W (SpTowerShriek.R l E n)).obj
        ((Etale.tateObject 𝚲 W 1)⟦(2 : ℤ)⟧) :=
  ((g.pushEvaluation n).inv.app (unit X (Arings l E X)) ≫
    (SpTowerShriek.Ev l E W n).map δ ≫
    ((SpTowerShriek.Ev l E W n).commShiftIso (2 : ℤ)).hom.app (line l E cW) ≫
    (((SpTowerShriek.ev l E W n).mapDerivedCategorySingleFunctor 0).hom.app _ ≫
      (DerivedCategory.singleFunctor _ 0).map (lineEvaluation l E cW n).hom)⟦(2 : ℤ)⟧') ≫
    (levelTateCoordinateIso l E n W ccW).inv⟦(2 : ℤ)⟧' ≫
    ((finiteCoefficientIntrinsicComparison W
      (SpTowerShriek.R l E n)).mapDerivedCategory.commShiftIso (2 : ℤ)).inv.app _

/-- The level `n` image `C(Ri_* Λ_X) ⟶ C(Λ_W(1)[2])` of a tower class `δ : i_* O_X ⟶ L_W[2]`,
read through coefficient coordinates. -/
def levelTowerClassImage
    (δ : (SpTowerShriek.push l E b g).obj (unit X (Arings l E X)) ⟶ (line l E cW)⟦(2 : ℤ)⟧) :
    (finiteCoefficientIntrinsicDerivedComparison W (SpTowerShriek.R l E n)).obj
        ((Etale.lowerStar (ModuleCat.{u + 1} 𝚲) i).rightDerivedFunctor.obj (𝟙_ _)) ⟶
      (finiteCoefficientIntrinsicDerivedComparison W (SpTowerShriek.R l E n)).obj
        ((Etale.tateObject 𝚲 W 1)⟦(2 : ℤ)⟧) :=
  (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n) i).app (𝟙_ _) ≫
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) i).rightDerivedFunctor.map
      ((levelUnitCoordinateIso l E n X ccX).hom ≫
        ((SpTowerShriek.ev l E X n).mapDerivedCategorySingleFunctor 0).inv.app _) ≫
    levelTowerClassTail l E n g cW ccW δ

attribute [local instance] Etale.leftDerivedUpperStarMonoidal

/-- **The cycle class of an étale class with comparison `levelTowerClassImage δ`.** Let
`δ : i_* O_X ⟶ L_W[2]` be a tower class whose composite with the unit of a coefficient pullback
`θ` is the first Chern class of `L`, for Chern data with the finite Kummer normalization. If the
comparison of an étale class `c : Ri_* Λ_X ⟶ Λ_W(1)[2]` is the level `n` image of `δ`, then the
cycle class `Λ_W ⟶ Ri_* Li^* Λ_W ⟶ Ri_* Λ_X ⟶ Λ_W(1)[2]` of `c` is the first Chern class of
`L`. -/
theorem unit_comp_map_η_comp_eq_chernClass [CompactSpace W] [QuasiSeparatedSpace W]
    (θ : CoefficientPullback l E b i g)
    (hc : FiniteChernNormalization l E cW) (L : W.Pic)
    (δ : (SpTowerShriek.push l E b g).obj (unit X (Arings l E X)) ⟶ (line l E cW)⟦(2 : ℤ)⟧)
    (hδ : unitArrow l E θ ≫ δ = firstChern l E cW L)
    (c : (Etale.lowerStar (ModuleCat.{u + 1} 𝚲) i).rightDerivedFunctor.obj (𝟙_ _) ⟶
      (Etale.tateObject 𝚲 W 1)⟦(2 : ℤ)⟧)
    (hcδ : (finiteCoefficientIntrinsicDerivedComparison W (SpTowerShriek.R l E n)).map c =
      levelTowerClassImage l E n g cW ccX ccW δ) :
    (Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} 𝚲) i).unit.app (𝟙_ _) ≫
        (Etale.lowerStar (ModuleCat.{u + 1} 𝚲) i).rightDerivedFunctor.map
          (Functor.OplaxMonoidal.η (L(Etale.upperStar (ModuleCat.{u + 1} 𝚲) i))) ≫ c =
      Etale.chernClass 𝚲 W L := by
  have hU := Etale.constructibleFiniteTor_unit (Λ := 𝚲) (X := W)
  have hT := Etale.DerivedCategory.boundedConstructibleFiniteTor.shift
    (Etale.boundedConstructibleFiniteTor_tateObject 𝚲 W 1) 2
  apply (bijective_map_finiteCoefficientIntrinsicDerivedComparison W _ hU hT).1
  have e1 :=
    (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n) i).naturality
    (Functor.OplaxMonoidal.η (L(Etale.upperStar (ModuleCat.{u + 1} 𝚲) i)))
  have e2 := unit_comp_finiteCoefficientIntrinsicDerivedComparisonPushforward_app
    (SpTowerShriek.R l E n) i (𝟙_ _)
  have eU := map_levelUnitCoordinateIso_inv_comp_η_comp_levelUnitCoordinateIso l E n i ccX ccW
  have eB := levelUnitCoordinateIso_inv_comp_map_comp_levelTateCoordinateIso l E n W ccW
    (Etale.chernClass 𝚲 W L)
  rw [singleFunctorObjUnitIso_hom_comp_chernClass_comp_tateObjectOneIso_levelRing l E n W
      (hT := hW),
    ← levelCycleClass_eq_finiteOrdinaryCoordinateArrow l E θ cW hc L δ hδ n ccW _
    (Etale.ordinaryFiniteFirstChern_class _ _ _ _ _ _)] at eB
  replace e1 : (finiteCoefficientIntrinsicDerivedComparison W (SpTowerShriek.R l E n)).map
      ((Etale.lowerStar (ModuleCat.{u + 1} 𝚲) i).rightDerivedFunctor.map
        (Functor.OplaxMonoidal.η (L(Etale.upperStar (ModuleCat.{u + 1} 𝚲) i)))) ≫
      (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n) i).app
        (𝟙_ _) =
      (finiteCoefficientIntrinsicDerivedComparisonPushforward (SpTowerShriek.R l E n) i).app _ ≫
      (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) i).rightDerivedFunctor.map
        ((finiteCoefficientIntrinsicDerivedComparison X (SpTowerShriek.R l E n)).map
          (Functor.OplaxMonoidal.η (L(Etale.upperStar (ModuleCat.{u + 1} 𝚲) i)))) := e1
  rw [Functor.map_comp, Functor.map_comp, hcδ, levelTowerClassImage, levelTowerClassTail]
  exact unit_comp_map_comp_eq_of_eq
    (proEtaleConstantRingPushforward (SpTowerShriek.R l E n) i).rightDerivedFunctor
    (proEtaleConstantRingDerivedPullback (SpTowerShriek.R l E n) i) _ _ _ _
    ((finiteCoefficientIntrinsicDerivedComparison X (SpTowerShriek.R l E n)).map
      (Functor.OplaxMonoidal.η (L(Etale.upperStar (ModuleCat.{u + 1} 𝚲) i))))
    _ _ (levelUnitCoordinateIso l E n W ccW) _ _ _ _ _ _ _ _ _ _
    e1 e2 eU (Iso.hom_inv_id_app _ _)
    ((proEtaleConstantRingAdjunction (SpTowerShriek.R l E n)
      i).mapDerivedCategoryRightDerivedAdjunction.unit.naturality _) eB
    (by simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app]; rfl)


/-- **Étale classes with comparison `levelTowerClassImage δ`.** If `Ri_* Λ_X` is constructible of
finite Tor dimension, there is an étale class `c : Ri_* Λ_X ⟶ Λ_W(1)[2]` whose comparison is the
level `n` image of `δ`; its cycle class is the first Chern class of `L`. -/
theorem exists_map_eq_levelTowerClassImage [CompactSpace W] [QuasiSeparatedSpace W]
    (hR : Etale.DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} 𝚲) W
      ((Etale.lowerStar (ModuleCat.{u + 1} 𝚲) i).rightDerivedFunctor.obj (𝟙_ _)))
    (θ : CoefficientPullback l E b i g) (hc : FiniteChernNormalization l E cW) (L : W.Pic)
    (δ : (SpTowerShriek.push l E b g).obj (unit X (Arings l E X)) ⟶ (line l E cW)⟦(2 : ℤ)⟧)
    (hδ : unitArrow l E θ ≫ δ = firstChern l E cW L) :
    ∃ c : (Etale.lowerStar (ModuleCat.{u + 1} 𝚲) i).rightDerivedFunctor.obj (𝟙_ _) ⟶
      (Etale.tateObject 𝚲 W 1)⟦(2 : ℤ)⟧,
      (finiteCoefficientIntrinsicDerivedComparison W (SpTowerShriek.R l E n)).map c =
        levelTowerClassImage l E n g cW ccX ccW δ ∧
      (Etale.derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} 𝚲) i).unit.app (𝟙_ _) ≫
        (Etale.lowerStar (ModuleCat.{u + 1} 𝚲) i).rightDerivedFunctor.map
          (Functor.OplaxMonoidal.η (L(Etale.upperStar (ModuleCat.{u + 1} 𝚲) i))) ≫ c =
      Etale.chernClass 𝚲 W L := by
  obtain ⟨c, hc'⟩ := (bijective_map_finiteCoefficientIntrinsicDerivedComparison W _ hR
    (Etale.DerivedCategory.boundedConstructibleFiniteTor.shift
      (Etale.boundedConstructibleFiniteTor_tateObject 𝚲 W 1) 2)).2
    (levelTowerClassImage l E n g cW ccX ccW δ)
  exact ⟨c, hc', unit_comp_map_η_comp_eq_chernClass l E n g cW ccX ccW θ hc L δ hδ c hc'⟩

end AlgebraicGeometry.ProEtale.DiagonalTrace
