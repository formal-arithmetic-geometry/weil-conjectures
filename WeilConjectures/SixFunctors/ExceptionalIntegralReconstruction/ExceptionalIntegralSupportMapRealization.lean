/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportLevelRealization
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleCoordinatesNaturality
public import WeilConjectures.AlgebraicGeometry.Canonical.CanonicalCompactSupportSiteComparisonSplit
import WeilConjectures.AlgebraicGeometry.Exceptional.ExceptionalProperOpenOriginProperties
import all WeilConjectures.SmoothPurity.Integral.IntegralExceptionalInverseImage

/-!
# The étale proper/open comparison through pro-étale level realizations

For systems `s` over a compactification `c`, the level-`n` evaluation of the étale proper/open
comparison `Systems.supportMap`, followed by the pro-étale identification
`Systems.supportLevelRealization`, is the finite proper/open projection
`Systems.supportProjection`, provided the realized level comparison
`exceptionalSystemLevelComparison` is compatible with the étale support realization and the
compact-support site comparison (`Systems.levelComparison_realization`).

## Main statements

* `Systems.levelComparison_realization`: the realized level comparison is compatible with the
  étale support realization and the compact-support site comparison.
* `Systems.supportMap_levelRealization`: the support map, followed by the pro-étale
  identification, is the finite proper/open projection.
* `systemLeftBridge_normalization`: `systemLeftBridge` is normalized against
  `Systems.supportProjection`.

## Implementation details

The intrinsic equivalences cancel against the intrinsic compact-support comparison, which is
the intrinsic open comparison followed by the intrinsic direct-image comparison. On fixed
pro-étale sheaves, the coordinate/evaluation comparisons are natural, and the finite evaluation
of `exceptionalSystemComparison` is `exceptionalSystemLevelComparison`
(`exceptionalProperOpenOriginProperties`); the site realizations of the inverse evaluations then
cancel.

`Systems.levelComparison_realization` splits along the open extension and the proper direct
image: the level comparison is the mate of the level proper square followed by the level open
comparison, the pro-étale level support realization is the level proper realization followed by
the level open realization, and the compact-support site comparison is the open-extension site
comparison followed by the direct-image site mate (`compactSupportSiteComparison_inv_app`). The
open and proper squares are `Systems.levelOpenComparison_realization` and
`Systems.levelProperComparison_realization`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization SheafOfModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

/-- The open level square: at level `n`, the realized level open comparison of `s.comparison`,
followed by the pro-étale level open realization and the extension by zero of the site
realization at `X`, is the site realization at `c.Z` followed by the étale level open realization
and the open-extension site comparison, on étale level complexes with bounded-below realization.
-/
theorem Systems.levelOpenComparison_realization (s : Systems l E c) (n : ℕ)
    (B : DerivedCategory (strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n))
    (h : DerivedCategory.TStructure.t.plus
      ((integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj B)) :
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
        ((s.comparison.levelOpenComparison n).hom.app B) ≫
      (integralExceptionalProLevelOpen l E c s.properOpen n).hom.app
        ((s.siteX.image.level n).inverse.obj B) ≫
      (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
        ((integralExceptionalSiteDerivedInverse l E X s.ordinary.PX
          (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).hom.app B) =
    (integralExceptionalSiteDerivedInverse l E c.Z s.ordinary.PZ
        (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).hom.app
        ((s.ordinary.levelDerivedOpen n).obj B) ≫
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z).mapDerivedCategory.map
        ((integralExceptionalEtaleDerivedOpen l E f c s.ordinary n).hom.app B) ≫
      DerivedCategory.Plus.ι.map ((ProEtale.properOpenSiteExtensionIso
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) c.i).hom.app
          ⟨(integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj B, h⟩) := by
  sorry

/-- The proper level square: at level `n`, the realized mate of the level proper square of
`s.comparison`, followed by the pro-étale level proper realization and the direct image of the
site realization at `c.Z`, is the site realization at `Y` followed by the étale level proper
realization and the canonical direct-image site mate, on étale level complexes with bounded-below
realization. -/
theorem Systems.levelProperComparison_realization (s : Systems l E c) (n : ℕ)
    (V : DerivedCategory (strictEtaleLevel c.Z (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n))
    (h : DerivedCategory.TStructure.t.plus
      ((integralExceptionalEtaleRealization l E c.Z n).mapDerivedCategory.obj V)) :
    (integralExceptionalProRealization l E Y n).mapDerivedCategory.map
        ((mateEquiv (s.ordinary.properDerived.level n).adjunction
          (s.properOpen.val.properDerived.level n).adjunction
          (.mk _ _ _ _ (s.comparison.properSquare.derivedLevel n).hom)).app V) ≫
      (integralExceptionalProLevelProper l E c s.properOpen n).hom.app
        ((s.siteZ.image.level n).inverse.obj V) ≫
      (ProEtale.lowerStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor.map
        ((integralExceptionalSiteDerivedInverse l E c.Z s.ordinary.PZ
          (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).hom.app V) =
    (integralExceptionalSiteDerivedInverse l E Y s.ordinary.PY
        (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n).hom.app
        ((s.ordinary.properDerived.level n).direct.obj V) ≫
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) Y).mapDerivedCategory.map
        ((integralExceptionalEtaleDerivedRight l E c.g s.ordinary.properImage n
          (s.ordinary.properDerived.level n)).hom.app V) ≫
      (ProEtale.fixedComparisonDirectImageMateι
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) c.g).app
          ⟨(integralExceptionalEtaleRealization l E c.Z n).mapDerivedCategory.obj V, h⟩ := by
  sorry


/-- The diagram chase for `Systems.levelComparison_realization`, in an arbitrary category. -/
private theorem levelComparison_chase {C : Type*} [Category C]
    {o₀ o₁ o₂ o₃ o₄ o₅ p₁ p₂ q₁ q₂ q₃ q₅ : C}
    {i₀ : o₀ ⟶ o₀} {j₀ : q₁ ⟶ q₁} {x₁ : o₀ ⟶ o₁} {x₂ : o₁ ⟶ o₂} {x₃ : o₂ ⟶ o₃}
    {x₄ : o₃ ⟶ o₄} {x₅ : o₄ ⟶ o₅}
    {L : o₁ ⟶ p₁} {y : p₁ ⟶ o₃} {s : p₁ ⟶ p₂} {z : p₂ ⟶ q₅} {r₅ : q₅ ⟶ o₅}
    {r₁ : o₀ ⟶ q₁} {r₂ : q₁ ⟶ q₂} {θ : q₂ ⟶ p₂} {r₃ : q₂ ⟶ q₃} {θ' : q₃ ⟶ q₅}
    (ha : x₂ ≫ x₃ = L ≫ y) (hc : y ≫ x₄ ≫ x₅ = s ≫ z ≫ r₅)
    (hb : x₁ ≫ L ≫ s = r₁ ≫ r₂ ≫ θ) (hd : r₃ ≫ θ' = θ ≫ z) (hi : i₀ = 𝟙 _) (hj : j₀ = 𝟙 _) :
    i₀ ≫ x₁ ≫ x₂ ≫ x₃ ≫ x₄ ≫ x₅ = r₁ ≫ j₀ ≫ r₂ ≫ r₃ ≫ θ' ≫ r₅ := by
  rw [hi, hj, Category.id_comp, Category.id_comp, reassoc_of% ha, hc, reassoc_of% hb,
    reassoc_of% hd]

/-- At level `n`, the realized proper/open level comparison of `s.comparison`, followed by the
pro-étale level support realization and the site realization at `X`, is the site realization at
`Y` followed by the étale support realization and the inverse compact-support site comparison,
on étale level complexes with bounded-below realization. -/
theorem Systems.levelComparison_realization (s : Systems l E c) (n : ℕ)
    (B : DerivedCategory (strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n))
    (h : DerivedCategory.TStructure.t.plus
      ((integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj B)) :
    (integralExceptionalProRealization l E Y n).mapDerivedCategory.map
        ((exceptionalSystemLevelComparison s.comparison n).app B) ≫
      (integralExceptionalProLevelSupport l E c s.properOpen n).hom.app
        ((s.siteX.image.level n).inverse.obj B) ≫
      (ProEtale.rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c).map
        ((integralExceptionalSiteDerivedInverse l E X s.ordinary.PX
          (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).hom.app B) =
    (integralExceptionalSiteDerivedInverse l E Y s.ordinary.PY
        (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n).hom.app
        ((s.ordinary.levelFunctor n).obj B) ≫
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) Y).mapDerivedCategory.map
        ((integralExceptionalEtaleSupportComparison l E f c s.ordinary n).hom.app B) ≫
      ((ProEtale.compactSupportSiteComparison
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) c).app
          ⟨(integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj B, h⟩).inv := by
  let A := ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))
  let ρetX := (integralExceptionalEtaleRealization l E X n).mapDerivedCategory
  let ρetZ := (integralExceptionalEtaleRealization l E c.Z n).mapDerivedCategory
  let V := (s.ordinary.levelDerivedOpen n).obj B
  let eO := integralExceptionalEtaleDerivedOpen l E f c s.ordinary n
  let K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} A)) := ⟨ρetX.obj B, h⟩
  let K' := (Etale.openImmersionLowerShriek (ModuleCat.{u + 1} A) c.i).mapDerivedCategoryPlus.obj K
  have hV : DerivedCategory.TStructure.t.plus (ρetZ.obj V) :=
    ObjectProperty.prop_of_iso _ (eO.app B).symm K'.property
  let φ : (⟨ρetZ.obj V, hV⟩ : DerivedCategory.Plus (Sheaf c.Z.smallEtaleTopology
    (ModuleCat.{u + 1} A))) ⟶ K' := ObjectProperty.homMk (eO.hom.app B)
  have ha := (integralExceptionalProLevelProper l E c s.properOpen n).hom.naturality
    ((s.comparison.levelOpenComparison n).hom.app B)
  have hb := s.levelProperComparison_realization l E c n V hV
  have hc := congrArg (ProEtale.lowerStar (ModuleCat.{u + 1} A) c.g).rightDerivedFunctor.map
    (s.levelOpenComparison_realization l E c n B h)
  simp only [Functor.map_comp] at hc
  have hd := (ProEtale.fixedComparisonDirectImageMateι A c.g).naturality φ
  rw [ProEtale.compactSupportSiteComparison_inv_app]
  simp only [exceptionalSystemLevelComparison, integralExceptionalProLevelSupport,
    integralExceptionalEtaleSupportComparison, NatTrans.comp_app, Iso.trans_hom,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.map_comp, Category.id_comp, Category.comp_id, Category.assoc,
    Iso.symm_hom, Functor.comp_map]
  exact levelComparison_chase ha hc hb hd (CategoryTheory.Functor.map_id _ _)
    (CategoryTheory.Functor.map_id _ _)

/-- Conjugating a component of a natural transformation by an isomorphism, after a functor. -/
private theorem nat_cancel₃ {C D E : Type*} [Category C] [Category D] [Category E]
    {F G : C ⥤ D} (α : F ⟶ G) (ρ : D ⥤ E) {X Y : C} (e : X ≅ Y) :
    ρ.map (F.map e.hom) ≫ ρ.map (α.app Y) ≫ ρ.map (G.map e.inv) = ρ.map (α.app X) := by
  simp only [← ρ.map_comp, α.naturality_assoc, ← G.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- Conjugating a factored component of a natural transformation by an isomorphism, after a
functor. -/
private theorem nat_cancel {C D E : Type*} [Category C] [Category D] [Category E]
    {F G : C ⥤ D} (α : F ⟶ G) (ρ : D ⥤ E) {X Y : C} (e : X ≅ Y) {Z : E}
    {u : ρ.obj (F.obj Y) ⟶ Z} {v : Z ⟶ ρ.obj (G.obj Y)} (h : ρ.map (α.app Y) = u ≫ v) :
    ρ.map (F.map e.hom) ≫ u ≫ v ≫ ρ.map (G.map e.inv) = ρ.map (α.app X) := by
  rw [← reassoc_of% h, nat_cancel₃]

/-- The diagram chase reducing `Systems.supportMap_levelFixed` to
`Systems.levelComparison_realization`, in an arbitrary category. -/
private theorem supportMap_chase {C : Type*} [Category C]
    {a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ a₁₁ a₁₂ b₁ b₂ b₃ b₄ b₅ b₆ b₇ q₁ q₂ q₃ q₄ q₆ q₇
      : C}
    {sm₁ : a₀ ⟶ a₁} {sm₂ : a₁ ⟶ a₂} {sm₃ : a₂ ⟶ a₃} {jt : a₃ ⟶ a₄} {m₄ : a₄ ⟶ a₅}
    {m₅ : a₅ ⟶ a₆} {m₆ : a₆ ⟶ a₇} {zi : a₇ ⟶ a₈} {zh : a₈ ⟶ a₇} {m₇ : a₇ ⟶ a₉}
    {m₈ : a₉ ⟶ a₁₀} {m₉ : a₁₀ ⟶ a₁₁} {m₁₀ : a₁₁ ⟶ a₁₂}
    {js : a₀ ⟶ b₁} {r₁ : b₁ ⟶ b₂} {r₂ : b₂ ⟶ b₃} {r₃ : b₃ ⟶ b₄} {r₄ : b₄ ⟶ b₅} {r₅ : b₅ ⟶ b₆}
    {r₆ : b₆ ⟶ b₇} {r₇ : b₇ ⟶ a₁₁} {r₈ : a₁₁ ⟶ a₁₂}
    {p₁ : b₁ ⟶ q₁} {p₂ : q₁ ⟶ q₂} {p₃ : q₂ ⟶ a₄} {e : q₂ ⟶ a₆} {d₁ : a₆ ⟶ q₃} {d₂ : q₃ ⟶ q₄}
    {lp : q₄ ⟶ a₁₀} {pse : q₁ ⟶ q₄} {lx : q₄ ⟶ a₁₁} {wf : q₄ ⟶ q₆} {wfi : q₆ ⟶ q₄}
    {li : b₂ ⟶ q₇} {lc : q₇ ⟶ q₆} {lb : q₆ ⟶ b₇} {sY : q₇ ⟶ b₄} {sX : b₇ ⟶ b₆}
    (hI : sm₁ ≫ sm₂ ≫ sm₃ ≫ jt = js ≫ p₁ ≫ p₂ ≫ p₃)
    (h₃₄₅ : p₃ ≫ m₄ ≫ m₅ = e) (hz : zi ≫ zh = 𝟙 _) (hP : d₁ ≫ d₂ ≫ lp = m₆ ≫ m₇ ≫ m₈)
    (hmid : p₂ ≫ e ≫ d₁ ≫ d₂ = pse) (hΛ : lp ≫ m₉ = lx)
    (hS : p₁ ≫ pse ≫ wf = r₁ ≫ li ≫ lc) (hw : wf ≫ wfi = 𝟙 _) (hn : wfi ≫ lx = lb ≫ r₇)
    (hY : li ≫ sY = r₂ ≫ r₃) (hcube : lc ≫ lb ≫ sX = sY ≫ r₄ ≫ r₅) (hX : sX ≫ r₆ = 𝟙 _)
    (hm : m₁₀ = r₈) :
    sm₁ ≫ sm₂ ≫ sm₃ ≫ jt ≫ m₄ ≫ m₅ ≫ m₆ ≫ zi ≫ zh ≫ m₇ ≫ m₈ ≫ m₉ ≫ m₁₀ =
      js ≫ r₁ ≫ r₂ ≫ r₃ ≫ r₄ ≫ r₅ ≫ r₆ ≫ r₇ ≫ r₈ := by
  rw [reassoc_of% hI, reassoc_of% h₃₄₅, reassoc_of% hz, ← reassoc_of% hP, reassoc_of% hΛ,
    reassoc_of% hmid, ← hm, ← reassoc_of% hY, ← reassoc_of% hcube, reassoc_of% hX]
  have h₁ : pse ≫ lx = pse ≫ wf ≫ wfi ≫ lx := by rw [reassoc_of% hw]
  rw [reassoc_of% h₁, reassoc_of% hS, reassoc_of% hn]

/-- The support map followed by the pro-étale identification, on fixed pro-étale sheaves: the
étale support map and the coordinate counit at `c.Z`, followed by `Systems.properLevelFixed`
and the direct image of `Systems.openLevelFixed`, is the fixed form of
`Systems.supportProjection`. -/
theorem Systems.supportMap_levelFixed (s : Systems l E c)
    (A : DerivedCategory (strictEtaleCoefficientSystem X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E))) (n : ℕ)
    (h : DerivedCategory.TStructure.t.plus
      ((integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj
        ((s.ordinary.PX.evaluation n).obj A))) :
    (sfIntrinsicDerivedEquivalence Y (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E Y n).map (s.supportMap l E c A) ≫
          (coefficientSequenceDerivedEvaluation l E Y n).map
            ((coordinates l E Y).inverse.map (s.properOpen.val.properDerived.system.direct.map
            ((coordinates l E c.Z).counitIso.inv.app (s.properOpen.val.derivedOpen.obj
              ((coordinates l E X).functor.obj (s.etaleInput l E c A))))))) ≫
      (s.properLevelFixed l E c n (s.properOpen.val.derivedOpen.obj
        ((coordinates l E X).functor.obj (s.etaleInput l E c A)))).hom ≫
      (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1}
        (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor.map
        (s.openLevelFixed l E c n (s.siteX.image.system.inverse.obj A)).hom =
    (integralExceptionalCoordinatesInvFixed l E Y s.siteY.proEvaluation
        (s.siteY.image.system.inverse.obj (s.ordinary.functor.obj A)) n ≪≫
      (integralExceptionalProRealization l E Y n).mapDerivedCategory.mapIso
        ((s.siteY.image.inverseEvaluation n).app (s.ordinary.functor.obj A)) ≪≫
      (integralExceptionalSiteDerivedInverse l E Y s.ordinary.PY
        (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n).app
        ((s.ordinary.PY.evaluation n).obj (s.ordinary.functor.obj A)) ≪≫
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) Y).mapDerivedCategory.mapIso
        ((integralExceptionalEtaleRealization l E Y n).mapDerivedCategory.mapIso
          ((s.ordinary.evaluation n).app A) ≪≫
          (integralExceptionalEtaleSupportComparison l E f c s.ordinary n).app
            ((s.ordinary.PX.evaluation n).obj A)) ≪≫
      ((ProEtale.compactSupportSiteComparison
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) c).app
          ⟨(integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj
            ((s.ordinary.PX.evaluation n).obj A), h⟩).symm ≪≫
      (ProEtale.rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c).mapIso
        (integralExceptionalCoordinatesInvFixed l E X s.siteX.proEvaluation
            (s.siteX.image.system.inverse.obj A) n ≪≫
          (integralExceptionalProRealization l E X n).mapDerivedCategory.mapIso
            ((s.siteX.image.inverseEvaluation n).app A) ≪≫
          (integralExceptionalSiteDerivedInverse l E X s.ordinary.PX
            (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).app
            ((s.ordinary.PX.evaluation n).obj A)).symm).hom := by
  obtain ⟨-, -, hfinite, -⟩ := exceptionalStages l E
  let (k : ℕ) : Finite (integralExceptionalIntegers l E ⧸
      (Ideal.span ({integralExceptionalUniformizer l E} : Set _)) ^ (k + 1)) := hfinite k
  have hS₁ := (exceptionalProperOpenOriginProperties s.right s.siteX s.siteY s.siteZ
    s.transport.val.siteX s.transport.val.siteY s.transport.val.siteZ s.properOpen
    s.comparison).2.2.2.2.2 n A
  let N := s.siteX.image.system.inverse.obj A
  let M := s.properOpen.val.derivedOpen.obj
    ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N))
  let ρY := (integralExceptionalProRealization l E Y n).mapDerivedCategory
  let PYe := s.siteY.proEvaluation.evaluation n
  let PZe := s.siteZ.proEvaluation.evaluation n
  let PXe := s.siteX.proEvaluation.evaluation n
  let dir := s.properOpen.val.properDerived.system.direct
  let dirL := (s.properOpen.val.properDerived.level n).direct
  let dEv := s.properOpen.val.properDerived.directEvaluation n
  let W := s.properOpen.val.levelDerivedOpen n ⋙ dirL
  let Rg := (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1}
    (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor
  let Fs := ProEtale.rightDerivedLowerShriekOfCompactification (ModuleCat.{u + 1}
    (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c
  let q₁ := (s.properOpen.val.openDerivedEvaluation n).hom.app
    ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N))
  let q₂ := (s.properOpen.val.levelDerivedOpen n).map
    (PXe.map ((coordinates l E X).counitIso.hom.app N))
  let sY := integralExceptionalSiteDerivedInverse l E Y s.ordinary.PY
    (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n
  let sX := integralExceptionalSiteDerivedInverse l E X s.ordinary.PX
    (Systems.siteRealization l E X s.ordinary.PX s.siteX) n
  let Λ := integralExceptionalProLevelSupport l E c s.properOpen n
  have hI := integralExceptionalCoordinatesInvFixed_naturality l E Y s.siteY.proEvaluation
    ((exceptionalSystemComparison s.comparison).app A ≫
      (exceptionalProSupport s.properOpen).map ((coordinates l E X).counitIso.inv.app N) ≫
      dir.map ((coordinates l E c.Z).counitIso.inv.app M)) n
  simp only [Functor.map_comp, Category.assoc] at hI
  have h₃₄₅ : ρY.map (PYe.map (dir.map ((coordinates l E c.Z).counitIso.inv.app M))) ≫
      ρY.map (dEv.hom.app
        ((coordinates l E c.Z).functor.obj ((coordinates l E c.Z).inverse.obj M))) ≫
      ρY.map (dirL.map (PZe.map ((coordinates l E c.Z).counitIso.hom.app M))) =
      ρY.map (dEv.hom.app M) := by
    exact nat_cancel₃ dEv.hom ρY ((coordinates l E c.Z).counitIso.app M).symm
  have hz : Rg.map (integralExceptionalCoordinatesInvFixed l E c.Z s.siteZ.proEvaluation M n).inv ≫
      Rg.map (integralExceptionalCoordinatesInvFixed l E c.Z s.siteZ.proEvaluation M n).hom =
      𝟙 _ := by
    exact (Rg.mapIso (integralExceptionalCoordinatesInvFixed l E c.Z s.siteZ.proEvaluation M
      n)).inv_hom_id
  have hP : ρY.map (dirL.map q₁) ≫ ρY.map (dirL.map q₂) ≫
      (integralExceptionalProLevelProper l E c s.properOpen n).hom.app
        ((s.properOpen.val.levelDerivedOpen n).obj (PXe.obj N)) =
      (integralExceptionalProLevelProper l E c s.properOpen n).hom.app (PZe.obj M) ≫
      Rg.map ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map q₁) ≫
      Rg.map ((integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map q₂) := by
    have hn := (integralExceptionalProLevelProper l E c s.properOpen n).hom.naturality (q₁ ≫ q₂)
    simp only [Functor.comp_map, Functor.map_comp, Category.assoc] at hn
    exact hn
  have hmid : ρY.map (PYe.map ((exceptionalProSupport s.properOpen).map
        ((coordinates l E X).counitIso.inv.app N))) ≫ ρY.map (dEv.hom.app M) ≫
      ρY.map (dirL.map q₁) ≫ ρY.map (dirL.map q₂) =
      ρY.map ((exceptionalProSupportEvaluation s.properOpen n).hom.app N) := by
    have he : (exceptionalProSupportEvaluation s.properOpen n).hom.app
        ((coordinates l E X).functor.obj ((coordinates l E X).inverse.obj N)) =
        dEv.hom.app M ≫ dirL.map q₁ := by
      simp only [Functor.comp_obj, exceptionalProSupportEvaluation, Functor.id_obj, Iso.trans_hom,
        Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, NatTrans.comp_app,
        Functor.associator_hom_app, Functor.whiskerLeft_app, Functor.associator_inv_app,
        Functor.whiskerRight_app, Category.comp_id, Category.id_comp, M, dirL, dEv, q₁]
      exact Category.id_comp _
    exact nat_cancel (exceptionalProSupportEvaluation s.properOpen n).hom ρY
      ((coordinates l E X).counitIso.app N).symm ((congrArg ρY.map he).trans (ρY.map_comp _ _))
  have hΛ : (integralExceptionalProLevelProper l E c s.properOpen n).hom.app
        ((s.properOpen.val.levelDerivedOpen n).obj (PXe.obj N)) ≫
      Rg.map ((integralExceptionalProLevelOpen l E c s.properOpen n).hom.app (PXe.obj N)) =
      Λ.hom.app (PXe.obj N) := by
    simp [Λ, integralExceptionalProLevelSupport, Rg]
  have hS := congrArg ρY.map hS₁
  simp only [Functor.map_comp] at hS
  have hw : ρY.map (W.map ((s.siteX.image.inverseEvaluation n).hom.app A)) ≫
      ρY.map (W.map ((s.siteX.image.inverseEvaluation n).inv.app A)) = 𝟙 _ := by
    exact ((W ⋙ ρY).mapIso ((s.siteX.image.inverseEvaluation n).app A)).hom_inv_id
  have hn : ρY.map (W.map ((s.siteX.image.inverseEvaluation n).inv.app A)) ≫
      Λ.hom.app (PXe.obj N) =
      Λ.hom.app ((s.siteX.image.level n).inverse.obj ((s.ordinary.PX.evaluation n).obj A)) ≫
      Fs.map ((integralExceptionalProRealization l E X n).mapDerivedCategory.map
        ((s.siteX.image.inverseEvaluation n).inv.app A)) :=
    Λ.hom.naturality ((s.siteX.image.inverseEvaluation n).inv.app A)
  have hY : ρY.map ((s.siteY.image.level n).inverse.map ((s.ordinary.evaluation n).hom.app A)) ≫
      sY.hom.app ((s.ordinary.levelFunctor n).obj ((s.ordinary.PX.evaluation n).obj A)) =
      sY.hom.app ((s.ordinary.PY.evaluation n).obj (s.ordinary.functor.obj A)) ≫
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) Y).mapDerivedCategory.map
        ((integralExceptionalEtaleRealization l E Y n).mapDerivedCategory.map
          ((s.ordinary.evaluation n).hom.app A)) :=
    sY.hom.naturality ((s.ordinary.evaluation n).hom.app A)
  have hcube := s.levelComparison_realization l E c n ((s.ordinary.PX.evaluation n).obj A) h
  have hX : Fs.map (sX.hom.app ((s.ordinary.PX.evaluation n).obj A)) ≫
      Fs.map (sX.inv.app ((s.ordinary.PX.evaluation n).obj A)) = 𝟙 _ := by
    exact (Fs.mapIso (sX.app ((s.ordinary.PX.evaluation n).obj A))).hom_inv_id
  simp only [Systems.properLevelFixed, Systems.openLevelFixed, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.app_hom, Iso.app_inv, Functor.map_comp,
    Category.assoc, Systems.supportMap, Iso.trans_inv]
  exact supportMap_chase hI h₃₄₅ hz hP hmid hΛ hS hw hn hY hcube hX rfl

/-- The intrinsic compact-support comparison is the intrinsic open comparison followed by the
intrinsic direct-image comparison. -/
theorem sfIntrinsicCompactSupportComparison_inv_app (n : ℕ)
    (K : DerivedCategory (Sheaf (ProEt.topology X) (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))) :
    (ProEtale.sfIntrinsicCompactSupportComparison
        (Padic.coefficientExtensionRing l E (n + 1)) c).inv.app K =
      (sfIntrinsicDerivedDirectImageComparison c.g
          (Padic.coefficientExtensionRing l E (n + 1))).inv.app
        ((ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.obj
          K) ≫
      (proEtaleConstantDerivedDirectImage c.g (Padic.coefficientExtensionRing l E (n + 1))).map
        ((sfIntrinsicDerivedOpenComparison l E c n).inv.app K) := by
  simp [ProEtale.sfIntrinsicCompactSupportComparison, sfIntrinsicDerivedOpenComparison]

/-- Cancellation of intrinsic equivalences around an intrinsic direct-image comparison. -/
private theorem intrinsic_cancel {IY FY IZ FZ IX : Type*} [Category IY] [Category FY]
    [Category IZ] [Category FZ] [Category IX] (EYf : FY ⥤ IY) (EYi : IY ⥤ FY)
    (cY : EYi ⋙ EYf ≅ 𝟭 IY) (EZf : FZ ⥤ IZ) (EZi : IZ ⥤ FZ) (cZ : EZi ⋙ EZf ≅ 𝟭 IZ)
    (g : IZ ⥤ IY) (Rg : FZ ⥤ FY) (d : EZf ⋙ g ≅ Rg ⋙ EYf) (i : IX ⥤ IZ) {x₀ x₁ x₂ : IY}
    {z : IZ} {w : FZ} {v y : IX} (a : x₀ ⟶ x₁) (b : x₁ ⟶ x₂)
    (P : EYi.obj x₂ ⟶ Rg.obj (EZi.obj z)) (O : EZi.obj z ⟶ w) (t : EZf.obj w ⟶ i.obj v)
    (k : v ⟶ y) {cs : EYf.obj (Rg.obj w) ⟶ g.obj (i.obj v)} (hcs : cs = d.inv.app w ≫ g.map t) :
    a ≫ b ≫ (cY.inv.app x₂ ≫ EYf.map P ≫ d.inv.app (EZi.obj z) ≫ g.map (cZ.hom.app z)) ≫
      g.map (cZ.inv.app z ≫ EZf.map O ≫ t ≫ i.map k) =
    cY.inv.app x₀ ≫ EYf.map (EYi.map (a ≫ b) ≫ P ≫ Rg.map O) ≫ cs ≫ (i ⋙ g).map k := by
  have h₁ := cY.inv.naturality a
  have h₂ := cY.inv.naturality b
  have h₃ := d.inv.naturality O
  simp only [Functor.id_map, Functor.comp_map] at h₁ h₂ h₃
  simp only [hcs, Functor.map_comp, Category.assoc, Functor.comp_map]
  rw [reassoc_of% h₂, reassoc_of% h₁, ← g.map_comp_assoc, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← reassoc_of% h₃]

/-- The étale proper/open comparison `Systems.supportMap`, evaluated at level `n` and followed
by the pro-étale identification `Systems.supportLevelRealization`, is the finite proper/open
projection `Systems.supportProjection`. -/
theorem Systems.supportMap_levelRealization (s : Systems l E c)
    (A : DerivedCategory (strictEtaleCoefficientSystem X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E))) (n : ℕ)
    (h : DerivedCategory.TStructure.t.plus
      ((integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj
        ((s.ordinary.PX.evaluation n).obj A))) :
    (coefficientSequenceDerivedEvaluation l E Y n).map (s.supportMap l E c A) ≫
      (s.supportLevelRealization l E c n (s.siteX.image.system.inverse.obj A)).hom =
    (s.supportProjection l E c A n h).hom := by
  have hf := s.supportMap_levelFixed l E c A n h
  have hR : (s.supportProjection l E c A n h).hom =
      (sfIntrinsicDerivedEquivalence Y
        (Padic.coefficientExtensionRing l E (n + 1))).counitIso.inv.app _ ≫
      (sfIntrinsicDerivedEquivalence Y (Padic.coefficientExtensionRing l E (n + 1))).functor.map
        ((sfIntrinsicDerivedEquivalence Y (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E Y n).map (s.supportMap l E c A) ≫
          (coefficientSequenceDerivedEvaluation l E Y n).map
            ((coordinates l E Y).inverse.map (s.properOpen.val.properDerived.system.direct.map
            ((coordinates l E c.Z).counitIso.inv.app (s.properOpen.val.derivedOpen.obj
              ((coordinates l E X).functor.obj (s.etaleInput l E c A))))))) ≫
        (s.properLevelFixed l E c n (s.properOpen.val.derivedOpen.obj
          ((coordinates l E X).functor.obj (s.etaleInput l E c A)))).hom ≫
        (ProEtale.lowerStar (ModuleCat.{u + 1} (ULift.{u + 1}
          (Padic.coefficientExtensionRing l E (n + 1)))) c.g).rightDerivedFunctor.map
          (s.openLevelFixed l E c n (s.siteX.image.system.inverse.obj A)).hom) ≫
      (ProEtale.sfIntrinsicCompactSupportComparison
        (Padic.coefficientExtensionRing l E (n + 1)) c).inv.app _ ≫
      (sfAmbientCompactSupportCandidate (Padic.coefficientExtensionRing l E (n + 1)) c).map
        ((sfIntrinsicDerivedEquivalence X
          (Padic.coefficientExtensionRing l E (n + 1))).counitIso.hom.app _) := by
    rw [hf]
    simp only [Systems.supportProjection, Iso.trans_hom, Iso.symm_hom, Iso.app_hom, Iso.app_inv,
      Functor.mapIso_hom, Category.assoc]
    rfl
  rw [hR]
  exact intrinsic_cancel _ _
    (sfIntrinsicDerivedEquivalence Y (Padic.coefficientExtensionRing l E (n + 1))).counitIso
    _ _ (sfIntrinsicDerivedEquivalence c.Z (Padic.coefficientExtensionRing l E (n + 1))).counitIso
    _ _ (sfIntrinsicDerivedDirectImageComparison c.g (Padic.coefficientExtensionRing l E (n + 1)))
    _ _ _ _ _ _ _ (sfIntrinsicCompactSupportComparison_inv_app l E c n _)

/-- `systemLeftBridge` is normalized against the finite proper/open projections
`Systems.supportProjection`. -/
theorem systemLeftBridge_normalization (s : Systems l E c) (o : Operations l E)
    (A : DerivedCategory (strictEtaleCoefficientSystem X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E))) (n : ℕ)
    (h : DerivedCategory.TStructure.t.plus
      ((integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj
        ((s.ordinary.PX.evaluation n).obj A))) :
    (coefficientSequenceDerivedEvaluation l E Y n).map
        (s.supportMap l E c A ≫ (systemLeftBridge l E c s o).hom.app (s.etaleInput l E c A)) ≫
      (supportEvaluation l E o c n).hom.app (s.etaleInput l E c A) =
    (s.supportProjection l E c A n h).hom := by
  rw [Functor.map_comp, Category.assoc]
  exact (congrArg _ (systemLeftBridge_levelRealization l E c s o n
    (s.siteX.image.system.inverse.obj A))).trans (s.supportMap_levelRealization l E c A n h)

end WeilConjectures.ExceptionalIntegralReconstruction
