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
# The proper level square of the étale proper/open comparison

At level `n`, the realized mate of the level proper square of a system of compactification data,
followed by the pro-étale level proper realization, agrees with the étale direct-image realization
and the direct-image site mate (`Systems.levelProperComparison_realization`).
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

end WeilConjectures.ExceptionalIntegralReconstruction
