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
# The open level square of the étale proper/open comparison

At level `n`, the realized level open comparison of a system of compactification data, followed
by the pro-étale level open realization, agrees with the étale open realization and the
open-extension site comparison (`Systems.levelOpenComparison_realization`).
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

end WeilConjectures.ExceptionalIntegralReconstruction
