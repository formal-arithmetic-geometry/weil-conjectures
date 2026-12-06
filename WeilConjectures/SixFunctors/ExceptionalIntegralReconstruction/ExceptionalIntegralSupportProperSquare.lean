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
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportProperSquareEtale
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportProperSquareOrdinary
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportProperSquareSite
import WeilConjectures.CategoryTheory.ProperBaseChange.ExchangeMateCube

/-!
# The proper level square of the étale proper/open comparison

At level `n`, the realized mate of the level proper square of a system of compactification data,
followed by the pro-étale level proper realization, agrees with the étale direct-image realization
and the direct-image site mate (`Systems.levelProperComparison_realization`).

## Implementation details

The three direct-image realizations are mates of inverse-image realizations: the pro-étale one by
its counit equation, the étale one by `integralExceptionalEtaleDerivedRight_hom_app_eq_mateEquiv`,
and the direct-image site mate by `fixedComparisonDirectImageMateι_app_eq`. The statement is
therefore `exchangeMate_cube` for the cube of derived inverse images, whose commutativity is
checked on representatives (`derivedCube_inv_of_representative`) and reduces to the ordinary cube
`Systems.properLevelInverseCube`.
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

/-- The derived cube of the level proper square: the level inverse-image realizations, the derived
site realizations at `Y` and `c.Z` and the comparison `g^* ν_Y^* ≅ ν_Z^* g^*` are compatible with
the derived level proper square, in the form of the hypothesis of `exchangeMate_cube`. -/
private theorem Systems.properLevelDerivedCube (s : Systems l E c) (n : ℕ)
    (W : DerivedCategory (strictEtaleLevel Y (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n)) :
    (ProEtale.upperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).mapDerivedCategory.map
        ((integralExceptionalSiteDerivedInverse l E Y s.ordinary.PY
          (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n).inv.app W) ≫
      (integralExceptionalProLevelInverse l E c.g s.properOpen.val.properImage n
        (s.properOpen.val.properDerived.level n)).inv.app
        ((s.siteY.image.level n).inverse.obj W) ≫
      (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
        ((s.comparison.properSquare.derivedLevel n).hom.app W) =
    (ProEtale.unboundedDirectImagePullbackIso
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) c.g).hom.app
        ((integralExceptionalEtaleRealization l E Y n).mapDerivedCategory.obj W) ≫
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z).mapDerivedCategory.map
        ((integralExceptionalEtaleLevelInverse l E c.g s.ordinary.properImage n
          (s.ordinary.properDerived.level n)).inv.app W) ≫
      (integralExceptionalSiteDerivedInverse l E c.Z s.ordinary.PZ
        (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).inv.app
        ((s.ordinary.properDerived.level n).inverse.obj W) :=
  derivedCube_inv_of_representative (s.comparison.properSquare.property.2.2.1 n)
    (integralExceptionalSiteDerivedInverse_isRepresentativeSquare l E Y s.ordinary.PY
      (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n)
    (integralExceptionalSiteDerivedInverse_isRepresentativeSquare l E c.Z s.ordinary.PZ
      (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n)
    (integralExceptionalProLevelInverse_hom_app_Q l E c.g s.properOpen.val.properImage n
      (s.properOpen.val.properDerived.level n))
    (integralExceptionalEtaleLevelInverse_hom_app_Q l E c.g s.ordinary.properImage n
      (s.ordinary.properDerived.level n))
    (isRepresentativeSquare_mapDerivedCategory _)
    (Systems.properLevelInverseCube l E c s n) W

/-- The pro-étale level proper realization is the mate of the inverse of the level inverse-image
realization. -/
private theorem integralExceptionalProLevelProper_hom_app_eq_mateEquiv
    {PX : ExceptionalProEvaluation X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)}
    {PY : ExceptionalProEvaluation Y (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)}
    {PZ : ExceptionalProEvaluation c.Z (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E)}
    (P : ExceptionalProCompactSupport (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) c PX PY PZ) (n : ℕ)
    (W : DerivedCategory (coefficientLevelModules (J := Scheme.ProEt.topology c.Z)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n)) :
    (mateEquiv (P.val.properDerived.level n).adjunction
      (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
        ).mapDerivedCategoryRightDerivedAdjunction
      (.mk _ _ _ _ (integralExceptionalProLevelInverse l E c.g P.val.properImage n
        (P.val.properDerived.level n)).inv)).app W =
      (integralExceptionalProLevelProper l E c P n).hom.app W := by
  apply ((ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
    (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
    ).mapDerivedCategoryRightDerivedAdjunction.homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, mateEquiv_counit,
    ← integralExceptionalProLevelProper_counit l E c P n, Iso.inv_hom_id_app_assoc]

/-- On a bounded below object, the canonical direct-image mate is the mate of the comparison of
inverse images. -/
private theorem fixedComparisonDirectImageMateι_app_eq_mateEquiv (n : ℕ)
    (K : DerivedCategory.Plus (Sheaf c.Z.smallEtaleTopology (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))) :
    (mateEquiv (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
        ).mapDerivedCategoryRightDerivedAdjunction
      (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
        ).mapDerivedCategoryRightDerivedAdjunction
      (.mk _ _ _ _ (ProEtale.unboundedDirectImagePullbackIso
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) c.g).hom)).app K.obj =
      (ProEtale.fixedComparisonDirectImageMateι
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) c.g).app K := by
  rw [ProEtale.fixedComparisonDirectImageMateι_app_eq, mateEquiv_app_eq_homEquiv]
  rfl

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
  have key := exchangeMate_cube (s.ordinary.properDerived.level n).adjunction
    (s.properOpen.val.properDerived.level n).adjunction
    (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
      ).mapDerivedCategoryRightDerivedAdjunction
    (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g
      ).mapDerivedCategoryRightDerivedAdjunction
    (integralExceptionalEtaleRealization l E Y n).mapDerivedCategory
    (integralExceptionalEtaleRealization l E c.Z n).mapDerivedCategory
    (integralExceptionalProRealization l E Y n).mapDerivedCategory
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory
    (integralExceptionalEtaleLevelInverse l E c.g s.ordinary.properImage n
      (s.ordinary.properDerived.level n))
    (integralExceptionalSiteDerivedInverse l E Y s.ordinary.PY
      (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n)
    (integralExceptionalSiteDerivedInverse l E c.Z s.ordinary.PZ
      (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n)
    (integralExceptionalProLevelInverse l E c.g s.properOpen.val.properImage n
      (s.properOpen.val.properDerived.level n))
    (s.comparison.properSquare.derivedLevel n).hom
    (ProEtale.unboundedDirectImagePullbackIso
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) c.g).hom
    (Systems.properLevelDerivedCube l E c s n) V
  rw [← integralExceptionalEtaleDerivedRight_hom_app_eq_mateEquiv,
    integralExceptionalProLevelProper_hom_app_eq_mateEquiv,
    fixedComparisonDirectImageMateι_app_eq_mateEquiv l E c n ⟨_, h⟩] at key
  exact key

end WeilConjectures.ExceptionalIntegralReconstruction
