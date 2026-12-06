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
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportOpenSquareChase
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportOpenSquareOrdinary
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportOpenSquareRepresentative
import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProLevelOpenRepresentative
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalDerivedSiteRealization

/-!
# The open level square of the étale proper/open comparison

At level `n`, the realized level open comparison of a system of compactification data, followed
by the pro-étale level open realization, agrees with the étale open realization and the
open-extension site comparison (`Systems.levelOpenComparison_realization`).

## Implementation details

Both sides are components of natural transformations, so it suffices to compare them on images
of cochain complexes (`OpenSquare.levelOpenComparison_realization_Q`). There, every derived
comparison is fixed by its representative equation: the level open comparison is the ordinary
mate of the level inverse-image square (`OpenSquare.levelOpenComparison_inv_app_Q`), and the
open-extension site comparison is induced by the ordinary comparison of extensions by zero
(`OpenSquare.plusExtension_hom_app`, `OpenSquare.extension_fac`). The resulting ordinary
square is `OpenSquare.ordinarySquare`.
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

namespace OpenSquare

attribute [local irreducible] integralExceptionalProRealization integralExceptionalEtaleRealization
  ProEtale.openImmersionLowerShriek ProEtale.comparisonUpperStar

/-- `Systems.levelOpenComparison_realization` on the image of a cochain complex, with the
open-extension site comparison on unbounded derived categories. -/
theorem levelOpenComparison_realization_Q (s : Systems l E c) (n : ℕ)
    (P : CochainComplex (strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) ℤ) :
    (integralExceptionalProRealization l E c.Z n).mapDerivedCategory.map
        ((s.comparison.levelOpenComparison n).hom.app (DerivedCategory.Q.obj P)) ≫
      (integralExceptionalProLevelOpen l E c s.properOpen n).hom.app
        ((s.siteX.image.level n).inverse.obj (DerivedCategory.Q.obj P)) ≫
      (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapDerivedCategory.map
        ((integralExceptionalSiteDerivedInverse l E X s.ordinary.PX
          (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).hom.app
            (DerivedCategory.Q.obj P)) =
    (integralExceptionalSiteDerivedInverse l E c.Z s.ordinary.PZ
        (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).hom.app
        ((s.ordinary.levelDerivedOpen n).obj (DerivedCategory.Q.obj P)) ≫
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z).mapDerivedCategory.map
        ((integralExceptionalEtaleDerivedOpen l E f c s.ordinary n).hom.app
          (DerivedCategory.Q.obj P)) ≫
      (Functor.mapDerivedCategoryCompIso (Etale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)
        (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z)).hom.app
          ((integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)) ≫
      (Functor.mapDerivedCategoryNatIso (ProEtale.openImmersionLowerShriekComparisonUpperStarIso
        (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))
          c.i)).hom.app
          ((integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)) ≫
      (Functor.mapDerivedCategoryCompIso (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) X)
        (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).inv.app
          ((integralExceptionalEtaleRealization l E X n).mapDerivedCategory.obj
            (DerivedCategory.Q.obj P)) := by
  let MA := ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))
  let ρeX := integralExceptionalEtaleRealization l E X n
  let ρeZ := integralExceptionalEtaleRealization l E c.Z n
  let ρpX := integralExceptionalProRealization l E X n
  let ρpZ := integralExceptionalProRealization l E c.Z n
  let Ie := Etale.openImmersionLowerShriek MA c.i
  let Ip := ProEtale.openImmersionLowerShriek MA c.i
  let νX := ProEtale.comparisonUpperStar MA X
  let νZ := ProEtale.comparisonUpperStar MA c.Z
  let je := s.ordinary.val.levelOpen n
  let CX := (s.siteX.ordinary.lift n).modules
  let CZ := (s.siteZ.ordinary.lift n).modules
  let jp := s.properOpen.val.levelOpen n
  let sX := integralExceptionalSiteInverse l E X s.ordinary.PX
    (Systems.siteRealization l E X s.ordinary.PX s.siteX) n
  let sXD := integralExceptionalSiteDerivedInverse l E X s.ordinary.PX
    (Systems.siteRealization l E X s.ordinary.PX s.siteX) n
  let sZD := integralExceptionalSiteDerivedInverse l E c.Z s.ordinary.PZ
    (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n
  let oe := integralExceptionalEtaleOpen l E f c s.ordinary n
  let oeD := integralExceptionalEtaleDerivedOpen l E f c s.ordinary n
  let PLO := integralExceptionalProLevelOpen l E c s.properOpen n
  let x := ProEtale.openImmersionLowerShriekComparisonUpperStarIso MA c.i
  let τ := (mateEquiv (s.ordinary.val.levelOpenAdjunction n)
    (s.properOpen.val.levelOpenAdjunction n)).symm
    (.mk _ _ _ _ (s.comparison.openSquare.level n).inv)
  let fje := s.ordinary.val.levelOpenFactors n
  let fjp := s.properOpen.val.levelOpenFactors n
  let fCX := (s.siteX.image.level n).inverseFactors
  let fCZ := (s.siteZ.image.level n).inverseFactors
  let Q := DerivedCategory.Q (C := strictEtaleLevel X (integralExceptionalIntegers l E)
    (integralExceptionalUniformizer l E) n)
  let K' := (ρeX.mapHomologicalComplex (.up ℤ)).obj P
  let J := (CX.mapHomologicalComplex (.up ℤ)).obj P
  let J' := (je.mapHomologicalComplex (.up ℤ)).obj P
  have h3 : Ip.mapDerivedCategory.map (sXD.hom.app (Q.obj P)) ≫
      Ip.mapDerivedCategory.map
        (νX.mapDerivedCategory.map (ρeX.mapDerivedCategoryFactors.hom.app P)) ≫
      Ip.mapDerivedCategory.map (νX.mapDerivedCategoryFactors.hom.app K') =
      Ip.mapDerivedCategory.map (ρpX.mapDerivedCategory.map (fCX.hom.app P)) ≫
      Ip.mapDerivedCategory.map (ρpX.mapDerivedCategoryFactors.hom.app J) ≫
      Ip.mapDerivedCategory.map (DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex sX.hom (.up ℤ)).app P)) := by
    have h := (integralExceptionalSiteDerivedInverse_existsUnique l E X s.ordinary.PX
      (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).choose_spec.1 P
    simp only [← Functor.map_comp]
    exact congrArg Ip.mapDerivedCategory.map h
  have hIp : Ip.mapDerivedCategory.map (DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex sX.hom (.up ℤ)).app P)) ≫
      Ip.mapDerivedCategoryFactors.hom.app ((νX.mapHomologicalComplex (.up ℤ)).obj K') =
      Ip.mapDerivedCategoryFactors.hom.app ((ρpX.mapHomologicalComplex (.up ℤ)).obj J) ≫
      DerivedCategory.Q.map ((Ip.mapHomologicalComplex (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex sX.hom (.up ℤ)).app P)) :=
    Ip.mapDerivedCategoryFactors.hom.naturality _
  have hPLO : PLO.hom.app ((s.siteX.image.level n).inverse.obj (Q.obj P)) ≫
      Ip.mapDerivedCategory.map (ρpX.mapDerivedCategory.map (fCX.hom.app P)) =
      ρpZ.mapDerivedCategory.map ((s.properOpen.val.levelDerivedOpen n).map (fCX.hom.app P)) ≫
      PLO.hom.app (DerivedCategory.Q.obj J) :=
    (PLO.hom.naturality (fCX.hom.app P)).symm
  have h2 := integralExceptionalProLevelOpen_hom_app_Q l E c s.properOpen n J
  have hO := congrArg DerivedCategory.Q.map (ordinarySquare_complex l E c s n P)
  simp only [Functor.map_comp] at hO
  have hρ : ρpZ.mapDerivedCategoryFactors.hom.app ((jp.mapHomologicalComplex (.up ℤ)).obj J) ≫
      DerivedCategory.Q.map ((ρpZ.mapHomologicalComplex (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app P)) =
      ρpZ.mapDerivedCategory.map (DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app P)) ≫
      ρpZ.mapDerivedCategoryFactors.hom.app ((CZ.mapHomologicalComplex (.up ℤ)).obj J') :=
    (ρpZ.mapDerivedCategoryFactors.hom.naturality _).symm
  have h1 : ρpZ.mapDerivedCategory.map ((s.comparison.levelOpenComparison n).hom.app (Q.obj P)) ≫
      ρpZ.mapDerivedCategory.map ((s.properOpen.val.levelDerivedOpen n).map (fCX.hom.app P)) ≫
      ρpZ.mapDerivedCategory.map (fjp.hom.app J) ≫
      ρpZ.mapDerivedCategory.map (DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app P)) =
      ρpZ.mapDerivedCategory.map ((s.siteZ.image.level n).inverse.map (fje.hom.app P)) ≫
      ρpZ.mapDerivedCategory.map (fCZ.hom.app J') := by
    have h := levelOpenComparison_inv_app_Q l E c s n P
    have h' : (s.comparison.levelOpenComparison n).hom.app (Q.obj P) ≫
        (s.properOpen.val.levelDerivedOpen n).map (fCX.hom.app P) ≫ fjp.hom.app J ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app P) =
        (s.siteZ.image.level n).inverse.map (fje.hom.app P) ≫ fCZ.hom.app J' := by
      rw [← h, Iso.hom_inv_id_app_assoc]
    simp only [← Functor.map_comp]
    exact congrArg ρpZ.mapDerivedCategory.map h'
  have h4 := ((integralExceptionalSiteDerivedInverse_existsUnique l E c.Z s.ordinary.PZ
    (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).choose_spec.1 J').symm
  have hsZ : ρpZ.mapDerivedCategory.map ((s.siteZ.image.level n).inverse.map (fje.hom.app P)) ≫
      sZD.hom.app (DerivedCategory.Q.obj J') =
      sZD.hom.app ((s.ordinary.levelDerivedOpen n).obj (Q.obj P)) ≫
      νZ.mapDerivedCategory.map (ρeZ.mapDerivedCategory.map (fje.hom.app P)) :=
    sZD.hom.naturality _
  have h5 : νZ.mapDerivedCategory.map (oeD.hom.app (Q.obj P)) ≫
      νZ.mapDerivedCategory.map (Ie.mapDerivedCategory.map
        (ρeX.mapDerivedCategoryFactors.hom.app P)) ≫
      νZ.mapDerivedCategory.map (Ie.mapDerivedCategoryFactors.hom.app K') =
      νZ.mapDerivedCategory.map (ρeZ.mapDerivedCategory.map (fje.hom.app P)) ≫
      νZ.mapDerivedCategory.map (ρeZ.mapDerivedCategoryFactors.hom.app J') ≫
      νZ.mapDerivedCategory.map (DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex oe.hom (.up ℤ)).app P)) := by
    have h :=
      (integralExceptionalEtaleDerivedOpen_existsUnique l E f c s.ordinary n).choose_spec.1 P
    simp only [← Functor.map_comp]
    exact congrArg νZ.mapDerivedCategory.map h
  have hνZ : νZ.mapDerivedCategory.map (DerivedCategory.Q.map
        ((NatTrans.mapHomologicalComplex oe.hom (.up ℤ)).app P)) ≫
      νZ.mapDerivedCategoryFactors.hom.app ((Ie.mapHomologicalComplex (.up ℤ)).obj K') =
      νZ.mapDerivedCategoryFactors.hom.app ((ρeZ.mapHomologicalComplex (.up ℤ)).obj J') ≫
      DerivedCategory.Q.map ((νZ.mapHomologicalComplex (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex oe.hom (.up ℤ)).app P)) :=
    νZ.mapDerivedCategoryFactors.hom.naturality _
  have h6 : (Ie.mapDerivedCategoryCompIso νZ).hom.app (ρeX.mapDerivedCategory.obj (Q.obj P)) ≫
      (Functor.mapDerivedCategoryNatIso x).hom.app (ρeX.mapDerivedCategory.obj (Q.obj P)) ≫
      (νX.mapDerivedCategoryCompIso Ip).inv.app (ρeX.mapDerivedCategory.obj (Q.obj P)) ≫
      Ip.mapDerivedCategory.map (νX.mapDerivedCategory.map
        (ρeX.mapDerivedCategoryFactors.hom.app P)) ≫
      Ip.mapDerivedCategory.map (νX.mapDerivedCategoryFactors.hom.app K') ≫
      Ip.mapDerivedCategoryFactors.hom.app ((νX.mapHomologicalComplex (.up ℤ)).obj K') =
      νZ.mapDerivedCategory.map (Ie.mapDerivedCategory.map
        (ρeX.mapDerivedCategoryFactors.hom.app P)) ≫
      νZ.mapDerivedCategory.map (Ie.mapDerivedCategoryFactors.hom.app K') ≫
      νZ.mapDerivedCategoryFactors.hom.app ((Ie.mapHomologicalComplex (.up ℤ)).obj K') ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex x.hom (.up ℤ)).app K') := by
    have n₁ := (Ie.mapDerivedCategoryCompIso νZ).hom.naturality
      (ρeX.mapDerivedCategoryFactors.hom.app P)
    have n₂ := (Functor.mapDerivedCategoryNatIso x).hom.naturality
      (ρeX.mapDerivedCategoryFactors.hom.app P)
    have n₃ := (νX.mapDerivedCategoryCompIso Ip).inv.naturality
      (ρeX.mapDerivedCategoryFactors.hom.app P)
    simp only [Functor.comp_map] at n₁ n₃
    rw [← reassoc_of% n₃, ← reassoc_of% n₂, ← reassoc_of% n₁, extension_fac]
  exact derived_chase _ _ _ h3 hIp hPLO h2 hO hρ h1 h4 hsZ h5 hνZ h6

/-- The open-extension site comparison on bounded below complexes, through the inclusion into
the unbounded derived category. -/
theorem plusExtension_hom_app (n : ℕ)
    (K : DerivedCategory.Plus (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))) :
    DerivedCategory.Plus.ι.map ((ProEtale.properOpenSiteExtensionIso
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))) c.i).hom.app K) =
      (Functor.mapDerivedCategoryCompIso (Etale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)
        (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z)).hom.app
          (DerivedCategory.Plus.ι.obj K) ≫
      (Functor.mapDerivedCategoryNatIso (ProEtale.openImmersionLowerShriekComparisonUpperStarIso
        (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))
          c.i)).hom.app
          (DerivedCategory.Plus.ι.obj K) ≫
      (Functor.mapDerivedCategoryCompIso (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) X)
        (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i)).inv.app
          (DerivedCategory.Plus.ι.obj K) := by
  simp only [ProEtale.properOpenSiteExtensionIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.map_comp, ι_map_mapDerivedCategoryPlusCompIso_inv_app,
    Functor.ι_map_mapDerivedCategoryPlusNatIso_hom_app,
    Functor.ι_map_mapDerivedCategoryPlusCompIso_hom_app]

end OpenSquare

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
  let MA := ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))
  let ρeXD := (integralExceptionalEtaleRealization l E X n).mapDerivedCategory
  let ρpZD := (integralExceptionalProRealization l E c.Z n).mapDerivedCategory
  let IpD := (ProEtale.openImmersionLowerShriek MA c.i).mapDerivedCategory
  let νZD := (ProEtale.comparisonUpperStar MA c.Z).mapDerivedCategory
  let sXD := integralExceptionalSiteDerivedInverse l E X s.ordinary.PX
    (Systems.siteRealization l E X s.ordinary.PX s.siteX) n
  let sZD := integralExceptionalSiteDerivedInverse l E c.Z s.ordinary.PZ
    (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n
  have key : Functor.whiskerRight (s.comparison.levelOpenComparison n).hom ρpZD ≫
      Functor.whiskerLeft (s.siteX.image.level n).inverse
        (integralExceptionalProLevelOpen l E c s.properOpen n).hom ≫
      Functor.whiskerRight sXD.hom IpD =
      Functor.whiskerLeft (s.ordinary.levelDerivedOpen n) sZD.hom ≫
      Functor.whiskerRight (integralExceptionalEtaleDerivedOpen l E f c s.ordinary n).hom νZD ≫
      Functor.whiskerLeft ρeXD ((Functor.mapDerivedCategoryCompIso _ _).hom ≫
        (Functor.mapDerivedCategoryNatIso
          (ProEtale.openImmersionLowerShriekComparisonUpperStarIso MA c.i)).hom ≫
        (Functor.mapDerivedCategoryCompIso _ _).inv) := by
    apply Localization.natTrans_ext DerivedCategory.Q (HomologicalComplex.quasiIso _ (.up ℤ))
    intro P
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    exact OpenSquare.levelOpenComparison_realization_Q l E c s n P
  have hB := congr_app key B
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app] at hB
  rw [OpenSquare.plusExtension_hom_app]
  exact hB

end WeilConjectures.ExceptionalIntegralReconstruction
