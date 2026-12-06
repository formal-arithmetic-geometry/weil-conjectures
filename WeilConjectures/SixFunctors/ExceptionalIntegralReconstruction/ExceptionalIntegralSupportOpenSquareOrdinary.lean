/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportLevelRealization
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportOpenSquareChase
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportOpenSquareSheaf
import all WeilConjectures.AlgebraicGeometry.ComparisonPullbackCoherence
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalSiteRealization

/-!
# The ordinary open level square

At level `n`, on étale level sheaves, the ordinary open comparison of `s.comparison` (the mate
of the level inverse-image square), followed by the realization of the pro-étale open extension
and the extension by zero of the site realization at `X`, is the site realization at `c.Z`
followed by the realization of the étale open extension and the comparison of the extensions by
zero (`OpenSquare.ordinarySquare`).

## Implementation details

All the squares involved are mates of squares of inverse images, which are in turn mates of
squares of direct images. The cube of direct images (`OpenSquare.directCube`) is checked on
sections: the direct-image realizations are the identity on sections, and the conjugate of the
level inverse-image square is computed on underlying sheaves of sets from its normalization
(`OpenSquare.underlyingCube`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization SheafOfModules

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]
  {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

namespace OpenSquare

/-- The cube of underlying direct images. -/
theorem underlyingCube (s : Systems l E c) (n : ℕ)
    (K : coefficientLevelModules (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) :
    (coefficientUnderlying (J := c.Z.smallEtaleTopology) (integralExceptionalIntegers l E)
        (integralExceptionalUniformizer l E) n).map
        ((mateEquiv (s.properOpen.val.openImage.levelAdj n) (s.ordinary.openImage.levelAdj n)
          (mateEquiv (s.siteZ.ordinary.levelAdj n) (s.siteX.ordinary.levelAdj n)
            (.mk _ _ _ _ (s.comparison.openSquare.level n).inv))).app K) ≫
      (s.ordinary.openImage.rightUnderlying n).hom.app ((s.siteX.ordinary.right n).obj K) ≫
      ((MorphismProperty.Over.pullback @Etale ⊤ c.i).sheafPushforwardContinuous
        (Type (u + 1)) (c.Z.smallGrothendieckTopology @Etale)
        (X.smallGrothendieckTopology @Etale)).map
        ((s.siteX.ordinary.rightUnderlying n).hom.app K) =
    (s.siteZ.ordinary.rightUnderlying n).hom.app ((s.properOpen.val.openImage.right n).obj K) ≫
      ((toProEt c.Z).sheafPushforwardContinuous (Type (u + 1)) c.Z.smallEtaleTopology
        (ProEt.topology c.Z)).map ((s.properOpen.val.openImage.rightUnderlying n).hom.app K) ≫
      (ProEtale.lowerStarCompComparisonLowerStarIso c.i (Type (u + 1))).hom.app
        ((coefficientUnderlying (J := Scheme.ProEt.topology X) (integralExceptionalIntegers l E)
          (integralExceptionalUniformizer l E) n).obj K) := by
  have h := underlying_chase (s.ordinary.openImage.levelAdj n)
    (s.properOpen.val.openImage.levelAdj n) (s.siteX.ordinary.levelAdj n)
    (s.siteZ.ordinary.levelAdj n) (strictEtaleSetAdjunction c.i)
    (Scheme.proEtaleSheafAdjunction c.i (Type (u + 1))) (Scheme.proEtaleSiteComparison X)
    (Scheme.proEtaleSiteComparison c.Z) (s.comparison.openSquare.level n)
    (s.ordinary.openImage.lift n).moduleUnderlying
    (s.properOpen.val.openImage.lift n).moduleUnderlying
    (s.siteX.ordinary.lift n).moduleUnderlying (s.siteZ.ordinary.lift n).moduleUnderlying
    (ProEtale.comparisonCoefficientPullbackIso (Type (u + 1)) c.i)
    (s.ordinary.openImage.rightUnderlying n) (s.properOpen.val.openImage.rightUnderlying n)
    (s.siteX.ordinary.rightUnderlying n) (s.siteZ.ordinary.rightUnderlying n)
    (s.comparison.openSquare.property.1 n)
    (mateEquiv_eq_of_transpose _ _ _ _ fun M N f ↦
      (s.ordinary.openImage.levelTranspose n M N f).symm)
    (mateEquiv_eq_of_transpose _ _ _ _ fun M N f ↦
      (s.properOpen.val.openImage.levelTranspose n M N f).symm)
    (mateEquiv_eq_of_transpose _ _ _ _ fun M N f ↦
      (s.siteX.ordinary.levelTranspose n M N f).symm)
    (mateEquiv_eq_of_transpose _ _ _ _ fun M N f ↦
      (s.siteZ.ordinary.levelTranspose n M N f).symm) K
  have hc : conjugateEquiv ((Scheme.proEtaleSiteComparison c.Z).comp
      (Scheme.proEtaleSheafAdjunction c.i (Type (u + 1))))
      ((strictEtaleSetAdjunction c.i).comp (Scheme.proEtaleSiteComparison X))
      (ProEtale.comparisonCoefficientPullbackIso (Type (u + 1)) c.i).hom =
      (ProEtale.lowerStarCompComparisonLowerStarIso c.i (Type (u + 1))).hom :=
    congrArg Iso.hom (ProEtale.comparison_conjugate (Type (u + 1)) c.i)
  rw [hc] at h
  exact h

/-- The cube of direct images. -/
theorem directCube (s : Systems l E c) (n : ℕ)
    (K : coefficientLevelModules (J := Scheme.ProEt.topology X)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) :
    (integralExceptionalEtaleRealization l E c.Z n).map
        ((mateEquiv (s.properOpen.val.openImage.levelAdj n) (s.ordinary.openImage.levelAdj n)
          (mateEquiv (s.siteZ.ordinary.levelAdj n) (s.siteX.ordinary.levelAdj n)
            (.mk _ _ _ _ (s.comparison.openSquare.level n).inv))).app K) ≫
      (integralExceptionalEtaleRight l E c.i s.ordinary.openImage n).hom.app
        (s.siteX.ordinary.right n |>.obj K) ≫
      (Etale.lowerStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).map
        ((integralExceptionalSiteRight l E X s.ordinary.PX
          (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).hom.app K) =
    (integralExceptionalSiteRight l E c.Z s.ordinary.PZ
        (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).hom.app
        ((s.properOpen.val.openImage.right n).obj K) ≫
      (ProEtale.comparisonLowerStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z).map
        ((integralExceptionalProRight l E c.i s.properOpen.val.openImage n).hom.app K) ≫
      (mateEquiv (ProEtale.openImmersionRestrictionLowerStarAdjunction _ c.i)
        (Etale.openImmersionRestrictionLowerStarAdjunction _ c.i)
        (mateEquiv (ProEtale.comparisonAdjunction _ c.Z) (ProEtale.comparisonAdjunction _ X)
          (mateEquiv (Etale.openImmersionLowerShriekAdjunction _ c.i)
            (ProEtale.openImmersionLowerShriekAdjunction _ c.i)
            (.mk _ _ _ _ (ProEtale.openImmersionLowerShriekComparisonUpperStarIso
              (ModuleCat.{u + 1}
                (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).inv)))).app
        ((integralExceptionalProRealization l E X n).obj K) := by
  have h := underlyingCube l E c s n K
  ext V x
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app, ModuleCat.hom_comp,
    LinearMap.coe_comp, Function.comp_apply]
  have hER : ∀ M W x, ModuleCat.Hom.hom (((integralExceptionalEtaleRight l E c.i
      s.ordinary.openImage n).hom.app M).hom.app W) x =
      ConcreteCategory.hom (((s.ordinary.openImage.rightUnderlying n).hom.app M).hom.app W) x :=
    (integralExceptionalEtaleRight_existsUnique l E c.i s.ordinary.openImage n).choose_spec.1
  have hRX : ∀ M W x, ModuleCat.Hom.hom (((integralExceptionalSiteRight l E X s.ordinary.PX
      (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).hom.app M).hom.app W) x =
      ConcreteCategory.hom (((s.siteX.ordinary.rightUnderlying n).hom.app M).hom.app W) x :=
    (integralExceptionalSiteRight_existsUnique l E X s.ordinary.PX
      (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).exists.choose_spec
  have hRZ : ∀ M W x, ModuleCat.Hom.hom (((integralExceptionalSiteRight l E c.Z s.ordinary.PZ
      (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).hom.app M).hom.app W) x =
      ConcreteCategory.hom (((s.siteZ.ordinary.rightUnderlying n).hom.app M).hom.app W) x :=
    (integralExceptionalSiteRight_existsUnique l E c.Z s.ordinary.PZ
      (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).exists.choose_spec
  have hPR : ∀ M W x, ModuleCat.Hom.hom (((integralExceptionalProRight l E c.i
      s.properOpen.val.openImage n).hom.app M).hom.app W) x =
      ConcreteCategory.hom (((s.properOpen.val.openImage.rightUnderlying n).hom.app M).hom.app W)
        x :=
    (integralExceptionalProRight_existsUnique l E c.i s.properOpen.val.openImage
      n).exists.choose_spec
  refine (hRX K _ _).trans ?_
  refine (congrArg _ (hER _ _ _)).trans ?_
  have hV := ConcreteCategory.congr_hom (congrArg (fun φ ↦ φ.hom.app V) h)
  simp only [ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
    ConcreteCategory.comp_apply] at hV
  refine (hV x).trans ?_
  rw [lowerStarCompComparisonLowerStarIso_hom_app_hom_app, openImmersion_iteratedMate_app]
  erw [ConcreteCategory.id_apply]
  refine Eq.trans ?_ (ModuleCat.id_apply _ _).symm
  refine Eq.trans ?_ (hPR K ((Scheme.toProEt c.Z).op.obj V) _).symm
  exact congrArg _ (hRZ _ _ _).symm

/-- The ordinary open square. -/
theorem ordinarySquare (s : Systems l E c) (n : ℕ)
    (M : strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) :
    (integralExceptionalProOpen l E c s.properOpen n).inv.app
        ((s.siteX.ordinary.lift n).modules.obj M) ≫
      (ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).map
        ((integralExceptionalSiteInverse l E X s.ordinary.PX
          (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).hom.app M) =
    (integralExceptionalProRealization l E c.Z n).map
        (((mateEquiv (s.ordinary.val.levelOpenAdjunction n)
          (s.properOpen.val.levelOpenAdjunction n)).symm
          (.mk _ _ _ _ (s.comparison.openSquare.level n).inv)).app M) ≫
      (integralExceptionalSiteInverse l E c.Z s.ordinary.PZ
          (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).hom.app
        ((s.ordinary.val.levelOpen n).obj M) ≫
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z).map
        ((integralExceptionalEtaleOpen l E f c s.ordinary n).hom.app M) ≫
      (ProEtale.openImmersionLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).hom.app
        ((integralExceptionalEtaleRealization l E X n).obj M) := by
  let MA := ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))
  let ue := Etale.upperStarIsoOpenImmersionRestriction MA c.i
  let up := ProEtale.upperStarIsoOpenImmersionRestriction MA c.i
  let EI := integralExceptionalEtaleInverse l E c.i s.ordinary.openImage n ≪≫
    Functor.isoWhiskerLeft (integralExceptionalEtaleRealization l E c.Z n) ue
  let PI := Functor.isoWhiskerLeft (integralExceptionalProRealization l E c.Z n) up.symm ≪≫
    integralExceptionalProInverse l E c.i s.properOpen.val.openImage n
  refine ordinary_chase (s.ordinary.val.levelOpenAdjunction n)
    (s.properOpen.val.levelOpenAdjunction n) (s.ordinary.openImage.levelAdj n)
    (s.properOpen.val.openImage.levelAdj n) (s.siteX.ordinary.levelAdj n)
    (s.siteZ.ordinary.levelAdj n) (Etale.openImmersionLowerShriekAdjunction MA c.i)
    (ProEtale.openImmersionLowerShriekAdjunction MA c.i)
    (Etale.openImmersionRestrictionLowerStarAdjunction MA c.i)
    (ProEtale.openImmersionRestrictionLowerStarAdjunction MA c.i)
    (ProEtale.comparisonAdjunction MA X) (ProEtale.comparisonAdjunction MA c.Z)
    (s.comparison.openSquare.level n) _ _ EI PI _ _ _
    (integralExceptionalSiteRight l E X s.ordinary.PX
      (Systems.siteRealization l E X s.ordinary.PX s.siteX) n)
    (integralExceptionalSiteRight l E c.Z s.ordinary.PZ
      (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n)
    (integralExceptionalEtaleRight l E c.i s.ordinary.openImage n)
    (integralExceptionalProRight l E c.i s.properOpen.val.openImage n)
    ?_ ?_ ?_ ?_ ?_ ?_ (directCube l E c s n) M
  · intro M
    have h : ((Etale.openImmersionLowerShriekAdjunction MA c.i).ofNatIsoRight ue.symm).homEquiv
        _ _ ((integralExceptionalEtaleOpen l E f c s.ordinary n).inv.app M ≫
          (integralExceptionalEtaleRealization l E c.Z n).map (𝟙 _)) =
        (integralExceptionalEtaleRealization l E X n).map
          ((s.ordinary.val.levelOpenAdjunction n).homEquiv _ _ (𝟙 _)) ≫
          (integralExceptionalEtaleInverse l E c.i s.ordinary.openImage n).hom.app
            ((s.ordinary.val.levelOpen n).obj M) :=
      (integralExceptionalEtaleOpen_existsUnique l E f c s.ordinary n).choose_spec.1 M _ (𝟙 _)
    rw [Adjunction.homEquiv_ofNatIsoRight_apply] at h
    simp only [CategoryTheory.Functor.map_id, Adjunction.homEquiv_unit] at h
    erw [Category.comp_id, Category.comp_id] at h
    simp only [EI, Iso.trans_hom, Functor.isoWhiskerLeft_hom, NatTrans.comp_app,
      Functor.whiskerLeft_app]
    rw [← reassoc_of% h, Iso.symm_hom]
    erw [Iso.inv_hom_id_app, Category.comp_id]
  · intro K
    have h := unit_mateEquiv_symm (s.properOpen.val.levelOpenAdjunction n)
      (ProEtale.openImmersionLowerShriekUpperStarAdjunction MA c.i)
      (integralExceptionalProInverse l E c.i s.properOpen.val.openImage n).inv K
    have hadj : ProEtale.openImmersionLowerShriekUpperStarAdjunction MA c.i =
        (ProEtale.openImmersionLowerShriekAdjunction MA c.i).ofNatIsoRight up.symm := rfl
    rw [hadj, ofNatIsoRight_unit_app] at h
    have hop : (mateEquiv (s.properOpen.val.levelOpenAdjunction n)
        ((ProEtale.openImmersionLowerShriekAdjunction MA c.i).ofNatIsoRight up.symm)).symm
        (integralExceptionalProInverse l E c.i s.properOpen.val.openImage n).inv =
        (integralExceptionalProOpen l E c s.properOpen n).hom := rfl
    rw [hop] at h
    have hn : up.inv.app ((ProEtale.openImmersionLowerShriek MA c.i).obj
        ((integralExceptionalProRealization l E X n).obj K)) ≫
        (ProEtale.upperStar MA c.i).map
          ((integralExceptionalProOpen l E c s.properOpen n).hom.app K) =
        (ProEtale.openImmersionRestriction MA c.i).map
          ((integralExceptionalProOpen l E c s.properOpen n).hom.app K) ≫
        up.inv.app _ := (up.inv.naturality _).symm
    simp only [PI, Iso.trans_inv, Functor.isoWhiskerLeft_inv, Iso.symm_inv, NatTrans.comp_app,
      Functor.whiskerLeft_app]
    erw [reassoc_of% h]
    simp only [Iso.symm_hom]
    erw [reassoc_of% hn, Iso.inv_hom_id_app, Category.comp_id]
  · exact mateEquiv_eq_of_transpose _ _ _ _
      (integralExceptionalSiteInverse_existsUnique l E X s.ordinary.PX
        (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).exists.choose_spec
  · exact mateEquiv_eq_of_transpose _ _ _ _
      (integralExceptionalSiteInverse_existsUnique l E c.Z s.ordinary.PZ
        (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).exists.choose_spec
  · rw [Iso.trans_inv, Functor.isoWhiskerLeft_inv]
    exact (mateEquiv_leftAdjointUniq _ _ _ _).trans (mateEquiv_eq_of_transpose _ _ _ _
      (integralExceptionalEtaleInverse_existsUnique l E c.i s.ordinary.openImage n).choose_spec.1)
  · rw [Iso.trans_hom, Functor.isoWhiskerLeft_hom]
    exact (mateEquiv_leftAdjointUniq _ _ _ _).trans
      ((mateEquiv _ _).apply_symm_apply _)

attribute [local irreducible] integralExceptionalProRealization integralExceptionalEtaleRealization
  ProEtale.openImmersionLowerShriek ProEtale.comparisonUpperStar

/-- The ordinary open square on cochain complexes. -/
theorem ordinarySquare_complex (s : Systems l E c) (n : ℕ)
    (P : CochainComplex (strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) ℤ) :
    (NatTrans.mapHomologicalComplex (integralExceptionalProOpen l E c s.properOpen n).inv
        (.up ℤ)).app (((s.siteX.ordinary.lift n).modules.mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((ProEtale.openImmersionLowerShriek (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).mapHomologicalComplex
          (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (integralExceptionalSiteInverse l E X s.ordinary.PX
          (Systems.siteRealization l E X s.ordinary.PX s.siteX) n).hom (.up ℤ)).app P) =
    ((integralExceptionalProRealization l E c.Z n).mapHomologicalComplex (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex ((mateEquiv (s.ordinary.val.levelOpenAdjunction n)
          (s.properOpen.val.levelOpenAdjunction n)).symm
          (.mk _ _ _ _ (s.comparison.openSquare.level n).inv)) (.up ℤ)).app P) ≫
      (NatTrans.mapHomologicalComplex (integralExceptionalSiteInverse l E c.Z s.ordinary.PZ
          (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).hom (.up ℤ)).app
        (((s.ordinary.val.levelOpen n).mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
        (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z).mapHomologicalComplex
          (.up ℤ)).map
        ((NatTrans.mapHomologicalComplex (integralExceptionalEtaleOpen l E f c s.ordinary n).hom
          (.up ℤ)).app P) ≫
      (NatTrans.mapHomologicalComplex (ProEtale.openImmersionLowerShriekComparisonUpperStarIso
        (ModuleCat.{u + 1} (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.i).hom
          (.up ℤ)).app (((integralExceptionalEtaleRealization l E X n).mapHomologicalComplex
            (.up ℤ)).obj P) := by
  apply HomologicalComplex.hom_ext
  intro i
  simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
    Functor.mapHomologicalComplex_map_f]
  exact ordinarySquare l E c s n (P.X i)

end OpenSquare

end WeilConjectures.ExceptionalIntegralReconstruction
