/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportLevelRealization
public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralSupportProperSquareCube
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalSiteRealization
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProBaseChangeRealization
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalFiniteRealization
import WeilConjectures.CategoryTheory.DerivedCategory.AdjunctionMateTranspose

/-!
# The ordinary cube of the level proper square

For systems `s` over a compactification `c = (X ⟶[i] Z ⟶[g] Y)`, the ordinary level square of the
proper square of `s.comparison`, the ordinary site realizations at `Y` and `c.Z`, the ordinary
inverse-image realizations of the étale and pro-étale proper images and the comparison
`g^* ν_Y^* ≅ ν_Z^* g^*` form a commutative cube (`Systems.properLevelInverseCube`).

## Implementation details

All direct-image realizations are fixed on sections by the underlying set-sheaf comparisons, and
all inverse-image realizations are their transposes. The cube of right adjoints is therefore
checked on underlying set-valued sheaves, where it is the transpose of the underlying equation of
the ordinary level square (`rightCube_of_underlying`); the cube of left adjoints follows by
transposition (`leftCube_of_rightCube`).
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

section Transport

variable (R : Type (u + 1)) [Ring R]

/-- The underlying set-valued sheaf of an étale direct image. -/
theorem forget_map_etaleLowerStar_map {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    {K K' : Sheaf Z.smallEtaleTopology (ModuleCat.{u + 1} R)} (ψ : K ⟶ K') :
    (sheafCompose Y.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1} R))).map
        ((Etale.lowerStar (ModuleCat.{u + 1} R) g).map ψ) =
      ((MorphismProperty.Over.pullback @Etale ⊤ g).sheafPushforwardContinuous
          (Type (u + 1)) (Y.smallGrothendieckTopology @Etale)
          (Z.smallGrothendieckTopology @Etale)).map
        ((sheafCompose Z.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1} R))).map ψ) :=
  rfl

/-- The underlying set-valued sheaf of a comparison direct image. -/
theorem forget_map_comparisonLowerStar_map (Y : Scheme.{u})
    {K K' : Sheaf (Scheme.ProEt.topology Y) (ModuleCat.{u + 1} R)} (ψ : K ⟶ K') :
    (sheafCompose Y.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1} R))).map
        ((ProEtale.comparisonLowerStar (ModuleCat.{u + 1} R) Y).map ψ) =
      (ProEtale.comparisonLowerStar (Type (u + 1)) Y).map
        ((sheafCompose (Scheme.ProEt.topology Y)
          (CategoryTheory.forget (ModuleCat.{u + 1} R))).map ψ) :=
  rfl

/-- The underlying set-valued sheaf of the comparison of direct images. -/
theorem forget_map_lowerStarCompComparisonLowerStarIso_inv_app {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (K : Sheaf (Scheme.ProEt.topology Z) (ModuleCat.{u + 1} R)) :
    (sheafCompose Y.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1} R))).map
        ((ProEtale.lowerStarCompComparisonLowerStarIso g (ModuleCat.{u + 1} R)).inv.app K) =
      (ProEtale.lowerStarCompComparisonLowerStarIso g (Type (u + 1))).inv.app
        ((sheafCompose (Scheme.ProEt.topology Z)
          (CategoryTheory.forget (ModuleCat.{u + 1} R))).obj K) :=
  rfl

end Transport

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The underlying set-valued sheaf of the étale realization is the underlying sheaf. -/
theorem forget_map_integralExceptionalEtaleRealization_map (W : Scheme.{u}) (n : ℕ)
    {M M' : strictEtaleLevel W (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n} (φ : M ⟶ M') :
    (sheafCompose W.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))).map
        ((integralExceptionalEtaleRealization l E W n).map φ) =
      (SheafOfModules.coefficientUnderlying (J := W.smallEtaleTopology)
        (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n).map φ :=
  rfl

/-- The underlying set-valued sheaf map of the étale direct-image realization. -/
theorem forget_map_integralExceptionalEtaleRight_hom_app {X Y : Scheme.{u}} (g : X ⟶ Y)
    (A : StrictEtaleOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) (n : ℕ)
    (N : strictEtaleLevel X (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) :
    (sheafCompose Y.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))).map
        ((integralExceptionalEtaleRight l E g A n).hom.app N) =
      (A.rightUnderlying n).hom.app N := by
  ext W y
  exact (integralExceptionalEtaleRight_existsUnique l E g A n).choose_spec.1 N W y

/-- The underlying set-valued sheaf map of the site direct-image realization. -/
theorem forget_map_integralExceptionalSiteRight_hom_app (W : Scheme.{u})
    (P : StrictEtaleEvaluation W (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E))
    (B : IntegralExceptionalComparison l E W P) (n : ℕ)
    (N : coefficientLevelModules (J := Scheme.ProEt.topology W)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) :
    (sheafCompose W.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))).map
        ((integralExceptionalSiteRight l E W P B n).hom.app N) =
      (B.ordinary.rightUnderlying n).hom.app N := by
  ext V y
  exact (integralExceptionalSiteRight_existsUnique l E W P B n).exists.choose_spec N V y

/-- The underlying set-valued sheaf map of the pro-étale direct-image realization. -/
theorem forget_map_integralExceptionalProRight_hom_app {A B : Scheme.{u}} (g : A ⟶ B)
    (P : ExceptionalProOrdinaryImage (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) g) (n : ℕ)
    (N : coefficientLevelModules (J := Scheme.ProEt.topology A)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E) n) :
    (sheafCompose (Scheme.ProEt.topology B) (CategoryTheory.forget (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))).map
        ((integralExceptionalProRight l E g P n).hom.app N) =
      (P.rightUnderlying n).hom.app N := by
  ext V y
  exact (integralExceptionalProRight_existsUnique l E g P n).exists.choose_spec N V y

/-- The unit equation of the set-valued comparison of inverse images. -/
private theorem comparisonCoefficientPullbackIso_unit {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (t : Sheaf Y.smallEtaleTopology (Type (u + 1))) :
    ((ProEtale.etaleComparisonAdjunction (Type (u + 1)) g).comp
      (ProEtale.comparisonCoefficientAdjunction (Type (u + 1)) Z)).unit.app t ≫
      (ProEtale.lowerStarCompComparisonLowerStarIso g (Type (u + 1))).inv.app _ =
    ((ProEtale.comparisonCoefficientAdjunction (Type (u + 1)) Y).comp
      (ProEtale.proEtaleComparisonAdjunction (Type (u + 1)) g)).unit.app t ≫
      (ProEtale.comparisonLowerStar (Type (u + 1)) Y).map
        ((ProEtale.lowerStar (Type (u + 1)) g).map
          ((ProEtale.comparisonCoefficientPullbackIso (Type (u + 1)) g).inv.app t)) :=
  unit_conjugateEquiv_symm _ _ _ t

/-- `comparisonCoefficientPullbackIso_unit` for the adjunctions of the ordinary images. -/
private theorem comparisonCoefficientPullbackIso_unit' {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (t : Sheaf Y.smallEtaleTopology (Type (u + 1))) :
    ((strictEtaleSetAdjunction g).comp (Scheme.proEtaleSiteComparison Z)).unit.app t ≫
      (ProEtale.lowerStarCompComparisonLowerStarIso g (Type (u + 1))).inv.app _ =
    ((Scheme.proEtaleSiteComparison Y).comp
      (Scheme.proEtaleSheafAdjunction g (Type (u + 1)))).unit.app t ≫
      (ProEtale.comparisonLowerStar (Type (u + 1)) Y).map
        ((ProEtale.lowerStar (Type (u + 1)) g).map
          ((ProEtale.comparisonCoefficientPullbackIso (Type (u + 1)) g).inv.app t)) :=
  comparisonCoefficientPullbackIso_unit g t

/-- The unit equation of the comparison of inverse images `g^* ν^* ≅ ν^* g^*`. -/
private theorem comparisonUpperStarCompUpperStarIso_unit {Z Y : Scheme.{u}} (g : Z ⟶ Y)
    (R : Type (u + 1)) [CommRing R]
    (t : Sheaf Y.smallEtaleTopology (ModuleCat.{u + 1} R)) :
    ((Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g).comp
      (ProEtale.comparisonAdjunction (ModuleCat.{u + 1} R) Z)).unit.app t ≫
      (ProEtale.lowerStarCompComparisonLowerStarIso g (ModuleCat.{u + 1} R)).inv.app _ =
    ((ProEtale.comparisonAdjunction (ModuleCat.{u + 1} R) Y).comp
      (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1} R) g)).unit.app t ≫
      (ProEtale.comparisonLowerStar (ModuleCat.{u + 1} R) Y).map
        ((ProEtale.lowerStar (ModuleCat.{u + 1} R) g).map
          ((ProEtale.comparisonUpperStarCompUpperStarIso (ModuleCat.{u + 1} R) g).hom.app t)) :=
  unit_conjugateEquiv_symm _ _ _ t

variable {X Y : Scheme.{u}} {f : X ⟶ Y} (c : Compactification f)

/-- The cube of right adjoints, on underlying set-valued sheaves. -/
private theorem Systems.properUnderlyingCube (s : Systems l E c) (n : ℕ)
    (M : strictEtaleLevel Y (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) :
    (coefficientUnderlying (J := Y.smallEtaleTopology) (integralExceptionalIntegers l E)
        (integralExceptionalUniformizer l E) n).map
        ((s.ordinary.properImage.levelAdj n).unit.app M) ≫
      (s.ordinary.properImage.rightUnderlying n).hom.app
        ((s.ordinary.properImage.lift n).modules.obj M) ≫
      ((MorphismProperty.Over.pullback @Etale ⊤ c.g).sheafPushforwardContinuous
          (Type (u + 1)) (Y.smallGrothendieckTopology @Etale)
          (c.Z.smallGrothendieckTopology @Etale)).map
        ((coefficientUnderlying (J := c.Z.smallEtaleTopology) (integralExceptionalIntegers l E)
          (integralExceptionalUniformizer l E) n).map
          ((s.siteZ.ordinary.levelAdj n).unit.app
            ((s.ordinary.properImage.lift n).modules.obj M)) ≫
          (s.siteZ.ordinary.rightUnderlying n).hom.app
            ((s.siteZ.ordinary.lift n).modules.obj
              ((s.ordinary.properImage.lift n).modules.obj M))) ≫
      (ProEtale.lowerStarCompComparisonLowerStarIso c.g (Type (u + 1))).inv.app
        ((coefficientUnderlying (J := Scheme.ProEt.topology c.Z) (integralExceptionalIntegers l E)
          (integralExceptionalUniformizer l E) n).obj
          ((s.siteZ.ordinary.lift n).modules.obj ((s.ordinary.properImage.lift n).modules.obj M))) =
    (coefficientUnderlying (J := Y.smallEtaleTopology) (integralExceptionalIntegers l E)
        (integralExceptionalUniformizer l E) n).map
        ((s.siteY.ordinary.levelAdj n).homEquiv _ _
          ((s.properOpen.val.properImage.levelAdj n).homEquiv _ _
            ((s.comparison.properSquare.level n).hom.app M))) ≫
      (s.siteY.ordinary.rightUnderlying n).hom.app _ ≫
      (ProEtale.comparisonLowerStar (Type (u + 1)) Y).map
        ((s.properOpen.val.properImage.rightUnderlying n).hom.app _) :=
  rightCube_of_underlying (s.ordinary.properImage.levelAdj n) (s.siteY.ordinary.levelAdj n)
    (s.siteZ.ordinary.levelAdj n) (s.properOpen.val.properImage.levelAdj n)
    (strictEtaleSetAdjunction c.g) (Scheme.proEtaleSiteComparison Y)
    (Scheme.proEtaleSiteComparison c.Z) (Scheme.proEtaleSheafAdjunction c.g (Type (u + 1)))
    (s.ordinary.properImage.levelTranspose n) (s.siteY.ordinary.levelTranspose n)
    (s.siteZ.ordinary.levelTranspose n) (s.properOpen.val.properImage.levelTranspose n)
    (fun t ↦ comparisonCoefficientPullbackIso_unit' c.g t)
    (s.comparison.properSquare.property.1 n) M

/-- The cube of right adjoints, on finite realizations. -/
private theorem Systems.properRightCube (s : Systems l E c) (n : ℕ)
    (M : strictEtaleLevel Y (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) :
    (integralExceptionalEtaleRealization l E Y n).map
        ((s.ordinary.properImage.levelAdj n).unit.app M) ≫
      (integralExceptionalEtaleRight l E c.g s.ordinary.properImage n).hom.app
        ((s.ordinary.properImage.lift n).modules.obj M) ≫
      (Etale.lowerStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).map
        ((integralExceptionalEtaleRealization l E c.Z n).map
          ((s.siteZ.ordinary.levelAdj n).unit.app
            ((s.ordinary.properImage.lift n).modules.obj M)) ≫
          (integralExceptionalSiteRight l E c.Z s.ordinary.PZ
            (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).hom.app
            ((s.siteZ.ordinary.lift n).modules.obj
              ((s.ordinary.properImage.lift n).modules.obj M))) ≫
      (ProEtale.lowerStarCompComparisonLowerStarIso c.g (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1))))).inv.app
        ((integralExceptionalProRealization l E c.Z n).obj
          ((s.siteZ.ordinary.lift n).modules.obj ((s.ordinary.properImage.lift n).modules.obj M))) =
    (integralExceptionalEtaleRealization l E Y n).map
        ((s.siteY.ordinary.levelAdj n).homEquiv _ _
          ((s.properOpen.val.properImage.levelAdj n).homEquiv _ _
            ((s.comparison.properSquare.level n).hom.app M))) ≫
      (integralExceptionalSiteRight l E Y s.ordinary.PY
            (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n).hom.app _ ≫
      (ProEtale.comparisonLowerStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) Y).map
        ((integralExceptionalProRight l E c.g s.properOpen.val.properImage n).hom.app _) := by
  apply (sheafCompose Y.smallEtaleTopology (CategoryTheory.forget (ModuleCat.{u + 1}
    (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))).map_injective
  simp only [Functor.map_comp, forget_map_integralExceptionalEtaleRealization_map,
    forget_map_integralExceptionalEtaleRight_hom_app,
    forget_map_integralExceptionalSiteRight_hom_app,
    forget_map_integralExceptionalProRight_hom_app, forget_map_etaleLowerStar_map,
    forget_map_comparisonLowerStar_map, forget_map_lowerStarCompComparisonLowerStarIso_inv_app]
  have hT := Systems.properUnderlyingCube l E c s n M
  simp only [Functor.map_comp] at hT
  exact hT

/-- The ordinary cube of the level proper square: the pro-étale inverse-image realization, the
site realization at `Y` and the comparison `g^* ν_Y^* ≅ ν_Z^* g^*` agree with the ordinary level
square, the site realization at `c.Z` and the étale inverse-image realization. -/
theorem Systems.properLevelInverseCube (s : Systems l E c) (n : ℕ)
    (M : strictEtaleLevel Y (integralExceptionalIntegers l E)
      (integralExceptionalUniformizer l E) n) :
    (integralExceptionalProInverse l E c.g s.properOpen.val.properImage n).inv.app
        ((s.siteY.ordinary.lift n).modules.obj M) ≫
      (ProEtale.upperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).map
        ((integralExceptionalSiteInverse l E Y s.ordinary.PY
          (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n).hom.app M) ≫
      (ProEtale.comparisonUpperStarCompUpperStarIso (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g).hom.app
        ((integralExceptionalEtaleRealization l E Y n).obj M) =
    (integralExceptionalProRealization l E c.Z n).map
        ((s.comparison.properSquare.level n).hom.app M) ≫
      (integralExceptionalSiteInverse l E c.Z s.ordinary.PZ
          (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).hom.app
        ((s.ordinary.properImage.lift n).modules.obj M) ≫
      (ProEtale.comparisonUpperStar (ModuleCat.{u + 1}
          (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z).map
        ((integralExceptionalEtaleInverse l E c.g s.ordinary.properImage n).hom.app M) := by
  refine
    leftCube_of_rightCube (s.ordinary.properImage.levelAdj n) (s.siteY.ordinary.levelAdj n)
    (s.siteZ.ordinary.levelAdj n) (s.properOpen.val.properImage.levelAdj n)
    (Etale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g)
    (ProEtale.comparisonAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) Y)
    (ProEtale.comparisonAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.Z)
    (ProEtale.upperStarLowerStarAdjunction (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g)
    (etR := integralExceptionalEtaleRight l E c.g s.ordinary.properImage n)
    (sRY := integralExceptionalSiteRight l E Y s.ordinary.PY
      (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n)
    (sRZ := integralExceptionalSiteRight l E c.Z s.ordinary.PZ
      (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n)
    (pR := integralExceptionalProRight l E c.g s.properOpen.val.properImage n)
    (etI := integralExceptionalEtaleInverse l E c.g s.ordinary.properImage n)
    (sIY := integralExceptionalSiteInverse l E Y s.ordinary.PY
      (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n)
    (sIZ := integralExceptionalSiteInverse l E c.Z s.ordinary.PZ
      (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n)
    (pI := integralExceptionalProInverse l E c.g s.properOpen.val.properImage n)
    (lsc := ProEtale.lowerStarCompComparisonLowerStarIso c.g (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))))
    (β₀ := ProEtale.comparisonUpperStarCompUpperStarIso (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) c.g)
    (lev := s.comparison.properSquare.level n)
    ?_ ?_ ?_ ?_ ?_ ?_ M
  · exact (integralExceptionalEtaleInverse_existsUnique l E c.g s.ordinary.properImage n
      ).choose_spec.1
  · exact (integralExceptionalSiteInverse_existsUnique l E Y s.ordinary.PY
      (Systems.siteRealization l E Y s.ordinary.PY s.siteY) n).exists.choose_spec
  · exact (integralExceptionalSiteInverse_existsUnique l E c.Z s.ordinary.PZ
      (Systems.siteRealization l E c.Z s.ordinary.PZ s.siteZ) n).exists.choose_spec
  · exact fun M N h ↦ adjunctionMate_transpose _ _ _ M N h
  · exact fun t ↦ comparisonUpperStarCompUpperStarIso_unit c.g _ t
  · exact Systems.properRightCube l E c s n

end WeilConjectures.ExceptionalIntegralReconstruction
