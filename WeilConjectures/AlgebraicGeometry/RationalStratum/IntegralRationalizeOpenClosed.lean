/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module


public import WeilConjectures.AlgebraicGeometry.RationalStratum.RationalStratumIntegralModelBasic
public import WeilConjectures.AlgebraicGeometry.FiniteLocallyClosedStratification
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import WeilConjectures.AlgebraicGeometry.Integral.IntegralUniformCoefficient
public import WeilConjectures.CategoryTheory.RingedSiteModules
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.CochainTensorUniverses
public import WeilConjectures.Algebra.Homology.Site.SiteTensorFunctorialitySupplement
public import WeilConjectures.Algebra.Homology.KFlatCoefficientUniverse
public import WeilConjectures.Algebra.Homology.SmoothPurity.KFlatSupplement
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Homology.BifunctorShift
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import WeilConjectures.Mathlib.Algebra.Homology.Monoidal
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorSheafificationOfUniverses
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProductOfUniverses
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import Mathlib.CategoryTheory.Adjunction.FullyFaithfulLimits
import WeilConjectures.CategoryTheory.Scalar.ScalarLocalizationModuleColimit
import WeilConjectures.Algebra.Homology.ProperBaseChange.ExtensionTensorComparisonSupplement
import WeilConjectures.AlgebraicGeometry.Integral.IntegralStratifiedPerfectCharacterization
import WeilConjectures.AlgebraicGeometry.ProEtale.Ringed.ProEtaleRingedOpenClosed
public import WeilConjectures.AlgebraicGeometry.RationalStratum.IntegralLocalizationColimit

/-! # Rationalization commutes with closed direct image and open extension by zero

## Main statements

* `exists_isNormalizedClosedComparison`: rationalization commutes with direct image along a
  closed immersion, naturally and compatibly with all fractions `h / ϖⁿ`.
* `exists_isNormalizedOpenComparison`: rationalization commutes with extension by zero along a
  quasi-compact open immersion, naturally and compatibly with all fractions of the
  extension-by-zero generators.

## References

* Bhatt--Scholze, Lemma 6.8.2(2) and Remark 6.8.15
* Stacks Tags 03DI and 03DJ
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 2048

universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings
namespace AlgebraicGeometry.ProEtale.RationalStratum

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The map on ordinary rationalizations is sheafification of `1 ⊗ f`. -/
def integralPieceLocalizationMap (T : Scheme.{u})
    {H K : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))}
    (f : H ⟶ K) : integralModelRationalize l E T H ⟶ integralModelRationalize l E T K :=
  SheafOfModules.changeOfRingsHom (integralLatticeCoefficientMap T l E) H f

/-- The separate closed comparison on all localization fractions. Closed direct image
is evaluated on the actual base change. -/
def IsNormalizedClosedComparison {V S : Scheme.{u}} (t : S ⟶ V)
    (N : SheafOfModules.{u + 1} (latticeModuleRing S (latticeCoefficientIntegers l E)))
    (d : integralModelRationalize l E V
        ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) ≅
      (continuousModuleDirectImage t
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
          (integralModelRationalize l E S N)) : Prop :=
  ∀ (n : ℕ) (W : V.ProEt)
    (h : N.val.obj (op ((Scheme.proEtaleBaseChange t).obj W))),
    d.hom.val.app (op W)
      (tensorSection l E V ((continuousModuleDirectImage t
        (latticeCoefficientIntegers l E)).obj N) W ((uniformizer l E)⁻¹ ^ n) h) =
      tensorSection l E S N ((Scheme.proEtaleBaseChange t).obj W)
        ((uniformizer l E)⁻¹ ^ n) h

open Classical in
/-- The separate open comparison on every fraction of each presheaf extension generator. -/
def IsNormalizedOpenComparison {X : Scheme.{u}} (U : X.ProEt)
    (P : SheafOfModules.{u + 1}
      (latticeModuleRing U.left (latticeCoefficientIntegers l E)))
    (e : integralModelRationalize l E X
        ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).obj P) ≅
      (continuousModuleExtensionByZero U
        (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
          (integralModelRationalize l E U.left P)) : Prop :=
  ∀ (n : ℕ) (W : X.ProEt) (φ : W ⟶ U)
    (h : P.val.obj (op ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)))),
    e.hom.val.app (op W)
      (tensorSection l E X
        ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).obj P) W
        ((uniformizer l E)⁻¹ ^ n)
        (((PresheafOfModules.sheafificationAdjunction
          (𝟙 (latticeModuleRing X (latticeCoefficientIntegers l E)).obj)).unit.app
            ((SheafOfModules.extensionByZeroPresheaf
              (latticeModuleRing X (latticeCoefficientIntegers l E)) U).obj
                ((openSliceModules U (latticeCoefficientIntegers l E)).obj P))).app
                  (op W) (DirectSum.of _ φ h))) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (latticeModuleRing X
          (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj)).unit.app
            ((SheafOfModules.extensionByZeroPresheaf
              (latticeModuleRing X (WithAbs (Padic.coefficientExtensionAbsoluteValue l E)))
                U).obj ((openSliceModules U
                  (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
                    (integralModelRationalize l E U.left P)))).app (op W)
                      (DirectSum.of _ φ (tensorSection l E U.left P
                        ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ))
                          ((uniformizer l E)⁻¹ ^ n) h))

open Classical in
/-- Extension by zero of a morphism acts on the generator indexed by a factorization through
the open by the morphism on the indexed section. -/
theorem extensionByZero_map_generator {X : Scheme.{u}} (U : X.ProEt)
    (A : Type u) [TopologicalSpace A] [CommRing A] [IsTopologicalRing A]
    {P Q : SheafOfModules.{u + 1} (latticeModuleRing U.left A)} (g : P ⟶ Q)
    (W : X.ProEt) (φ : W ⟶ U)
    (h : P.val.obj (op ((Scheme.ProEt.sliceTo X U).obj (Over.mk φ)))) :
    ((continuousModuleExtensionByZero U A).map g).val.app (op W)
      (((PresheafOfModules.sheafificationAdjunction
        (𝟙 (latticeModuleRing X A).obj)).unit.app
          ((SheafOfModules.extensionByZeroPresheaf (latticeModuleRing X A) U).obj
            ((openSliceModules U A).obj P))).app (op W) (DirectSum.of _ φ h)) =
      ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (latticeModuleRing X A).obj)).unit.app
          ((SheafOfModules.extensionByZeroPresheaf (latticeModuleRing X A) U).obj
            ((openSliceModules U A).obj Q))).app (op W)
              (DirectSum.of _ φ (g.val.app _ h)) := by
  have := congrArg (fun k ↦ k.app (op W) (DirectSum.of _ φ h))
    ((PresheafOfModules.sheafificationAdjunction
        (𝟙 (latticeModuleRing X A).obj)).unit.naturality
      ((SheafOfModules.extensionByZeroPresheaf (latticeModuleRing X A) U).map
        ((openSliceModules U A).map g)))
  have key : ((SheafOfModules.extensionByZeroPresheaf (latticeModuleRing X A) U).map
      ((openSliceModules U A).map g)).app (op W) (DirectSum.of _ φ h) =
        DirectSum.of _ φ (g.val.app _ h) := by
    exact DFinsupp.mapRange_single (hf := fun _ ↦ map_zero _)
  rw [← key]
  exact this.symm


/-- Ordinary rationalization commutes with direct image along a closed immersion on
constructible integral module sheaves, through comparisons that are natural and fixed on
all localization fractions. -/
theorem exists_isNormalizedClosedComparison {V S : Scheme.{u}}
    [IsNoetherian V] [IsNoetherian S] (t : S ⟶ V) [IsClosedImmersion t] :
    ∃ d : ∀ (N : SheafOfModules.{u + 1}
          (latticeModuleRing S (latticeCoefficientIntegers l E)))
        (_hN : IsContinuousConstructible S (latticeCoefficientIntegers l E) N),
          integralModelRationalize l E V
            ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) ≅
          (continuousModuleDirectImage t
            (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
              (integralModelRationalize l E S N),
      (∀ N hN, IsNormalizedClosedComparison l E t N (d N hN)) ∧
      ∀ N N' hN hN' (f : N ⟶ N'),
        integralPieceLocalizationMap l E V
            ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).map f) ≫
            (d N' hN').hom =
          (d N hN).hom ≫
            (continuousModuleDirectImage t
              (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map
                (integralPieceLocalizationMap l E S f) := by
  sorry

/-- Ordinary rationalization commutes with extension by zero along a quasi-compact open
immersion on constructible integral module sheaves, through comparisons that are natural and
fixed on all fractions of the extension-by-zero generators. -/
theorem exists_isNormalizedOpenComparison {X : Scheme.{u}}
    [IsNoetherian X] (U : X.ProEt) [IsOpenImmersion U.hom] [QuasiCompact U.hom]
    [IsNoetherian U.left] :
    ∃ e : ∀ (P : SheafOfModules.{u + 1}
          (latticeModuleRing U.left (latticeCoefficientIntegers l E)))
        (_hP : IsContinuousConstructible U.left (latticeCoefficientIntegers l E) P),
          integralModelRationalize l E X
            ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).obj P) ≅
          (continuousModuleExtensionByZero U
            (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).obj
              (integralModelRationalize l E U.left P),
      (∀ P hP, IsNormalizedOpenComparison l E U P (e P hP)) ∧
      ∀ P P' hP hP' (g : P ⟶ P'),
        integralPieceLocalizationMap l E X
            ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).map g) ≫
            (e P' hP').hom =
          (e P hP).hom ≫
            (continuousModuleExtensionByZero U
              (WithAbs (Padic.coefficientExtensionAbsoluteValue l E))).map
                (integralPieceLocalizationMap l E U.left g) := by
  sorry

end AlgebraicGeometry.ProEtale.RationalStratum
