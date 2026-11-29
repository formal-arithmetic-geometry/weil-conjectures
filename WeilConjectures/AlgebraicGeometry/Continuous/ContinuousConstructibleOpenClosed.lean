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
public import WeilConjectures.AlgebraicGeometry.Continuous.ContinuousConstructibleModule

/-! # Continuous constructibility of closed direct images and open extensions by zero

## Main statements

* `isContinuousConstructible_continuousModuleDirectImage`: direct image along a closed
  immersion of Noetherian schemes preserves continuous constructibility.
* `isContinuousConstructible_continuousModuleExtensionByZero`: extension by zero along a
  quasi-compact open immersion of Noetherian schemes preserves continuous constructibility.

## References

* Bhatt--Scholze, Lemma 6.8.13
* Stacks Tag 03DJ
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 2048

universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped ChangeOfRings
namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- Direct image along a closed immersion of Noetherian schemes preserves continuous
constructibility of integral module sheaves. -/
theorem isContinuousConstructible_continuousModuleDirectImage {V S : Scheme.{u}}
    [IsNoetherian V] [IsNoetherian S] (t : S ⟶ V) [IsClosedImmersion t]
    (N : SheafOfModules.{u + 1} (latticeModuleRing S (latticeCoefficientIntegers l E)))
    (hN : IsContinuousConstructible S (latticeCoefficientIntegers l E) N) :
    IsContinuousConstructible V (latticeCoefficientIntegers l E)
      ((continuousModuleDirectImage t (latticeCoefficientIntegers l E)).obj N) := by
  sorry

/-- Extension by zero along a quasi-compact open immersion of Noetherian schemes preserves
continuous constructibility of integral module sheaves. -/
theorem isContinuousConstructible_continuousModuleExtensionByZero {X : Scheme.{u}}
    [IsNoetherian X] (U : X.ProEt) [IsOpenImmersion U.hom] [QuasiCompact U.hom]
    [IsNoetherian U.left]
    (P : SheafOfModules.{u + 1} (latticeModuleRing U.left (latticeCoefficientIntegers l E)))
    (hP : IsContinuousConstructible U.left (latticeCoefficientIntegers l E) P) :
    IsContinuousConstructible X (latticeCoefficientIntegers l E)
      ((continuousModuleExtensionByZero U (latticeCoefficientIntegers l E)).obj P) := by
  sorry

end AlgebraicGeometry.ProEtale
