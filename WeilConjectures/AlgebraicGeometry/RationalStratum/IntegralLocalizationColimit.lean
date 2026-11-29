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

/-! # Rationalization as the sequential colimit of multiplication by the uniformizer

## Main statements

* `hasNormalizedIntegralLocalization`: the ordinary rationalization of an integral module sheaf
  is the sequential colimit of multiplication by the uniformizer, with legs `h ↦ h / ϖⁿ`.

## References

* Stacks Tags 00CM, 03CY and 03EK
* Bhatt--Scholze, Lemma 6.8.2(2)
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

/-- The sequential localization colimit, with its transition and every leg specified
on sections. The coefficient restriction is the actual one along the integral inclusion.
The comparison to the cocone point is fixed by all fraction maps, rather than chosen
as an unspecified module isomorphism. -/
def HasNormalizedIntegralLocalization (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    Prop :=
  ∃ (s : H ⟶ H),
    (∀ (W : T.ProEt) (h : H.val.obj (op W)),
      s.val.app (op W) h = latticeConstantCoefficient T (latticeCoefficientIntegers l E) W
        ⟨uniformizer l E, (Padic.coefficientExtensionUniformizer l E).property⟩ • h) ∧
    ∃ (c : Cocone (Functor.ofSequence (X := fun _ : ℕ ↦ H) (fun _ ↦ s)))
      (b : c.pt ≅ (SheafOfModules.restrictScalars.{u + 1}
        ((sheafCompose (Scheme.ProEt.topology T)
          (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})).map
            (integralLatticeCoefficientMap T l E))).obj
            (integralModelRationalize l E T H)),
      Nonempty (IsColimit c) ∧
      ∀ (n : ℕ) (W : T.ProEt) (h : H.val.obj (op W)),
        (c.ι.app n ≫ b.hom).val.app (op W) h =
          tensorSection l E T H W ((uniformizer l E)⁻¹ ^ n) h

/-- Every integral module sheaf is the sequential colimit of multiplication by the uniformizer,
with colimit its ordinary rationalization and legs `h ↦ h / ϖⁿ`. -/
theorem hasNormalizedIntegralLocalization (T : Scheme.{u})
    (H : SheafOfModules.{u + 1} (latticeModuleRing T (latticeCoefficientIntegers l E))) :
    HasNormalizedIntegralLocalization l E T H := by
  sorry

end AlgebraicGeometry.ProEtale.RationalStratum
