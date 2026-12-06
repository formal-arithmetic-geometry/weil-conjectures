/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleRealization
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleRealization
import all WeilConjectures.SmoothPurity.Integral.IntegralExceptionalInverseImage

/-!
# Naturality of the finite coordinate comparisons

The coordinate/evaluation comparisons `integralExceptionalCoordinatesFixed` and
`integralExceptionalCoordinatesInvFixed` are natural in the system.

## Implementation details

`integralExceptionalCoordinatesFixed` is the component of a composite of natural isomorphisms:
the evaluation model, the localized coordinate equality and the derived level comparison.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry SheafOfModules
namespace WeilConjectures

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E] (W : Scheme.{u})
  (P : CoefficientEvaluationDerivedPackage.{u + 1, u, u + 1, u + 2} (J := Scheme.ProEt.topology W)
    (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E))

/-- The direct coordinate/evaluation comparison is natural in the system. -/
theorem integralExceptionalCoordinatesFixed_naturality {N N' : coefficientSequenceDerived l E W}
    (φ : N ⟶ N') (n : ℕ) :
    (integralExceptionalProRealization l E W n).mapDerivedCategory.map
        ((P.evaluation n).map ((integralExceptionalDerivedCoordinates l E W).map φ)) ≫
      (integralExceptionalCoordinatesFixed l E W P N' n).hom =
    (integralExceptionalCoordinatesFixed l E W P N n).hom ≫
      (Scheme.sfIntrinsicDerivedEquivalence W
        (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E W n).map φ) := by
  have h₁ := (Functor.whiskerLeft (integralExceptionalDerivedCoordinates l E W)
      (integralExceptionalProEvaluationModel l E W P n).hom ≫
    ((integralExceptionalCoordinates l E W).mapDerivedCategoryCompIso
      (coefficientEvaluation.{u + 1, u, u + 1} (J := Scheme.ProEt.topology W)
        (O := integralExceptionalIntegers l E) (ell := integralExceptionalUniformizer l E)
          n)).hom ≫
    (Functor.mapDerivedCategoryNatIso
      (eqToIso (integralExceptionalCoordinatesEvaluation l E W n))).hom ≫
    ((coefficientSequenceEvaluation l E W n).mapDerivedCategoryCompIso
      (integralExceptionalLevel l E W n)).inv).naturality φ
  have h₂ := (integralExceptionalDerivedLevelFixed l E W n).hom.naturality
    ((coefficientSequenceEvaluation l E W n).mapDerivedCategory.map φ)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.comp_map,
    Category.assoc] at h₁ h₂
  simp only [integralExceptionalCoordinatesFixed, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, Category.assoc]
  have h₃ := congrArg (integralExceptionalProRealization l E W n).mapDerivedCategory.map h₁
  simp only [Functor.map_comp] at h₃
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₃]
  exact congrArg _ (congrArg _ (congrArg _ (congrArg _ h₂)))

/-- The inverse coordinate/evaluation comparison is natural in the system. -/
theorem integralExceptionalCoordinatesInvFixed_naturality
    {N N' : DerivedCategory (CoefficientSystem (J := Scheme.ProEt.topology W)
      (integralExceptionalIntegers l E) (integralExceptionalUniformizer l E))}
    (φ : N ⟶ N') (n : ℕ) :
    (Scheme.sfIntrinsicDerivedEquivalence W
        (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E W n).map
          ((integralExceptionalDerivedCoordinatesInv l E W).map φ)) ≫
      (integralExceptionalCoordinatesInvFixed l E W P N' n).hom =
    (integralExceptionalCoordinatesInvFixed l E W P N n).hom ≫
      (integralExceptionalProRealization l E W n).mapDerivedCategory.map
        ((P.evaluation n).map φ) := by
  let : (integralExceptionalCoordinates l E W).asEquivalence.functor.Additive :=
    integralExceptionalCoordinates_additive l E W
  have h := integralExceptionalCoordinatesFixed_naturality l E W P
    ((integralExceptionalDerivedCoordinatesInv l E W).map φ) n
  have h' : (Scheme.sfIntrinsicDerivedEquivalence W
        (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceDerivedEvaluation l E W n).map
          ((integralExceptionalDerivedCoordinatesInv l E W).map φ)) ≫
      (integralExceptionalCoordinatesFixed l E W P
        ((integralExceptionalDerivedCoordinatesInv l E W).obj N') n).inv =
      (integralExceptionalCoordinatesFixed l E W P
        ((integralExceptionalDerivedCoordinatesInv l E W).obj N) n).inv ≫
      (integralExceptionalProRealization l E W n).mapDerivedCategory.map
        ((P.evaluation n).map ((integralExceptionalDerivedCoordinates l E W).map
          ((integralExceptionalDerivedCoordinatesInv l E W).map φ))) := by
    rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  have hε := ((integralExceptionalCoordinates l E W).asEquivalence.mapDerivedCategory
    ).counitIso.hom.naturality φ
  simp only [integralExceptionalCoordinatesInvFixed, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom]
  rw [reassoc_of% h', Category.assoc]
  congr 1
  simp only [← Functor.map_comp]
  exact congrArg _ (congrArg _ hε)

end WeilConjectures
