/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.FiniteFieldCoefficientBridges
import Mathlib.Util.CountHeartbeats

/-! # The canonical two-arrow formula for the source integral boundary

## References

* [Bhatt--Scholze, Proposition 6.8.14 and Remark 6.8.15]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true
set_option synthInstance.maxSize 2048
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
set_option genCtorIdx false
attribute [local irreducible] HasDerivedCategory.standard Padic
  CategoryTheory.ScalarLocalization.category
  Padic.coefficientExtensionIntegers Padic.coefficientExtensionUniformizer
attribute [local instance 2000] Shrink.instField
set_option allowUnsafeReducibility true in
attribute [local irreducible] WeilConjectures.PurCompactSupport.image
  CategoryTheory.Functor.mapDerivedCategory WeilConjectures.LocallyFiniteAdicRealization.sections
  WeilConjectures.PurCompactSupport.finiteTorIntegralInclusion
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
open scoped Obj
namespace WeilConjectures.LocallyFiniteAdicCompactSupport
open LocallyFiniteAdicRealization
open AlgebraicallyClosedCoefficients (Index Coefficient coefficientInclusion)
open ConstructibleExceptionalCoefficients
variable (l : ℕ) [Fact l.Prime]
variable (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
  {X Y : Scheme.{u}}
  [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
  [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
  {f : X ⟶ Y} [f.IsOver (Spec (.of D.k))]
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  (P : CoefficientConstruction l (ULift.{u} (PadicAlgCl l)) D hl (f := f))
  (c : Compactification f)

private theorem arrowHEq_of_comp_eq {C : Type*} [Category C] {A B D A' : C}
    (q : A ⟶ B) (r : B ⟶ D) {s : A ⟶ D} (hq : ArrowHEq q (𝟙 A')) (h : q ≫ r = s) :
    ArrowHEq r s := by
  obtain ⟨rfl, hB, hh⟩ := hq
  subst hB
  cases eq_of_heq hh
  subst h
  exact ⟨rfl, rfl, heq_of_eq (Category.id_comp r).symm⟩

/-- The rational left realization on a rationalized integral object is the raw localization of
the integral left realization. -/
theorem rationalLeft_app_rationalization (E : FieldStage.{u} l)
    (K : finiteTorConstructibleIntegralCategory l E.carrier X) :
    ArrowHEq ((P.ring.rationalLeft c E).hom.app
        ((rationalization l (ULift.{u} (PadicAlgCl l)) E X).obj K))
      ((sfRationalConstructibleLocalization l E.carrier Y).map
        ((P.ring.integralLeft c E).hom.app K)) :=
  arrowHEq_of_comp_eq _ _ ⟨rfl, (P.fields.rationalAction c E).1 K, P.localizationIdentity c E K⟩
    (P.fields.rationalization_normalized c E K)

set_option allowUnsafeReducibility true in
attribute [local irreducible] WeilConjectures.sfRationalConstructibleLocalization

/-- A rational arrow recorded as the rational left realization of a rationalized integral object
is the coefficient-level raw localization of the integral left realization. -/
theorem arrowHEq_localization_of_rationalLeft (E : Index l (PadicAlgCl l))
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X)
    {A B : sfRationalConstructibleCategory l (Coefficient.{u} l (PadicAlgCl l) E) Y} (r : A ⟶ B)
    (hr : ArrowHEq r ((P.ring.rationalLeft c (finiteField l E)).hom.app
      ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l E) X).obj K))) :
    ArrowHEq r ((sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).map
        ((P.ring.integralLeft c (finiteField l E)).hom.app K)) := by
  have h := hr.trans (rationalLeft_app_rationalization l D hl P c (finiteField l E) K)
  exact h

private theorem comp_assoc_of_eq {C : Type*} [Category C] {A B M D V : C} (n : A ⟶ B)
    (a : B ⟶ M) (t : A ⟶ D) (e : D ⟶ M) (r : M ⟶ V) (s : D ⟶ V) (h₁ : n ≫ a = t ≫ e)
    (h₂ : e ≫ r = s) : n ≫ a ≫ r = t ≫ s := by
  rw [← Category.assoc, h₁, Category.assoc, h₂]

/-- The integral left realization followed by the inverse compact-support realization is the
left realization. -/
theorem integralLeft_comp_inv (E : FieldStage.{u} l)
    (K : finiteTorConstructibleIntegralCategory l E.carrier X) :
    (sfIntegralConstructible l E.carrier Y).ι.map ((P.ring.integralLeft c E).hom.app K) ≫
      (sfQcqsCompactSupportRealization l E.carrier D.k
        (PurCompactSupport.coefficientPrimeUnit l D hl) c).inv.app
          ((PurCompactSupport.finiteTorIntegralInclusion l E.carrier X).obj K) =
      (P.ring.left c (.integral E)).hom.app K := by
  rw [P.ring.integralLeft_normalized c E K, Category.assoc, Iso.hom_inv_id_app]
  exact Category.comp_id _

set_option allowUnsafeReducibility true in
attribute [local irreducible] WeilConjectures.sfQcqsCompactSupportRealization

/-- `integralLeft_comp_inv` in the coefficient-level presentation. -/
theorem integralLeft_comp_inv_coefficient (E : Index l (PadicAlgCl l))
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X) :
    (sfIntegralConstructible l (Coefficient.{u} l (PadicAlgCl l) E) Y).ι.map
        ((P.ring.integralLeft c (finiteField l E)).hom.app K) ≫
      (sfQcqsCompactSupportRealization l (Coefficient.{u} l (PadicAlgCl l) E)
          D.k (PurCompactSupport.coefficientPrimeUnit l D hl) c).inv.app
            ((PurCompactSupport.finiteTorIntegralInclusion l
              (Coefficient.{u} l (PadicAlgCl l) E) X).obj K) =
      (P.ring.left c (.integral (finiteField l E))).hom.app K :=
  integralLeft_comp_inv l D hl P c (finiteField l E) K

/-- The source boundary arrow with its rational arrow replaced by the realized localization of
the integral left realization. -/
theorem integralSourceBoundary_arrowHEq [G : NativeGeometry.{u} l]
    (target : Realization l Y) (E : Index l (PadicAlgCl l))
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X)
    {U V : DerivedCategory (proEtaleRingModules Y (ringSheaf l Y))} (b : U ⟶ V)
    (hb : IntegralSourceBoundary l D hl P c target E K b) :
    ArrowHEq b
      ((sections l Y).mapDerivedCategory.map (target.J.map
          ((GeneralAlgebraicallyClosedCoefficients.inclusion
            (l := l) (Ω := PadicAlgCl l) (Y := Y) E).map
              ((sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).map
                ((P.ring.integralLeft c (finiteField l E)).hom.app K)))) ≫
        (target.integral E).hom.app
          ((sfCompactSupportFiniteIntegralFunctor l D.k
            (PurCompactSupport.coefficientPrimeUnit l D hl) c
            (Coefficient.{u} l (PadicAlgCl l) E)).obj
              ((PurCompactSupport.finiteTorIntegralInclusion l
                (Coefficient.{u} l (PadicAlgCl l) E) X).obj K)) ≫
        (pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
          ((sfQcqsCompactSupportRealization l (Coefficient.{u} l (PadicAlgCl l) E)
            D.k (PurCompactSupport.coefficientPrimeUnit l D hl) c).inv.app
              ((PurCompactSupport.finiteTorIntegralInclusion l
                (Coefficient.{u} l (PadicAlgCl l) E) X).obj K))) := by
  rcases hb with ⟨A, B, r, hr, M₁, M₂, a₀, a₁, a₂, h₀, h₁, h₂, rfl⟩
  have hr' := arrowHEq_localization_of_rationalLeft l D hl P c E K r hr
  have h₀' := h₀.trans (((hr'.map (GeneralAlgebraicallyClosedCoefficients.inclusion
    (l := l) (Ω := PadicAlgCl l) (Y := Y) E)).map target.J).map
      (sections l Y).mapDerivedCategory)
  exact h₀'.comp (h₁.comp h₂)

/-- Naturality of the target integral realization at the integral left realization. -/
theorem integral_naturality_integralLeft [G : NativeGeometry.{u} l]
    (target : Realization l Y) (E : Index l (PadicAlgCl l))
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X) :
    (sections l Y).mapDerivedCategory.map (target.J.map
          ((GeneralAlgebraicallyClosedCoefficients.inclusion
            (l := l) (Ω := PadicAlgCl l) (Y := Y) E).map
              ((sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).map
                ((P.ring.integralLeft c (finiteField l E)).hom.app K)))) ≫
        (target.integral E).hom.app
          ((sfCompactSupportFiniteIntegralFunctor l D.k
            (PurCompactSupport.coefficientPrimeUnit l D hl) c
            (Coefficient.{u} l (PadicAlgCl l) E)).obj
              ((PurCompactSupport.finiteTorIntegralInclusion l
                (Coefficient.{u} l (PadicAlgCl l) E) X).obj K)) =
      (target.integral E).hom.app
          ((PurCompactSupport.finiteTorIntegralInclusion l
            (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
              ((P.ring.operation c (.integral (finiteField l E))).F.obj K)) ≫
        (pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
          ((sfIntegralConstructible l (Coefficient.{u} l (PadicAlgCl l) E) Y).ι.map
            ((P.ring.integralLeft c (finiteField l E)).hom.app K)) :=
  (target.integral E).hom.naturality ((P.ring.integralLeft c (finiteField l E)).hom.app K)

/-- The coefficient-level inclusion of the integral left realization, followed by the inverse
compact-support realization, extends to the left realization. -/
theorem integralLeft_realized [G : NativeGeometry.{u} l]
    (target : Realization l Y) (E : Index l (PadicAlgCl l))
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X) :
    (pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
        ((sfIntegralConstructible l (Coefficient.{u} l (PadicAlgCl l) E) Y).ι.map
          ((P.ring.integralLeft c (finiteField l E)).hom.app K)) ≫
      (pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
        ((sfQcqsCompactSupportRealization l (Coefficient.{u} l (PadicAlgCl l) E)
          D.k (PurCompactSupport.coefficientPrimeUnit l D hl) c).inv.app
            ((PurCompactSupport.finiteTorIntegralInclusion l
              (Coefficient.{u} l (PadicAlgCl l) E) X).obj K)) =
      (pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
        ((P.ring.left c (.integral (finiteField l E))).hom.app K) := by
  rw [← Functor.map_comp, integralLeft_comp_inv_coefficient l D hl P c E K]

/-- The endpoint-recorded first three factors determine the source boundary arrow: it is the
target integral realization followed by extension of the left realization. -/
theorem integralSourceBoundary_formula [G : NativeGeometry.{u} l]
    (target : Realization l Y) (E : Index l (PadicAlgCl l))
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X)
    {U V : DerivedCategory (proEtaleRingModules Y (ringSheaf l Y))} (b : U ⟶ V)
    (hb : IntegralSourceBoundary l D hl P c target E K b) :
    ArrowHEq b
      ((target.integral E).hom.app
          ((PurCompactSupport.finiteTorIntegralInclusion l
            (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
              ((P.ring.operation c (.integral (finiteField l E))).F.obj K)) ≫
        (pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
          ((P.ring.left c (.integral (finiteField l E))).hom.app K)) := by
  refine (integralSourceBoundary_arrowHEq l D hl P c target E K b hb).trans
    ⟨rfl, rfl, heq_of_eq ?_⟩
  exact comp_assoc_of_eq _ _ _ _ _ _ (integral_naturality_integralLeft l D hl P c target E K)
    (integralLeft_realized l D hl P c target E K)

end WeilConjectures.LocallyFiniteAdicCompactSupport
