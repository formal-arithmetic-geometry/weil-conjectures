/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeCompactSupportScalarTransitions
public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralSourceBoundarySteps

/-! # Steps of the source boundary transition: compact support of the scalar realizations

Compact support of the inverse scalar realizations of the construction and of the common-field
scalar change (see `NativeIntegralSourceBoundarySteps` for the presentations used).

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

set_option allowUnsafeReducibility true in
attribute [local irreducible] WeilConjectures.PurCompactSupport.image
  CategoryTheory.Functor.mapDerivedCategory WeilConjectures.LocallyFiniteAdicRealization.sections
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

set_option allowUnsafeReducibility true in
attribute [local irreducible] WeilConjectures.integralScalarExtension

set_option allowUnsafeReducibility true in
attribute [local irreducible] WeilConjectures.sfRationalScalarExtension

private theorem heq_app_of_heq {C D : Type*} [Category C] [Category D] {F G F' G' : C ⥤ D}
    (α : F ⟶ G) (α' : F' ⟶ G') (hF : F = F') (hG : G = G') (h : HEq α α') (A : C) :
    HEq (α.app A) (α'.app A) := by
  subst hF hG
  cases h
  rfl

/-- The completed scalar comparison at a finite stage is the coefficient-level completed tensor
comparison. -/
theorem finiteField_completedScalarComparison (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (T : Scheme.{u}) :
    HEq (completedScalarComparison.{u, u} l (finiteField l i).carrier (finiteField l E).carrier
        (coefficientInclusion l (PadicAlgCl l) i E h) T)
      (completedScalarComparison.{u, u} l (Coefficient.{u} l (PadicAlgCl l) i)
        (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h) T) :=
  HEq.rfl

/-- The inverse scalar realization of the construction is the completed tensor comparison. -/
theorem integralScalar_realization_inv_heq (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (side : Bool) (M : finiteTorConstructibleIntegralCategory l
      (Coefficient.{u} l (PadicAlgCl l) i) (endpoint X Y side)) :
    HEq ((integralScalar l D hl P i E h side).realization.inv.app M)
      ((completedScalarComparison.{u, u} l (Coefficient.{u} l (PadicAlgCl l) i)
        (Coefficient.{u} l (PadicAlgCl l) E)
        (coefficientInclusion l (PadicAlgCl l) i E h) (endpoint X Y side)).app M.obj) :=
  (P.ring.integralScalar_normalized (finiteField l i) (finiteField l E)
    (coefficientInclusion l (PadicAlgCl l) i E h) side M).trans
      (heq_app_of_heq _ _ rfl rfl (finiteField_completedScalarComparison l i E h _) M.obj)

/-- A finite-Tor integral object over the larger field with the integral scalar extension as
underlying object is the scalar functor of the construction applied to the original object. -/
theorem integralScalar_obj_eq (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X)
    (KE : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X)
    (hKE : KE.obj =
      (integralScalarExtension l (Coefficient.{u} l (PadicAlgCl l) i)
        (Coefficient.{u} l (PadicAlgCl l) E)
        (coefficientInclusion l (PadicAlgCl l) i E h) X).obj K.obj) :
    KE = (integralScalar l D hl P i E h true).functor.obj K :=
  ObjectProperty.FullSubcategory.ext
    (hKE.trans (scalar_functor_obj_obj l D hl P (finiteField l i) (finiteField l E)
      (coefficientInclusion l (PadicAlgCl l) i E h) true K).symm)

/-- The integral transition of the integral operation is the finite-stage inclusion of its scalar
extension. -/
theorem integralTransition_operation (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    (GeneralAlgebraicallyClosedCoefficients.integralTransition l (PadicAlgCl l) Y i E h).obj
        ((PurCompactSupport.finiteTorIntegralInclusion l
          (Coefficient.{u} l (PadicAlgCl l) i) Y).obj
            ((P.ring.operation c (.integral (finiteField l i))).F.obj K)) =
      (finiteFieldInclusion l E Y).obj ((integralScalar l D hl P i E h false).functor.obj
        ((P.ring.operation c (.integral (finiteField l i))).F.obj K)) :=
  (scalar_functor_obj l D hl P i E h false _).symm.trans (finiteFieldInclusion_obj l E Y _)

omit [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] in
/-- The compact-support coefficient comparison of the finite-stage change is the
coefficient-level one. -/
theorem finiteField_comparison (i E : Index l (PadicAlgCl l)) (h : i ≤ E) :
    HEq (PurCompactSupport.comparison (integralChange l i E h) c)
      (PurCompactSupport.comparison
        (PurCompactSupport.completedChange l (Coefficient.{u} l (PadicAlgCl l) i)
          (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h)) c) :=
  HEq.rfl

omit [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] in
/-- The compact-support image of the finite-stage completed coefficients is the
coefficient-level one. -/
theorem finiteField_image (E : Index l (PadicAlgCl l)) :
    HEq (PurCompactSupport.image (stageCompleted l (finiteField l E)) c)
      (PurCompactSupport.image (PurCompactSupport.completed l
        (Coefficient.{u} l (PadicAlgCl l) E)) c) :=
  HEq.rfl

/-- The underlying object of the scalar functor of the construction is the coefficient-level
integral scalar extension. -/
theorem integralScalar_obj_obj (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ((integralScalar l D hl P i E h true).functor.obj K).obj =
      (integralScalarExtensionOfUniverses l (Coefficient.{u} l (PadicAlgCl l) i)
        (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h)
          X).obj K.obj :=
  (scalar_functor_obj_obj l D hl P (finiteField l i) (finiteField l E)
    (coefficientInclusion l (PadicAlgCl l) i E h) true K).trans
      (congrArg (fun F ↦ F.obj K.obj) (integralScalarExtensionOfUniverses_eq l
        (Coefficient.{u} l (PadicAlgCl l) i) (Coefficient.{u} l (PadicAlgCl l) E)
        (coefficientInclusion l (PadicAlgCl l) i E h) X).symm)

/-- The underlying object of the scalar functor of the construction is the coefficient-level
integral scalar extension, on either endpoint. -/
theorem integralScalar_obj_obj_side (i E : Index l (PadicAlgCl l)) (h : i ≤ E) (side : Bool)
    (M : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i)
      (endpoint X Y side)) :
    ((integralScalar l D hl P i E h side).functor.obj M).obj =
      (integralScalarExtensionOfUniverses l (Coefficient.{u} l (PadicAlgCl l) i)
        (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h)
          (endpoint X Y side)).obj M.obj :=
  (scalar_functor_obj_obj l D hl P (finiteField l i) (finiteField l E)
    (coefficientInclusion l (PadicAlgCl l) i E h) side M).trans
      (congrArg (fun F ↦ F.obj M.obj) (integralScalarExtensionOfUniverses_eq l
        (Coefficient.{u} l (PadicAlgCl l) i) (Coefficient.{u} l (PadicAlgCl l) E)
        (coefficientInclusion l (PadicAlgCl l) i E h) (endpoint X Y side)).symm)

omit [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f] in
/-- The compact-support coefficient comparison of the finite-stage change is the coefficient-level
one on components. -/
theorem support_comparison_app_arrowHEq (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ArrowHEq
      ((PurCompactSupport.comparison (integralChange l i E h) c).app
          ((RingStage.inclusion l (ULift.{u} (PadicAlgCl l)) X
            (.integral (finiteField l i))).obj K))
      ((PurCompactSupport.comparison
          (PurCompactSupport.completedChange l (Coefficient.{u} l (PadicAlgCl l) i)
            (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h))
            c).app K.obj) :=
  ⟨rfl, rfl, heq_app_of_heq _ _ rfl rfl (finiteField_comparison l c i E h) _⟩

/-- Compact support of the inverse scalar realization of the construction is compact support of
the completed tensor comparison. -/
theorem support_image_arrowHEq (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ArrowHEq
      ((PurCompactSupport.image (stageCompleted l (finiteField l E)) c).map
          ((integralScalar l D hl P i E h true).realization.inv.app K))
      ((PurCompactSupport.image (PurCompactSupport.completed l
          (Coefficient.{u} l (PadicAlgCl l) E)) c).map
            ((completedTensorComparison l X (Coefficient.{u} l (PadicAlgCl l) i)
              (Coefficient.{u} l (PadicAlgCl l) E)
              (coefficientInclusion l (PadicAlgCl l) i E h)).app K.obj)) :=
  ⟨rfl, eq_of_heq (Functor.obj_heq_of_heq rfl rfl HEq.rfl HEq.rfl (finiteField_image l c E)
      (heq_of_eq (integralScalar_obj_obj l D hl P i E h K))),
    Functor.map_heq_of_heq rfl rfl HEq.rfl HEq.rfl (finiteField_image l c E) _ _ HEq.rfl
      (heq_of_eq (integralScalar_obj_obj l D hl P i E h K))
      (integralScalar_realization_inv_heq l D hl P i E h true K)⟩

/-- The compact-support coefficient comparison followed by the inverse scalar realization of the
construction is the coefficient-level comparison followed by the completed tensor comparison. -/
theorem support_comparison_arrowHEq (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ArrowHEq
      (((PurCompactSupport.comparison (integralChange l i E h) c).app
          ((RingStage.inclusion l (ULift.{u} (PadicAlgCl l)) X
            (.integral (finiteField l i))).obj K) :) ≫
        ((PurCompactSupport.image (stageCompleted l (finiteField l E)) c).map
          ((integralScalar l D hl P i E h true).realization.inv.app K) :))
      (((PurCompactSupport.comparison
          (PurCompactSupport.completedChange l (Coefficient.{u} l (PadicAlgCl l) i)
            (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h))
            c).app K.obj :) ≫
        ((PurCompactSupport.image (PurCompactSupport.completed l
          (Coefficient.{u} l (PadicAlgCl l) E)) c).map
            ((completedTensorComparison l X (Coefficient.{u} l (PadicAlgCl l) i)
              (Coefficient.{u} l (PadicAlgCl l) E)
              (coefficientInclusion l (PadicAlgCl l) i E h)).app K.obj) :)) :=
  (support_comparison_app_arrowHEq l c i E h K).comp (support_image_arrowHEq l D hl P c i E h K)

/-- The canonical source boundary arrow at the integral scalar extension, in the presentation of
the construction. -/
theorem canonicalSource_scalar_arrowHEq [NativeGeometry.{u} l] (target : Realization l Y)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X)
    (KE : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X)
    (hKE : KE.obj =
      (integralScalarExtension l (Coefficient.{u} l (PadicAlgCl l) i)
        (Coefficient.{u} l (PadicAlgCl l) E)
        (coefficientInclusion l (PadicAlgCl l) i E h) X).obj K.obj) :
    ArrowHEq
      ((target.integral E).hom.app
          ((PurCompactSupport.finiteTorIntegralInclusion l
            (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
              ((P.ring.operation c (.integral (finiteField l E))).F.obj KE)) ≫
        (pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
          ((P.ring.left c (.integral (finiteField l E))).hom.app KE))
      (((target.integral E).hom.app ((finiteFieldInclusion l E Y).obj
        ((P.ring.operation c (.integral (finiteField l E))).F.obj
          ((integralScalar l D hl P i E h true).functor.obj K))) :) ≫
        ((realizationExtension l target E).map
          ((P.ring.left c (.integral (finiteField l E))).hom.app
            ((integralScalar l D hl P i E h true).functor.obj K)) :)) := by
  obtain rfl := integralScalar_obj_eq l D hl P i E h K KE hKE
  exact ⟨rfl, rfl, HEq.rfl⟩

private theorem app_arrowHEq_of_eq {C D : Type*} [Category C] [Category D] {F H : C ⥤ D}
    (α : F ⟶ H) {A B : C} (h : A = B) : ArrowHEq (α.app A) (α.app B) := by
  subst h
  exact ArrowHEq.refl _

/-- The inverse target integral realization at the integral transition is its value at the
finite-stage scalar extension. -/
theorem integral_inv_transition_arrowHEq [NativeGeometry.{u} l] (target : Realization l Y)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ArrowHEq
      ((target.integral E).inv.app
        ((GeneralAlgebraicallyClosedCoefficients.integralTransition l (PadicAlgCl l) Y i E h).obj
          ((PurCompactSupport.finiteTorIntegralInclusion l
            (Coefficient.{u} l (PadicAlgCl l) i) Y).obj
              ((P.ring.operation c (.integral (finiteField l i))).F.obj K))))
      ((target.integral E).inv.app ((finiteFieldInclusion l E Y).obj
        ((integralScalar l D hl P i E h false).functor.obj
          ((P.ring.operation c (.integral (finiteField l i))).F.obj K)))) :=
  app_arrowHEq_of_eq _ (integralTransition_operation l D hl P c i E h K)

/-- The realized completed tensor comparison of the common-field normalization is the realized
inverse scalar realization of the construction. -/
theorem completedTensor_realized_arrowHEq [NativeGeometry.{u} l] (target : Realization l Y)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ArrowHEq
      ((pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
        ((completedTensorComparison l Y (Coefficient.{u} l (PadicAlgCl l) i)
          (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h)).app
            ((PurCompactSupport.finiteTorIntegralInclusion l
              (Coefficient.{u} l (PadicAlgCl l) i) Y).obj
                ((P.ring.operation c (.integral (finiteField l i))).F.obj K)).obj))
      ((realizationExtension l target E).map
        ((integralScalar l D hl P i E h false).realization.inv.app
          ((P.ring.operation c (.integral (finiteField l i))).F.obj K))) :=
  ArrowHEq.map _ ⟨rfl, (integralScalar_obj_obj_side l D hl P i E h false _).symm,
    (integralScalar_realization_inv_heq l D hl P i E h false _).symm⟩

private theorem iso_inv_family_arrowHEq {α : Type*} {C : Type*} [Category C] {F G : α → C}
    (N : ∀ a, F a ≅ G a) {a b : α} (h : a = b) : ArrowHEq (N a).inv (N b).inv := by
  subst h
  exact ArrowHEq.refl _

set_option allowUnsafeReducibility true in
attribute [local semireducible] WeilConjectures.integralScalarExtension

/-- Compact support of the common-field scalar change, in the presentation of the construction. -/
theorem supportScalarTransition_arrowHEq [NativeGeometry.{u} l] (target : Realization l Y)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ArrowHEq
      (((realizationNormalization l target i E h
        ((PurCompactSupport.image (stageCompleted l (finiteField l i)) c).obj K.obj)).inv :) ≫
      ((realizationExtension l target E).map
        ((PurCompactSupport.comparison (integralChange l i E h) c).app
          ((RingStage.inclusion l (ULift.{u} (PadicAlgCl l)) X
            (.integral (finiteField l i))).obj K) ≫
        (PurCompactSupport.image (stageCompleted l (finiteField l E)) c).map
          ((integralScalar l D hl P i E h true).realization.inv.app K)) :))
      (supportScalarTransition l c target i E h K.obj) :=
  ((iso_inv_family_arrowHEq (realizationNormalization l target i E h)
    (eq_of_heq (Functor.obj_heq_of_heq rfl rfl HEq.rfl HEq.rfl (finiteField_image l c i)
      HEq.rfl))).comp
    ((support_comparison_arrowHEq l D hl P c i E h K).map
      (realizationExtension l target E))).trans ⟨rfl, rfl, HEq.rfl⟩

end WeilConjectures.LocallyFiniteAdicCompactSupport
