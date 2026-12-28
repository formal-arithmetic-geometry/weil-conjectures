/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralSourceBoundaryFormula

/-! # Steps of the source boundary transition: shared presentations

The shared abbreviations and first identifications for the compatibility of the initial integral
boundary with a completed finite coefficient change: the stage action on objects, the completed
integral scalar functor of the construction, and the integral coefficient comparison. The steps
themselves are in `NativeIntegralSourceBoundaryStageSteps` (the stage action),
`NativeIntegralSourceBoundarySupportSteps` (compact support of the scalar realizations) and
`NativeIntegralSourceBoundaryComparisonSteps` (the common-field normalization); they are
independent of each other.

## Implementation details

The construction is stated for arbitrary `FieldStage`s and the realizations for the coefficient
fields `Coefficient l (PadicAlgCl l) E`. The two presentations agree definitionally but carry
different instance terms, and unifying applied terms across them is expensive. Each statement
therefore uses one presentation for each arrow, the abbreviations below unfold exactly to the
terms of the construction, and every identification between the presentations is a separate
lemma. Components of composites are written as `(f :)` so that they are elaborated without an
expected type.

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

section RealizationAbbreviations

variable [NativeGeometry.{u} l] {T : Scheme.{u}} (R : Realization l T)

/-- Extension of scalars to the native coefficients of a realization. -/
abbrev realizationExtension (E : Index l (PadicAlgCl l)) :=
  pbcDerivedExtend ((R.coefficient E).integralMap l T)

/-- The common-field normalization of a realization between two coefficient stages. -/
abbrev realizationNormalization (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (M : DerivedCategory (scalarReductionSource l (Coefficient.{u} l (PadicAlgCl l) i) T)) :=
  pbcReductionNormalization
    (completedCoefficientMap l (Coefficient.{u} l (PadicAlgCl l) i)
      (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h) T)
    ((R.coefficient E).integralMap l T) ((R.coefficient i).integralMap l T)
    (R.coefficient_scalar i E h) M

end RealizationAbbreviations

theorem stage_eq (E : Index l (PadicAlgCl l)) (T : Scheme.{u}) :
    GeneralAlgebraicallyClosedCoefficients.Stage l (PadicAlgCl l) T E =
      C l (ULift.{u} (PadicAlgCl l)) T (.rational (finiteField l E)) := rfl

theorem stage_instance_heq (E : Index l (PadicAlgCl l)) (T : Scheme.{u}) :
    HEq (GeneralAlgebraicallyClosedCoefficients.stageCategory l (PadicAlgCl l) T E)
      (category l (ULift.{u} (PadicAlgCl l)) T (.rational (finiteField l E))) := HEq.rfl

/-- The stage action agrees on objects with the prescribed finite-stage operation. -/
theorem stageAction_obj_heq (stage : StageAction l D hl P c) (E : Index l (PadicAlgCl l))
    (A : GeneralAlgebraicallyClosedCoefficients.Stage l (PadicAlgCl l) X E) :
    HEq ((stage.system.Φ E).obj A)
      ((P.ring.operation c (.rational (finiteField l E))).F.obj A) :=
  Functor.obj_heq_of_heq (stage_eq l E X) (stage_eq l E Y) (stage_instance_heq l E X)
    (stage_instance_heq l E Y) (stage.finite E) HEq.rfl

/-- The stage action on a rationalized integral object is the raw localization of the integral
operation. -/
theorem stageAction_obj_rationalization (stage : StageAction l D hl P c)
    (E : Index l (PadicAlgCl l))
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X) :
    (stage.system.Φ E).obj
        ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l E) X).obj K) =
      (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
        ((PurCompactSupport.finiteTorIntegralInclusion l
          (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
            ((P.ring.operation c (.integral (finiteField l E))).F.obj K)) :=
  eq_of_heq ((stageAction_obj_heq l D hl P c stage E _).trans
    (heq_of_eq (((P.fields.rationalAction c (finiteField l E)).1 K).trans
      (finiteField_localization_obj l E Y _))))

/-- The equal-universe instance of `integralScalarExtensionOfUniverses` is
`integralScalarExtension`. -/
theorem integralScalarExtensionOfUniverses_eq (E L : Type u) [Field E] [Algebra (Padic l) E]
    [FiniteDimensional (Padic l) E] [Field L] [Algebra (Padic l) L]
    [FiniteDimensional (Padic l) L] (ι : E →ₐ[Padic l] L) (T : Scheme.{u}) :
    integralScalarExtensionOfUniverses.{u, u} l E L ι T = integralScalarExtension l E L ι T :=
  rfl

/-- The completed integral scalar functor of the construction is the integral scalar extension on
underlying objects. -/
theorem scalar_functor_obj_obj (E L : FieldStage.{u} l) (ι : E.carrier →ₐ[Padic l] L.carrier)
    (side : Bool) (M : C l (ULift.{u} (PadicAlgCl l)) (endpoint X Y side) (.integral E)) :
    ((P.ring.scalar (s := .integral E) (t := .integral L)
      (PurCompactSupport.completedChange l E.carrier L.carrier ι)
      (Allowed.integral E L ι) side).functor.obj M).obj =
      (integralScalarExtension l E.carrier L.carrier ι (endpoint X Y side)).obj M.obj :=
  (congrArg (fun F ↦ F.obj M) (P.ring.integralScalar_eq E L ι side)).trans
    (congrArg (fun F ↦ F.obj M.obj)
      (integralScalarExtensionOfUniverses_eq l E.carrier L.carrier ι (endpoint X Y side)))

set_option allowUnsafeReducibility true in
attribute [local irreducible] WeilConjectures.integralScalarExtension

/-- The completed integral scalar functor of the construction is the integral transition of the
common coefficient stages. -/
theorem scalar_functor_obj (i E : Index l (PadicAlgCl l)) (h : i ≤ E) (side : Bool)
    (M : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i)
      (endpoint X Y side)) :
    (PurCompactSupport.finiteTorIntegralInclusion l (Coefficient.{u} l (PadicAlgCl l) E)
        (endpoint X Y side)).obj
      ((P.ring.scalar (s := .integral (finiteField l i)) (t := .integral (finiteField l E))
        (PurCompactSupport.completedChange l (finiteField l i).carrier (finiteField l E).carrier
          (coefficientInclusion l (PadicAlgCl l) i E h))
        (Allowed.integral (finiteField l i) (finiteField l E)
          (coefficientInclusion l (PadicAlgCl l) i E h)) side).functor.obj M) =
      (GeneralAlgebraicallyClosedCoefficients.integralTransition l (PadicAlgCl l)
        (endpoint X Y side) i E h).obj
          ((PurCompactSupport.finiteTorIntegralInclusion l (Coefficient.{u} l (PadicAlgCl l) i)
            (endpoint X Y side)).obj M) :=
  ObjectProperty.FullSubcategory.ext
    (scalar_functor_obj_obj l D hl P (finiteField l i) (finiteField l E)
      (coefficientInclusion l (PadicAlgCl l) i E h) side M)

set_option allowUnsafeReducibility true in
attribute [local irreducible] WeilConjectures.sfRationalScalarExtension

section Abbreviations

variable (i E : Index l (PadicAlgCl l)) (h : i ≤ E)

/-- The finite-Tor inclusion at a common coefficient stage, in the presentation of the
construction. -/
abbrev finiteFieldInclusion (T : Scheme.{u}) :=
  @PurCompactSupport.finiteTorIntegralInclusion l _ (finiteField l E).carrier
    (finiteField l E).field (finiteField l E).algebra (finiteField l E).finite T

/-- The completed coefficients of a coefficient field stage. -/
abbrev stageCompleted (S : FieldStage.{u} l) := PurCompactSupport.completed l S.carrier

/-- The completed integral coefficient change along a map of coefficient field stages. -/
abbrev stageChange (S T : FieldStage.{u} l) (ι : S.carrier →ₐ[Padic l] T.carrier) :=
  PurCompactSupport.completedChange l S.carrier T.carrier ι

/-- The completed integral coefficient change between two common coefficient stages. -/
abbrev integralChange :=
  stageChange l (finiteField l i) (finiteField l E) (coefficientInclusion l (PadicAlgCl l) i E h)

/-- The completed integral scalar functor of the construction between two common coefficient
stages, on the source (`true`) or target (`false`) of the compactified morphism. -/
abbrev integralScalar (side : Bool) :=
  P.ring.scalar (s := .integral (finiteField l i)) (t := .integral (finiteField l E))
    (integralChange l i E h)
    (Allowed.integral (finiteField l i) (finiteField l E)
      (coefficientInclusion l (PadicAlgCl l) i E h)) side

/-- The integral coefficient comparison of the construction between two common coefficient
stages. -/
abbrev integralComparison :=
  Scalar.counitQ l (ULift.{u} (PadicAlgCl l)) (integralScalar l D hl P i E h true)
    (integralScalar l D hl P i E h false)
    (P.ring.comparison c (s := .integral (finiteField l i)) (t := .integral (finiteField l E))
      (integralChange l i E h)
      (Allowed.integral (finiteField l i) (finiteField l E)
        (coefficientInclusion l (PadicAlgCl l) i E h)))

end Abbreviations

/-- The two presentations of the finite-Tor inclusion agree on objects. -/
theorem finiteFieldInclusion_obj (E : Index l (PadicAlgCl l)) (T : Scheme.{u})
    (M : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) T) :
    (PurCompactSupport.finiteTorIntegralInclusion l (Coefficient.{u} l (PadicAlgCl l) E) T).obj M =
      (finiteFieldInclusion l E T).obj M := rfl

end WeilConjectures.LocallyFiniteAdicCompactSupport
