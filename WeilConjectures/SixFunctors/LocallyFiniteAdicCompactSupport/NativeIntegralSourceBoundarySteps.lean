/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralSourceBoundaryFormula
public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeCompactSupportScalarTransitions
import Mathlib.Util.CountHeartbeats
import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralStageObject
import WeilConjectures.AlgebraicGeometry.Rational.RationalPullComputation

/-! # Steps of the source boundary transition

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

variable [G : NativeGeometry.{u} l] {T : Scheme.{u}} (R : Realization l T)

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

/-- A morphism of stage systems sends the canonical isomorphism to a later stage to the canonical
isomorphism of the image followed by the stage component of its transition comparison. -/
theorem StageSystem.Morphism.map_isoToStage
    {I : Type*} [Preorder I] [IsDirectedOrder I]
    {A : I → Type*} [∀ i, Category (A i)]
    {B : I → Type*} [∀ i, Category (B i)]
    {S : StageSystem A} {T : StageSystem B} (F : S.Morphism T)
    {i j : I} (h : i ≤ j) (K : A i) :
    F.functor.map (S.isoToStage ⟨i, K⟩ h).hom =
      (T.isoToStage ⟨i, (F.Φ i).obj K⟩ h).hom ≫
        (T.ι j).map ((F.β h).hom.app K) := by
  dsimp only [StageSystem.isoToStage]
  erw [StageSystem.ι_map_eq (le_rfl : j ≤ j), F.functor_map_mkHom,
    StageSystem.PairCategory.mkHom_comp_mkHom]
  congr 1
  dsimp only [StageSystem.Morphism.mapAt]
  have hc := F.coh h (le_rfl : j ≤ j) K
  have hc' := congrArg (fun t ↦
    ((T.assoc h (le_rfl : j ≤ j)).inv.app ((F.Φ i).obj K)) ≫ t ≫
      (F.Φ j).map ((S.assoc h (le_rfl : j ≤ j)).inv.app K) ≫
        (F.β (le_rfl : j ≤ j)).inv.app ((S.T h).obj K)) hc
  simp only [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id_app] at hc'
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app,
    Category.comp_id, Iso.inv_hom_id_app_assoc] at hc'
  exact hc'.symm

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
  obj_heq_congr (stage_eq l E X) (stage_eq l E Y) (stage_instance_heq l E X)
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

private theorem isoToStage_congr {I : Type*} [Preorder I] [IsDirectedOrder I]
    {A : I → Type*} [∀ i, Category (A i)] {T : Type*} [Category T]
    (S : StageSystem A) (G : S.PairCategory ⥤ T) {i j : I} (h : i ≤ j) {x x' : A i}
    (hx : x = x') :
    ArrowHEq (G.map (S.isoToStage ⟨i, x⟩ h).hom) (G.map (S.isoToStage ⟨i, x'⟩ h).hom) := by
  subst hx
  exact ArrowHEq.refl _

/-- The common-field normalization of the target realization, at the stage-action image of a
rationalized integral object. -/
theorem stageAction_commonField [G : NativeGeometry.{u} l] (target : Realization l Y)
    (stage : StageAction l D hl P c) (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    let L := (PurCompactSupport.finiteTorIntegralInclusion l
      (Coefficient.{u} l (PadicAlgCl l) i) Y).obj
        ((P.ring.operation c (.integral (finiteField l i))).F.obj K)
    ArrowHEq
      ((sections l Y).mapDerivedCategory.map (target.J.map
        (StageSystem.isoToStage
          (GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) Y)
          ⟨i, (stage.system.Φ i).obj
            ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K)⟩ h).hom))
      ((target.integral i).hom.app L ≫
        (pbcReductionNormalization
          (completedCoefficientMap l (Coefficient.{u} l (PadicAlgCl l) i)
            (Coefficient.{u} l (PadicAlgCl l) E)
            (coefficientInclusion l (PadicAlgCl l) i E h) Y)
          ((target.coefficient E).integralMap l Y) ((target.coefficient i).integralMap l Y)
          (target.coefficient_scalar i E h) L.obj).inv ≫
        (realizationExtension l target E).map
          ((completedTensorComparison l Y (Coefficient.{u} l (PadicAlgCl l) i)
            (Coefficient.{u} l (PadicAlgCl l) E)
            (coefficientInclusion l (PadicAlgCl l) i E h)).app L.obj) ≫
        (target.integral E).inv.app
          ((GeneralAlgebraicallyClosedCoefficients.integralTransition l (PadicAlgCl l) Y
            i E h).obj L)) := by
  intro L
  have hx := stageAction_obj_rationalization l D hl P c stage i K
  refine (isoToStage_congr _ (target.J ⋙ (sections l Y).mapDerivedCategory) h hx).trans
    ⟨rfl, ?_, target.common_field i E h L⟩
  exact congrArg (fun A ↦ (sections l Y).mapDerivedCategory.obj (target.J.obj
    ((GeneralAlgebraicallyClosedCoefficients.inclusion (l := l) (Ω := PadicAlgCl l)
      (Y := Y) E).obj A))) (integralStageObject l Y i E h L)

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

/-- The stage-system transition is the rational scalar functor of the construction. -/
theorem stageTransition_heq (T : Scheme.{u}) (i E : Index l (PadicAlgCl l)) (h : i ≤ E) :
    HEq ((GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) T).T h)
      (rationalScalar l (ULift.{u} (PadicAlgCl l)) (finiteField l i) (finiteField l E)
        (coefficientInclusion l (PadicAlgCl l) i E h) T) :=
  (heq_of_eq ((GeneralAlgebraicallyClosedCoefficients.stageSystem_existsUnique l (PadicAlgCl l)
    T).exists.choose_spec.1 i E h)).trans HEq.rfl

section Congruence

universe u₁ v₁ u₂ v₂ u₃ v₃

private theorem comp_heq_congr {C C' : Type u₁} {D D' : Type u₂} {E E' : Type u₃}
    [iC : Category.{v₁} C] [iC' : Category.{v₁} C'] [iD : Category.{v₂} D]
    [iD' : Category.{v₂} D'] [iE : Category.{v₃} E] [iE' : Category.{v₃} E']
    (hC : C = C') (hD : D = D') (hE : E = E') (hiC : HEq iC iC') (hiD : HEq iD iD')
    (hiE : HEq iE iE') {F : C ⥤ D} {F' : C' ⥤ D'} {G : D ⥤ E} {G' : D' ⥤ E'}
    (hF : HEq F F') (hG : HEq G G') : HEq (F ⋙ G) (F' ⋙ G') := by
  subst hC hD hE
  cases hiC; cases hiD; cases hiE; cases hF; cases hG
  rfl

private theorem iso_hom_heq_congr {C C' : Type u₁} {D D' : Type u₂}
    [iC : Category.{v₁} C] [iC' : Category.{v₁} C'] [iD : Category.{v₂} D]
    [iD' : Category.{v₂} D'] (hC : C = C') (hD : D = D') (hiC : HEq iC iC') (hiD : HEq iD iD')
    {F G : C ⥤ D} {F' G' : C' ⥤ D'} (hF : HEq F F') (hG : HEq G G') (e : F ≅ G)
    (e' : F' ≅ G') (he : HEq e e') : HEq e.hom e'.hom := by
  subst hC hD
  cases hiC; cases hiD; cases hF; cases hG; cases he
  rfl

end Congruence

/-- The transition comparison of the stage action agrees on components with the rational
coefficient comparison of the construction. -/
theorem stageAction_beta_heq (stage : StageAction l D hl P c) (i E : Index l (PadicAlgCl l))
    (h : i ≤ E) (A : GeneralAlgebraicallyClosedCoefficients.Stage l (PadicAlgCl l) X i) :
    HEq ((stage.system.β h).hom.app A)
      ((P.fields.rationalComparison c (finiteField l i) (finiteField l E)
        (coefficientInclusion l (PadicAlgCl l) i E h)).q.hom.app A) := by
  have hF := comp_heq_congr (stage_eq l i X) (stage_eq l i Y) (stage_eq l E Y)
    (stage_instance_heq l i X) (stage_instance_heq l i Y) (stage_instance_heq l E Y)
    (stage.finite i) (stageTransition_heq l Y i E h)
  have hG := comp_heq_congr (stage_eq l i X) (stage_eq l E X) (stage_eq l E Y)
    (stage_instance_heq l i X) (stage_instance_heq l E X) (stage_instance_heq l E Y)
    (stageTransition_heq l X i E h) (stage.finite E)
  exact app_heq_congr (stage_eq l i X) (stage_eq l E Y) (stage_instance_heq l i X)
    (stage_instance_heq l E Y) hF hG _ _
    (iso_hom_heq_congr (stage_eq l i X) (stage_eq l E Y) (stage_instance_heq l i X)
      (stage_instance_heq l E Y) hF hG _ _ (stage.scalar i E h)) HEq.rfl

section Abbreviations

variable (i E : Index l (PadicAlgCl l)) (h : i ≤ E)

/-- The finite-Tor inclusion at a common coefficient stage, in the presentation of the
construction. -/
abbrev finiteFieldInclusion (T : Scheme.{u}) :=
  @PurCompactSupport.finiteTorIntegralInclusion l _ (finiteField l E).carrier (finiteField l E).field
    (finiteField l E).algebra (finiteField l E).finite T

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

/-- The transition comparison of the stage action at a rationalized integral object is the raw
localization of the integral coefficient comparison. -/
theorem stageAction_beta_rationalization_heq (stage : StageAction l D hl P c)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    HEq ((stage.system.β h).hom.app
        ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K))
      ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l E) Y).map
        ((integralComparison l D hl P c i E h).hom.app K)) :=
  (stageAction_beta_heq l D hl P c stage i E h _).trans
    (P.fields.rational_normalized c (finiteField l i) (finiteField l E)
      (coefficientInclusion l (PadicAlgCl l) i E h) K)

/-- Rationalization of the finite stage is raw localization of the coefficient-level inclusion. -/
theorem rationalization_obj_eq (E : Index l (PadicAlgCl l)) (T : Scheme.{u})
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) T) :
    (rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l E) T).obj K =
      (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) T).obj
        ((PurCompactSupport.finiteTorIntegralInclusion l
          (Coefficient.{u} l (PadicAlgCl l) E) T).obj K) :=
  finiteField_localization_obj l E T _

/-- The source of the stage-action transition comparison at a rationalized integral object. -/
theorem stageAction_beta_source (stage : StageAction l D hl P c)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ((GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) Y).T h).obj
        ((stage.system.Φ i).obj
          ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K)) =
      (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
        ((PurCompactSupport.finiteTorIntegralInclusion l
          (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
            ((integralScalar l D hl P i E h false).functor.obj
              ((P.ring.operation c (.integral (finiteField l i))).F.obj K))) :=
  ((congrArg ((GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) Y).T h).obj
    (stageAction_obj_rationalization l D hl P c stage i K)).trans
      (integralStageObject l Y i E h _)).trans
    (congrArg (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
      (scalar_functor_obj l D hl P i E h false _).symm)

/-- The stage-system transition of a rationalized integral object is the rationalization of its
integral scalar extension. -/
theorem stageTransition_rationalization (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ((GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) X).T h).obj
        ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K) =
      (rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l E) X).obj
        ((integralScalar l D hl P i E h true).functor.obj K) :=
  (((congrArg ((GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) X).T h).obj
    (rationalization_obj_eq l i X K)).trans (integralStageObject l X i E h _)).trans
      (congrArg (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) X).obj
        (scalar_functor_obj l D hl P i E h true K).symm)).trans
    (rationalization_obj_eq l E X _).symm

/-- The target of the stage-action transition comparison at a rationalized integral object. -/
theorem stageAction_beta_target (stage : StageAction l D hl P c)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    (stage.system.Φ E).obj
        (((GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) X).T h).obj
          ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K)) =
      (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
        ((PurCompactSupport.finiteTorIntegralInclusion l
          (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
            ((P.ring.operation c (.integral (finiteField l E))).F.obj
              ((integralScalar l D hl P i E h true).functor.obj K))) :=
  (congrArg (stage.system.Φ E).obj (stageTransition_rationalization l D hl P i E h K)).trans
    (stageAction_obj_rationalization l D hl P c stage E _)

/-- The two presentations of the finite-Tor inclusion agree on objects. -/
theorem finiteFieldInclusion_obj (E : Index l (PadicAlgCl l)) (T : Scheme.{u})
    (M : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) T) :
    (PurCompactSupport.finiteTorIntegralInclusion l (Coefficient.{u} l (PadicAlgCl l) E) T).obj M =
      (finiteFieldInclusion l E T).obj M := rfl

/-- The transition comparison of the stage action at a rationalized integral object is the
coefficient-level raw localization of the integral coefficient comparison. -/
theorem stageAction_beta_arrowHEq (stage : StageAction l D hl P c)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ArrowHEq ((stage.system.β h).hom.app
        ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K))
      ((sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).map
        ((finiteFieldInclusion l E Y).map ((integralComparison l D hl P c i E h).hom.app K))) :=
  ⟨(stageAction_beta_source l D hl P c stage i E h K).trans
      (congrArg (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
        (finiteFieldInclusion_obj l E Y _)),
    (stageAction_beta_target l D hl P c stage i E h K).trans
      (congrArg (sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).obj
        (finiteFieldInclusion_obj l E Y _)),
    (stageAction_beta_rationalization_heq l D hl P c stage i E h K).trans
      (finiteField_localization_map_heq l E Y _)⟩

/-- Naturality of the target integral realization at the integral coefficient comparison. -/
theorem integral_naturality_comparison [G : NativeGeometry.{u} l] (target : Realization l Y)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    (sections l Y).mapDerivedCategory.map (target.J.map
        ((GeneralAlgebraicallyClosedCoefficients.inclusion (l := l) (Ω := PadicAlgCl l)
          (Y := Y) E).map
          ((sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).map
            ((finiteFieldInclusion l E Y).map
              ((integralComparison l D hl P c i E h).hom.app K))))) ≫
      (target.integral E).hom.app ((finiteFieldInclusion l E Y).obj
        ((P.ring.operation c (.integral (finiteField l E))).F.obj
          ((integralScalar l D hl P i E h true).functor.obj K))) =
    (target.integral E).hom.app ((finiteFieldInclusion l E Y).obj
        ((integralScalar l D hl P i E h false).functor.obj
          ((P.ring.operation c (.integral (finiteField l i))).F.obj K))) ≫
      (realizationExtension l target E).map
        ((sfIntegralConstructible l (Coefficient.{u} l (PadicAlgCl l) E) Y).ι.map
          ((finiteFieldInclusion l E Y).map ((integralComparison l D hl P c i E h).hom.app K))) :=
  (target.integral E).hom.naturality _

private theorem core_rearrange {C D A B : Type*} [Category C] [Category D] [Category A]
    [Category B] (H : D ⥤ C) {F G : A ⥤ C} (y : F ≅ G) (Z : A) {M : C} (q : F.obj Z ⟶ M)
    {F' G' : B ⥤ D} (x : F' ≅ G') (W : B) (l' : M ⟶ H.obj (F'.obj W))
    {N : C} (r₁ : G.obj Z ⟶ N) (r₂ : N ⟶ H.obj (G'.obj W))
    (hn : q ≫ l' ≫ H.map (x.hom.app W) = y.hom.app Z ≫ r₁ ≫ r₂) :
    y.inv.app Z ≫ q ≫ l' = r₁ ≫ r₂ ≫ H.map (x.inv.app W) := by
  rw [← Iso.app_inv, Iso.inv_comp_eq, Iso.app_hom, ← reassoc_of% hn, ← H.map_comp,
    Iso.hom_inv_id_app, H.map_id, Category.comp_id]

/-- The integral coefficient comparison of the construction, read through the left realizations
and the scalar realizations. -/
theorem integralComparison_core (E L : FieldStage.{u} l) (ι : E.carrier →ₐ[Padic l] L.carrier)
    (K : C l (ULift.{u} (PadicAlgCl l)) X (.integral E)) :
    ((P.ring.scalar (s := .integral E) (t := .integral L)
        (PurCompactSupport.completedChange l E.carrier L.carrier ι)
        (Allowed.integral E L ι) false).realization.inv.app
          ((P.ring.operation c (.integral E)).F.obj K) :) ≫
        ((RingStage.inclusion l (ULift.{u} (PadicAlgCl l)) Y (.integral L)).map
          ((Scalar.counitQ l (ULift.{u} (PadicAlgCl l))
            (P.ring.scalar (s := .integral E) (t := .integral L)
              (PurCompactSupport.completedChange l E.carrier L.carrier ι)
              (Allowed.integral E L ι) true)
            (P.ring.scalar (s := .integral E) (t := .integral L)
              (PurCompactSupport.completedChange l E.carrier L.carrier ι)
              (Allowed.integral E L ι) false)
            (P.ring.comparison c (s := .integral E) (t := .integral L)
              (PurCompactSupport.completedChange l E.carrier L.carrier ι)
              (Allowed.integral E L ι))).hom.app K) :) ≫
        ((P.ring.left c (.integral L)).hom.app
          ((P.ring.scalar (s := .integral E) (t := .integral L)
            (PurCompactSupport.completedChange l E.carrier L.carrier ι)
            (Allowed.integral E L ι) true).functor.obj K) :) =
      ((pbcDerivedExtend ((PurCompactSupport.completedChange l E.carrier L.carrier ι).map Y)).map
          ((P.ring.left c (.integral E)).hom.app K) :) ≫
        ((PurCompactSupport.comparison
          (PurCompactSupport.completedChange l E.carrier L.carrier ι) c).app
          ((RingStage.inclusion l (ULift.{u} (PadicAlgCl l)) X (.integral E)).obj K) :) ≫
        ((PurCompactSupport.image (PurCompactSupport.completed l L.carrier) c).map
          ((P.ring.scalar (s := .integral E) (t := .integral L)
            (PurCompactSupport.completedChange l E.carrier L.carrier ι)
            (Allowed.integral E L ι) true).realization.inv.app K) :) := by
  have hn := P.ring.comparison_normalized c (s := .integral E) (t := .integral L)
    (PurCompactSupport.completedChange l E.carrier L.carrier ι) (Allowed.integral E L ι) K
  exact core_rearrange (PurCompactSupport.image (PurCompactSupport.completed l L.carrier) c)
    (P.ring.scalar (s := .integral E) (t := .integral L)
      (PurCompactSupport.completedChange l E.carrier L.carrier ι) (Allowed.integral E L ι)
      false).realization _ _
    (P.ring.scalar (s := .integral E) (t := .integral L)
      (PurCompactSupport.completedChange l E.carrier L.carrier ι) (Allowed.integral E L ι)
      true).realization _ _ _ _ hn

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

/-- The compact-support coefficient comparison of the finite-stage change is the
coefficient-level one. -/
theorem finiteField_comparison (i E : Index l (PadicAlgCl l)) (h : i ≤ E) :
    HEq (PurCompactSupport.comparison (integralChange l i E h) c)
      (PurCompactSupport.comparison
        (PurCompactSupport.completedChange l (Coefficient.{u} l (PadicAlgCl l) i)
          (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h)) c) :=
  HEq.rfl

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
  ⟨rfl, eq_of_heq (obj_heq_congr rfl rfl HEq.rfl HEq.rfl (finiteField_image l c E)
      (heq_of_eq (integralScalar_obj_obj l D hl P i E h K))),
    map_heq_congr rfl rfl HEq.rfl HEq.rfl (finiteField_image l c E) _ _ HEq.rfl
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

private theorem normalization_assembly {C : Type*} [Category C] {P Q R₁ R₂ R₃ Q' P' : C}
    (n₁ : P ⟶ Q) (s : Q ⟶ R₁) (t : R₁ ⟶ R₂) (y : R₂ ⟶ R₃) (e : Q ⟶ Q') (z : Q' ⟶ R₃)
    (g : P ⟶ P') (n₂ : P' ⟶ Q') (hcore : s ≫ t ≫ y = e ≫ z) (hnat : n₁ ≫ e = g ≫ n₂) :
    n₁ ≫ s ≫ t ≫ y = g ≫ n₂ ≫ z := by
  rw [hcore, ← Category.assoc, hnat, Category.assoc]

private theorem map_eq_of_eq {C D : Type*} [Category C] [Category D] (F : C ⥤ D)
    {P Q R S Q' : C} {a : P ⟶ Q} {b : Q ⟶ R} {c : R ⟶ S} {d : P ⟶ Q'} {e : Q' ⟶ S}
    (h : a ≫ b ≫ c = d ≫ e) : F.map a ≫ F.map b ≫ F.map c = F.map d ≫ F.map e := by
  rw [← F.map_comp, ← F.map_comp, h, F.map_comp]

private theorem inv_naturality_of_hom {C : Type*} [Category C] {P Q P' Q' : C} (N : Q ≅ P)
    (N' : Q' ≅ P') (e : Q ⟶ Q') (g : P ⟶ P') (h : e ≫ N'.hom = N.hom ≫ g) :
    N.inv ≫ e = g ≫ N'.inv := by
  rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, Iso.hom_inv_id, Category.comp_id]

/-- The integral coefficient comparison core equation, extended to the target realization. -/
theorem extended_integralComparison_core [G : NativeGeometry.{u} l] (target : Realization l Y)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ((realizationExtension l target E).map
        ((integralScalar l D hl P i E h false).realization.inv.app
          ((P.ring.operation c (.integral (finiteField l i))).F.obj K)) :) ≫
      ((realizationExtension l target E).map
        ((RingStage.inclusion l (ULift.{u} (PadicAlgCl l)) Y (.integral (finiteField l E))).map
          ((integralComparison l D hl P c i E h).hom.app K)) :) ≫
      ((realizationExtension l target E).map
        ((P.ring.left c (.integral (finiteField l E))).hom.app
          ((integralScalar l D hl P i E h true).functor.obj K)) :) =
    ((realizationExtension l target E).map
        ((pbcDerivedExtend ((integralChange l i E h).map Y)).map
          ((P.ring.left c (.integral (finiteField l i))).hom.app K)) :) ≫
      ((realizationExtension l target E).map
        ((PurCompactSupport.comparison (integralChange l i E h) c).app
          ((RingStage.inclusion l (ULift.{u} (PadicAlgCl l)) X
            (.integral (finiteField l i))).obj K) ≫
        (PurCompactSupport.image (stageCompleted l (finiteField l E)) c).map
          ((integralScalar l D hl P i E h true).realization.inv.app K)) :) :=
  map_eq_of_eq (realizationExtension l target E)
    (integralComparison_core l D hl P c (finiteField l i) (finiteField l E)
      (coefficientInclusion l (PadicAlgCl l) i E h) K)

/-- Naturality of the common-field normalization at the integral left realization. -/
theorem normalization_naturality_left [G : NativeGeometry.{u} l] (target : Realization l Y)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ((realizationNormalization l target i E h
        ((PurCompactSupport.finiteTorIntegralInclusion l
          (Coefficient.{u} l (PadicAlgCl l) i) Y).obj
            ((P.ring.operation c (.integral (finiteField l i))).F.obj K)).obj).inv :) ≫
      ((realizationExtension l target E).map
        ((pbcDerivedExtend (completedCoefficientMap l (Coefficient.{u} l (PadicAlgCl l) i)
          (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h)
            Y)).map ((P.ring.left c (.integral (finiteField l i))).hom.app K)) :) =
    ((realizationExtension l target i).map
        ((P.ring.left c (.integral (finiteField l i))).hom.app K) :) ≫
      ((realizationNormalization l target i E h
        ((PurCompactSupport.image (stageCompleted l (finiteField l i)) c).obj K.obj)).inv :) :=
  inv_naturality_of_hom _ _ _ _ (pbcReductionNormalization_naturality _ _ _ _ _)

/-- The finite-stage completed coefficient change extends scalars as the coefficient-level
completed coefficient map. -/
theorem integralChange_extend_map [G : NativeGeometry.{u} l] (target : Realization l Y)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ((realizationExtension l target E).map
        ((pbcDerivedExtend ((integralChange l i E h).map Y)).map
          ((P.ring.left c (.integral (finiteField l i))).hom.app K)) :) =
      ((realizationExtension l target E).map
        ((pbcDerivedExtend (completedCoefficientMap l (Coefficient.{u} l (PadicAlgCl l) i)
          (Coefficient.{u} l (PadicAlgCl l) E) (coefficientInclusion l (PadicAlgCl l) i E h)
            Y)).map ((P.ring.left c (.integral (finiteField l i))).hom.app K)) :) :=
  rfl

/-- Naturality of the common-field normalization at the integral left realization, through the
finite-stage coefficient change. -/
theorem normalization_naturality_change [G : NativeGeometry.{u} l] (target : Realization l Y)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ((realizationNormalization l target i E h
        ((PurCompactSupport.finiteTorIntegralInclusion l
          (Coefficient.{u} l (PadicAlgCl l) i) Y).obj
            ((P.ring.operation c (.integral (finiteField l i))).F.obj K)).obj).inv :) ≫
      ((realizationExtension l target E).map
        ((pbcDerivedExtend ((integralChange l i E h).map Y)).map
          ((P.ring.left c (.integral (finiteField l i))).hom.app K)) :) =
    ((realizationExtension l target i).map
        ((P.ring.left c (.integral (finiteField l i))).hom.app K) :) ≫
      ((realizationNormalization l target i E h
        ((PurCompactSupport.image (stageCompleted l (finiteField l i)) c).obj K.obj)).inv :) := by
  rw [integralChange_extend_map l D hl P c target i E h K]
  exact normalization_naturality_left l D hl P c target i E h K

/-- The realized stage action of the canonical isomorphism to a later stage is the realized
canonical isomorphism of the image followed by the realized transition comparison. -/
theorem stageAction_map_isoToStage [G : NativeGeometry.{u} l] (target : Realization l Y)
    (stage : StageAction l D hl P c) (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (A : GeneralAlgebraicallyClosedCoefficients.Stage l (PadicAlgCl l) X i) :
    (sections l Y).mapDerivedCategory.map ((stage.system.functor ⋙ target.J).map
        (StageSystem.isoToStage
          (GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) X) ⟨i, A⟩ h).hom) =
      ((sections l Y).mapDerivedCategory.map (target.J.map
        (StageSystem.isoToStage
          (GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) Y)
          ⟨i, (stage.system.Φ i).obj A⟩ h).hom) :) ≫
      ((sections l Y).mapDerivedCategory.map (target.J.map
        (((GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) Y).ι E).map
          ((stage.system.β h).hom.app A))) :) := by
  rw [Functor.comp_map, StageSystem.Morphism.map_isoToStage, Functor.map_comp, Functor.map_comp]

/-- The realized transition comparison of the stage action at a rationalized integral object is the
realized raw localization of the integral coefficient comparison. -/
theorem stageAction_beta_realized [G : NativeGeometry.{u} l] (target : Realization l Y)
    (stage : StageAction l D hl P c) (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    ArrowHEq
      ((sections l Y).mapDerivedCategory.map (target.J.map
        (((GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) Y).ι E).map
          ((stage.system.β h).hom.app
            ((rationalization l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K)))))
      ((sections l Y).mapDerivedCategory.map (target.J.map
        ((GeneralAlgebraicallyClosedCoefficients.inclusion (l := l) (Ω := PadicAlgCl l)
          (Y := Y) E).map
          ((sfRationalConstructibleLocalization l (Coefficient.{u} l (PadicAlgCl l) E) Y).map
            ((finiteFieldInclusion l E Y).map
              ((integralComparison l D hl P c i E h).hom.app K)))))) :=
  (((stageAction_beta_arrowHEq l D hl P c stage i E h K).map
    ((GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) Y).ι E)).map
      target.J).map (sections l Y).mapDerivedCategory

/-- The canonical source boundary arrow at the integral scalar extension, in the presentation of
the construction. -/
theorem canonicalSource_scalar_arrowHEq [G : NativeGeometry.{u} l] (target : Realization l Y)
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
theorem integral_inv_transition_arrowHEq [G : NativeGeometry.{u} l] (target : Realization l Y)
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
theorem completedTensor_realized_arrowHEq [G : NativeGeometry.{u} l] (target : Realization l Y)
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

/-- The coefficient-level inclusion of the finite-stage inclusion of the integral coefficient
comparison is the integral coefficient comparison. -/
theorem integralComparison_inclusion_realized [G : NativeGeometry.{u} l]
    (target : Realization l Y) (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    (pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
        ((sfIntegralConstructible l (Coefficient.{u} l (PadicAlgCl l) E) Y).ι.map
          ((finiteFieldInclusion l E Y).map ((integralComparison l D hl P c i E h).hom.app K))) =
      (realizationExtension l target E).map
        ((RingStage.inclusion l (ULift.{u} (PadicAlgCl l)) Y (.integral (finiteField l E))).map
          ((integralComparison l D hl P c i E h).hom.app K)) :=
  rfl

private theorem iso_inv_family_arrowHEq {α : Type*} {C : Type*} [Category C] {F G : α → C}
    (N : ∀ a, F a ≅ G a) {a b : α} (h : a = b) : ArrowHEq (N a).inv (N b).inv := by
  subst h
  exact ArrowHEq.refl _

set_option allowUnsafeReducibility true in
attribute [local semireducible] WeilConjectures.integralScalarExtension

/-- Compact support of the common-field scalar change, in the presentation of the construction. -/
theorem supportScalarTransition_arrowHEq [G : NativeGeometry.{u} l] (target : Realization l Y)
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
    (eq_of_heq (obj_heq_congr rfl rfl HEq.rfl HEq.rfl (finiteField_image l c i)
      HEq.rfl))).comp
    ((support_comparison_arrowHEq l D hl P c i E h K).map
      (realizationExtension l target E))).trans ⟨rfl, rfl, HEq.rfl⟩

end WeilConjectures.LocallyFiniteAdicCompactSupport
