/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralSourceBoundarySteps
import WeilConjectures.AlgebraicGeometry.Rational.RationalPullComputation

/-! # Steps of the source boundary transition: the common-field normalization

The common-field normalization of the target realization and the counit normalization of the
integral coefficient comparison of the construction (see `NativeIntegralSourceBoundarySteps` for
the presentations used).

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

/-- Naturality of the target integral realization at the integral coefficient comparison. -/
theorem integral_naturality_comparison [NativeGeometry.{u} l] (target : Realization l Y)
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
theorem extended_integralComparison_core [NativeGeometry.{u} l] (target : Realization l Y)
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
theorem normalization_naturality_left [NativeGeometry.{u} l] (target : Realization l Y)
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
theorem integralChange_extend_map [NativeGeometry.{u} l] (target : Realization l Y)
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
theorem normalization_naturality_change [NativeGeometry.{u} l] (target : Realization l Y)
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

/-- The coefficient-level inclusion of the finite-stage inclusion of the integral coefficient
comparison is the integral coefficient comparison. -/
theorem integralComparison_inclusion_realized [NativeGeometry.{u} l]
    (target : Realization l Y) (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X) :
    (pbcDerivedExtend ((target.coefficient E).integralMap l Y)).map
        ((sfIntegralConstructible l (Coefficient.{u} l (PadicAlgCl l) E) Y).ι.map
          ((finiteFieldInclusion l E Y).map ((integralComparison l D hl P c i E h).hom.app K))) =
      (realizationExtension l target E).map
        ((RingStage.inclusion l (ULift.{u} (PadicAlgCl l)) Y (.integral (finiteField l E))).map
          ((integralComparison l D hl P c i E h).hom.app K)) :=
  rfl

end WeilConjectures.LocallyFiniteAdicCompactSupport
