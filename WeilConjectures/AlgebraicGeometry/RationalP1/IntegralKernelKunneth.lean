/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.AlgebraicGeometry.RationalP1.Native.NativeNormalizedSelfSquareProjection
public import WeilConjectures.AlgebraicGeometry.RationalP1.Projective.ProjectiveFirstSectionComparison
public import WeilConjectures.CategoryTheory.Projection.KunnethPaths
import all WeilConjectures.AlgebraicGeometry.RationalP1.Native.NativeNormalizedSelfSquareProjection
import all WeilConjectures.AlgebraicGeometry.RationalP1.Projective.ProjectiveDiagonalFirstPathSection
import all WeilConjectures.CategoryTheory.Native.NativeForwardSelfSquareProjection
import all WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Trace.TraceBaseChangeFirst
import WeilConjectures.AlgebraicGeometry.RationalP1.SectionEvaluationCongruence

/-! # The two Künneth paths for the self-square of `ℙ¹_Y → Y`

For arbitrary condensed coefficients, the projection map followed by the exchange of the
self-square of `ℙ¹_Y → Y` equals the projection mate followed by the opposite exchange. This is
`CategoryTheory.Adjunction.kunnethPaths_eq_of_mates` applied to the three derived inverse images,
once the projection maps are written as adjunction transposes of the tensor comparisons and the
tensor compatibility of the pullback square comparison (`trace_square_tensor`) is transported to
the tensor structures used by `projectionMap` and `projectionMateMap`. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
set_option backward.defeqAttrib.useBackward false
set_option maxRecDepth 4096
universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace AlgebraicGeometry.ProEtale.RationalP1
open DiagonalCoefficients CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

attribute [local instance 30000] internalMonoidal in
/-- The left projection map is the adjunction transpose of the tensor comparison. -/
private theorem projectionMap_eq_homEquiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory (Modules Λ Y)) (N : DerivedCategory (Modules Λ X)) :
    projectionMap Λ f K N = (CondensedRing.derivedUpperStarLowerStarAdjunction Λ f).homEquiv _ _
      ((nativeProjectionTensorIso Λ f K ((moduleObjectDerivedPushforward Λ f).obj N)).hom ≫
        (moduleObjectDerivedPullback Λ f).obj K ◁
          (CondensedRing.derivedUpperStarLowerStarAdjunction Λ f).counit.app N) := by
  rw [bundled_projection Λ (projectionMap Λ) (projection_existsUnique Λ).exists.choose_spec]
  unfold traceProjectionFromComparison
  rw [id_tensorHom]
  unfold traceAdjunction
  rfl

attribute [local instance 30000] internalMonoidal in
/-- The right projection map is the adjunction transpose of the tensor comparison. -/
private theorem projectionMateMap_eq_homEquiv {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : DerivedCategory (Modules Λ X)) (B : DerivedCategory (Modules Λ Y)) :
    projectionMateMap Λ f A B = (CondensedRing.derivedUpperStarLowerStarAdjunction Λ f).homEquiv _ _
      ((nativeProjectionTensorIso Λ f ((moduleObjectDerivedPushforward Λ f).obj A) B).hom ≫
        (CondensedRing.derivedUpperStarLowerStarAdjunction Λ f).counit.app A ▷
          (moduleObjectDerivedPullback Λ f).obj B) := by
  have h := (projectionMate_existsUnique Λ).exists.choose_spec f A B
  apply eq_of_heq (h.trans _)
  unfold moduleObjectProjectionMate nativeProjectionTensorIso
    internalMonoidal internalTensorBundle nativeTensorBundle
  rw [Adjunction.rightAdjointProjectionMap_app_app]
  apply heq_of_eq
  unfold traceTensorComparison
  dsimp only [Iso.app, asIso, id]
  rfl

attribute [local instance 30000] internalMonoidal in
private theorem nativeProjectionTensorIso_whiskerLeft {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory (Modules Λ Y)) {L L' : DerivedCategory (Modules Λ Y)} (g : L ⟶ L') :
    (moduleObjectDerivedPullback Λ f).map (K ◁ g) ≫ (nativeProjectionTensorIso Λ f K L').hom =
      (nativeProjectionTensorIso Λ f K L).hom ≫
        (moduleObjectDerivedPullback Λ f).obj K ◁ (moduleObjectDerivedPullback Λ f).map g := by
  unfold nativeProjectionTensorIso internalMonoidal internalTensorBundle nativeTensorBundle
  exact ((traceTensorComparison Λ f).app K).hom.naturality g

attribute [local instance 30000] internalMonoidal in
private theorem nativeProjectionTensorIso_whiskerRight {X Y : Scheme.{u}} (f : X ⟶ Y)
    {K K' : DerivedCategory (Modules Λ Y)} (g : K ⟶ K') (L : DerivedCategory (Modules Λ Y)) :
    (moduleObjectDerivedPullback Λ f).map (g ▷ L) ≫ (nativeProjectionTensorIso Λ f K' L).hom =
      (nativeProjectionTensorIso Λ f K L).hom ≫
        (moduleObjectDerivedPullback Λ f).map g ▷ (moduleObjectDerivedPullback Λ f).obj L := by
  unfold nativeProjectionTensorIso internalMonoidal internalTensorBundle nativeTensorBundle
  exact NatTrans.congr_app ((traceTensorComparison Λ f).hom.naturality g) L

/-- Tensor compatibility of a square comparison, for the tensor structures stored in `d`. -/
private def ForwardTensorCompat {C D V : Type*} [Category C] [Category D] [Category V]
    {F : C ⥤ D} {U₁ U₂ : D ⥤ V} (d : ForwardTensorData F U₁ U₂) (s : F ⋙ U₂ ≅ F ⋙ U₁) :
    Prop :=
  letI := d.monoidalC
  letI := d.monoidalD
  letI := d.monoidalV
  ∀ K L : C, s.hom.app (K ⊗ L) ≫ U₁.map (d.tensorF K L) ≫ d.tensorOne (F.obj K) (F.obj L) =
    U₂.map (d.tensorF K L) ≫ d.tensorTwo (F.obj K) (F.obj L) ≫ (s.hom.app K ⊗ₘ s.hom.app L)

private theorem forwardTensorCompat_transport {C D V : Type*} [Category C] [Category D]
    [Category V] {F : C ⥤ D} {U₁ U₂ : D ⥤ V}
    (d e : TraceComparisonData F U₁ U₂) (t : ForwardTensorData F U₁ U₂)
    (he : d = e) (ht : forgetForwardTensorData e = t) (s : F ⋙ U₂ ≅ F ⋙ U₁)
    (h : ForwardTensorCompat (forgetForwardTensorData d) s) : ForwardTensorCompat t s := by
  cases he
  cases ht
  exact h

private theorem forwardTensorCompat_forget {C D V : Type*} [Category C] [Category D]
    [Category V] {F : C ⥤ D} {U₁ U₂ : D ⥤ V} (d : TraceComparisonData F U₁ U₂)
    (s : F ⋙ U₂ ≅ F ⋙ U₁) (h : traceDataSquare d s) :
    ForwardTensorCompat (forgetForwardTensorData d) s :=
  h

private theorem forwardTensorCompat_mk {C D V : Type*} [Category C] [Category D] [Category V]
    [mC : MonoidalCategory C] [mD : MonoidalCategory D] [mV : MonoidalCategory V]
    {F : C ⥤ D} {U₁ U₂ : D ⥤ V}
    (dF : ∀ A B, F.obj (A ⊗ B) ⟶ F.obj A ⊗ F.obj B)
    (d₁ : ∀ A B, U₁.obj (A ⊗ B) ⟶ U₁.obj A ⊗ U₁.obj B)
    (d₂ : ∀ A B, U₂.obj (A ⊗ B) ⟶ U₂.obj A ⊗ U₂.obj B) (s : F ⋙ U₂ ≅ F ⋙ U₁)
    (h : ForwardTensorCompat
      { monoidalC := mC, monoidalD := mD, monoidalV := mV,
        tensorF := dF, tensorOne := d₁, tensorTwo := d₂ } s) (K L : C) :
    s.hom.app (K ⊗ L) ≫ U₁.map (dF K L) ≫ d₁ (F.obj K) (F.obj L) =
      U₂.map (dF K L) ≫ d₂ (F.obj K) (F.obj L) ≫ (s.hom.app K ⊗ₘ s.hom.app L) :=
  h K L

private theorem forwardTensorCompat_congr {C D V : Type*} [Category C] [Category D]
    [Category V] {F : C ⥤ D} {U₁ U₂ : D ⥤ V} (t : ForwardTensorData F U₁ U₂)
    {s s' : F ⋙ U₂ ≅ F ⋙ U₁} (hs : s = s') (h : ForwardTensorCompat t s) :
    ForwardTensorCompat t s' := by
  cases hs
  exact h

/-- The tensor compatibility of the comparison for the self-square of `ℙ¹_Y → Y`, for the tensor
structures used by `projectionMap` and `projectionMateMap`. -/
private theorem bundled_compat (Y : Scheme.{u}) :
    ForwardTensorCompat
      (bundled_data Λ (ProjectiveLine Y ↘ Y) (firstProjection Y) (secondProjection Y))
      (condensedAmbientPullbackComparison Λ (square Y)) :=
  forwardTensorCompat_congr _
    ((comparison_trace Λ _ _ _ (square Y)).symm.trans (comparison_ambient Λ _ _ _ (square Y)))
    (forwardTensorCompat_transport (traceNativeComparisonData Λ _ _ _) _
      (bundled_data Λ _ _ _) (native_data_eq Λ _ _ _) (bundled_data_eq Λ _ _ _) _
      (forwardTensorCompat_forget _ _ (trace_square_tensor Λ _ _ _ (square Y).w)))

section Identification

/-! The comparisons below restate the existing native maps with the derived categories carrying
the instances of `DerivedCategory (Modules Λ _)` used by `projectionMap`, so that the abstract
Künneth computation applies verbatim. -/

attribute [local irreducible] Functor.leftDerivedFunctor Functor.rightDerivedFunctor
  CondensedRing.derivedUpperStarLowerStarAdjunction condensedAmbientPullbackComparison
  firstProjection secondProjection square

/-- The derived inverse and direct image adjunction. -/
private def pullPushAdjunction {X Y : Scheme.{u}} (f : X ⟶ Y) :
    @Adjunction (DerivedCategory (Modules Λ Y)) inferInstance (DerivedCategory (Modules Λ X))
      inferInstance (moduleObjectDerivedPullback Λ f) (moduleObjectDerivedPushforward Λ f) :=
  CondensedRing.derivedUpperStarLowerStarAdjunction Λ f

/-- The comparison of the two inverse images along the self-square of `ℙ¹_Y → Y`. -/
private def squareComparison (Y : Scheme.{u}) :
    @Functor.comp _ inferInstance _ inferInstance _ inferInstance
        (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
        (moduleObjectDerivedPullback Λ (secondProjection Y)) ≅
      @Functor.comp _ inferInstance _ inferInstance _ inferInstance
        (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
        (moduleObjectDerivedPullback Λ (firstProjection Y)) :=
  condensedAmbientPullbackComparison Λ (square Y)

/-- The tensor structures of `bundled_data`, over the same derived categories. -/
private def squareTensorData (Y : Scheme.{u}) :
    @ForwardTensorData (DerivedCategory (Modules Λ Y))
      (DerivedCategory (Modules Λ (ProjectiveLine Y)))
      (DerivedCategory (Modules Λ (diagonalSurface Y))) inferInstance inferInstance inferInstance
      (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
      (moduleObjectDerivedPullback Λ (firstProjection Y))
      (moduleObjectDerivedPullback Λ (secondProjection Y)) :=
  bundled_data Λ _ _ _

private theorem squareTensorData_compat (Y : Scheme.{u}) :
    ForwardTensorCompat (squareTensorData Λ Y) (squareComparison Λ Y) :=
  bundled_compat Λ Y

attribute [local instance 30000] internalMonoidal in
private theorem projectionMap_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : DerivedCategory (Modules Λ Y)) (N : DerivedCategory (Modules Λ X)) :
    projectionMap Λ f K N = (pullPushAdjunction Λ f).homEquiv _ _
      ((nativeProjectionTensorIso Λ f K ((moduleObjectDerivedPushforward Λ f).obj N)).hom ≫
        (moduleObjectDerivedPullback Λ f).obj K ◁ (pullPushAdjunction Λ f).counit.app N) :=
  projectionMap_eq_homEquiv Λ f K N

attribute [local instance 30000] internalMonoidal in
private theorem projectionMateMap_eq {X Y : Scheme.{u}} (f : X ⟶ Y)
    (A : DerivedCategory (Modules Λ X)) (B : DerivedCategory (Modules Λ Y)) :
    projectionMateMap Λ f A B = (pullPushAdjunction Λ f).homEquiv _ _
      ((nativeProjectionTensorIso Λ f ((moduleObjectDerivedPushforward Λ f).obj A) B).hom ≫
        (pullPushAdjunction Λ f).counit.app A ▷ (moduleObjectDerivedPullback Λ f).obj B) :=
  projectionMateMap_eq_homEquiv Λ f A B

/-- The exchange of the self-square is the mate of the pullback square comparison. -/
private theorem nativeSelfSquareExchange_eq (Y : Scheme.{u}) :
    nativeSelfSquareExchange Λ (ProjectiveLine Y ↘ Y) (firstProjection Y) (secondProjection Y)
        (square Y) =
      mateEquiv (pullPushAdjunction Λ (ProjectiveLine Y ↘ Y))
        (pullPushAdjunction Λ (secondProjection Y))
        (TwoSquare.mk (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
          (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
          (moduleObjectDerivedPullback Λ (secondProjection Y))
          (moduleObjectDerivedPullback Λ (firstProjection Y)) (squareComparison Λ Y).hom) := by
  rw [exchange_ambient, mate_formula, comparison_ambient]
  rfl

/-- The opposite exchange is the mate of the inverse pullback square comparison. -/
private theorem oppositeExchange_eq (Y : Scheme.{u}) :
    mateEquiv (CondensedRing.derivedUpperStarLowerStarAdjunction Λ (ProjectiveLine Y ↘ Y))
        (CondensedRing.derivedUpperStarLowerStarAdjunction Λ (firstProjection Y))
        (TwoSquare.mk _ _ _ _ (condensedAmbientPullbackComparison Λ (square Y)).inv) =
      mateEquiv (pullPushAdjunction Λ (ProjectiveLine Y ↘ Y))
        (pullPushAdjunction Λ (firstProjection Y))
        (TwoSquare.mk (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
          (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y))
          (moduleObjectDerivedPullback Λ (firstProjection Y))
          (moduleObjectDerivedPullback Λ (secondProjection Y)) (squareComparison Λ Y).inv) :=
  rfl

/-- The comparison of the two direct-image paths is the conjugate of the inverse pullback
square comparison. -/
private theorem firstPathComparison_hom_eq (Y : Scheme.{u}) :
    (firstPathComparison Λ Y).hom =
      conjugateEquiv
        ((pullPushAdjunction Λ (ProjectiveLine Y ↘ Y)).comp
          (pullPushAdjunction Λ (secondProjection Y)))
        ((pullPushAdjunction Λ (ProjectiveLine Y ↘ Y)).comp
          (pullPushAdjunction Λ (firstProjection Y)))
        (squareComparison Λ Y).inv := by
  section_evaluation_exact path_conjugate Λ Y

end Identification

attribute [local instance 30000] internalMonoidal in
/-- The two Künneth paths for the self-square of `ℙ¹_Y → Y` agree, for arbitrary condensed
coefficients: the projection map followed by the exchange of the square equals the projection
mate followed by the opposite exchange. -/
theorem integralKernel_native_kunneth (Y : Scheme.{u})
    (M T : DerivedCategory (Modules Λ (ProjectiveLine Y))) :
    let R := moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)
    let A := moduleObjectDerivedPullback Λ (firstProjection Y)
    let B := moduleObjectDerivedPullback Λ (secondProjection Y)
    let e := nativeSelfSquareExchange Λ (ProjectiveLine Y ↘ Y)
      (firstProjection Y) (secondProjection Y) (square Y)
    let e' := (mateEquiv
      (CondensedRing.derivedUpperStarLowerStarAdjunction Λ (ProjectiveLine Y ↘ Y))
      (CondensedRing.derivedUpperStarLowerStarAdjunction Λ (firstProjection Y))
      (TwoSquare.mk _ _ _ _ (condensedAmbientPullbackComparison Λ (square Y)).inv))
    projectionMap Λ (ProjectiveLine Y ↘ Y) (R.obj M) T ≫
      R.map ((e.app M ▷ T) ≫ projectionMateMap Λ (secondProjection Y) (A.obj M) T) ≫
      (firstPathComparison Λ Y).hom.app (A.obj M ⊗ B.obj T) =
    projectionMateMap Λ (ProjectiveLine Y ↘ Y) M (R.obj T) ≫
      R.map ((M ◁ e'.app T) ≫ projectionMap Λ (firstProjection Y) M (B.obj T)) := by
  intro R A B e e'
  rw [show e = _ from nativeSelfSquareExchange_eq Λ Y, show e' = _ from oppositeExchange_eq Λ Y,
    firstPathComparison_hom_eq Λ Y]
  -- The statement and the abstract computation use different (defeq) instances on the derived
  -- categories; compare them structurally rather than by kernel unfolding.
  section_evaluation_exact Adjunction.kunnethPaths_eq_of_mates
    (pullPushAdjunction Λ (ProjectiveLine Y ↘ Y)) (pullPushAdjunction Λ (firstProjection Y))
    (pullPushAdjunction Λ (secondProjection Y))
    (fun K L ↦ (nativeProjectionTensorIso Λ (ProjectiveLine Y ↘ Y) K L).hom)
    (fun K L ↦ (nativeProjectionTensorIso Λ (firstProjection Y) K L).hom)
    (fun K L ↦ (nativeProjectionTensorIso Λ (secondProjection Y) K L).hom)
    (nativeProjectionTensorIso_whiskerLeft Λ _) (nativeProjectionTensorIso_whiskerRight Λ _)
    (nativeProjectionTensorIso_whiskerLeft Λ _) (nativeProjectionTensorIso_whiskerRight Λ _)
    (squareComparison Λ Y) (forwardTensorCompat_mk _ _ _ _ (squareTensorData_compat Λ Y))
    (projectionMap Λ (ProjectiveLine Y ↘ Y)) (projectionMap_eq Λ _)
    (projectionMateMap Λ (ProjectiveLine Y ↘ Y)) (projectionMateMap_eq Λ _)
    (projectionMap Λ (firstProjection Y)) (projectionMap_eq Λ _)
    (projectionMateMap Λ (secondProjection Y)) (projectionMateMap_eq Λ _) M T

end AlgebraicGeometry.ProEtale.RationalP1
