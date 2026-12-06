/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalP1.IntegralKernelSecondPullSection
public import WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondPretraceData
public import WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondProjectionInterchangeCore
public import WeilConjectures.AlgebraicGeometry.RationalP1.Native.NativeSecondExtractProjection
public import WeilConjectures.AlgebraicGeometry.RationalP1.RationalP1StrengthProjectionAction
public import WeilConjectures.AlgebraicGeometry.RationalP1.RationalP1UnitInversionCondition
import WeilConjectures.AlgebraicGeometry.RationalP1.RationalP1ExtractionProjection
import WeilConjectures.AlgebraicGeometry.RationalP1.RationalP1TensorShiftNaturality
import all WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondExchangeProjectionNative
import all WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondProjectionTailCore
import all WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondProjectionInterchangeCore
import all WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondPretrace

/-! # The second projective-line kernel before the trace, for arbitrary coefficients

For condensed coefficients `Λ`, a family of modules `L` and comparisons `e₁`, `e₂` of the two
pulled-back shifted lines on `ℙ¹_Y ×_Y ℙ¹_Y`, we prove the exchange/projection reordering of
the second kernel calculation before any scalar trace is applied. The only extra input is that
the Koszul self-braiding of `L[2]` on `ℙ¹_Y ×_Y ℙ¹_Y` is the identity.

## Implementation details

The proofs instantiate the generic calculations used for the rational coefficients
(`second_exchange_projection`, `second_projection_tail_cancellation_expanded`,
`second_projection_interchange` and `second_pretrace`) with arbitrary line comparisons.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

universe u
open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.RationalP1
open DiagonalCoefficients CondensedRing

attribute [local irreducible] twist projectionMap tensorShiftIso twistProjectionMap
attribute [local irreducible] moduleObjectDerivedPullback moduleObjectDerivedPushforward
attribute [local irreducible] firstProjection secondProjection square condensedAmbientExchange

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})

/-- The forward scalar exchange `q^*q_*(L[2]) ⟶ p₂_*(L[2])` on the shifted line, through the
given comparison of the first pulled-back line. -/
@[irreducible]
def integralKernelSecondTraceExchange
    (LS : Modules Λ (ProjectiveLine Y)) (LW : Modules Λ (diagonalSurface Y))
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj LS) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj LW) ⟦(2 : ℤ)⟧) :
    (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj
      ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj LS)
          ⟦(2 : ℤ)⟧)) ⟶
    (moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj LW)
        ⟦(2 : ℤ)⟧) :=
  secondPretraceExchangeMap Λ Y _ ≫
    (moduleObjectDerivedPushforward Λ (secondProjection Y)).map e₁.hom

/-- The scalar exchange is invertible when the base-change exchange at the shifted line is. -/
theorem integralKernelSecondTraceExchange_isIso (L : ∀ X : Scheme.{u}, Modules Λ X)
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (hb : UnitInversionCondition Λ Y L e
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)) :
    IsIso (integralKernelSecondTraceExchange Λ Y (L (ProjectiveLine Y))
      (L (diagonalSurface Y)) e₁) := by
  have := secondPretraceExchangeMap_isIso Λ Y _ hb.1
  unfold integralKernelSecondTraceExchange
  infer_instance

/-- The forward exchange/projection square of the second kernel, before adding an outside
Tate factor. -/
theorem integralKernel_second_exchange_projection
    (LS : Modules Λ (ProjectiveLine Y)) (LW : Modules Λ (diagonalSurface Y))
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj LS) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj LW) ⟦(2 : ℤ)⟧)
    (K : DerivedCategory (Modules Λ Y)) :
    (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map
        (projectionMap Λ (ProjectiveLine Y ↘ Y) K
          (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj LS)
            ⟦(2 : ℤ)⟧)) ≫
      (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map
        ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).map
          (tensorShiftIso Λ (ProjectiveLine Y) LS
            ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)).hom) ≫
      secondPretraceExchangeMap Λ Y
        ((twist Λ (ProjectiveLine Y) LS).obj
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) =
    (secondTraceTensorIso Λ Y K
      ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj LS)
          ⟦(2 : ℤ)⟧))).inv ≫
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K ◁
        integralKernelSecondTraceExchange Λ Y LS LW e₁) ≫
      nativeSecondExtractProjection Λ Y LS LW e₁ K := by
  rw [pretrace_native]
  unfold integralKernelSecondTraceExchange
  exact native_twisted_self_square Λ Y LS LW e₁ K

/-- Monoidal strength naturality for an arbitrary morphism in the second factor. -/
theorem integralKernel_secondTraceStrength_naturality
    (LS : Modules Λ (ProjectiveLine Y))
    (K V : DerivedCategory (Modules Λ Y))
    (Q R Z : DerivedCategory (Modules Λ (ProjectiveLine Y)))
    (z : (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj V ⟶ Q)
    (q : ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K) ⊗ Q ⟶ R)
    (τ : (twist Λ (ProjectiveLine Y) LS).obj R ⟶ Z) :
    (secondTraceStrength Λ Y LS K V).hom ≫
        (twist Λ (ProjectiveLine Y) LS).map
          ((secondTraceTensorIso Λ Y K V).inv ≫
            ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K ◁ z) ≫ q) ≫ τ =
      (((twist Λ (ProjectiveLine Y) LS).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ◁ z) ≫
        secondTraceStrengthTail Λ Y LS K Q ≫
        (twist Λ (ProjectiveLine Y) LS).map q ≫ τ := by
  let F := moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)
  let H := twist Λ (ProjectiveLine Y) LS
  let := secondTracePullMonoidal Λ Y
  let := secondTraceBraided Λ Y
  have hstrength :
      (secondTraceStrength Λ Y LS K V).hom ≫
          H.map ((secondTraceTensorIso Λ Y K V).inv ≫ (F.obj K ◁ z)) =
        (H.obj (F.obj K) ◁ z) ≫ secondTraceStrengthTail Λ Y LS K Q := by
    rw [Functor.map_comp]
    simp only [secondTraceStrength, secondTraceStrengthTail, secondTraceTensorIso,
      secondTraceSwap, Iso.trans_hom, Iso.symm_hom, tensorIso, Iso.refl_hom,
      Functor.Monoidal.μIso]
    dsimp only [H, F]
    simp only [Category.assoc]
    rw [← reassoc_of% (tensorShiftIso_naturality Λ (ProjectiveLine Y) LS
      (Functor.OplaxMonoidal.δ
        (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)) K V))]
    rw [← tensorShiftIso_naturality Λ (ProjectiveLine Y) LS
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K ◁ z)]
    simp only [tensorHom_id]
    simpa only [secondTraceTensorIso, Functor.Monoidal.μIso, tensorIso,
      Iso.refl_hom, tensorHom_id, id_tensorHom] using
      conjugatedTail_naturality
      (tensorShiftIso Λ (ProjectiveLine Y) LS
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))
      (tensorShiftIso Λ (ProjectiveLine Y) LS
        (((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K) ⊗ Q))
      (secondTraceTensorIso Λ Y K V) z
  calc
    (secondTraceStrength Λ Y LS K V).hom ≫
          H.map ((secondTraceTensorIso Λ Y K V).inv ≫ (F.obj K ◁ z) ≫ q) ≫ τ =
        ((secondTraceStrength Λ Y LS K V).hom ≫
          H.map ((secondTraceTensorIso Λ Y K V).inv ≫ (F.obj K ◁ z))) ≫
          H.map q ≫ τ := by
      simp only [Functor.map_comp, Category.assoc]
    _ = _ := by
      rw [hstrength]
      simp only [Category.assoc]
      rfl

variable (L : ∀ X : Scheme.{u}, Modules Λ X)

/-- The fixed projection tail obtained after the strength naturality step is the forward
second projection of `q^*K ⊗ L[2]`, provided the Koszul self-braiding of `L[2]` on
`ℙ¹_Y ×_Y ℙ¹_Y` is the identity. -/
theorem integralKernel_second_projection_tail_cancellation
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e₂ : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (hb : (tensorBraiding Λ (diagonalSurface Y)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)).hom = 𝟙 _)
    (K : DerivedCategory (Modules Λ Y)) :
    secondTraceStrengthTail Λ Y (L (ProjectiveLine Y)) K
        ((moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
          (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
            (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)) ≫
      (twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).map
        (nativeSecondExtractProjection Λ Y (L (ProjectiveLine Y)) (L (diagonalSurface Y))
          e₁ K) ≫
      twistProjectionMap Λ (secondProjection Y)
        (L (ProjectiveLine Y)) (L (diagonalSurface Y)) e₂
        ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj
          ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
            ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))) =
      integralKernelSecondForwardProjection Λ Y L e₁ e₂ K := by
  let A := (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K
  let P := moduleObjectDerivedPullback Λ (secondProjection Y)
  let P₁ := moduleObjectDerivedPullback Λ (firstProjection Y)
  let R := moduleObjectDerivedPushforward Λ (secondProjection Y)
  let LS := L (ProjectiveLine Y)
  let LX := L (diagonalSurface Y)
  let H := twist Λ (ProjectiveLine Y) LS
  let J := twist Λ (diagonalSurface Y) LX
  let T := (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj LX)
    ⟦(2 : ℤ)⟧)
  let D := P₁.obj (H.obj A)
  let a := pullTwistIso Λ (firstProjection Y) LS LX e₁ A
  let d := pullTwistIso Λ (secondProjection Y) LS LX e₂ A
  let b := (ambientPullbackComparison Λ (square Y)).app K
  let x := extractionInsideMap Λ (secondProjection Y) (firstProjection Y) LS LX e₁ A b
  have hc : d.hom ≫ J.map b.hom ≫ a.inv =
      (integralKernelSecondPullComparison Λ Y L e₁ e₂ K).inv := by
    have h₂ := inverse_comparison J (ambientPullbackComparison Λ (square Y)) K a d
    rw [integralKernelSecondPullComparison_eq]
    exact h₂
  have hi := comparison_tail J T
    (tensorShiftIso Λ (diagonalSurface Y) LX (P.obj A))
    (tensorShiftIso Λ (diagonalSurface Y) LX (P₁.obj A))
    (tensorShiftIso Λ (diagonalSurface Y) LX (P.obj A ⊗ T))
    (tensorShiftIso Λ (diagonalSurface Y) LX D) a d b
    (tensorBraiding Λ (diagonalSurface Y) T T).hom hb x
    (extractionInsideMap_eq Λ (secondProjection Y) (firstProjection Y) LS LX e₁ A b)
    (tensorShiftIso_naturality Λ (diagonalSurface Y) LX x).symm
    (tensorShiftIso_naturality Λ (diagonalSurface Y) LX
      (A := P.obj A) (B := P₁.obj A) b.hom)
  have he := congrArg
    (fun f : P.obj (H.obj A) ⟶ D ↦
      (f ▷ T) ≫ (tensorShiftIso Λ (diagonalSurface Y) LX D).hom) hc
  have hi := hi.trans he
  have hp := second_trace_strength_projection_action Λ Y (diagonalSurface Y)
    (secondProjection Y) LS LX e₂ K T D x
  have hir := congrArg
    (fun f : P.obj (H.obj A) ⊗ T ⟶ J.obj D ↦
      projectionMap Λ (secondProjection Y) (H.obj A) T ≫ R.map f) hi
  have hp := hp.trans hir
  have hex : nativeSecondExtractProjection Λ Y LS LX e₁ K =
      projectionMap Λ (secondProjection Y) A T ≫ R.map x :=
    (native_extract_generic Λ Y LS LX e₁ K).trans
      (extractionProjectionMap_eq Λ (secondProjection Y) (firstProjection Y) LS LX e₁ A b)
  have hl := congrArg
    (fun f : A ⊗ R.obj T ⟶ R.obj D ↦
      secondTraceStrengthTail Λ Y LS K (R.obj T) ≫ H.map f ≫
        twistProjectionMap Λ (secondProjection Y) LS LX e₂ D) hex
  have hr := congrArg
    (fun f : P.obj (H.obj A) ⊗ T ⟶ D ⊗ T ↦
      projectionMap Λ (secondProjection Y) (H.obj A) T ≫ R.map
        (f ≫ (tensorShiftIso Λ (diagonalSurface Y) LX D).hom))
    (tensorHom_id (integralKernelSecondPullComparison Λ Y L e₁ e₂ K).inv T)
  unfold integralKernelSecondForwardProjection
  exact hl.trans (hp.trans hr.symm)

/-- Move an outside shifted Tate factor across the forward two-factor projection of the
second kernel. -/
theorem integralKernel_second_projection_interchange
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e₂ : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (hb : (tensorBraiding Λ (diagonalSurface Y)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)).hom = 𝟙 _)
    (K V : DerivedCategory (Modules Λ Y))
    (z : (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj V ⟶
      (moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
          (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)) :
    (secondTraceStrength Λ Y (L (ProjectiveLine Y)) K V).hom ≫
        (twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).map
          ((secondTraceTensorIso Λ Y K V).inv ≫
            ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K ◁ z) ≫
            nativeSecondExtractProjection Λ Y (L (ProjectiveLine Y)) (L (diagonalSurface Y))
              e₁ K) ≫
        twistProjectionMap Λ (secondProjection Y)
          (L (ProjectiveLine Y)) (L (diagonalSurface Y)) e₂
          ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj
            ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
              ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))) =
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K) ◁ z) ≫
        integralKernelSecondForwardProjection Λ Y L e₁ e₂ K := by
  rw [integralKernel_secondTraceStrength_naturality]
  exact congrArg (fun f ↦
    ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K) ◁ z) ≫ f)
    (integralKernel_second_projection_tail_cancellation Λ Y L e₁ e₂ hb K)

/-- Exchange/projection reordering of the second kernel before applying any scalar trace,
for arbitrary coefficients. -/
theorem integralKernel_second_pretrace
    (e₁ : (moduleObjectDerivedPullback Λ (firstProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (e₂ : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (hb : (tensorBraiding Λ (diagonalSurface Y)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)).hom = 𝟙 _)
    (K : DerivedCategory (Modules Λ Y))
    (hq : IsIso (projectionMap Λ (ProjectiveLine Y ↘ Y) K
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)))
    (hx : IsIso (integralKernelSecondTraceExchange Λ Y (L (ProjectiveLine Y))
      (L (diagonalSurface Y)) e₁)) :
    SecondPretraceEquation Λ Y L e₂
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj
          (K ⊗ (moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
            (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
              (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))))
      ((moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
          (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧))
      ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
        (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
          (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).map
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map
          (counitProjectionPart Λ Y (L (ProjectiveLine Y)) K hq)))
      (@inv _ _ _ _ (integralKernelSecondTraceExchange Λ Y (L (ProjectiveLine Y))
        (L (diagonalSurface Y)) e₁) hx)
      (secondTraceStrength Λ Y (L (ProjectiveLine Y)) K
        ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
          (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
            (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))).hom
      (integralKernelSecondForwardProjection Λ Y L e₁ e₂ K) := by
  let F : DerivedCategory (Modules Λ Y) ⥤
      DerivedCategory (Modules Λ (ProjectiveLine Y)) :=
    moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)
  let R : DerivedCategory (Modules Λ (ProjectiveLine Y)) ⥤
      DerivedCategory (Modules Λ Y) :=
    moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)
  let H := twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))
  let T := ((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
    (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧
  let M := H.obj (F.obj K)
  let a := projectionMap Λ (ProjectiveLine Y ↘ Y) K T
  let t := tensorShiftIso Λ (ProjectiveLine Y) (L (ProjectiveLine Y)) (F.obj K)
  let b := secondPretraceExchangeMap Λ Y M
  let β := integralKernelSecondTraceExchange Λ Y (L (ProjectiveLine Y))
    (L (diagonalSurface Y)) e₁
  let s := secondTraceStrength Λ Y (L (ProjectiveLine Y)) K (R.obj T)
  have haIso : IsIso a := hq
  have hxIso : IsIso β := hx
  have htwo := integralKernel_second_projection_interchange Λ Y L e₁ e₂ hb K (R.obj T) β
  have he := integralKernel_second_exchange_projection Λ Y (L (ProjectiveLine Y))
    (L (diagonalSurface Y)) e₁ K
  let τ := twistProjectionMap Λ (secondProjection Y)
    (L (ProjectiveLine Y)) (L (diagonalSurface Y)) e₂
    ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)
  have h : s.hom ≫ H.map (F.map a ≫ (F.mapIso (R.mapIso t)).hom ≫ b) ≫ τ =
      (M ◁ β) ≫ integralKernelSecondForwardProjection Λ Y L e₁ e₂ K :=
    transport_forward H s.hom τ (M ◁ β)
      (integralKernelSecondForwardProjection Λ Y L e₁ e₂ K) he htwo
  have hc : counitProjectionPart Λ Y (L (ProjectiveLine Y)) K hq =
      R.map t.inv ≫ inv a := by
    unfold counitProjectionPart
    rfl
  exact generic_record_assembly Λ Y L e₂
    (K ⊗ R.obj T) (F.obj K ⊗ T) M (R.obj T)
    ((moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧))
    a haIso t (counitProjectionPart Λ Y (L (ProjectiveLine Y)) K hq)
    β hxIso s.hom (integralKernelSecondForwardProjection Λ Y L e₁ e₂ K) hc h

end AlgebraicGeometry.ProEtale.RationalP1
