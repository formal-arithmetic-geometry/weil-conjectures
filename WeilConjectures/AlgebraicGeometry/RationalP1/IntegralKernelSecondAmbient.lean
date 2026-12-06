/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.RationalP1.IntegralKernelSecondPretrace
public import WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondTraceEquation
public import WeilConjectures.AlgebraicGeometry.RationalP1.Scalar.RationalP1ScalarChernMaps
import all WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondTraceReordering

/-! # The second ambient projective-line contraction for arbitrary coefficients

For condensed coefficients `Λ`, a diagonal diagram `d` with Tate lines `L` and comparisons of
the pulled-back shifted lines on `ℙ¹_Y ×_Y ℙ¹_Y`, we prove the second kernel contraction: the
normalized unit at `q^*K ⊗ L[2]` followed by the twisted pullback of the normalized counit at
`K` is tensoring with `support₂ ≫ R₂ δ ≫ trace₂`. The inputs are the diagonal restrictions of
the line comparisons, the triviality of the Koszul self-braiding of `L[2]`, and the base change
of the scalar trace along the second projection.

## Implementation details

The proofs instantiate the generic calculations used for the rational coefficients
(`second_trace_reordering` and `rationalP1_second_ambient_contraction`) with arbitrary line
comparisons and an arbitrary scalar trace base change.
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

attribute [local irreducible] unitComponent counitComponent twistProjectionMap
attribute [local irreducible] moduleObjectDerivedPushforward moduleObjectDerivedPullback
attribute [local irreducible] twist projectionMap singleUnitIso
attribute [local irreducible] firstProjection secondProjection square
attribute [local irreducible] condensedAmbientExchange

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
  [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u}) (L : ∀ X : Scheme.{u}, Modules Λ X)

/-- The forward second projection cancels the exchange/projection tail against the pulled
normalized counit, given the base change of the scalar trace along the second projection. -/
theorem integralKernel_second_trace_reordering
    (d : Diagram Λ Y L)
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
    (hbr : (tensorBraiding Λ (diagonalSurface Y)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)).hom = 𝟙 _)
    (hx : IsIso (integralKernelSecondTraceExchange Λ Y (L (ProjectiveLine Y))
      (L (diagonalSurface Y)) e₁))
    (ht : integralKernelSecondTraceExchange Λ Y (L (ProjectiveLine Y))
        (L (diagonalSurface Y)) e₁ ≫
      (secondDiagramPushIso Λ Y L d).inv.app
        (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
          (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ≫
      d.trace₂ =
    (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map (trace Λ Y L d) ≫
      (scalarUnitPullIso Λ Y).hom)
    (K : DerivedCategory (Modules Λ Y))
    (ε : (moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ⟶ K)
    (hε : CounitComponentNormalized Λ Y L d K ε) :
    SecondTraceEquation Λ Y L d e₂
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).map
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map ε))
      (integralKernelSecondForwardProjection Λ Y L e₁ e₂ K) := by
  replace ht : integralKernelSecondTraceExchange Λ Y (L (ProjectiveLine Y))
        (L (diagonalSurface Y)) e₁ ≫
      (secondDiagramPushIso Λ Y L d).inv.app
        (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
          (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ≫
      d.trace₂ ≫ (singleUnitIso Λ (ProjectiveLine Y)).hom =
    (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map
      (trace Λ Y L d ≫ (singleUnitIso Λ Y).hom) ≫ (secondTraceUnitIso Λ Y).hom := by
    have h := congrArg (fun z ↦ z ≫ (singleUnitIso Λ (ProjectiveLine Y)).hom) ht
    simpa only [scalarUnitPullIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
      Functor.map_comp, Category.assoc, Iso.inv_hom_id, Category.comp_id] using h
  obtain ⟨hq, hε⟩ := hε
  have he : ε = counitComponent Λ Y L d K hq := eq_of_heq hε
  subst ε
  let := hx
  constructor
  intro hb hp
  have hpre := (integralKernel_second_pretrace Λ Y L e₁ e₂ hbr K hq hx).equation hb hp
  have heval := secondTraceStrength_evaluation Λ Y (L (ProjectiveLine Y)) K
    ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
    (trace Λ Y L d ≫ (singleUnitIso Λ Y).hom)
  have hscalar := congrArg (fun a ↦ inv (integralKernelSecondTraceExchange Λ Y
    (L (ProjectiveLine Y)) (L (diagonalSurface Y)) e₁) ≫ a) ht
  simp only [Functor.map_comp, Category.assoc, IsIso.inv_hom_id_assoc] at hscalar
  rw [counitComponent_factor]
  simp only [Functor.map_comp, Category.assoc] at heval ⊢
  rw [reassoc_of% hpre, heval]
  simp only [← whiskerLeft_comp_assoc]
  rw [hscalar]

/-- The second kernel calculation at one object `K` for arbitrary coefficients: the normalized
unit at `q^*K ⊗ L[2]` followed by the twisted pullback of the normalized counit at `K` is
tensoring with `support₂ ≫ R₂ δ ≫ trace₂`, between unitors. -/
theorem integralKernel_second_ambient_contraction
    (d : Diagram Λ Y L)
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
    (eD : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)
    (h₁ : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map e₁.hom ≫ eD.hom =
      (pullSectionIso Λ Y (firstProjection Y)
        (by unfold firstProjection; exact pullback.diagonal_fst _)).hom.app
        (((DerivedCategory.singleFunctor _ 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
    (h₂ : (moduleObjectDerivedPullback Λ (diagonalImmersion Y)).map e₂.hom ≫ eD.hom =
      (pullSectionIso Λ Y (secondProjection Y)
        (by unfold secondProjection; exact pullback.diagonal_snd _)).hom.app
        (((DerivedCategory.singleFunctor _ 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧))
    (hbr : (tensorBraiding Λ (diagonalSurface Y)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)).hom = 𝟙 _)
    (hx : IsIso (integralKernelSecondTraceExchange Λ Y (L (ProjectiveLine Y))
      (L (diagonalSurface Y)) e₁))
    (ht : integralKernelSecondTraceExchange Λ Y (L (ProjectiveLine Y))
        (L (diagonalSurface Y)) e₁ ≫
      (secondDiagramPushIso Λ Y L d).inv.app
        (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
          (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ≫
      d.trace₂ =
    (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map (trace Λ Y L d) ≫
      (scalarUnitPullIso Λ Y).hom)
    (K : DerivedCategory (Modules Λ Y))
    (η : ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ⟶
      (twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj
          ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
            ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
              ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)))))
    (ε : (moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ⟶ K)
    (hη : UnitComponentNormalized Λ Y L d e₂
      ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) η)
    (hε : CounitComponentNormalized Λ Y L d K ε) :
    η ≫ (twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).map
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map ε) =
      (ρ_ ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))).inv ≫
        (((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K)) ◁
          ((singleUnitIso Λ (ProjectiveLine Y)).inv ≫ d.support₂.hom ≫
            d.R₂.R.map d.delta ≫ d.trace₂ ≫ (singleUnitIso Λ (ProjectiveLine Y)).hom)) ≫
        (ρ_ ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
          ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))).hom := by
  obtain ⟨hb, hp, hη⟩ := hη
  rw [eq_of_heq hη]
  have hi := integralKernel_second_diagonal_insertion Λ Y L d e₁ e₂ eD h₁ h₂ K
  have ht := integralKernel_second_trace_reordering Λ Y L d e₁ e₂ hbr hx ht K ε hε
  exact assemble_second_unit Λ Y L d e₂
    ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).obj
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj K))
    ((twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).map
      ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).map ε))
    (integralKernelSecondForwardProjection Λ Y L e₁ e₂ K) hi ht hb hp

end AlgebraicGeometry.ProEtale.RationalP1
