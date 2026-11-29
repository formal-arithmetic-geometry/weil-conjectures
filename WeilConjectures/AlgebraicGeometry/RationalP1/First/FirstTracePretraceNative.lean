/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.AlgebraicGeometry.RationalP1.Ambient.RationalP1AmbientComposites
public import WeilConjectures.AlgebraicGeometry.RationalP1.First.RationalP1FirstTraceData
public import WeilConjectures.AlgebraicGeometry.RationalP1.First.FirstSectionKernelComposites
public import WeilConjectures.AlgebraicGeometry.RationalP1.Second.RationalP1SecondPretraceData
public import WeilConjectures.AlgebraicGeometry.RationalP1.Native.NativeNormalizedSelfSquareProjection
public import WeilConjectures.AlgebraicGeometry.RationalP1.FlatCoefficientExchange
public import WeilConjectures.AlgebraicGeometry.RationalP1.RationalP1TensorShiftNaturality
import all WeilConjectures.AlgebraicGeometry.RationalP1.IntegralKernelTraceTransport
import WeilConjectures.AlgebraicGeometry.RationalP1.IntegralKernelKunneth
import WeilConjectures.AlgebraicGeometry.RationalP1.SectionEvaluationCongruence

/-! # The trace-free first Künneth comparison for arbitrary condensed coefficients

For arbitrary condensed coefficients `Λ`, a line `L` and a shifted line comparison `e` on the
second projection of the self-square of `ℙ¹_Y → Y`, the inverse ambient exchange tail followed
by the projection part of the counit, the projection mate, the opposite exchange and a first
projection functional equals the first terminal functional.

## Implementation details

This is the two Künneth paths `integralKernel_native_kunneth` of the self-square, transported
along the line comparison `e`; the inverse tail is cancelled against the forward projection
square as in `integralKernel_first_trace_transport`.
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
attribute [local instance 20000] projectionModuleAbelian projectionModuleHasDerived
  projectionModuleCategory projectionCoefficientMonObj projectionSheafMonoidal
  projectionModuleMonoidal
attribute [local instance 20001] CategoryTheory.traceSheafSymmetric
attribute [local instance 30000] internalMonoidal
attribute [local implicit_reducible] ProEtale.sheafMonoidalCategory
  ProEtale.sheafBraidedCategory ProEtale.sheafSymmetricCategory
  GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.symmetricCategory_sheaf_of_essentiallySmall
  Sheaf.symmetricCategory Sheaf.braidedCategory
attribute [local irreducible] Functor.leftDerivedFunctor Functor.rightDerivedFunctor
  Functor.mapDerivedCategory CondensedRing.upperStar CondensedRing.lowerStar
  CondensedRing.derivedUpperStarLowerStarAdjunction
attribute [local irreducible] firstProjection secondProjection square condensedAmbientExchange
attribute [local irreducible] projectionMap projectionMateMap tensorShiftIso twist

/-- The inverse of the ambient exchange of the self-square, through the module-object names. -/
local macro "ambientInverse%" Λ:term:max Y:term:max M:term:max hb:term:max : term =>
  `((by
      unfold moduleObjectDerivedPullback moduleObjectDerivedPushforward
      exact @inv _ _ _ _ ((condensedAmbientExchange $Λ (square $Y)).app $M) $hb))

/-- The terminal evaluation of a Künneth square, for an arbitrary first functional `f`. -/
private theorem terminal_of_kunneth_generic
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (M T : DerivedCategory (Modules Λ (ProjectiveLine Y)))
    (N : DerivedCategory (Modules Λ (diagonalSurface Y)))
    (e : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj T ≅ N)
    (f : (moduleObjectDerivedPushforward Λ (firstProjection Y)).obj N ⟶
      unit Λ (ProjectiveLine Y))
    (h₁ : IsIso (projectionMap Λ (firstProjection Y) M N))
    (J : (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj
        ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj M) ⊗ T ⟶
      (moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
        ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M ⊗ N))
    (hK :
      let R := moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)
      let A := moduleObjectDerivedPullback Λ (firstProjection Y)
      projectionMap Λ (ProjectiveLine Y ↘ Y) (R.obj M) T ≫ R.map J ≫
          (firstPathComparison Λ Y).hom.app (A.obj M ⊗ N) =
        projectionMateMap Λ (ProjectiveLine Y ↘ Y) M (R.obj T) ≫
          R.map ((M ◁ firstTraceExchange Λ Y T N e) ≫
            projectionMap Λ (firstProjection Y) M N)) :
    let R := moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)
    let A := moduleObjectDerivedPullback Λ (firstProjection Y)
    projectionMap Λ (ProjectiveLine Y ↘ Y) (R.obj M) T ≫ R.map J ≫
        (firstPathComparison Λ Y).hom.app (A.obj M ⊗ N) ≫
        R.map (@inv _ _ _ _ (projectionMap Λ (firstProjection Y) M N) h₁ ≫
          (M ◁ f) ≫ (M ◁ (singleUnitIso Λ (ProjectiveLine Y)).hom) ≫ (ρ_ M).hom) =
      projectionMateMap Λ (ProjectiveLine Y ↘ Y) M (R.obj T) ≫
        R.map ((M ◁ firstTraceExchange Λ Y T N e) ≫
          (M ◁ f) ≫ (M ◁ (singleUnitIso Λ (ProjectiveLine Y)).hom) ≫ (ρ_ M).hom) := by
  let R := moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)
  let W := @inv _ _ _ _ (projectionMap Λ (firstProjection Y) M N) h₁ ≫
    (M ◁ f) ≫ (M ◁ (singleUnitIso Λ (ProjectiveLine Y)).hom) ≫ (ρ_ M).hom
  have hW : ((M ◁ firstTraceExchange Λ Y T N e) ≫
      projectionMap Λ (firstProjection Y) M N) ≫ W =
      (M ◁ firstTraceExchange Λ Y T N e) ≫ (M ◁ f) ≫
        (M ◁ (singleUnitIso Λ (ProjectiveLine Y)).hom) ≫ (ρ_ M).hom := by
    dsimp only [W]
    simp only [Category.assoc, IsIso.hom_inv_id_assoc]
  have h := congrArg (fun z ↦ z ≫ R.map W) hK
  simp only [Category.assoc] at h
  rw [← R.map_comp, hW] at h
  exact h

/-- Evaluate the first terminal functional on a Künneth square, for arbitrary `T` and `N`. -/
private theorem terminal_of_kunneth
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X) (d : Diagram Λ Y L)
    (M T : DerivedCategory (Modules Λ (ProjectiveLine Y)))
    (N : DerivedCategory (Modules Λ (diagonalSurface Y)))
    (e : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj T ≅ N)
    (t : d.R₁.R.obj N ⟶ unit Λ (ProjectiveLine Y))
    (h₁ : IsIso (projectionMap Λ (firstProjection Y) M N))
    (J : (moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj
        ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj M) ⊗ T ⟶
      (moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
        ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M ⊗ N))
    (hK :
      let R := moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)
      let A := moduleObjectDerivedPullback Λ (firstProjection Y)
      projectionMap Λ (ProjectiveLine Y ↘ Y) (R.obj M) T ≫ R.map J ≫
          (firstPathComparison Λ Y).hom.app (A.obj M ⊗ N) =
        projectionMateMap Λ (ProjectiveLine Y ↘ Y) M (R.obj T) ≫
          R.map ((M ◁ firstTraceExchange Λ Y T N e) ≫
            projectionMap Λ (firstProjection Y) M N)) :
    let R := moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)
    projectionMap Λ (ProjectiveLine Y ↘ Y) (R.obj M) T ≫ R.map J ≫
        firstTerminalFunctional Λ Y L d M N t h₁ =
      projectionMateMap Λ (ProjectiveLine Y ↘ Y) M (R.obj T) ≫
        R.map ((M ◁ firstTraceExchange Λ Y T N e) ≫
          (M ◁ firstNativeFunctional Λ Y L d N t) ≫
          (M ◁ (singleUnitIso Λ (ProjectiveLine Y)).hom) ≫ (ρ_ M).hom) := by
  have h := terminal_of_kunneth_generic Λ Y M T N e (firstNativeFunctional Λ Y L d N t) h₁ J hK
  simp only [firstTerminalFunctional]
  coefficient_finish h

/-- The two Künneth paths of the self-square, with the line comparison `e` applied on the
second path and the first trace exchange `firstTraceExchange` on the first. -/
private theorem native_kunneth_line
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (M T : DerivedCategory (Modules Λ (ProjectiveLine Y)))
    (N : DerivedCategory (Modules Λ (diagonalSurface Y)))
    (e : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj T ≅ N) :
    let R := moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)
    let U := moduleObjectDerivedPushforward Λ (secondProjection Y)
    let A := moduleObjectDerivedPullback Λ (firstProjection Y)
    let b := (nativeSelfSquareExchange Λ (ProjectiveLine Y ↘ Y)
      (firstProjection Y) (secondProjection Y) (square Y)).app M
    projectionMap Λ (ProjectiveLine Y ↘ Y) (R.obj M) T ≫
      R.map ((b ▷ T) ≫ projectionMateMap Λ (secondProjection Y) (A.obj M) T ≫
        U.map (A.obj M ◁ e.hom)) ≫
      (firstPathComparison Λ Y).hom.app (A.obj M ⊗ N) =
    projectionMateMap Λ (ProjectiveLine Y ↘ Y) M (R.obj T) ≫
      R.map ((M ◁ firstTraceExchange Λ Y T N e) ≫
        projectionMap Λ (firstProjection Y) M N) :=
  kernel_coefficient_naturality Λ Y M T N e (by
    section_evaluation_exact integralKernel_native_kunneth Λ Y M T)

attribute [local irreducible] moduleObjectDerivedPullback moduleObjectDerivedPushforward in
/-- The trace-free first Künneth comparison for arbitrary condensed coefficients: the inverse
ambient exchange tail, the projection part of the counit, the projection mate, the opposite
exchange and a first projection functional compose to the first terminal functional. -/
theorem first_trace_pretrace_native
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1})
    [MonObj Λ] [IsCommMonObj Λ] (Y : Scheme.{u})
    (L : ∀ X : Scheme.{u}, Modules Λ X)
    (e : (moduleObjectDerivedPullback Λ (secondProjection Y)).obj
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)
    (d : Diagram Λ Y L)
    (M : DerivedCategory (Modules Λ (ProjectiveLine Y)))
    (hq : IsIso (projectionMap Λ (ProjectiveLine Y ↘ Y)
      ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj M)
      (((DerivedCategory.singleFunctor
        (Modules Λ (ProjectiveLine Y)) 0).obj
          (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)))
    (hb : IsIso ((condensedAmbientExchange Λ (square Y)).app M))
    (hp : IsIso (twistProjectionMap Λ (secondProjection Y)
      (L (ProjectiveLine Y)) (L (diagonalSurface Y))
      e
      ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)))
    (h₁ : IsIso (projectionMap Λ (firstProjection Y) M
      (((DerivedCategory.singleFunctor
        (Modules Λ (diagonalSurface Y)) 0).obj
          (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)))
    (t : d.R₁.R.obj
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) ⟶
      unit Λ (ProjectiveLine Y)) :
    (moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).map
      (X := (moduleObjectDerivedPushforward Λ (secondProjection Y)).obj
        ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M ⊗
          (((DerivedCategory.singleFunctor
            (Modules Λ (diagonalSurface Y)) 0).obj
              (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)))
      ((moduleObjectDerivedPushforward Λ (secondProjection Y)).map
        (X := ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M ⊗
          (((DerivedCategory.singleFunctor
            (Modules Λ (diagonalSurface Y)) 0).obj
              (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧)))
          (tensorShiftIso Λ (diagonalSurface Y)
            (L (diagonalSurface Y))
            ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)).hom ≫
        @inv _ _ _ _ (twistProjectionMap Λ (secondProjection Y)
          (L (ProjectiveLine Y)) (L (diagonalSurface Y))
          e
          ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)) hp ≫
        (twist Λ (ProjectiveLine Y)
          (L (ProjectiveLine Y))).map
          (by
            unfold moduleObjectDerivedPullback moduleObjectDerivedPushforward
            exact @inv _ _ _ _
              ((condensedAmbientExchange Λ (square Y)).app M) hb)) ≫
      counitProjectionPart Λ Y (L (ProjectiveLine Y))
        ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj M) hq ≫
      projectionMateMap Λ (ProjectiveLine Y ↘ Y) M
        ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj
          (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
            (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)) ≫
      (moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).map
        (M ◁ firstTraceExchange Λ Y
          (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
            (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)
          (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
            (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) e) ≫
      (moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).map
        ((M ◁ firstNativeFunctional Λ Y L d
          (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) t) ≫
          (M ◁ (singleUnitIso Λ (ProjectiveLine Y)).hom) ≫ (ρ_ M).hom) =
    firstTerminalFunctional Λ Y L d M
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) t h₁ := by
  have hb_eq : ((nativeSelfSquareExchange Λ (ProjectiveLine Y ↘ Y) (firstProjection Y)
      (secondProjection Y) (square Y)).app M) = secondPretraceExchangeMap Λ Y M := by
    as_aux_lemma =>
      unfold nativeSelfSquareExchange secondPretraceExchangeMap
      rfl
  have : IsIso ((nativeSelfSquareExchange Λ (ProjectiveLine Y ↘ Y) (firstProjection Y)
      (secondProjection Y) (square Y)).app M) := by
    rw [hb_eq]
    exact secondPretraceExchangeMap_isIso Λ Y M hb
  have := hp
  have := h₁
  have := hq
  have hJ : ((((nativeSelfSquareExchange Λ (ProjectiveLine Y ↘ Y) (firstProjection Y)
      (secondProjection Y) (square Y)).app M) ▷ (((DerivedCategory.singleFunctor (Modules Λ
      (ProjectiveLine Y)) 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)) ≫ projectionMateMap Λ
      (secondProjection Y) ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≫ (moduleObjectDerivedPushforward Λ
        (secondProjection Y)).map
      ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M ◁ e.hom)) =
      (tensorShiftIso Λ (ProjectiveLine Y) (L (ProjectiveLine Y))
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj
          ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj M))).hom ≫
      (twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).map ((nativeSelfSquareExchange Λ
        (ProjectiveLine Y ↘ Y) (firstProjection Y) (secondProjection Y) (square Y)).app M) ≫
      twistProjectionMap Λ (secondProjection Y)
        (L (ProjectiveLine Y)) (L (diagonalSurface Y)) e ((moduleObjectDerivedPullback Λ
          (firstProjection Y)).obj M) ≫
      (moduleObjectDerivedPushforward Λ (secondProjection Y)).map (tensorShiftIso Λ
        (diagonalSurface Y) (L (diagonalSurface Y))
        ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)).inv := by
    as_aux_lemma =>
      rw [← reassoc_of% (tensorShiftIso_naturality Λ (ProjectiveLine Y)
        (L (ProjectiveLine Y)) ((nativeSelfSquareExchange Λ (ProjectiveLine Y ↘ Y)
          (firstProjection Y) (secondProjection Y) (square Y)).app M))]
      simp only [tensorHom_id, twistProjectionMap, Category.assoc,
        Iso.hom_inv_id_assoc, Functor.map_comp]
      simp only [← Functor.map_comp, Iso.hom_inv_id, Category.comp_id]
  have : IsIso ((((nativeSelfSquareExchange Λ (ProjectiveLine Y ↘ Y) (firstProjection Y)
      (secondProjection Y) (square Y)).app M) ▷ (((DerivedCategory.singleFunctor (Modules Λ
      (ProjectiveLine Y)) 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)) ≫ projectionMateMap Λ
      (secondProjection Y) ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≫ (moduleObjectDerivedPushforward Λ
        (secondProjection Y)).map
      ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M ◁ e.hom)) := by
    rw [hJ]
    infer_instance
  have hbi : (ambientInverse% Λ Y M hb) = inv ((nativeSelfSquareExchange Λ
      (ProjectiveLine Y ↘ Y) (firstProjection Y) (secondProjection Y) (square Y)).app M) := by
    as_aux_lemma =>
      symm
      apply IsIso.inv_eq_of_hom_inv_id
      dsimp only [nativeSelfSquareExchange]
      unfold moduleObjectDerivedPullback moduleObjectDerivedPushforward
      have h := @IsIso.hom_inv_id _ _ _ _
        ((condensedAmbientExchange Λ (square Y)).app M) hb
      coefficient_finish h
  have hJH : ((((nativeSelfSquareExchange Λ (ProjectiveLine Y ↘ Y) (firstProjection Y)
      (secondProjection Y) (square Y)).app M) ▷ (((DerivedCategory.singleFunctor (Modules Λ
      (ProjectiveLine Y)) 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)) ≫ projectionMateMap Λ
      (secondProjection Y) ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)
      (((DerivedCategory.singleFunctor (Modules Λ (ProjectiveLine Y)) 0).obj
        (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧) ≫ (moduleObjectDerivedPushforward Λ
        (secondProjection Y)).map
      ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M ◁ e.hom)) ≫
      ((moduleObjectDerivedPushforward Λ (secondProjection Y)).map (tensorShiftIso Λ
        (diagonalSurface Y) (L (diagonalSurface Y))
        ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)).hom ≫
      inv (twistProjectionMap Λ (secondProjection Y) (L (ProjectiveLine Y))
        (L (diagonalSurface Y)) e ((moduleObjectDerivedPullback Λ (firstProjection Y)).obj M)) ≫
      (twist Λ (ProjectiveLine Y) (L (ProjectiveLine Y))).map
        (ambientInverse% Λ Y M hb)) ≫
      (tensorShiftIso Λ (ProjectiveLine Y) (L (ProjectiveLine Y))
        ((moduleObjectDerivedPullback Λ (ProjectiveLine Y ↘ Y)).obj
          ((moduleObjectDerivedPushforward Λ (ProjectiveLine Y ↘ Y)).obj M))).inv = 𝟙 _ := by
    rw [hJ, hbi]
    exact kernel_cancel_loop _ _ _ _ _ _
  have hK := native_kunneth_line Λ Y M (((DerivedCategory.singleFunctor (Modules Λ
    (ProjectiveLine Y)) 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)
    (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
      (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) e
  have hf := kernel_inverse_terminal_evaluation Λ (ProjectiveLine Y ↘ Y) _ _ _ _ _ _ hJH
    (terminal_of_kunneth Λ Y L d M (((DerivedCategory.singleFunctor (Modules Λ
      (ProjectiveLine Y)) 0).obj (L (ProjectiveLine Y))) ⟦(2 : ℤ)⟧)
      (((DerivedCategory.singleFunctor (Modules Λ (diagonalSurface Y)) 0).obj
        (L (diagonalSurface Y))) ⟦(2 : ℤ)⟧) e t h₁ _ hK)
  refine Eq.trans ?_ hf
  simp only [counitProjectionPart, Category.assoc, kernel_push_map_comp]

end AlgebraicGeometry.ProEtale.RationalP1
