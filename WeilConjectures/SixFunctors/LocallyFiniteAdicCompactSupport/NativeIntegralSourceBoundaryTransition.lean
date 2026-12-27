/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralScalarBoundaryConditions
public import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeCompactSupportScalarTransitions

import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralSourceBoundaryComparisonSteps
import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralSourceBoundaryStageSteps
import WeilConjectures.SixFunctors.LocallyFiniteAdicCompactSupport.NativeIntegralSourceBoundarySupportSteps

/-! # Integral scalar-mate steps for native compact support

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
attribute [local irreducible] HasDerivedCategory.standard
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

private theorem transition_assembly {𝒞 : Type*} [Category 𝒞]
    {A₀ A₁ A₂ A₃ B₀ B₁ B₂ C₀ C₁ C₂ C₃ C₄ D₀ D₁ D₂ D₃ D₄ E₂ E₃ Q P' : 𝒞}
    (S₀ : A₀ ⟶ A₂) (bE : A₂ ⟶ A₃) (bi : B₀ ⟶ B₁) (sST : B₁ ⟶ B₂)
    (s : A₀ ⟶ A₁) (b : A₁ ⟶ A₂) (hB : S₀ = s ≫ b)
    (a₁ : C₀ ⟶ C₁) (n₁ : C₁ ⟶ C₂) (t₁ : C₂ ⟶ C₃) (ai : C₃ ⟶ C₄)
    (hS : ArrowHEq s (a₁ ≫ n₁ ≫ t₁ ≫ ai))
    (b' : D₀ ⟶ D₁) (hb : ArrowHEq b b')
    (αt : D₁ ⟶ D₂) (αs : D₀ ⟶ D₃) (x : D₃ ⟶ D₂) (hNat : b' ≫ αt = αs ≫ x)
    (y : D₂ ⟶ D₄) (hbE : ArrowHEq bE (αt ≫ y))
    (ai' : D₃ ⟶ D₀) (hai : ArrowHEq ai ai') (hInv : ai' ≫ αs = 𝟙 D₃)
    (t₁' : E₂ ⟶ E₃) (ht : ArrowHEq t₁ t₁') (x' : E₃ ⟶ D₂) (hx : ArrowHEq x x')
    (e : E₂ ⟶ Q) (z : Q ⟶ D₄) (hcore : t₁' ≫ x' ≫ y = e ≫ z)
    (n₁' : C₁ ⟶ E₂) (hn : ArrowHEq n₁ n₁') (fi : C₁ ⟶ P') (n₂ : P' ⟶ Q)
    (hnat : n₁' ≫ e = fi ≫ n₂) (hbi : ArrowHEq bi (a₁ ≫ fi))
    (hsST : ArrowHEq (n₂ ≫ z) sST) :
    ArrowHEq (S₀ ≫ bE) (bi ≫ sST) := by
  obtain ⟨h₁, h₂, hS⟩ := hS
  cases h₁; cases h₂; cases eq_of_heq hS
  obtain ⟨h₁, h₂, hb⟩ := hb
  cases h₁; cases h₂; cases eq_of_heq hb
  obtain ⟨h₁, h₂, hbE⟩ := hbE
  cases h₁; cases h₂; cases eq_of_heq hbE
  obtain ⟨h₁, h₂, hai⟩ := hai
  cases h₁; cases h₂; cases eq_of_heq hai
  obtain ⟨h₁, h₂, ht⟩ := ht
  cases h₁; cases h₂; cases eq_of_heq ht
  obtain ⟨h₁, h₂, hx⟩ := hx
  cases h₁; cases h₂; cases eq_of_heq hx
  obtain ⟨h₁, h₂, hn⟩ := hn
  cases h₁; cases h₂; cases eq_of_heq hn
  obtain ⟨h₁, h₂, hbi⟩ := hbi
  cases h₁; cases h₂; cases eq_of_heq hbi
  obtain ⟨h₁, h₂, hsST⟩ := hsST
  cases h₁; cases h₂; cases eq_of_heq hsST
  subst hB
  refine ⟨rfl, rfl, heq_of_eq ?_⟩
  simp only [Category.assoc]
  rw [reassoc_of% hNat, reassoc_of% hInv, hcore, reassoc_of% hnat]

/-- The initial three-arrow boundary respects a completed finite coefficient change: it
intertwines the stage transition with `supportScalarTransition`. -/
theorem integralSourceBoundary_transition [G : NativeGeometry.{u} l]
    (target : Realization l Y) (stage : StageAction l D hl P c)
    (i E : Index l (PadicAlgCl l)) (h : i ≤ E)
    (K : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) i) X)
    (KE : finiteTorConstructibleIntegralCategory l (Coefficient.{u} l (PadicAlgCl l) E) X)
    (hKE : KE.obj =
      (integralScalarExtension l (Coefficient.{u} l (PadicAlgCl l) i)
        (Coefficient.{u} l (PadicAlgCl l) E)
        (coefficientInclusion l (PadicAlgCl l) i E h) X).obj K.obj)
    (bi : (sections l Y).mapDerivedCategory.obj
        ((GeneralAlgebraicallyClosedCoefficients.inclusion
          (l := l) (Ω := PadicAlgCl l) (Y := X) i ⋙
          stage.system.functor ⋙ target.J).obj
          ((rationalization.{u, u} l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K)) ⟶
      (PurCompactSupport.image (PurCompactSupport.completed l
        (Coefficient.{u} l (PadicAlgCl l) i)) c ⋙
        pbcDerivedExtend ((target.coefficient i).integralMap l Y)).obj K.obj)
    (bE : (sections l Y).mapDerivedCategory.obj
        ((GeneralAlgebraicallyClosedCoefficients.inclusion
          (l := l) (Ω := PadicAlgCl l) (Y := X) E ⋙
          stage.system.functor ⋙ target.J).obj
          ((⟨i, (rationalization.{u, u} l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K⟩ :
            generalAlgebraicallyClosedConstructibleCategory l (PadicAlgCl l) X).toStage h)) ⟶
      (PurCompactSupport.image (PurCompactSupport.completed l
        (Coefficient.{u} l (PadicAlgCl l) E)) c ⋙
        pbcDerivedExtend ((target.coefficient E).integralMap l Y)).obj KE.obj)
    (hbi : IntegralSourceBoundary l D hl P c target i K bi)
    (hbE : IntegralSourceBoundary l D hl P c target E KE bE) :
    ArrowHEq
      ((sections l Y).mapDerivedCategory.map
          ((stage.system.functor ⋙ target.J).map
            ((StageSystem.isoToStage
              (GeneralAlgebraicallyClosedCoefficients.stageSystem l (PadicAlgCl l) X)
              ⟨i, (rationalization.{u, u} l (ULift.{u} (PadicAlgCl l)) (finiteField l i) X).obj K⟩
              h).hom)) ≫ bE)
      (bi ≫ supportScalarTransition l c target i E h K.obj) :=
  transition_assembly _ _ _ _ _ _
    (stageAction_map_isoToStage l D hl P c target stage i E h _) _ _ _ _
    (stageAction_commonField l D hl P c target stage i E h K) _
    (stageAction_beta_realized l D hl P c target stage i E h K) _ _ _
    (integral_naturality_comparison l D hl P c target i E h K) _
    ((integralSourceBoundary_formula l D hl P c target E KE bE hbE).trans
      (canonicalSource_scalar_arrowHEq l D hl P c target i E h K KE hKE)) _
    (integral_inv_transition_arrowHEq l D hl P c target i E h K)
    ((target.integral E).inv_hom_id_app _) _
    (completedTensor_realized_arrowHEq l D hl P c target i E h K) _
    ⟨rfl, rfl, heq_of_eq (integralComparison_inclusion_realized l D hl P c target i E h K)⟩
    _ _ (extended_integralComparison_core l D hl P c target i E h K) _ (ArrowHEq.refl _) _ _
    (by exact normalization_naturality_change l D hl P c target i E h K)
    (integralSourceBoundary_formula l D hl P c target i K bi hbi)
    (supportScalarTransition_arrowHEq l D hl P c target i E h K)

end WeilConjectures.LocallyFiniteAdicCompactSupport
