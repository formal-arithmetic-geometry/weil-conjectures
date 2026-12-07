/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackSteps
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedRestrictionPull
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedSourceGeneratorPull
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedSourceGeneratorExt

/-! # The limit cone of the reduced integral sources under inverse image

Let `g : Y' ⟶ Y`. The inverse image along `baseW g` of the limit cone of the reduced integral
sources on `W`, read through a completed source comparison `cs` whose realization is the
canonical ordinary supported-source map and through a tower comparison `σ` which is the
reduction of the integral source pullback, is the limit cone of the reduced integral sources on
`W'`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients
open DiagonalTrace

variable (l : ℕ) [Fact l.Prime] {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
  [DiagonalTraceLocalizations l (diagonalSurface Y)]
  [DiagonalTraceLocalizations l (diagonalSurface Y')]

/-- The inverse image along `baseW g` of the limit cone of the reduced integral sources on `W`,
read through a completed source comparison `cs` realizing the canonical ordinary supported-source
map and through a tower comparison `σ` reducing the integral source pullback, is the limit cone of
the reduced integral sources on `W'`. -/
theorem diagonalSourceCone_pullback_of_realization
    (E : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y)))
    (E' : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y')))
    (s₀ : (diagonalCompletedRestriction l (diagonalSurface Y)).obj
        (diagonalCompletedSource l Y) ≅ limit (E.E.obj (diagonalIntegralSource Y)))
    (s₀' : (diagonalCompletedRestriction l (diagonalSurface Y')).obj
        (diagonalCompletedSource l Y') ≅ limit (E'.E.obj (diagonalIntegralSource Y')))
    (hs₀ : ∀ n : ℕ,
      diagonalCompletedGenerator l Y ≫ (diagonalForget l (diagonalSurface Y)).map
          (s₀.hom ≫ limit.π (E.E.obj (diagonalIntegralSource Y)) (op n)) =
        (diagonalScalarAdjunction l (diagonalSurface Y)).unit.app (diagonalIntegralSource Y) ≫
          (diagonalForget l (diagonalSurface Y)).map ((E.π n).app (diagonalIntegralSource Y)))
    (hs₀' : ∀ n : ℕ,
      diagonalCompletedGenerator l Y' ≫ (diagonalForget l (diagonalSurface Y')).map
          (s₀'.hom ≫ limit.π (E'.E.obj (diagonalIntegralSource Y')) (op n)) =
        (diagonalScalarAdjunction l (diagonalSurface Y')).unit.app
            (diagonalIntegralSource Y') ≫
          (diagonalForget l (diagonalSurface Y')).map
            ((E'.π n).app (diagonalIntegralSource Y')))
    (eP : CompletedRealization l (ProjectiveLine Y))
    (eW : CompletedRealization l (diagonalSurface Y))
    (eP' : CompletedRealization l (ProjectiveLine Y'))
    (eW' : CompletedRealization l (diagonalSurface Y'))
    (s : eW.F.obj (diagonalCompletedSource l Y) ≅
      source (Profinite.continuousMapRingObj.{u} ℤ_[l]) Y)
    (s' : eW'.F.obj (diagonalCompletedSource l Y') ≅
      source (Profinite.continuousMapRingObj.{u} ℤ_[l]) Y')
    (hs : HEq (eW.underlying.inv.app (diagonalCompletedSource l Y) ≫ s.hom.hom)
      ((lowerStar Ab.{u + 1} (diagonalImmersion Y)).map
        (eP.underlying.inv.app (SheafOfModules.unit
          (Scheme.purTwistRing (ProjectiveLine Y)
            (Scheme.purTwistZlCompletion (ProjectiveLine Y) l))) ≫ eP.unitIso.hom.hom)))
    (hs' : HEq (eW'.underlying.inv.app (diagonalCompletedSource l Y') ≫ s'.hom.hom)
      ((lowerStar Ab.{u + 1} (diagonalImmersion Y')).map
        (eP'.underlying.inv.app (SheafOfModules.unit
          (Scheme.purTwistRing (ProjectiveLine Y')
            (Scheme.purTwistZlCompletion (ProjectiveLine Y') l))) ≫ eP'.unitIso.hom.hom)))
    {mP : (upperStar Ab.{u + 1} (baseP g)).obj (zlLine l (ProjectiveLine Y)).X ⟶
      (zlLine l (ProjectiveLine Y')).X}
    {mW : (upperStar Ab.{u + 1} (baseW g)).obj (zlLine l (diagonalSurface Y)).X ⟶
      (zlLine l (diagonalSurface Y')).X}
    (data : SourcePullback (Profinite.continuousMapRingObj.{u} ℤ_[l]) g (zlLine l) mP mW)
    (cs : (diagonalRealizationPull l (baseW g)).obj (diagonalCompletedSource l Y) ≅
      diagonalCompletedSource l Y')
    (hcs : endpointComposite (Scheme.proEtaleRingModulePullback (baseW g)
        (Scheme.purTwistZlCompletion (diagonalSurface Y) l)
        (Scheme.purTwistZlCompletion (diagonalSurface Y') l)
        (diagonalPullbackCoefficientIso l (baseW g))) eW'.F eW.F
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) (baseW g))
      (diagonalPullbackOrdinaryComparison l (baseW g) eW' eW) (diagonalCompletedSource l Y) s
      (PullEndpoint.ofIso data.supported).iso = eW'.F.map cs.hom ≫ s'.hom)
    (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj
        (E.E.obj (diagonalIntegralSource Y)) ⟶
      E'.E.obj (diagonalIntegralSource Y'))
    (hσ : DiagonalSourceTowerPullback l g data.geometry E E' σ) (n : ℕ) :
    (diagonalCompletedRestrictionPull l (baseW g)).inv.app (diagonalCompletedSource l Y) ≫
        (diagonalRlimPull l (baseW g)).map
          (s₀.hom ≫ limit.π (E.E.obj (diagonalIntegralSource Y)) (op n)) ≫ σ.app (op n) =
      (diagonalCompletedRestriction l (diagonalSurface Y')).map cs.hom ≫ s₀'.hom ≫
        limit.π (E'.E.obj (diagonalIntegralSource Y')) (op n) := by
  have hcs' : (diagonalPullbackOrdinaryComparison l (baseW g) eW' eW).hom.app
        (diagonalCompletedSource l Y) ≫
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) (baseW g)).map
        s.hom ≫ sourcePullbackMap _ g data.geometry.diagonal_square data.endpoints.cP =
      eW'.F.map cs.hom ≫ s'.hom := by
    rw [← data.supported_normalization]
    exact hcs
  have hgen := diagonalGeneratorPull l g data.geometry.diagonal_square data.endpoints.cP eP eW
    eP' eW' s s' hs hs' cs hcs'
  have : (diagonalForget l (diagonalSurface Y)).Faithful := by
    unfold diagonalForget
    infer_instance
  have hf {A B : DiagonalMod l (diagonalSurface Y')} (φ : A ⟶ B) :
      (diagonalForget l (diagonalSurface Y)).map
        ((lowerStar (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) (baseW g)).map φ) =
      (lowerStar Ab.{u + 1} (baseW g)).map ((diagonalForget l (diagonalSurface Y')).map φ) :=
    rfl
  rw [← Iso.app_inv, Iso.inv_comp_eq]
  apply ((upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l]))
    (baseW g)).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right, Iso.app_hom,
    Functor.map_comp, ← Category.assoc, completedRestrictionPull_homEquiv_comp]
  refine diagonalCompletedSource_hom_ext l Y n (fun U x ↦ diagonalMod_nsmul_eq_zero l
    (DiagonalReductionPresentation.nsmul_id_eq_zero l E' _ n) _ x) ?_
  have hσ' := hσ n
  have hs₀n := hs₀ n
  have hs₀n' := congrArg (lowerStar Ab.{u + 1} (baseW g)).map (hs₀' n)
  simp only [Functor.map_comp, Category.assoc] at hσ' hs₀n hs₀n' hgen ⊢
  rw [reassoc_of% hs₀n]
  refine hσ'.trans ?_
  rw [reassoc_of% hgen, hf, hf, hs₀n', IntegralSourceExchange.diagonalBoundarySource_exchange]

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
