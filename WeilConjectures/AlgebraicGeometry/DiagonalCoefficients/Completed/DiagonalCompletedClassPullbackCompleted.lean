/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackRealization
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackLimit
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackCharacterization

/-! # The completed diagonal class under geometric inverse image

Let `g : Y' ⟶ Y`. The completed classes `δ`, `δ'` of `Y`, `Y'` are characterized by
`DiagonalTrace.IsDiagonalLimit`, presented by `DiagonalTrace.ClassLimitPresentation` through the
tower Cartier–Kummer classes and the derived limit. The naturality of the tower class
(`diagonalCartierClass_towerPullback`) and the commutation of the derived limit with inverse image
(`diagonalLimitCones_pullback`) show that the inverse image of `δ` satisfies the characterizing
equation of `δ'`; by uniqueness it equals `δ'`.

## Main statements

* `diagonalCompletedClass_pullback_cones`: the inverse image of `δ` satisfies the characterizing
  equation on `Y'`.
* `diagonalCompletedClass_pullback_completed`: the inverse image of `δ` is `δ'`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients
open DiagonalTrace

/-- The inverse image along `baseW g` of a completed arrow `δ` satisfying the limit
characterization of a presentation `d` of `Y`, through completed source and line comparisons
normalized by the realizations, satisfies the limit characterization of any presentation `d'` of
`Y'`. -/
theorem diagonalCompletedClass_pullback_cones (l : ℕ) [Fact l.Prime]
    {Y Y' : Scheme.{u}}
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (g : Y' ⟶ Y)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y)))
    (D' : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y')))
    (d : ClassLimitPresentation l Y hY D) (d' : ClassLimitPresentation l Y' hY' D')
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y)
    (hd : (diagonalCompletedUnderlying l (diagonalSurface Y)).map δ ≫
          diagonalShiftedSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y))
            d.L (Scheme.purTwistZlModule (diagonalSurface Y) l) d.H d.t₀ =
        diagonalSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y)) d.L
            (diagonalCompletedSource l Y) _ d.s₀ ≫ d.L.R.map d.towerClass)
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
    (hmW : mW = spIntegralComparison (baseW g) l (bottomField l))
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
    (cl : (diagonalRealizationPull l (baseW g)).obj
        (Scheme.purTwistZlModule (diagonalSurface Y) l) ≅
      Scheme.purTwistZlModule (diagonalSurface Y') l)
    (hcl : endpointComposite (Scheme.proEtaleRingModulePullback (baseW g)
        (Scheme.purTwistZlCompletion (diagonalSurface Y) l)
        (Scheme.purTwistZlCompletion (diagonalSurface Y') l)
        (diagonalPullbackCoefficientIso l (baseW g))) eW'.F eW.F
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) (baseW g))
      (diagonalPullbackOrdinaryComparison l (baseW g) eW' eW)
      (Scheme.purTwistZlModule (diagonalSurface Y) l) eW.lineIso data.endpoints.lineW.iso =
        eW'.F.map cl.hom ≫ eW'.lineIso.hom) :
    (diagonalCompletedUnderlying l (diagonalSurface Y')).map
        ((diagonalRealizationPullSingle l (baseW g) cs).inv ≫
          (diagonalRealizationPull l (baseW g)).mapDerivedCategory.map δ ≫
          (diagonalRealizationPullShift l (baseW g) cl 2).hom) ≫
        diagonalShiftedSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y'))
          d'.L (Scheme.purTwistZlModule (diagonalSurface Y') l) d'.H d'.t₀ =
      diagonalSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y')) d'.L
          (diagonalCompletedSource l Y') _ d'.s₀ ≫ d'.L.R.map d'.towerClass := by
  obtain ⟨σ, ρ, hσ, hρ, hθ⟩ := diagonalCartierClass_towerPullback l g data.geometry hY hY' D D' d d'
  obtain ⟨M, hu, hl⟩ := diagonalLimitCones_pullback l g hY hY' D D' d d' eP eW eP' eW' s s' hs hs'
    hmW data cs hcs cl hcl σ hσ ρ hρ
  exact pullback_arrow_of_cones
    (diagonalRealizationPull l (baseW g)).mapDerivedCategory
    (diagonalCompletedUnderlying l (diagonalSurface Y))
    (diagonalCompletedUnderlying l (diagonalSurface Y'))
    (diagonalRlimPull l (baseW g)).mapDerivedCategory d.L.R
    ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).mapDerivedCategory d'.L.R
    (Functor.mapDerivedCategorySquareIso (diagonalCompletedRestrictionPull l (baseW g))) M
    (diagonalRealizationPullSingle l (baseW g) cs) (diagonalRealizationPullShift l (baseW g) cl 2)
    _ _ _ _ _ _ δ d.towerClass d'.towerClass hd hθ hu hl

/-- The completed positive diagonal classes of `Y` and `Y'` correspond under the inverse image
along `baseW g`, through completed source and line comparisons normalized by the
realizations. -/
theorem diagonalCompletedClass_pullback_completed (l : ℕ) [Fact l.Prime]
    {Y Y' : Scheme.{u}}
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (g : Y' ⟶ Y)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y)))
    (D' : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y')))
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y)
    (δ' : diagonalCompletedDomain l Y' ⟶ diagonalCompletedCodomain l Y')
    (hdelta : DiagonalTrace.IsDiagonalLimit l Y hY D δ)
    (hdelta' : DiagonalTrace.IsDiagonalLimit l Y' hY' D' δ')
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
    (hmW : mW = spIntegralComparison (baseW g) l (bottomField l))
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
    (cl : (diagonalRealizationPull l (baseW g)).obj
        (Scheme.purTwistZlModule (diagonalSurface Y) l) ≅
      Scheme.purTwistZlModule (diagonalSurface Y') l)
    (hcl : endpointComposite (Scheme.proEtaleRingModulePullback (baseW g)
        (Scheme.purTwistZlCompletion (diagonalSurface Y) l)
        (Scheme.purTwistZlCompletion (diagonalSurface Y') l)
        (diagonalPullbackCoefficientIso l (baseW g))) eW'.F eW.F
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u} ℤ_[l]) (baseW g))
      (diagonalPullbackOrdinaryComparison l (baseW g) eW' eW)
      (Scheme.purTwistZlModule (diagonalSurface Y) l) eW.lineIso data.endpoints.lineW.iso =
        eW'.F.map cl.hom ≫ eW'.lineIso.hom) :
    (diagonalRealizationPullSingle l (baseW g) cs).inv ≫
        (diagonalRealizationPull l (baseW g)).mapDerivedCategory.map δ ≫
        (diagonalRealizationPullShift l (baseW g) cl 2).hom = δ' := by
  obtain ⟨d, hd⟩ := ClassLimitPresentation.exists_characterizes δ hdelta
  obtain ⟨d', hd'⟩ := ClassLimitPresentation.exists_characterizes δ' hdelta'
  refine d'.eq_of_characterizes ((d'.characterizes_iff _).mpr ?_) hd'
  exact diagonalCompletedClass_pullback_cones l g hY hY' D D' d d' δ
    ((d.characterizes_iff δ).mp hd) eP eW eP' eW' s s' hs hs' hmW data cs hcs cl hcl

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
