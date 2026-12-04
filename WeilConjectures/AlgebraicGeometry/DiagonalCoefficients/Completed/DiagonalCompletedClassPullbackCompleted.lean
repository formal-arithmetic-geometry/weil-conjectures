/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackRealization
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackLimit

/-! # The completed diagonal class under geometric inverse image

Let `g : Y' ⟶ Y`. The completed classes `δ`, `δ'` of `Y`, `Y'` are characterized by
`DiagonalTrace.IsDiagonalLimit` through the tower Cartier–Kummer classes and the derived limit.
The naturality of the tower class (`diagonalCartierClass_towerPullback`) and the commutation of the
derived limit with inverse image (`diagonalLimitCones_pullback`) show that the inverse image of
`δ` satisfies the characterizing equation of `δ'`; by uniqueness it equals `δ'`.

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

attribute [-instance] CategoryTheory.catToReflQuiver in
/-- The inverse image along `baseW g` of the completed positive diagonal class `δ` of `Y`, through
completed source and line comparisons normalized by the realizations, satisfies the limit
characterization of the completed class on `Y'` with the data `H'`, `c'`, `L'`, `s₀'`, `t₀'`. -/
theorem diagonalCompletedClass_pullback_cones (l : ℕ) [Fact l.Prime]
    {Y Y' : Scheme.{u}}
    [DiagonalTraceLocalizations l (diagonalSurface Y)]
    [DiagonalTraceLocalizations l (diagonalSurface Y')]
    (g : Y' ⟶ Y)
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y)))
    (D' : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y')))
    (δ : diagonalCompletedDomain l Y ⟶ diagonalCompletedCodomain l Y)
    (hdelta : DiagonalTrace.IsDiagonalLimit l Y hY D δ)
    (H' : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y'))
    (roots' : H' ⋙ diagonalForget l (diagonalSurface Y') ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y') l (Fact.out : l.Prime))
    (a' : D'.T.obj ((DerivedCategory.singleFunctor _ 0).obj (diagonalIntegralSource Y')) ≅
      (DerivedCategory.singleFunctor _ 0).obj (D'.ordinary.E.obj (diagonalIntegralSource Y')))
    (b' : D'.T.obj (((DerivedCategory.singleFunctor _ 0).obj
      (diagonalComparisonUnits Y'))⟦(1 : ℤ)⟧) ≅
      ((DerivedCategory.singleFunctor _ 0).obj H')⟦(2 : ℤ)⟧)
    (c' : Abelian.Ext (D'.ordinary.E.obj (diagonalIntegralSource Y')) H' 2)
    (ha' : a'.hom = diagonalDerivedSingleCounit l
      (diagonalScalarExtension l (diagonalSurface Y')) D' (diagonalIntegralSource Y'))
    (hc' : c'.hom = a'.inv ≫ D'.T.map (diagonalIntegralBoundary Y').hom ≫ b'.hom)
    (hfin' : DiagonalTrace.FiniteCartierNormalization l Y' hY' D'.ordinary H' roots' c')
    (L' : DiagonalRlim (DiagonalMod l (diagonalSurface Y')))
    (s₀' : (diagonalCompletedRestriction l (diagonalSurface Y')).obj
        (diagonalCompletedSource l Y') ≅ limit (D'.ordinary.E.obj (diagonalIntegralSource Y')))
    (t₀' : (diagonalCompletedRestriction l (diagonalSurface Y')).obj
        (Scheme.purTwistZlModule (diagonalSurface Y') l) ≅ limit H')
    (hs₀' : ∀ n : ℕ,
      diagonalCompletedGenerator l Y' ≫ (diagonalForget l (diagonalSurface Y')).map
          (s₀'.hom ≫ limit.π (D'.ordinary.E.obj (diagonalIntegralSource Y')) (op n)) =
        (diagonalScalarAdjunction l (diagonalSurface Y')).unit.app
            (diagonalIntegralSource Y') ≫
          (diagonalForget l (diagonalSurface Y')).map
            ((D'.ordinary.π n).app (diagonalIntegralSource Y')))
    (ht₀' : HEq ((diagonalForget l (diagonalSurface Y')).map t₀'.hom)
      (diagonalRootLimitComparison l (diagonalSurface Y') H' roots').inv)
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
        diagonalLimitTargetCone l Y' H' L' t₀' =
      diagonalLimitSourceCone l Y' D'.ordinary L' s₀' ≫ L'.R.map c'.hom := by
  obtain ⟨H, roots, a, b, c, ha, hc, hfin, L, M, s₀, t₀, ⟨hs₀, ht₀, -⟩, hz⟩ := hdelta
  obtain ⟨σ, ρ, hσ, hρ, hext⟩ := diagonalCartierClass_towerPullback l g data.geometry hY hY'
    D D' H roots a b c ha hc hfin H' roots' a' b' c' ha' hc' hfin'
  obtain ⟨T, Mt, hu, hl⟩ := diagonalLimitCones_pullback l g hY hY' D.ordinary D'.ordinary
    H roots H' roots' L L' s₀ s₀' hs₀ hs₀' t₀ t₀' ht₀ ht₀' eP eW eP' eW' s s' hs hs' data
    cs hcs cl hcl σ hσ ρ hρ
  have hz₀ := (comp_map_eq_iff_of_conj (diagonalCompletedUnderlying l (diagonalSurface Y)) L.R δ
    (D.T.map (diagonalIntegralBoundary Y).hom) a b c.hom
    (diagonalLimitSourceCone l Y D.ordinary L s₀) (diagonalLimitTargetCone l Y H L t₀) _ _
    (diagonalSingleLimitComparison_eq l Y D.ordinary L _ s₀ a)
    (diagonalShiftedSingleLimitComparison_eq l Y H L _ t₀ b) hc).mp hz
  exact pullback_arrow_of_cones
    (diagonalRealizationPull l (baseW g)).mapDerivedCategory
    (diagonalCompletedUnderlying l (diagonalSurface Y))
    (diagonalCompletedUnderlying l (diagonalSurface Y'))
    (DiagonalTrace.diagonalRlimPull l (baseW g)).mapDerivedCategory L.R
    (diagonalTowerPull l (baseW g)).mapDerivedCategory L'.R T Mt
    (diagonalRealizationPullSingle l (baseW g) cs) (diagonalRealizationPullShift l (baseW g) cl 2)
    _ _ _ _ _ _ δ c.hom c'.hom hz₀
    (CategoryTheory.Abelian.Ext.mapExactFunctor_naturality_hom _ c c' σ ρ hext) hu hl

attribute [-instance] CategoryTheory.catToReflQuiver in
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
  obtain ⟨H', roots', a', b', c', ha', hc', hfin', L', M', s₀', t₀', ⟨hs₀', ht₀', hcompat'⟩,
    hz'⟩ := hdelta'
  obtain ⟨-, -, -, -, huniq, -⟩ := hcompat'
  exact huniq.unique ((comp_map_eq_iff_of_conj (diagonalCompletedUnderlying l (diagonalSurface Y'))
    L'.R _ (D'.T.map (diagonalIntegralBoundary Y').hom) a' b' c'.hom
    (diagonalLimitSourceCone l Y' D'.ordinary L' s₀') (diagonalLimitTargetCone l Y' H' L' t₀') _ _
    (diagonalSingleLimitComparison_eq l Y' D'.ordinary L' _ s₀' a')
    (diagonalShiftedSingleLimitComparison_eq l Y' H' L' _ t₀' b') hc').mpr
    (diagonalCompletedClass_pullback_cones l g hY hY' D D' δ hdelta H' roots' a' b' c' ha' hc'
      hfin' L' s₀' t₀' hs₀' ht₀' eP eW eP' eW' s s' hs hs' data cs hcs cl hcl)) hz'

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
