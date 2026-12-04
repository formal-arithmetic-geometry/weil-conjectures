/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackSteps
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackScalars
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackFormal
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Local.DiagonalLocalChernPullbackData
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Local.DiagonalLocalChernRootPullback

/-! # The derived limit of the diagonal characterization under inverse image

Let `f : X ⟶ S`. Inverse image along `f` commutes with the derived limits of towers of discrete
`ℤ_ℓ`-module sheaves through the mate of the constant/limit adjunctions, which sends the derived
cone map of an ordinary cone to the derived cone map of its inverse image. Consequently the source
and target cones of the limit characterization of a completed diagonal class are compatible with
inverse image as soon as the underlying ordinary cones are.

## Main statements

* `exists_diagonalRlimPullbackMate`: the derived-limit pullback mate.
* `limitCone_pullback_transport`: transport of a derived limit cone along an exact square.
* `diagonalLimitCones_pullback`: the source and target cones of the limit characterization are
  compatible with inverse image along `baseW g`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients
open DiagonalTrace

-- Hom types are elaborated through `CategoryStruct.toQuiver`, as in the generic lemmas used.
attribute [-instance] CategoryTheory.catToReflQuiver

/-- A derived cone map along an exact square `v : U ⋙ P ≅ Hf ⋙ V`, with a derived-limit mate
`M` sending derived cone maps of ordinary cones to derived cone maps of their images, is
transported to the derived cone map of a compatible ordinary cone. -/
theorem limitCone_pullback_transport
    {A₁ A₂ B₁ B₂ : Type*} [Category A₁] [Category A₂] [Category B₁] [Category B₂]
    [Abelian A₁] [Abelian A₂] [Abelian B₁] [Abelian B₂]
    [HasLimitsOfShape ℕᵒᵖ B₁] [HasLimitsOfShape ℕᵒᵖ B₂]
    [HasDerivedCategory A₁] [HasDerivedCategory A₂] [HasDerivedCategory B₁]
    [HasDerivedCategory B₂] [HasDerivedCategory (ℕᵒᵖ ⥤ B₁)] [HasDerivedCategory (ℕᵒᵖ ⥤ B₂)]
    (U : A₁ ⥤ B₁) (V : A₂ ⥤ B₂) (Hf : A₁ ⥤ A₂) (P : B₁ ⥤ B₂)
    [U.Additive] [V.Additive] [Hf.Additive] [P.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [PreservesFiniteLimits Hf] [PreservesFiniteColimits Hf]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P)]
    [PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P)]
    (v : U ⋙ P ≅ Hf ⋙ V) (L₁ : DiagonalRlim B₁) (L₂ : DiagonalRlim B₂)
    (M : L₁.R ⋙ P.mapDerivedCategory ⟶
      ((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).mapDerivedCategory ⋙ L₂.R)
    (hM : ∀ (K : ℕᵒᵖ ⥤ B₁) (c : Cone K),
      P.mapDerivedCategory.map (diagonalTraceConeMap L₁ K c) ≫
          M.app ((DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ B₁) 0).obj K) ≫
          L₂.R.map ((((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).mapDerivedCategorySingleFunctor
            0).hom.app K) =
        (P.mapDerivedCategorySingleFunctor 0).hom.app c.pt ≫
          diagonalTraceConeMap L₂ (((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).obj K)
            (P.mapCone c))
    {X₁ : A₁} {X₂ : A₂} (cs : Hf.obj X₁ ≅ X₂) {K₁ : ℕᵒᵖ ⥤ B₁} {K₂ : ℕᵒᵖ ⥤ B₂}
    (s₁ : U.obj X₁ ≅ limit K₁) (s₂ : V.obj X₂ ≅ limit K₂)
    (σ : ((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).obj K₁ ⟶ K₂)
    (hσ : ∀ n : ℕ, v.inv.app X₁ ≫ P.map (s₁.hom ≫ limit.π K₁ (op n)) ≫ σ.app (op n) =
      V.map cs.hom ≫ s₂.hom ≫ limit.π K₂ (op n)) :
    (Functor.mapDerivedCategorySquareIso v).inv.app ((DerivedCategory.singleFunctor A₁ 0).obj X₁) ≫
        P.mapDerivedCategory.map ((U.mapDerivedCategorySingleFunctor 0).hom.app X₁ ≫
          (DerivedCategory.singleFunctor B₁ 0).map s₁.hom ≫ diagonalOrdinaryRlim L₁ K₁) ≫
        M.app ((DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ B₁) 0).obj K₁) ≫
        L₂.R.map ((((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).mapDerivedCategorySingleFunctor
            0).hom.app K₁ ≫ (DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ B₂) 0).map σ) =
      V.mapDerivedCategory.map ((Hf.mapDerivedCategorySingleFunctor 0).app X₁ ≪≫
          (DerivedCategory.singleFunctor A₂ 0).mapIso cs).hom ≫
        (V.mapDerivedCategorySingleFunctor 0).hom.app X₂ ≫
        (DerivedCategory.singleFunctor B₂ 0).map s₂.hom ≫ diagonalOrdinaryRlim L₂ K₂ := by
  let c₁ := (limit.cone K₁).extend s₁.hom
  let c₂ := (limit.cone K₂).extend s₂.hom
  have hc₁ : (DerivedCategory.singleFunctor B₁ 0).map s₁.hom ≫ diagonalOrdinaryRlim L₁ K₁ =
      diagonalTraceConeMap L₁ K₁ c₁ := by
    unfold diagonalTraceConeMap
    congr 2
    apply limit.hom_ext
    intro n
    simp [c₁]
  have hc₂ : (DerivedCategory.singleFunctor B₂ 0).map s₂.hom ≫ diagonalOrdinaryRlim L₂ K₂ =
      diagonalTraceConeMap L₂ K₂ c₂ := by
    unfold diagonalTraceConeMap
    congr 2
    apply limit.hom_ext
    intro n
    simp [c₂]
  have hnat : diagonalTraceConeMap L₂ (((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).obj K₁)
        (P.mapCone c₁) ≫ L₂.R.map ((DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ B₂) 0).map σ) =
      (DerivedCategory.singleFunctor B₂ 0).map (v.hom.app X₁ ≫ V.map cs.hom) ≫
        diagonalTraceConeMap L₂ K₂ c₂ :=
    (traceCone_naturality L₂ (P.mapCone c₁) c₂ (v.hom.app X₁ ≫ V.map cs.hom) σ (by
      ext n
      obtain ⟨n⟩ := n
      have h := congrArg (fun k ↦ v.hom.app X₁ ≫ k) (hσ n)
      simp only [Iso.hom_inv_id_app_assoc] at h
      simpa [c₁, c₂] using h)).symm
  have hsq := exactSquare_single U P Hf V v X₁
  have hV := (V.mapDerivedCategorySingleFunctor 0).hom.naturality cs.hom
  simp only [Functor.comp_map] at hV
  rw [hc₁, hc₂]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% (hM K₁ c₁), hnat]
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hV]
  erw [← reassoc_of% hsq]
  rw [Iso.inv_hom_id_app_assoc]

variable (l : ℕ) [Fact l.Prime]

/-- The derived-limit pullback mate along `f`, the mate of the constant-tower interchange along
normalized derived constant/limit adjunctions, commutes with the shifts and sends the derived cone
map of an ordinary cone to the derived cone map of its inverse image. -/
theorem exists_diagonalRlimPullbackMate {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S]
    (LS : DiagonalRlim (DiagonalMod l S)) (LX : DiagonalRlim (DiagonalMod l X)) :
    ∃ M : LS.R ⋙ (diagonalRlimPull l f).mapDerivedCategory ⟶
        (diagonalTowerPull l f).mapDerivedCategory ⋙ LX.R,
      NatTrans.CommShift M ℤ ∧
      ∀ (K : ℕᵒᵖ ⥤ DiagonalMod l S) (c : Cone K),
        (diagonalRlimPull l f).mapDerivedCategory.map (diagonalTraceConeMap LS K c) ≫
            M.app ((DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ DiagonalMod l S) 0).obj K) ≫
            LX.R.map (((diagonalTowerPull l f).mapDerivedCategorySingleFunctor 0).hom.app K) =
          ((diagonalRlimPull l f).mapDerivedCategorySingleFunctor 0).hom.app c.pt ≫
            diagonalTraceConeMap LX ((diagonalTowerPull l f).obj K)
              ((diagonalRlimPull l f).mapCone c) := by
  let : IsGrothendieckAbelian.{u + 1} (ℕᵒᵖ ⥤ DiagonalMod l S) :=
    tower_grothendieck (DiagonalMod l S)
  let : IsGrothendieckAbelian.{u + 1} (ℕᵒᵖ ⥤ DiagonalMod l X) :=
    tower_grothendieck (DiagonalMod l X)
  obtain ⟨adjS, hcS, -⟩ := limitAdjunctionNormalized_exists (DiagonalMod l S) LS
  obtain ⟨adjX, hcX, -⟩ := limitAdjunctionNormalized_exists (DiagonalMod l X) LX
  have hS := diagonalRlim_counitFac l S LS adjS hcS
  have hX := diagonalRlim_counitFac l X LX adjX hcX
  exact ⟨_, diagonalRlim_mate_commShift (diagonalRlimPull l f) LX LS adjX adjS
      (diagonalRlim_counit_commShift l X LX adjX hX)
      (diagonalRlim_counit_commShift l S LS adjS hS),
    fun K c ↦ diagonalRlim_mate_coneMap (diagonalRlimPull l f) LX LS adjX adjS hX hS K c⟩

/-- The canonical comparison of the restriction of completed modules to the discrete scalars
with inverse image along `f`: the inverse-image mate of the section-preserving comparison of
completed direct image with restriction. -/
def diagonalCompletedRestrictionPull {X S : Scheme.{u}} (f : X ⟶ S)
    [DiagonalTraceLocalizations l X] [DiagonalTraceLocalizations l S] :
    diagonalCompletedRestriction l S ⋙ diagonalRlimPull l f ≅
      diagonalRealizationPull l f ⋙ diagonalCompletedRestriction l X :=
  have := diagonalCompletedScalarMate_isIso l f _
    (diagonalCompletedScalarPush_exists l f).choose_spec
  asIso ((mateEquiv (Scheme.proEtaleRingModuleAdjunction f
      (Scheme.purTwistZlCompletion S l) (Scheme.purTwistZlCompletion X l)
      (asIso (diagonalCompletedCoefficientMap l f)))
    (upperStarLowerStarAdjunction (ModuleCat.{u + 1} (ULift.{u + 1} ℤ_[l])) f)).symm
    (TwoSquare.mk _ _ _ _ (diagonalCompletedScalarPush_exists l f).choose.hom))

section Cones

variable {Y Y' : Scheme.{u}} (g : Y' ⟶ Y)
  [DiagonalTraceLocalizations l (diagonalSurface Y)]
  [DiagonalTraceLocalizations l (diagonalSurface Y')]

/-- The inverse image along `baseW g` of the limit cone of the reduced integral sources on `W`,
read through the normalized completed source comparison `cs` and the normalized tower
comparison `σ`, is the limit cone of the reduced integral sources on `W'`. -/
theorem diagonalSourceCone_pullback
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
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
    (σ : (diagonalTowerPull l (baseW g)).obj (E.E.obj (diagonalIntegralSource Y)) ⟶
      E'.E.obj (diagonalIntegralSource Y'))
    (hσ : DiagonalSourceTowerPullback l g data.geometry E E' σ) (n : ℕ) :
    (diagonalCompletedRestrictionPull l (baseW g)).inv.app (diagonalCompletedSource l Y) ≫
        (diagonalRlimPull l (baseW g)).map
          (s₀.hom ≫ limit.π (E.E.obj (diagonalIntegralSource Y)) (op n)) ≫ σ.app (op n) =
      (diagonalCompletedRestriction l (diagonalSurface Y')).map cs.hom ≫ s₀'.hom ≫
        limit.π (E'.E.obj (diagonalIntegralSource Y')) (op n) := by
  sorry

/-- The inverse image along `baseW g` of the limit cone of the root tower `H` on `W`, read through
the normalized completed Tate-line comparison `cl` and the normalized tower comparison `ρ`, is the
limit cone of the root tower `H'` on `W'`. -/
theorem diagonalTargetCone_pullback
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (H : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y))
    (roots : H ⋙ diagonalForget l (diagonalSurface Y) ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y) l (Fact.out : l.Prime))
    (H' : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y'))
    (roots' : H' ⋙ diagonalForget l (diagonalSurface Y') ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y') l (Fact.out : l.Prime))
    (t₀ : (diagonalCompletedRestriction l (diagonalSurface Y)).obj
        (Scheme.purTwistZlModule (diagonalSurface Y) l) ≅ limit H)
    (t₀' : (diagonalCompletedRestriction l (diagonalSurface Y')).obj
        (Scheme.purTwistZlModule (diagonalSurface Y') l) ≅ limit H')
    (ht₀ : HEq ((diagonalForget l (diagonalSurface Y)).map t₀.hom)
      (diagonalRootLimitComparison l (diagonalSurface Y) H roots).inv)
    (ht₀' : HEq ((diagonalForget l (diagonalSurface Y')).map t₀'.hom)
      (diagonalRootLimitComparison l (diagonalSurface Y') H' roots').inv)
    (eW : CompletedRealization l (diagonalSurface Y))
    (eW' : CompletedRealization l (diagonalSurface Y'))
    {mP : (upperStar Ab.{u + 1} (baseP g)).obj (zlLine l (ProjectiveLine Y)).X ⟶
      (zlLine l (ProjectiveLine Y')).X}
    {mW : (upperStar Ab.{u + 1} (baseW g)).obj (zlLine l (diagonalSurface Y)).X ⟶
      (zlLine l (diagonalSurface Y')).X}
    (data : SourcePullback (Profinite.continuousMapRingObj.{u} ℤ_[l]) g (zlLine l) mP mW)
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
        eW'.F.map cl.hom ≫ eW'.lineIso.hom)
    (ρ : (diagonalTowerPull l (baseW g)).obj H ⟶ H')
    (hρ : DiagonalRootTowerPullback l (baseW g) H roots H' roots' ρ) (n : ℕ) :
    (diagonalCompletedRestrictionPull l (baseW g)).inv.app
          (Scheme.purTwistZlModule (diagonalSurface Y) l) ≫
        (diagonalRlimPull l (baseW g)).map (t₀.hom ≫ limit.π H (op n)) ≫ ρ.app (op n) =
      (diagonalCompletedRestriction l (diagonalSurface Y')).map cl.hom ≫ t₀'.hom ≫
        limit.π H' (op n) := by
  sorry

/-- The source cone of the limit characterization on `W` is carried by inverse image along
`baseW g`, through a derived-limit mate `Mt` transporting derived cone maps, to the source cone
on `W'`. -/
theorem diagonalLimitSourceCone_pullback
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (E : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y)))
    (E' : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y')))
    (L : DiagonalRlim (DiagonalMod l (diagonalSurface Y)))
    (L' : DiagonalRlim (DiagonalMod l (diagonalSurface Y')))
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
    (σ : (diagonalTowerPull l (baseW g)).obj (E.E.obj (diagonalIntegralSource Y)) ⟶
      E'.E.obj (diagonalIntegralSource Y'))
    (hσ : DiagonalSourceTowerPullback l g data.geometry E E' σ)
    (Mt : L.R ⋙ (diagonalRlimPull l (baseW g)).mapDerivedCategory ⟶
      (diagonalTowerPull l (baseW g)).mapDerivedCategory ⋙ L'.R)
    (hMc : ∀ (K : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y)) (c : Cone K),
      (diagonalRlimPull l (baseW g)).mapDerivedCategory.map (diagonalTraceConeMap L K c) ≫
          Mt.app ((DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y)) 0).obj
            K) ≫
          L'.R.map (((diagonalTowerPull l (baseW g)).mapDerivedCategorySingleFunctor 0).hom.app K) =
        ((diagonalRlimPull l (baseW g)).mapDerivedCategorySingleFunctor 0).hom.app c.pt ≫
          diagonalTraceConeMap L' ((diagonalTowerPull l (baseW g)).obj K)
            ((diagonalRlimPull l (baseW g)).mapCone c)) :
    (Functor.mapDerivedCategorySquareIso (diagonalCompletedRestrictionPull l (baseW g))).inv.app
        (diagonalCompletedDomain l Y) ≫
          (diagonalRlimPull l (baseW g)).mapDerivedCategory.map
            (diagonalLimitSourceCone l Y E L s₀) ≫
          Mt.app ((DerivedCategory.singleFunctor _ 0).obj
            (E.E.obj (diagonalIntegralSource Y))) ≫
          L'.R.map ((((diagonalTowerPull l (baseW g)).mapDerivedCategorySingleFunctor
            0).hom.app (E.E.obj (diagonalIntegralSource Y))) ≫
              (DerivedCategory.singleFunctor _ 0).map σ) =
        (diagonalCompletedUnderlying l (diagonalSurface Y')).map
            (diagonalRealizationPullSingle l (baseW g) cs).hom ≫
          diagonalLimitSourceCone l Y' E' L' s₀' :=
  limitCone_pullback_transport (diagonalCompletedRestriction l (diagonalSurface Y))
    (diagonalCompletedRestriction l (diagonalSurface Y')) (diagonalRealizationPull l (baseW g))
    (diagonalRlimPull l (baseW g)) (diagonalCompletedRestrictionPull l (baseW g)) L L' Mt hMc
    cs s₀ s₀' σ (diagonalSourceCone_pullback l g hY hY' E E' s₀ s₀' hs₀ hs₀' eP eW eP' eW'
      s s' hs hs' data cs hcs σ hσ)

/-- The target cone of the limit characterization on `W` is carried by inverse image along
`baseW g`, through a derived-limit mate `Mt` transporting derived cone maps and commuting with
the shifts, to the target cone on `W'`. -/
theorem diagonalLimitTargetCone_pullback
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (H : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y))
    (roots : H ⋙ diagonalForget l (diagonalSurface Y) ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y) l (Fact.out : l.Prime))
    (H' : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y'))
    (roots' : H' ⋙ diagonalForget l (diagonalSurface Y') ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y') l (Fact.out : l.Prime))
    (L : DiagonalRlim (DiagonalMod l (diagonalSurface Y)))
    (L' : DiagonalRlim (DiagonalMod l (diagonalSurface Y')))
    (t₀ : (diagonalCompletedRestriction l (diagonalSurface Y)).obj
        (Scheme.purTwistZlModule (diagonalSurface Y) l) ≅ limit H)
    (t₀' : (diagonalCompletedRestriction l (diagonalSurface Y')).obj
        (Scheme.purTwistZlModule (diagonalSurface Y') l) ≅ limit H')
    (ht₀ : HEq ((diagonalForget l (diagonalSurface Y)).map t₀.hom)
      (diagonalRootLimitComparison l (diagonalSurface Y) H roots).inv)
    (ht₀' : HEq ((diagonalForget l (diagonalSurface Y')).map t₀'.hom)
      (diagonalRootLimitComparison l (diagonalSurface Y') H' roots').inv)
    (eW : CompletedRealization l (diagonalSurface Y))
    (eW' : CompletedRealization l (diagonalSurface Y'))
    {mP : (upperStar Ab.{u + 1} (baseP g)).obj (zlLine l (ProjectiveLine Y)).X ⟶
      (zlLine l (ProjectiveLine Y')).X}
    {mW : (upperStar Ab.{u + 1} (baseW g)).obj (zlLine l (diagonalSurface Y)).X ⟶
      (zlLine l (diagonalSurface Y')).X}
    (data : SourcePullback (Profinite.continuousMapRingObj.{u} ℤ_[l]) g (zlLine l) mP mW)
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
        eW'.F.map cl.hom ≫ eW'.lineIso.hom)
    (ρ : (diagonalTowerPull l (baseW g)).obj H ⟶ H')
    (hρ : DiagonalRootTowerPullback l (baseW g) H roots H' roots' ρ)
    (Mt : L.R ⋙ (diagonalRlimPull l (baseW g)).mapDerivedCategory ⟶
      (diagonalTowerPull l (baseW g)).mapDerivedCategory ⋙ L'.R)
    (hMc : ∀ (K : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y)) (c : Cone K),
      (diagonalRlimPull l (baseW g)).mapDerivedCategory.map (diagonalTraceConeMap L K c) ≫
          Mt.app ((DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y)) 0).obj
            K) ≫
          L'.R.map (((diagonalTowerPull l (baseW g)).mapDerivedCategorySingleFunctor 0).hom.app K) =
        ((diagonalRlimPull l (baseW g)).mapDerivedCategorySingleFunctor 0).hom.app c.pt ≫
          diagonalTraceConeMap L' ((diagonalTowerPull l (baseW g)).obj K)
            ((diagonalRlimPull l (baseW g)).mapCone c))
    [NatTrans.CommShift Mt ℤ] :
    (Functor.mapDerivedCategorySquareIso (diagonalCompletedRestrictionPull l (baseW g))).inv.app
        (diagonalCompletedCodomain l Y) ≫
          (diagonalRlimPull l (baseW g)).mapDerivedCategory.map
            (diagonalLimitTargetCone l Y H L t₀) ≫
          Mt.app (((DerivedCategory.singleFunctor _ 0).obj H)⟦(2 : ℤ)⟧) ≫
          L'.R.map (((diagonalTowerPull l (baseW g)).mapDerivedCategory.commShiftIso
              (2 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj H) ≫
            ((((diagonalTowerPull l (baseW g)).mapDerivedCategorySingleFunctor 0).hom.app
              H ≫ (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧')) =
        (diagonalCompletedUnderlying l (diagonalSurface Y')).map
            (diagonalRealizationPullShift l (baseW g) cl 2).hom ≫
          diagonalLimitTargetCone l Y' H' L' t₀' := by
  have : NatTrans.CommShift
      (Functor.mapDerivedCategorySquareIso (diagonalCompletedRestrictionPull l (baseW g))).hom ℤ :=
    exactSquare_commShift _ _ _ _ _
  exact shift_endpoint (diagonalRealizationPull l (baseW g)).mapDerivedCategory
    (diagonalCompletedUnderlying l (diagonalSurface Y))
    (diagonalCompletedUnderlying l (diagonalSurface Y'))
    (diagonalRlimPull l (baseW g)).mapDerivedCategory L.R
    (diagonalTowerPull l (baseW g)).mapDerivedCategory L'.R
    (Functor.mapDerivedCategorySquareIso (diagonalCompletedRestrictionPull l (baseW g))) Mt
    _ _ _ _ (limitCone_pullback_transport (diagonalCompletedRestriction l (diagonalSurface Y))
      (diagonalCompletedRestriction l (diagonalSurface Y'))
      (diagonalRealizationPull l (baseW g)) (diagonalRlimPull l (baseW g))
      (diagonalCompletedRestrictionPull l (baseW g)) L L' Mt hMc cl t₀ t₀' ρ
      (diagonalTargetCone_pullback l g hY hY' H roots H' roots' t₀ t₀' ht₀ ht₀' eW eW' data
        cl hcl ρ hρ)) 2

/-- The derived limit commutes with inverse image along `baseW g`, compatibly with the source and
target cones of the limit characterization: for the normalized completed comparisons `cs`, `cl`
and the normalized tower comparisons `σ`, `ρ`, the inverse image of each cone on `W` is the
corresponding cone on `W'`. -/
theorem diagonalLimitCones_pullback
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (E : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y)))
    (E' : DiagonalReductionPresentation l (diagonalScalarExtension l (diagonalSurface Y')))
    (H : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y))
    (roots : H ⋙ diagonalForget l (diagonalSurface Y) ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y) l (Fact.out : l.Prime))
    (H' : ℕᵒᵖ ⥤ DiagonalMod l (diagonalSurface Y'))
    (roots' : H' ⋙ diagonalForget l (diagonalSurface Y') ≅
      Scheme.proEtaleRootsOfUnityTower (diagonalSurface Y') l (Fact.out : l.Prime))
    (L : DiagonalRlim (DiagonalMod l (diagonalSurface Y)))
    (L' : DiagonalRlim (DiagonalMod l (diagonalSurface Y')))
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
    (t₀ : (diagonalCompletedRestriction l (diagonalSurface Y)).obj
        (Scheme.purTwistZlModule (diagonalSurface Y) l) ≅ limit H)
    (t₀' : (diagonalCompletedRestriction l (diagonalSurface Y')).obj
        (Scheme.purTwistZlModule (diagonalSurface Y') l) ≅ limit H')
    (ht₀ : HEq ((diagonalForget l (diagonalSurface Y)).map t₀.hom)
      (diagonalRootLimitComparison l (diagonalSurface Y) H roots).inv)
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
        eW'.F.map cl.hom ≫ eW'.lineIso.hom)
    (σ : (diagonalTowerPull l (baseW g)).obj (E.E.obj (diagonalIntegralSource Y)) ⟶
      E'.E.obj (diagonalIntegralSource Y'))
    (hσ : DiagonalSourceTowerPullback l g data.geometry E E' σ)
    (ρ : (diagonalTowerPull l (baseW g)).obj H ⟶ H')
    (hρ : DiagonalRootTowerPullback l (baseW g) H roots H' roots' ρ) :
    ∃ (T : diagonalCompletedUnderlying l (diagonalSurface Y) ⋙
          (diagonalRlimPull l (baseW g)).mapDerivedCategory ≅
        (diagonalRealizationPull l (baseW g)).mapDerivedCategory ⋙
          diagonalCompletedUnderlying l (diagonalSurface Y'))
      (M : L.R ⋙ (diagonalRlimPull l (baseW g)).mapDerivedCategory ⟶
        (diagonalTowerPull l (baseW g)).mapDerivedCategory ⋙ L'.R),
      T.inv.app (diagonalCompletedDomain l Y) ≫
          (diagonalRlimPull l (baseW g)).mapDerivedCategory.map
            (diagonalLimitSourceCone l Y E L s₀) ≫
          M.app ((DerivedCategory.singleFunctor _ 0).obj
            (E.E.obj (diagonalIntegralSource Y))) ≫
          L'.R.map ((((diagonalTowerPull l (baseW g)).mapDerivedCategorySingleFunctor
            0).hom.app (E.E.obj (diagonalIntegralSource Y))) ≫
              (DerivedCategory.singleFunctor _ 0).map σ) =
        (diagonalCompletedUnderlying l (diagonalSurface Y')).map
            (diagonalRealizationPullSingle l (baseW g) cs).hom ≫
          diagonalLimitSourceCone l Y' E' L' s₀' ∧
      T.inv.app (diagonalCompletedCodomain l Y) ≫
          (diagonalRlimPull l (baseW g)).mapDerivedCategory.map
            (diagonalLimitTargetCone l Y H L t₀) ≫
          M.app (((DerivedCategory.singleFunctor _ 0).obj H)⟦(2 : ℤ)⟧) ≫
          L'.R.map (((diagonalTowerPull l (baseW g)).mapDerivedCategory.commShiftIso
              (2 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj H) ≫
            ((((diagonalTowerPull l (baseW g)).mapDerivedCategorySingleFunctor 0).hom.app
              H ≫ (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧')) =
        (diagonalCompletedUnderlying l (diagonalSurface Y')).map
            (diagonalRealizationPullShift l (baseW g) cl 2).hom ≫
          diagonalLimitTargetCone l Y' H' L' t₀' := by
  obtain ⟨Mt, hMs, hMc⟩ := exists_diagonalRlimPullbackMate l (baseW g) L L'
  exact ⟨Functor.mapDerivedCategorySquareIso (diagonalCompletedRestrictionPull l (baseW g)), Mt,
    diagonalLimitSourceCone_pullback l g hY hY' E E' L L' s₀ s₀' hs₀ hs₀' eP eW eP' eW' s s' hs
      hs' data cs hcs σ hσ Mt hMc,
    diagonalLimitTargetCone_pullback l g hY hY' H roots H' roots' L L' t₀ t₀' ht₀ ht₀' eW eW' data
      cl hcl ρ hρ Mt hMc⟩

end Cones

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
