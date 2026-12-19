/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedClassPullbackSteps
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackScalars
public import WeilConjectures.AlgebraicGeometry.DiagonalTrace.DiagonalRlimPullbackFormal
public import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedTargetConePullback
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Local.DiagonalLocalChernPullbackData
import all WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Local.DiagonalLocalChernRootPullback
import WeilConjectures.AlgebraicGeometry.DiagonalCoefficients.Completed.DiagonalCompletedSourceConePullback
import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoCommShift

/-! # The derived limit of the diagonal characterization under inverse image

Let `f : X ⟶ S`. Inverse image along `f` commutes with the derived limits of towers of discrete
`ℤ_ℓ`-module sheaves through the mate of the constant/limit adjunctions, which sends the derived
cone map of an ordinary cone to the derived cone map of its inverse image. Consequently the source
and target cones of the limit characterization of a completed diagonal class are compatible with
inverse image as soon as the underlying ordinary cones are.

## Main statements

* `limitCone_pullback_transport`, `shiftedLimitCone_pullback_transport`: transport of a derived
  limit cone along an exact square.
* `exists_diagonalRlimMate`: the derived-limit mate of an exact functor.
* `diagonalLimitCones_pullback`: the source and target cones of the limit characterization are
  compatible with inverse image along `baseW g`.

## Implementation details

The cones are the generic `diagonalSingleLimitCone` and `diagonalShiftedSingleLimitCone`
applied to the completed restrictions, and their compatibilities are instances of generic
lemmas, so that the kernel never unfolds a definition at the concrete categories.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option genSizeOf false
set_option genInjectivity false
set_option synthInstance.maxSize 4096
universe u w a b v
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
open scoped CategoryTheory.Obj CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale.DiagonalCoefficients
open DiagonalTrace

/-- A derived cone along an exact square `v : U ⋙ P ≅ Hf ⋙ V`, with a derived-limit mate `M`
sending derived cone maps of ordinary cones to derived cone maps of their images, is transported
to the derived cone of a compatible ordinary cone. -/
theorem limitCone_pullback_transport
    {A₁ A₂ B₁ B₂ : Type*} [Category A₁] [Category A₂] [Category B₁] [Category B₂]
    [Abelian A₁] [Abelian A₂] [Abelian B₁] [Abelian B₂]
    [HasLimitsOfShape ℕᵒᵖ B₁] [HasLimitsOfShape ℕᵒᵖ B₂]
    [HasDerivedCategory.{w} A₁] [HasDerivedCategory.{w} A₂] [HasDerivedCategory.{w} B₁]
    [HasDerivedCategory.{w} B₂] [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B₁)]
    [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B₂)]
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
        P.mapDerivedCategory.map (diagonalSingleLimitCone U L₁ X₁ K₁ s₁) ≫
        M.app ((DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ B₁) 0).obj K₁) ≫
        L₂.R.map ((((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).mapDerivedCategorySingleFunctor
            0).hom.app K₁ ≫ (DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ B₂) 0).map σ) =
      V.mapDerivedCategory.map ((Hf.mapDerivedCategorySingleFunctor 0).app X₁ ≪≫
          (DerivedCategory.singleFunctor A₂ 0).mapIso cs).hom ≫
        diagonalSingleLimitCone V L₂ X₂ K₂ s₂ := by
  unfold diagonalSingleLimitCone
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

/-- The shifted version of `limitCone_pullback_transport`: the shifted derived cones are
compatible along the exact square, through the shift compatibilities of the comparisons. -/
theorem shiftedLimitCone_pullback_transport
    {A₁ A₂ B₁ B₂ : Type*} [Category A₁] [Category A₂] [Category B₁] [Category B₂]
    [Abelian A₁] [Abelian A₂] [Abelian B₁] [Abelian B₂]
    [HasLimitsOfShape ℕᵒᵖ B₁] [HasLimitsOfShape ℕᵒᵖ B₂]
    [HasDerivedCategory.{w} A₁] [HasDerivedCategory.{w} A₂] [HasDerivedCategory.{w} B₁]
    [HasDerivedCategory.{w} B₂] [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B₁)]
    [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B₂)]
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
    [NatTrans.CommShift M ℤ]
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
    (Functor.mapDerivedCategorySquareIso v).inv.app
        (((DerivedCategory.singleFunctor A₁ 0).obj X₁)⟦(2 : ℤ)⟧) ≫
        P.mapDerivedCategory.map (diagonalShiftedSingleLimitCone U L₁ X₁ K₁ s₁) ≫
        M.app (((DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ B₁) 0).obj K₁)⟦(2 : ℤ)⟧) ≫
        L₂.R.map ((((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).mapDerivedCategory.commShiftIso
            (2 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj K₁) ≫
          (((((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).mapDerivedCategorySingleFunctor
            0).hom.app K₁ ≫ (DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ B₂) 0).map σ)⟦(2 : ℤ)⟧')) =
      V.mapDerivedCategory.map ((Hf.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
          ((DerivedCategory.singleFunctor A₁ 0).obj X₁) ≫
          ((Hf.mapDerivedCategorySingleFunctor 0).app X₁ ≪≫
            (DerivedCategory.singleFunctor A₂ 0).mapIso cs).hom⟦(2 : ℤ)⟧') ≫
        diagonalShiftedSingleLimitCone V L₂ X₂ K₂ s₂ := by
  have : NatTrans.CommShift (Functor.mapDerivedCategorySquareIso v).hom ℤ :=
    Functor.commShift_mapDerivedCategorySquareIso_hom _ _ _ _ _
  exact shift_endpoint Hf.mapDerivedCategory U.mapDerivedCategory V.mapDerivedCategory
    P.mapDerivedCategory L₁.R ((Functor.whiskeringRight ℕᵒᵖ B₁ B₂).obj P).mapDerivedCategory L₂.R
    (Functor.mapDerivedCategorySquareIso v) M _ _ _ _
    (limitCone_pullback_transport U V Hf P v L₁ L₂ M hM cs s₁ s₂ σ hσ) 2

variable (l : ℕ) [Fact l.Prime]

/-- For an exact functor `F` between Grothendieck abelian categories and derived limits `LA`,
`LB`, there is a derived-limit mate of `F`, commuting with the shifts and sending the derived
cone map of an ordinary cone to the derived cone map of its image. -/
theorem exists_diagonalRlimMate {A : Type a} {B : Type b} [Category.{v} A] [Category.{v} B]
    [Abelian A] [Abelian B] [IsGrothendieckAbelian.{v} A] [IsGrothendieckAbelian.{v} B]
    [HasLimitsOfShape ℕᵒᵖ A] [HasLimitsOfShape ℕᵒᵖ B]
    [HasDerivedCategory.{w} A] [HasDerivedCategory.{w} B]
    [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ A)] [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ B)]
    (F : B ⥤ A) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ B A).obj F)]
    [PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ B A).obj F)]
    (LA : DiagonalRlim A) (LB : DiagonalRlim B) :
    ∃ M : LB.R ⋙ F.mapDerivedCategory ⟶
        ((Functor.whiskeringRight ℕᵒᵖ B A).obj F).mapDerivedCategory ⋙ LA.R,
      NatTrans.CommShift M ℤ ∧
      ∀ (K : ℕᵒᵖ ⥤ B) (c : Cone K),
        F.mapDerivedCategory.map (diagonalTraceConeMap LB K c) ≫
            M.app ((DerivedCategory.singleFunctor (ℕᵒᵖ ⥤ B) 0).obj K) ≫
            LA.R.map ((((Functor.whiskeringRight ℕᵒᵖ B A).obj F).mapDerivedCategorySingleFunctor
              0).hom.app K) =
          (F.mapDerivedCategorySingleFunctor 0).hom.app c.pt ≫
            diagonalTraceConeMap LA (((Functor.whiskeringRight ℕᵒᵖ B A).obj F).obj K)
              (F.mapCone c) := by
  let := isGrothendieckAbelian_tower.{a, v, v} A
  let := isGrothendieckAbelian_tower.{b, v, v} B
  obtain ⟨adjA, hcA, -⟩ := limitAdjunctionNormalized_exists A LA
  obtain ⟨adjB, hcB, -⟩ := limitAdjunctionNormalized_exists B LB
  have hA := DiagonalRlim.map_η_comp_counit LA adjA (exists_isKInjective_tower A) hcA
  have hB := DiagonalRlim.map_η_comp_counit LB adjB (exists_isKInjective_tower B) hcB
  exact ⟨_, diagonalRlim_mate_commShift F LA LB adjA adjB
      (DiagonalRlim.counit_commShift LA adjA (exists_isKInjective_tower A) hA)
      (DiagonalRlim.counit_commShift LB adjB (exists_isKInjective_tower B) hB),
    fun K c ↦ diagonalRlim_mate_coneMap F LA LB adjA adjB hA hB K c⟩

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
    (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj
        (E.E.obj (diagonalIntegralSource Y)) ⟶
      E'.E.obj (diagonalIntegralSource Y'))
    (hσ : DiagonalSourceTowerPullback l g data.geometry E E' σ) (n : ℕ) :
    (diagonalCompletedRestrictionPull l (baseW g)).inv.app (diagonalCompletedSource l Y) ≫
        (diagonalRlimPull l (baseW g)).map
          (s₀.hom ≫ limit.π (E.E.obj (diagonalIntegralSource Y)) (op n)) ≫ σ.app (op n) =
      (diagonalCompletedRestriction l (diagonalSurface Y')).map cs.hom ≫ s₀'.hom ≫
        limit.π (E'.E.obj (diagonalIntegralSource Y')) (op n) := by
  -- The invertibility of `l` is not needed for the source cone.
  have _ := hY
  have _ := hY'
  exact diagonalSourceCone_pullback_of_realization l g E E' s₀ s₀' hs₀ hs₀' eP eW eP' eW' s s' hs
    hs' data cs hcs σ hσ n

/-- The inverse image along `baseW g` of the limit cone of the root tower `H` on `W`, read through
the normalized completed Tate-line comparison `cl` and the normalized tower comparison `ρ`, is the
limit cone of the root tower `H'` on `W'`, when the line endpoint of `data` is the integral
comparison `spIntegralComparison`. -/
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
    (hmW : mW = spIntegralComparison (baseW g) l (bottomField l))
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
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj H ⟶ H')
    (hρ : DiagonalRootTowerPullback l (baseW g) H roots H' roots' ρ) (n : ℕ) :
    (diagonalCompletedRestrictionPull l (baseW g)).inv.app
          (Scheme.purTwistZlModule (diagonalSurface Y) l) ≫
        (diagonalRlimPull l (baseW g)).map (t₀.hom ≫ limit.π H (op n)) ≫ ρ.app (op n) =
      (diagonalCompletedRestriction l (diagonalSurface Y')).map cl.hom ≫ t₀'.hom ≫
        limit.π H' (op n) := by
  subst hmW
  have hP : IsUnit (l : Γ(ProjectiveLine Y, ⊤)) := by
    simpa only [map_natCast] using hY.map (ProjectiveLine Y ↘ Y).appTop.hom
  have hP' : IsUnit (l : Γ(ProjectiveLine Y', ⊤)) := by
    simpa only [map_natCast] using hY'.map (ProjectiveLine Y' ↘ Y').appTop.hom
  have hW : IsUnit (l : Γ(diagonalSurface Y, ⊤)) := by
    simpa only [map_natCast] using hP.map
      (pullback.fst (ProjectiveLine Y ↘ Y) (ProjectiveLine Y ↘ Y)).appTop.hom
  have hW' : IsUnit (l : Γ(diagonalSurface Y', ⊤)) := by
    simpa only [map_natCast] using hP'.map
      (pullback.fst (ProjectiveLine Y' ↘ Y') (ProjectiveLine Y' ↘ Y')).appTop.hom
  exact diagonalTargetCone_pullback_of_normalized l (baseW g) H roots H' roots' t₀ t₀' ht₀ ht₀'
    cl (completedLine_normalization_of_pullEndpoint l (baseW g) hW' hW eW' eW
      data.endpoints.lineW cl hcl) ρ hρ n

/-- The derived limit commutes with inverse image along `baseW g`, compatibly with the source and
target cones of the limit characterizations of the presentations `d`, `d'`: for normalized
completed comparisons `cs`, `cl` and normalized tower comparisons `σ`, `ρ`, the inverse image of
each cone on `W` is the corresponding cone on `W'`. -/
theorem diagonalLimitCones_pullback
    (hY : IsUnit (l : Γ(Y, ⊤))) (hY' : IsUnit (l : Γ(Y', ⊤)))
    (D : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y)))
    (D' : DiagonalDerivedReduction l (diagonalScalarExtension l (diagonalSurface Y')))
    (d : ClassLimitPresentation l Y hY D) (d' : ClassLimitPresentation l Y' hY' D')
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
        eW'.F.map cl.hom ≫ eW'.lineIso.hom)
    (σ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj
        (D.ordinary.E.obj (diagonalIntegralSource Y)) ⟶
      D'.ordinary.E.obj (diagonalIntegralSource Y'))
    (hσ : DiagonalSourceTowerPullback l g data.geometry D.ordinary D'.ordinary σ)
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ _ _).obj (diagonalRlimPull l (baseW g))).obj d.H ⟶
      d'.H)
    (hρ : DiagonalRootTowerPullback l (baseW g) d.H d.roots d'.H d'.roots ρ) :
    ∃ M : d.L.R ⋙ (diagonalRlimPull l (baseW g)).mapDerivedCategory ⟶
        ((Functor.whiskeringRight ℕᵒᵖ _ _).obj
          (diagonalRlimPull l (baseW g))).mapDerivedCategory ⋙ d'.L.R,
      (Functor.mapDerivedCategorySquareIso (diagonalCompletedRestrictionPull l (baseW g))).inv.app
          ((DerivedCategory.singleFunctor _ 0).obj (diagonalCompletedSource l Y)) ≫
          (diagonalRlimPull l (baseW g)).mapDerivedCategory.map
            (diagonalSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y)) d.L
              (diagonalCompletedSource l Y) _ d.s₀) ≫
          M.app ((DerivedCategory.singleFunctor _ 0).obj
            (D.ordinary.E.obj (diagonalIntegralSource Y))) ≫
          d'.L.R.map (((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
            (diagonalRlimPull l (baseW g))).mapDerivedCategorySingleFunctor
            0).hom.app (D.ordinary.E.obj (diagonalIntegralSource Y))) ≫
              (DerivedCategory.singleFunctor _ 0).map σ) =
        (diagonalCompletedRestriction l (diagonalSurface Y')).mapDerivedCategory.map
            (((diagonalRealizationPull l (baseW g)).mapDerivedCategorySingleFunctor 0).app
              (diagonalCompletedSource l Y) ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso cs).hom ≫
          diagonalSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y')) d'.L
            (diagonalCompletedSource l Y') _ d'.s₀ ∧
      (Functor.mapDerivedCategorySquareIso (diagonalCompletedRestrictionPull l (baseW g))).inv.app
          (((DerivedCategory.singleFunctor _ 0).obj
            (Scheme.purTwistZlModule (diagonalSurface Y) l))⟦(2 : ℤ)⟧) ≫
          (diagonalRlimPull l (baseW g)).mapDerivedCategory.map
            (diagonalShiftedSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y))
              d.L (Scheme.purTwistZlModule (diagonalSurface Y) l) d.H d.t₀) ≫
          M.app (((DerivedCategory.singleFunctor _ 0).obj d.H)⟦(2 : ℤ)⟧) ≫
          d'.L.R.map ((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
            (diagonalRlimPull l (baseW g))).mapDerivedCategory.commShiftIso
              (2 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj d.H) ≫
            (((((Functor.whiskeringRight ℕᵒᵖ _ _).obj
              (diagonalRlimPull l (baseW g))).mapDerivedCategorySingleFunctor 0).hom.app
              d.H ≫ (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧')) =
        (diagonalCompletedRestriction l (diagonalSurface Y')).mapDerivedCategory.map
            (((diagonalRealizationPull l (baseW g)).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
              ((DerivedCategory.singleFunctor _ 0).obj
                (Scheme.purTwistZlModule (diagonalSurface Y) l)) ≫
            (((diagonalRealizationPull l (baseW g)).mapDerivedCategorySingleFunctor 0).app
              (Scheme.purTwistZlModule (diagonalSurface Y) l) ≪≫
                (DerivedCategory.singleFunctor _ 0).mapIso cl).hom⟦(2 : ℤ)⟧') ≫
          diagonalShiftedSingleLimitCone (diagonalCompletedRestriction l (diagonalSurface Y'))
            d'.L (Scheme.purTwistZlModule (diagonalSurface Y') l) d'.H d'.t₀ := by
  obtain ⟨Mt, hMs, hMc⟩ := exists_diagonalRlimMate (diagonalRlimPull l (baseW g)) d'.L d.L
  exact ⟨Mt,
    limitCone_pullback_transport (diagonalCompletedRestriction l (diagonalSurface Y))
      (diagonalCompletedRestriction l (diagonalSurface Y'))
      (diagonalRealizationPull l (baseW g)) (diagonalRlimPull l (baseW g))
      (diagonalCompletedRestrictionPull l (baseW g)) d.L d'.L Mt hMc cs d.s₀ d'.s₀ σ
      (diagonalSourceCone_pullback l g hY hY' D.ordinary D'.ordinary d.s₀ d'.s₀
        d.source_normalization d'.source_normalization eP eW eP' eW' s s' hs hs' data cs hcs
        σ hσ),
    shiftedLimitCone_pullback_transport (diagonalCompletedRestriction l (diagonalSurface Y))
      (diagonalCompletedRestriction l (diagonalSurface Y'))
      (diagonalRealizationPull l (baseW g)) (diagonalRlimPull l (baseW g))
      (diagonalCompletedRestrictionPull l (baseW g)) d.L d'.L Mt hMc cl d.t₀ d'.t₀ ρ
      (diagonalTargetCone_pullback l g hY hY' d.H d.roots d'.H d'.roots d.t₀ d'.t₀
        d.target_normalization d'.target_normalization eW eW' hmW data cl hcl ρ hρ)⟩

end Cones

end AlgebraicGeometry.ProEtale.DiagonalCoefficients
