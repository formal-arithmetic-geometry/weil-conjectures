/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.InvertibleExponent
public import WeilConjectures.EtaleCohomology.PoincareDuality.CompactSupportPerfect
public import WeilConjectures.SixFunctors.Etale.Derived.Stability.DirectImage
public import WeilConjectures.TraceFormula.CoefficientMorphismPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.DegreeOne
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativeFrobenius

/-!
# The trace formula with finite coefficients along a morphism of models

Let `f : X ⟶ Y` be the base change of a morphism `f₀ : X₀ ⟶ Y₀` of models over a finite field,
commuting with the model Frobenii. If the trace formula in degree one holds on `Y` and on the fibres
of `f` over the rational points of `Y` fixed by `Φ_Y`, it holds on `X`
(`AlgebraicGeometry.Etale.traceFormulaHolds_of_fibres`).

## Implementation details

The pushforward `ψ' = Rf_! ψ ∘ θ_f` of a correspondence `ψ` on `K`
(`AlgebraicGeometry.Etale.lowerShriekFrobeniusCorrespondence`) has the same operator on
compactly supported cohomology as `ψ`, and compact-support base change identifies its stalk map
at a fixed point `y` with the operator of the restriction of `ψ` to the fibre `X ×_Y y`
(`AlgebraicGeometry.Etale.trace_frobeniusStalkMap_lowerShriekFrobeniusCorrespondence`). The fixed
points of `Φ_X` are the disjoint union over the fixed points `y` of `Φ_Y` of the fixed points of
the restriction of `Φ_X` to the fibres (`ProEtale.CondensedRing.fixedPointCompFibreEquiv`).

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme ProEtale.CondensedRing

open ProEtale (iterateHom iterateHom_one)

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {X Y : Over (Spec (.of Ω))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

attribute [local instance] DerivedCategory.braidedCategory' HasCompactification.of_over

omit [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] in
/-- Conjugating an endomorphism `f` of `F A` by `F e⁻¹` for an isomorphism `e : A ≅ B` and
transporting back along `F e⁻¹` recovers `f`. -/
lemma map_inv_comp_comp_map_hom_comp_mapIso_symm_hom {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) {A B : C} (e : A ≅ B) {f g : F.obj A ⟶ F.obj A} (h : f = g) :
    (F.map e.inv ≫ f ≫ F.map e.hom) ≫ (F.mapIso e.symm).hom = (F.mapIso e.symm).hom ≫ g := by
  subst h
  simp

omit [LocallyOfFiniteType Y.hom] in
/-- **The trace of the stalk map of the pushforward at a fixed point**: for `y` fixed by `Φ_Y`,
if the trace formula in degree one holds on every model of the fibre `Z = X ×_Y y`, the trace of
the stalk map at `y` of the pushforward `ψ' = Rf_! ψ ∘ θ_f` is the sum of the traces of the stalk
maps of `ψ` at the fixed points of `Φ_X` lying over `y`. -/
theorem trace_frobeniusStalkMap_lowerShriekFrobeniusCorrespondence [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))] {k₀ : Type u} [Field k₀] [Finite k₀]
    [Algebra k₀ Ω] {X₀ Y₀ : Scheme.{u}} {fX₀ : X₀ ⟶ Spec (.of k₀)} {fY₀ : Y₀ ⟶ Spec (.of k₀)}
    [LocallyOfFiniteType fX₀] {pX : X.left ⟶ X₀} {pY : Y.left ⟶ Y₀} {ΦX : X ⟶ X} {ΦY : Y ⟶ Y}
    (hX : IsModelFrobenius ΦX fX₀ pX) (hY : IsModelFrobenius ΦY fY₀ pY) [IsFinite ΦX.left]
    [IsUniversalHomeomorphism ΦX.left] [IsFinite ΦY.left] [IsUniversalHomeomorphism ΦY.left]
    {f : X ⟶ Y} (hf : ΦX ≫ f = f ≫ ΦY) {f₀ : X₀ ⟶ Y₀} (hfp : f.left ≫ pY = pX ≫ f₀)
    (h₀ : f₀ ≫ fY₀ = fX₀) (y : {y : RationalPoint Y // y ≫ ΦY = y})
    (hfib : ∀ (k' : Type u) [Field k'] [Finite k'] [Algebra k' Ω] (Z₀ : Scheme.{u})
      (g₀ : Z₀ ⟶ Spec (.of k')) [LocallyOfFiniteType g₀] (pZ : (pullback f y.val).left ⟶ Z₀),
      IsModelFrobenius (fibreFrobenius f hf 1 y.val (comp_frobeniusIterate_one_of_comp_eq
          y.property))
          g₀ pZ →
        ∀ [IsProper (fibreFrobenius f hf 1 y.val (comp_frobeniusIterate_one_of_comp_eq
            y.property)).left],
          TraceFormulaHolds Λ
            (fibreFrobenius f hf 1 y.val (comp_frobeniusIterate_one_of_comp_eq y.property)))
    (K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (hK : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) X.left K)
    (ψ : (L((ΦX.left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K)
    [HasRightDual ((geometricStalk Λ y.val.left).obj ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K))]
    [∀ x : {x : RationalPoint X // x ≫ ΦX = x}, HasRightDual ((geometricStalk Λ x.val.left).obj K)]
    [Fintype {x : {x : RationalPoint X // x ≫ ΦX = x} // fixedPointComp hf x = y}] :
    trace (X := (geometricStalk Λ y.val.left).obj ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K))
        (frobeniusStalkMap (left_comp_left_eq_of_comp_eq y.property)
        (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ)) =
      ∑ x : {x : {x : RationalPoint X // x ≫ ΦX = x} // fixedPointComp hf x = y},
        trace (X := (geometricStalk Λ x.val.val.left).obj K)
          (frobeniusStalkMap (left_comp_left_eq_of_comp_eq x.val.property) ψ) := by
  obtain ⟨k', _, _, _, Z₀, g₀, pZ, -, _, hZm⟩ :=
    hX.exists_isModelFrobenius_fibreFrobenius hY hf hfp h₀ one_ne_zero y.val
      (comp_frobeniusIterate_one_of_comp_eq y.property)
  have : IsFinite (fibreFrobenius f hf 1 y.val (comp_frobeniusIterate_one_of_comp_eq
      y.property)).left := by
    have := hZm.isFinite 1
    rwa [frobeniusIterate_one] at this
  have hi : (pullback.fst f y.val).left ≫ iterateHom ΦX.left 1 =
      (fibreFrobenius f hf 1 y.val (comp_frobeniusIterate_one_of_comp_eq y.property)).left ≫
        (pullback.fst f y.val).left := by
    rw [iterateHom_one, ← Over.comp_left, ← Over.comp_left, fibreFrobenius_fst,
      frobeniusIterate_one]
  have hZ := isPullback_pullbackFst_left f y.val
  have : LocallyOfFiniteType (pullback f y.val).hom := by
    have : LocallyOfFiniteType (f.left ≫ Y.hom) := by
      rw [Over.w f]
      infer_instance
    have := locallyOfFiniteType_of_comp f.left Y.hom
    exact MorphismProperty.of_isPullback hZ this
  have : QuasiCompact (pullback f y.val).hom := MorphismProperty.of_isPullback hZ inferInstance
  have : IsSeparated (pullback f y.val).hom := by
    have : IsSeparated (f.left ≫ Y.hom) := by
      rw [Over.w f]
      infer_instance
    have := IsSeparated.of_comp f.left Y.hom
    exact MorphismProperty.of_isPullback hZ this
  have := isIso_rightDerivedLowerShriekBaseChangeMap Λ hZ
  let KZ := (L(((pullback.fst f y.val).left)^*[ModuleCat.{u + 1} Λ])).obj K
  have hKZ : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) _ KZ :=
    constructibleFiniteTor_leftDerivedUpperStar _ _ hK
  let : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      (pullback f y.val).hom).obj KZ) :=
    (isPerfect_compactlySupportedGlobalSections Λ _ KZ hKZ).isDualizable.some
  let (z : RationalPoint (pullback f y.val)) : HasRightDual ((geometricStalk Λ z.left).obj KZ) :=
    (isPerfect_geometricStalk Λ z.left KZ hKZ).isDualizable.some
  let := Fintype.ofEquiv _ (fixedPointCompFibreEquiv hf y)
  rw [trace_eq_of_iso
    (X := (geometricStalk Λ y.val.left).obj ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K))
    (X' := (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) (pullback f y.val).hom).obj KZ)
    ((rightDerivedGlobalSections _ _).mapIso
      (asIso ((rightDerivedLowerShriekBaseChangeMap Λ hZ).app K))) _ _
    (frobeniusStalkMap_lowerShriekFrobeniusCorrespondence_one Λ ΦX ΦY hf ψ hi
      (left_comp_left_eq_of_comp_eq y.property) hZ),
    hfib k' Z₀ g₀ pZ hZm KZ hKZ, finsum_eq_sum_of_fintype]
  refine Fintype.sum_equiv (fixedPointCompFibreEquiv hf y).symm _ _ fun z ↦ ?_
  refine trace_eq_of_iso (X := (geometricStalk Λ z.val.left).obj KZ)
    (X' := (geometricStalk Λ ((fixedPointCompFibreEquiv hf y).symm z).val.val.left).obj K)
    ((rightDerivedGlobalSections _ _).mapIso
    ((leftDerivedUpperStarComp _ z.val.left (pullback.fst f y.val).left).app K).symm) _ _ ?_
  have hx : (z.val.left ≫ (pullback.fst f y.val).left) ≫ iterateHom ΦX.left 1 =
      z.val.left ≫ (pullback.fst f y.val).left := by
    rw [Category.assoc, hi, ← Category.assoc, left_comp_left_eq_of_comp_eq z.property]
  have hx' : (z.val.left ≫ (pullback.fst f y.val).left) ≫ ΦX.left =
      z.val.left ≫ (pullback.fst f y.val).left := by
    rwa [iterateHom_one] at hx
  rw [frobeniusStalkMap_upperStarRestrict _ hi _ (left_comp_left_eq_of_comp_eq z.property) hx,
    frobeniusStalkMap_weilDatumIterate_one Λ hx hx']
  exact map_inv_comp_comp_map_hom_comp_mapIso_symm_hom _
    ((leftDerivedUpperStarComp _ z.val.left (pullback.fst f y.val).left).app K) rfl

/-- **The trace formula along a morphism of models**: let `f : X ⟶ Y` be the base change of a
morphism `f₀ : X₀ ⟶ Y₀` of models over the finite field `k₀`, commuting with the model Frobenii.
If the trace formula in degree one with finite coefficients holds on `Y` and on the fibres of `f`
over the rational points of `Y` fixed by `Φ_Y`, for every model of these fibres, it holds on `X`. -/
theorem traceFormulaHolds_of_fibres [IsAlgClosed Ω] [HasInvertibleExponent Λ (Spec (.of Ω))]
    {k₀ : Type u} [Field k₀] [Finite k₀] [Algebra k₀ Ω] {X₀ Y₀ : Scheme.{u}}
    {fX₀ : X₀ ⟶ Spec (.of k₀)} {fY₀ : Y₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType fX₀]
    [LocallyOfFiniteType fY₀] {pX : X.left ⟶ X₀} {pY : Y.left ⟶ Y₀} {ΦX : X ⟶ X} {ΦY : Y ⟶ Y}
    (hX : IsModelFrobenius ΦX fX₀ pX) (hY : IsModelFrobenius ΦY fY₀ pY) [IsProper ΦX.left]
    [IsProper ΦY.left] {f : X ⟶ Y} (hf : ΦX ≫ f = f ≫ ΦY) {f₀ : X₀ ⟶ Y₀}
    (hfp : f.left ≫ pY = pX ≫ f₀) (h₀ : f₀ ≫ fY₀ = fX₀)
    (hfib : ∀ (y : RationalPoint Y) (hy : y ≫ ΦY = y) (k' : Type u) [Field k'] [Finite k']
      [Algebra k' Ω] (Z₀ : Scheme.{u}) (g₀ : Z₀ ⟶ Spec (.of k')) [LocallyOfFiniteType g₀]
      (pZ : (pullback f y).left ⟶ Z₀),
      IsModelFrobenius (fibreFrobenius f hf 1 y (comp_frobeniusIterate_one_of_comp_eq hy)) g₀ pZ →
        ∀ [IsProper (fibreFrobenius f hf 1 y (comp_frobeniusIterate_one_of_comp_eq hy)).left],
          TraceFormulaHolds Λ (fibreFrobenius f hf 1 y (comp_frobeniusIterate_one_of_comp_eq hy)))
    (hYtf : TraceFormulaHolds Λ ΦY) : TraceFormulaHolds Λ ΦX := by
  intro K hK ψ _ _
  classical
  have : IsFinite ΦX.left := by
    have := hX.isFinite 1
    rwa [frobeniusIterate_one] at this
  have : IsUniversalHomeomorphism ΦX.left := by
    have := hX.isUniversalHomeomorphism 1
    rwa [frobeniusIterate_one] at this
  have : IsFinite ΦY.left := by
    have := hY.isFinite 1
    rwa [frobeniusIterate_one] at this
  have : IsUniversalHomeomorphism ΦY.left := by
    have := hY.isUniversalHomeomorphism 1
    rwa [frobeniusIterate_one] at this
  have : QuasiCompact fX₀ := hX.quasiCompact
  have : QuasiCompact fY₀ := hY.quasiCompact
  have hfinX := hX.finite_fixedPoint (m := 1) one_ne_zero
  have hfinY := hY.finite_fixedPoint (m := 1) one_ne_zero
  simp only [FixedPoint, frobeniusIterate_one] at hfinX hfinY
  let := Fintype.ofFinite {x : RationalPoint X // x ≫ ΦX = x}
  let := Fintype.ofFinite {y : RationalPoint Y // y ≫ ΦY = y}
  have : HasInvertibleExponent Λ Y.left := .of_hom Y.hom
  have hL : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) Y.left
      ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K) :=
    constructibleFiniteTor_rightDerivedLowerShriek Λ Y.hom f.left hK
  let : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) Y.hom).obj
      ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K)) :=
    (isPerfect_compactlySupportedGlobalSections Λ _ _ hL).isDualizable.some
  let (y : RationalPoint Y) :
      HasRightDual ((geometricStalk Λ y.left).obj ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K)) :=
    (isPerfect_geometricStalk Λ y.left _ hL).isDualizable.some
  rw [← trace_eq_of_iso
    (X := (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) Y.hom).obj
      ((R(f.left)_![ModuleCat.{u + 1} Λ]).obj K))
    (X' := (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) X.hom).obj K)
    ((compactlySupportedGlobalSectionsCompIso Λ f).app K) _ _
    (correspondenceOperator_lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ),
    hYtf _ hL (lowerShriekFrobeniusCorrespondence Λ ΦX ΦY hf ψ), finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← Fintype.sum_fiberwise (fixedPointComp hf)]
  exact Finset.sum_congr rfl fun y _ ↦
    trace_frobeniusStalkMap_lowerShriekFrobeniusCorrespondence Λ hX hY hf hfp h₀ y
      (hfib y.val y.property) K hK ψ

end AlgebraicGeometry.Etale
