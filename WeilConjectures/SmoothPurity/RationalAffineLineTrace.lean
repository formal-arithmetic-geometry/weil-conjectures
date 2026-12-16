/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SmoothPurity.IntegralAffineLineTrace
public import WeilConjectures.SmoothPurity.RationalPurityIso
public import WeilConjectures.SmoothPurity.AffineSpaceTrace

/-!
# The trace map of the affine line with coefficients in `E` and `ℚ̄_ℓ`

Let `Y` be a separated `k`-scheme of finite type, `p : 𝔸¹_Y ⟶ Y` the affine line and `E ⊆ ℚ̄_ℓ` a
finite extension of `ℚ_ℓ`. The trace maps of the affine line with coefficients in `E` and in
`ℚ̄_ℓ` are obtained from the one with coefficients in `𝒪_E` by extension of scalars, and the
standard purity isomorphism with coefficients in `E` is normalized by its trace map.

## Main definitions

- `ProEtale.CondensedRing.ContinuousMapRingObj.affineLineTrace`: the trace map with coefficients
  in `E`.
- `ProEtale.CondensedRing.affineLineTrace`: the trace map with coefficients in `ℚ̄_ℓ`.

## Main statements

- `ContinuousMapRingObj.smoothPurityTrace_standardSmoothPurityIso_affineLine`:
  `ε_p ∘ Rp_!(γ^std_p) = Tr_p` with coefficients in `E`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.ContinuousMapRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]

section Purity

variable (E : PadicAlgCl.FiniteIntermediateField ℓ) {X Z : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
  (f : X ⟶ Z) (d : ℕ) [SmoothOfRelativeDimension d f.left]

/-- The **standard purity isomorphism** `γ^std_f = (-1)^d • γ_f` with coefficients in `E`. -/
noncomputable def standardSmoothPurityIso :
    twistedUpperStar ℓ E f d ≅ boundedConstructibleUpperShriek ℓ E f :=
  ((-1 : ℤˣ) ^ d) • smoothPurityIso ℓ E f d

lemma standardSmoothPurityIso_hom_app
    (K : Dᵇc(Z.left)⟦Profinite.continuousMapRingObj E.val⟧) :
    (standardSmoothPurityIso ℓ E f d).hom.app K =
      ((-1 : ℤˣ) ^ d) • (smoothPurityIso ℓ E f d).hom.app K := by
  simp only [standardSmoothPurityIso, Preadditive.smul_iso_hom, Units.smul_def, NatTrans.app_zsmul]

/-- The trace map `Tr_f` with coefficients in `E` is natural in `K`. -/
lemma lowerShriek_map_twistedUpperStar_map_comp_smoothPurityTrace
    {K K' : Dᵇc(Z.left)⟦Profinite.continuousMapRingObj E.val⟧} (g : K ⟶ K') :
    (boundedConstructibleLowerShriek ℓ E f).map ((twistedUpperStar ℓ E f d).map g) ≫
        smoothPurityTrace ℓ E f d K' =
      smoothPurityTrace ℓ E f d K ≫ g := by
  rw [smoothPurityTrace, smoothPurityTrace, ← Functor.map_comp_assoc,
    (smoothPurityIso ℓ E f d).hom.naturality g, Functor.map_comp_assoc,
    Adjunction.counit_naturality, Category.assoc]

end Purity

variable (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
  [IsSeparated Y.hom] (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The **trace map of the affine line** `Tr_p : Rp_! E(1)[2] ⟶ E` with coefficients in `E`: the
extension of scalars along `𝒪_E ⟶ E` of the trace map with coefficients in `𝒪_E`
(`PadicIntegersRingObj.affineLineTrace`), read through the comparison
`T(Rp_! -) ≅ Rp_!(T -)` and `T(𝒪_E) ≅ E`. -/
noncomputable def affineLineTrace :
    (boundedConstructibleLowerShriek ℓ E (relativeAffineLineProj Y)).obj
      (boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ))) ⟶ 𝟙_ _ :=
  (boundedConstructibleLowerShriekExtendScalarsIso ℓ E (relativeAffineLineProj Y)).inv.app _ ≫
    (boundedConstructibleExtendScalars Y.left ℓ E).map
      (PadicIntegersRingObj.affineLineTrace ℓ Y E) ≫
    (Functor.Monoidal.εIso (boundedConstructibleExtendScalars Y.left ℓ E)).inv

/-- The identification `Lp^* E ⊗ E(1)[2] ≅ E(1)[2]`, through `E ≅ T(𝒪_E)`, the comparison of the
twisted pullbacks with `T` and `Lp^* 𝒪_E ⊗ 𝒪_E(1)[2] ≅ 𝒪_E(1)[2]`. -/
noncomputable def twistedUpperStarUnitIso :
    (twistedUpperStar ℓ E (relativeAffineLineProj Y) 1).obj (𝟙_ _) ≅
      boundedConstructibleTateTwist ℓ E (relativeAffineLine Y) 1 (2 * (1 : ℕ)) :=
  (twistedUpperStar ℓ E (relativeAffineLineProj Y) 1).mapIso
      (Functor.Monoidal.εIso (boundedConstructibleExtendScalars Y.left ℓ E)) ≪≫
    (twistedUpperStarExtendScalarsIso ℓ E (relativeAffineLineProj Y) 1).symm.app _ ≪≫
    (boundedConstructibleExtendScalars _ ℓ E).mapIso
      (PadicIntegersRingObj.twistedUpperStarUnitIso ℓ E (relativeAffineLineProj Y) 1)

/-- **Normalization of the standard purity isomorphism on the affine line, with coefficients in
`E`.** For the affine line `p : 𝔸¹_Y ⟶ Y`, the smooth trace `ε_p ∘ Rp_!(γ^std_p)` of the
standard purity isomorphism at `E` (`standardSmoothPurityIso`), read from `E(1)[2]`, is the trace
map of the affine line (`affineLineTrace`), as soon as the canonical finite orientations of `p`
are compatible with the change of level. -/
theorem smoothPurityTrace_standardSmoothPurityIso_affineLine
    (h : CanonicalIntegralOrientationCompatible ℓ E (relativeAffineLineProj Y) 1) :
    (boundedConstructibleLowerShriek ℓ E (relativeAffineLineProj Y)).map
        (twistedUpperStarUnitIso ℓ Y E).inv ≫
      (boundedConstructibleLowerShriek ℓ E (relativeAffineLineProj Y)).map
        ((standardSmoothPurityIso ℓ E (relativeAffineLineProj Y) 1).hom.app (𝟙_ _)) ≫
      (boundedConstructibleUpperShriekAdjunction ℓ E (relativeAffineLineProj Y)).counit.app (𝟙_ _) =
    affineLineTrace ℓ Y E := by
  have hT : (boundedConstructibleExtendScalars Y.left ℓ E).Additive := by
    have := (Mod.derivedExtendMapDerivedCategoryAdjunction
      (padicIntegersToPadicSubfield Y.left ℓ E)).left_adjoint_additive
    unfold boundedConstructibleExtendScalars
    infer_instance
  have hL : (boundedConstructibleLowerShriek ℓ E (relativeAffineLineProj Y)).Additive :=
    additive_boundedConstructibleLowerShriek ℓ E _
  have :
      (PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val
        (relativeAffineLineProj Y)).Additive :=
    PadicIntegersRingObj.additive_boundedConstructibleLowerShriek ℓ E.val _
  have h6 := PadicIntegersRingObj.smoothTrace_standardSmoothPurityIso_affineLine ℓ Y E h
  rw [PadicIntegersRingObj.smoothTrace, Iso.app_hom,
    PadicIntegersRingObj.standardSmoothPurityIso_hom_app, pow_one, Units.neg_smul, one_smul,
    Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, ← Functor.map_comp_assoc] at h6
  have hmap := map_smoothPurityTrace ℓ E (relativeAffineLineProj Y) 1 (𝟙_ _)
  have hnat := lowerShriek_map_twistedUpperStar_map_comp_smoothPurityTrace ℓ E
    (relativeAffineLineProj Y) 1
    (Functor.Monoidal.εIso (boundedConstructibleExtendScalars Y.left ℓ E)).inv
  rw [standardSmoothPurityIso_hom_app, pow_one, Units.neg_smul, one_smul, Functor.map_neg,
    Preadditive.neg_comp, Preadditive.comp_neg]
  have hmap' : (boundedConstructibleLowerShriek ℓ E (relativeAffineLineProj Y)).map
        ((twistedUpperStarExtendScalarsIso ℓ E (relativeAffineLineProj Y) 1).hom.app (𝟙_ _)) ≫
      smoothPurityTrace ℓ E (relativeAffineLineProj Y) 1
        ((boundedConstructibleExtendScalars Y.left ℓ E).obj (𝟙_ _)) =
      (boundedConstructibleLowerShriekExtendScalarsIso ℓ E (relativeAffineLineProj Y)).inv.app _ ≫
        (boundedConstructibleExtendScalars Y.left ℓ E).map
          (PadicIntegersRingObj.smoothPurityTrace ℓ E (relativeAffineLineProj Y) 1 (𝟙_ _)) := by
    rw [hmap, Iso.inv_hom_id_app_assoc]
  have hn :=
    (boundedConstructibleLowerShriekExtendScalarsIso ℓ E (relativeAffineLineProj Y)).inv.naturality
    (PadicIntegersRingObj.twistedUpperStarUnitIso ℓ E (relativeAffineLineProj Y) 1).inv
  simp only [Functor.comp_map] at hn
  have h6' :
      (PadicIntegersRingObj.boundedConstructibleLowerShriek ℓ E.val (relativeAffineLineProj Y)).map
        (PadicIntegersRingObj.twistedUpperStarUnitIso ℓ E (relativeAffineLineProj Y) 1).inv ≫
      PadicIntegersRingObj.smoothPurityTrace ℓ E (relativeAffineLineProj Y) 1 (𝟙_ _) =
      -PadicIntegersRingObj.affineLineTrace ℓ Y E := by
    rw [← h6, PadicIntegersRingObj.smoothPurityTrace, Functor.map_comp_assoc]
    simp only [neg_neg]
  change -((boundedConstructibleLowerShriek ℓ E (relativeAffineLineProj Y)).map
    (twistedUpperStarUnitIso ℓ Y E).inv ≫
      smoothPurityTrace ℓ E (relativeAffineLineProj Y) 1 (𝟙_ _)) = _
  simp only [twistedUpperStarUnitIso, Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv,
    Iso.symm_inv, Functor.map_comp, Category.assoc]
  rw [hnat, reassoc_of% hmap', reassoc_of% hn, ← Functor.map_comp_assoc, h6', Functor.map_neg,
    Preadditive.neg_comp, Preadditive.comp_neg]
  simp only [neg_neg, affineLineTrace]

end AlgebraicGeometry.ProEtale.CondensedRing.ContinuousMapRingObj

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] [NeZero (ℓ : k)]
  (Y : Over (Spec (.of k))) [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

/-- The trace map `Rp_! ℚ̄_ℓ(1)[2] ⟶ ℚ̄_ℓ` of the affine line obtained from the trace map with
coefficients in `𝒪_E` (`PadicIntegersRingObj.affineLineTrace`) by extension of scalars along
`𝒪_E ⟶ ℚ̄_ℓ`, read through the comparisons for `Rp_!`, for the Tate twist and for the unit. -/
noncomputable def affineLineTraceOfIntegers (E : PadicAlgCl.FiniteIntermediateField ℓ) :
    (boundedConstructibleLowerShriek ℓ (relativeAffineLineProj Y)).obj
      (boundedConstructibleTateTwist ℓ (relativeAffineLine Y) 1 (2 * (1 : ℕ))) ⟶ 𝟙_ _ :=
  (boundedConstructibleLowerShriek ℓ (relativeAffineLineProj Y)).map
      (extendScalarsIntegralTateTwistBoundedConstructibleIso ℓ E (relativeAffineLine Y) 1
        (2 * (1 : ℕ))).inv ≫
    (boundedConstructibleLowerShriekIntegersToPadicAlgClIso ℓ E (relativeAffineLineProj Y)).hom.app
      _ ≫
    (boundedConstructibleToPadicAlgCl Y.left ℓ E).map
      ((boundedConstructibleExtendScalars Y.left ℓ E).map
        (PadicIntegersRingObj.affineLineTrace ℓ Y E)) ≫
    (boundedConstructibleToPadicAlgCl Y.left ℓ E).map
      (Functor.Monoidal.εIso (boundedConstructibleExtendScalars Y.left ℓ E)).inv ≫
    (Functor.Monoidal.εIso (constructibleToPadicAlgCl Y.left ℓ E)).inv

/-- The **trace map of the affine line** `Tr_p : Rp_! ℚ̄_ℓ(1)[2] ⟶ ℚ̄_ℓ` with coefficients in
`ℚ̄_ℓ`: the extension of scalars along `ℤ_ℓ ⟶ ℚ̄_ℓ` of the trace map with coefficients in `ℤ_ℓ`
(`affineLineTraceOfIntegers`). -/
noncomputable def affineLineTrace :
    (boundedConstructibleLowerShriek ℓ (relativeAffineLineProj Y)).obj
      (boundedConstructibleTateTwist ℓ (relativeAffineLine Y) 1 (2 * (1 : ℕ))) ⟶ 𝟙_ _ :=
  affineLineTraceOfIntegers ℓ Y ⟨⊥, inferInstance⟩

end AlgebraicGeometry.ProEtale.CondensedRing
