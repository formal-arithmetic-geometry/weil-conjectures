/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.Curve
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.Fibres
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.Point
public import WeilConjectures.TraceFormula.ModelLineTower

/-!
# The trace formula with finite coefficients on an affine model

For the model Frobenius `Φ` of an affine model `X₀` of finite type over a finite field, the trace
formula in degree one with finite coefficients holds
(`AlgebraicGeometry.Etale.traceFormulaHolds_of_isAffine`).

## Implementation details

The affine model is immersed into a tower of projective lines `P_d = ℙ¹ ×_{k₀} ⋯ ×_{k₀} ℙ¹`
(`AlgebraicGeometry.Scheme.exists_isImmersion_projectiveLineTower`). The trace formula passes along
a morphism of models whose fibres over the fixed rational points satisfy it
(`AlgebraicGeometry.Etale.traceFormulaHolds_of_fibres`). Applied to the projections
`ℙ¹_B ⟶ B`, whose fibres are projective lines, where the trace formula on a proper smooth curve
applies (`AlgebraicGeometry.Etale.traceFormulaHolds_of_smoothOfRelativeDimension_one`), it gives
the trace formula on the towers of projective lines
(`AlgebraicGeometry.Etale.traceFormulaHolds_of_isModelFrobenius_projectiveLineTower`). Applied to
the immersion of `X₀` into `P_d`, whose fibres are empty or a point, where the trace formula on a
point applies (`AlgebraicGeometry.Etale.traceFormulaHolds_of_isClosedImmersion`), it gives the
affine case.

-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Etale

open Scheme ProEtale.CondensedRing

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  [HasInvertibleExponent Λ (Spec (.of Ω))] {k₀ : Type u} [Field k₀] [Finite k₀] [Algebra k₀ Ω]

/-- **The trace formula on a tower of projective lines**: for every model Frobenius `Φ_Y` of
`Y = P_d ×_{k₀} Ω`, where `P_d = ℙ¹_{k₀} ×_{k₀} ⋯ ×_{k₀} ℙ¹_{k₀}` is the tower of projective
lines, the trace formula in degree one with finite coefficients holds. -/
theorem traceFormulaHolds_of_isModelFrobenius_projectiveLineTower (d : ℕ) :
    ∀ {Y : Over (Spec (.of Ω))} [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom]
      [IsSeparated Y.hom] {pY : Y.left ⟶ (projectiveLineTower (Spec (.of k₀)) d).left}
      {ΦY : Y ⟶ Y}, IsModelFrobenius ΦY (projectiveLineTower (Spec (.of k₀)) d).hom pY →
        ∀ [IsProper ΦY.left], TraceFormulaHolds Λ ΦY := by
  induction d with
  | zero =>
    intro Y _ _ _ pY ΦY hY _
    have : IsIso (projectiveLineTower (Spec (.of k₀)) 0).hom :=
      inferInstanceAs (IsIso (𝟙 (Spec (.of k₀))))
    have : IsIso Y.hom :=
      MorphismProperty.of_isPullback (P := MorphismProperty.isomorphisms Scheme.{u}) hY.isPullback
        (show IsIso (projectiveLineTower (Spec (.of k₀)) 0).hom from inferInstance)
    exact traceFormulaHolds_of_isClosedImmersion Λ ΦY
  | succ d ih =>
    intro Y _ _ _ pY ΦY hY _
    obtain ⟨Y', _, _, _, pY', ΦY', f, hY', hf, hfp, hpb⟩ :=
      hY.exists_comp_eq_comp (projectiveLineTower (Spec (.of k₀)) d)
        (overProjectiveLineProj (projectiveLineTower (Spec (.of k₀)) d)).left rfl
    have : IsFinite ΦY'.left := by
      have := hY'.isFinite 1
      rwa [frobeniusIterate_one] at this
    have : IsProper f.left := MorphismProperty.of_isPullback hpb.flip
      (inferInstanceAs (IsProper (overProjectiveLineProj
        (projectiveLineTower (Spec (.of k₀)) d)).left))
    have : SmoothOfRelativeDimension 1 f.left :=
      have := smoothOfRelativeDimension_isStableUnderBaseChange 1
      MorphismProperty.of_isPullback hpb.flip
        (inferInstanceAs (SmoothOfRelativeDimension 1 (overProjectiveLineProj
          (projectiveLineTower (Spec (.of k₀)) d)).left))
    refine traceFormulaHolds_of_fibres Λ hY hY' hf hfp rfl ?_ (ih hY')
    intro y hy k' _ _ _ Z₀ g₀ _ pZ hZ _
    have := isProper_pullback_hom f y
    have := smoothOfRelativeDimension_pullback_hom f y
    exact traceFormulaHolds_of_smoothOfRelativeDimension_one Λ hZ

/-- **The trace formula on an affine model**: for the model Frobenius `Φ` of an affine model `X₀`
of finite type over `k₀`, the trace formula in degree one with finite coefficients holds. -/
theorem traceFormulaHolds_of_isAffine {X : Over (Spec (.of Ω))} [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] {X₀ : Scheme.{u}} [IsAffine X₀]
    {f₀ : X₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType f₀] {p : X.left ⟶ X₀} {Φ : X ⟶ X}
    (hΦ : IsModelFrobenius Φ f₀ p) [IsProper Φ.left] : TraceFormulaHolds Λ Φ := by
  obtain ⟨d, ι, hι, hcomp⟩ := exists_isImmersion_projectiveLineTower f₀
  obtain ⟨Y, _, _, _, pY, ΦY, f, hY, hf, hfp, hpb⟩ :=
    hΦ.exists_comp_eq_comp (projectiveLineTower (Spec (.of k₀)) d) ι hcomp
  have : IsFinite ΦY.left := by
    have := hY.isFinite 1
    rwa [frobeniusIterate_one] at this
  have : IsImmersion f.left := MorphismProperty.of_isPullback hpb.flip hι
  refine traceFormulaHolds_of_fibres Λ hΦ hY hf hfp hcomp ?_
    (traceFormulaHolds_of_isModelFrobenius_projectiveLineTower Λ d hY)
  intro y hy k' _ _ _ Z₀ g₀ _ pZ hZ _
  have := isClosedImmersion_pullback_hom_of_isImmersion f y
  exact traceFormulaHolds_of_isClosedImmersion Λ _

end AlgebraicGeometry.Etale
