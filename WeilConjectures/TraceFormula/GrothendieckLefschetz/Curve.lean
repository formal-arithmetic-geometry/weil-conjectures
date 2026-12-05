/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.InvertibleExponent
public import WeilConjectures.TraceFormula.FixedPointScheme
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.DegreeOne
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LefschetzVerdier

/-!
# The trace formula with finite coefficients on a proper smooth curve

For the model Frobenius `Φ` of a model over a finite field of a proper smooth curve `X` over an
algebraically closed field `Ω`, and finite coefficients `Λ` of exponent invertible in `Ω`, the
trace formula in degree one holds
(`AlgebraicGeometry.Etale.traceFormulaHolds_of_smoothOfRelativeDimension_one`). This is the case of
`ℙ¹` in the proof of the trace formula: the Lefschetz–Verdier formula on the proper curve `X` writes
the trace as the sum of the local terms at the fixed points, and the Frobenius local term on a
curve is the trace of the stalk map.

-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme ProEtale.CondensedRing

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {X : Over (Spec (.of Ω))}

omit [Finite Λ] in
/-- A model over a finite field of a quasi-compact scheme over `Ω` is quasi-compact. -/
lemma quasiCompact_of_isModelFrobenius [QuasiCompact X.hom] {k₀ : Type u} [Field k₀]
    [Algebra k₀ Ω] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} {p : X.left ⟶ X₀} {Φ : X ⟶ X}
    (hΦ : IsModelFrobenius Φ f₀ p) : QuasiCompact f₀ := by
  have : Subsingleton (Spec (.of k₀)) := inferInstanceAs (Subsingleton (PrimeSpectrum k₀))
  have : Surjective (Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω))) :=
    ⟨fun y ↦ ⟨IsLocalRing.closedPoint Ω, Subsingleton.elim _ _⟩⟩
  have : Surjective p := MorphismProperty.of_isPullback hΦ.isPullback.flip this
  have := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : CompactSpace X₀ := ⟨by
    rw [← Set.range_eq_univ.mpr p.surjective]
    exact isCompact_range p.continuous⟩
  infer_instance

/-- **The trace formula on a proper smooth curve in degree `m`**: for `X` proper and smooth of
relative dimension one over `Ω` with the model Frobenius `Φ` of a model over a finite field and
`m ≥ 1`, the trace formula in degree one with finite coefficients holds for `Φ^m`. -/
theorem traceFormulaHolds_frobeniusIterate_of_smoothOfRelativeDimension_one [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {k₀ : Type u} [Field k₀] [Finite k₀] [Algebra k₀ Ω] {X₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType f₀] {p : X.left ⟶ X₀} {Φ : X ⟶ X}
    (hΦ : IsModelFrobenius Φ f₀ p) {m : ℕ} (hm : 1 ≤ m) [IsProper (frobeniusIterate Φ m).left] :
    TraceFormulaHolds Λ (frobeniusIterate Φ m) := by
  intro K hK ψ _ _
  have := quasiCompact_of_isModelFrobenius hΦ
  have := hΦ.finite_fixedPoint (m := m) (by omega)
  let := Fintype.ofFinite (FixedPoint Φ m)
  have : Subsingleton (Spec (.of Ω)) := inferInstanceAs (Subsingleton (PrimeSpectrum Ω))
  let c := CohomologicalCorrespondence.graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ
  obtain ⟨l⟩ := hΦ.nonempty_isLimit_fixedPointsFork hm
  let e : (sigmaPoint Ω (FixedPoint Φ m)).left ≅ c.fixedScheme :=
    IsLimit.conePointUniqueUpToIso (isLimitForkMapOfIsLimit (Over.forget _) _ l)
      (fixedSchemeIsLimit X.hom c.c₁ c.c₂ c.w)
  have he : e.hom ≫ fixedSchemeι X.hom c.c₁ c.c₂ c.w = (fixedPointsι Φ m).left :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  let j (x : FixedPoint Φ m) : Spec (.of Ω) ⟶ c.fixedScheme :=
    (sigmaPointι Ω (FixedPoint Φ m) x).left ≫ e.hom
  have hj (x : FixedPoint Φ m) :
      j x = CohomologicalCorrespondence.graphFixedPoint (frobeniusIterate Φ m) ψ x.1 x.2 := by
    rw [← cancel_mono (fixedSchemeι X.hom c.c₁ c.c₂ c.w),
      CohomologicalCorrespondence.graphFixedPoint, fixedSchemeLift_ι, Category.assoc, he,
      ← Over.comp_left, sigmaPointι_fixedPointsι]
  have hrange (x : FixedPoint Φ m) : Set.range (j x).base =
      e.hom.base '' Set.range (sigmaPointι Ω (FixedPoint Φ m) x).left.base := by
    rw [← Set.range_comp]
    rfl
  rw [← CohomologicalCorrespondence.globalOperator_graph, finsum_eq_sum_of_fintype,
    c.trace_globalOperator_eq_sum_localTerm hK (fun _ ↦ Spec (.of Ω)) j]
  · refine Finset.sum_congr rfl fun x _ ↦ ?_
    refine CohomologicalCorrespondence.localTerm_traceClass_graph_eq_trace hΦ hm hK ψ x.1 x.2
      (j x) ?_
    rw [hj x]
    ext y
    refine ⟨?_, fun hy ↦ ⟨_, hy.symm⟩⟩
    rintro ⟨z, rfl⟩
    rw [Set.mem_singleton_iff, Subsingleton.elim z (IsLocalRing.closedPoint Ω)]
  · intro x y hxy
    rw [hrange, hrange]
    exact (Set.disjoint_image_iff e.hom.isOpenEmbedding.injective).mpr
      (disjoint_range_sigmaPointι Ω _ hxy)
  · simp_rw [hrange, ← Set.image_iUnion, iUnion_range_sigmaPointι, Set.image_univ]
    exact Set.range_eq_univ.mpr e.hom.surjective

/-- **The trace formula on a proper smooth curve**: for `X` proper and smooth of relative
dimension one over `Ω` with the model Frobenius `Φ` of a model over a finite field, the trace
formula in degree one with finite coefficients holds for `Φ`. -/
theorem traceFormulaHolds_of_smoothOfRelativeDimension_one [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {k₀ : Type u} [Field k₀] [Finite k₀] [Algebra k₀ Ω] {X₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType f₀] {p : X.left ⟶ X₀} {Φ : X ⟶ X}
    (hΦ : IsModelFrobenius Φ f₀ p) [IsProper Φ.left] : TraceFormulaHolds Λ Φ := by
  have : IsProper (frobeniusIterate Φ 1).left := by
    rw [frobeniusIterate_one]
    infer_instance
  have h := traceFormulaHolds_frobeniusIterate_of_smoothOfRelativeDimension_one Λ hΦ le_rfl
  rwa [traceFormulaHolds_congr (frobeniusIterate_one Φ)] at h

end AlgebraicGeometry.Etale
