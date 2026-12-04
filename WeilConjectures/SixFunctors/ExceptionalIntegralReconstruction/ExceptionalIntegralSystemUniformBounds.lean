/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralReconstructionInterfaces
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralLevelEvaluation
import WeilConjectures.SixFunctors.Exceptional.ExceptionalFiniteOperations
import WeilConjectures.SixFunctors.Exceptional.ExceptionalFiniteIntrinsicBounds
import WeilConjectures.AlgebraicGeometry.ProEtale.Finite.ProEtaleFiniteCompactSupportAmplitude
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport

/-!
# Uniform enlargement bounds for the exceptional system operations

The system operations `s.left` and `s.exceptional` enlarge the cohomological and Tor intervals
of the evaluations of normalized systems by constants that do not depend on the coefficient
level (`UniformBounds`).

## Implementation details

At each level the evaluated outputs are the intrinsic finite compact support and exceptional
inverse image of the evaluated inputs (`Systems.nonempty_evaluation_left_iso`,
`Systems.nonempty_evaluation_exceptional_iso`). The finite operations then enlarge intervals by
constants chosen before the level varies: `[a, b + 2d]` for compact support, where `d` bounds
the dimensions of the compactification (for Tor intervals) or of the geometric fibres (for
cohomology), and the uniform exceptional constants for the
exceptional inverse image.

## References

* [Zheng, Propositions 2.23, 2.29, 3.16 and 5.24]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- Cohomological support is invariant under isomorphism. -/
private theorem cohomologicalSupport_eq_of_iso {T : Scheme.{u}} {A : Type u} [CommRing A]
    {K L : proEtaleDerivedCategory T A} (e : K ≅ L) :
    proEtaleCohomologicalSupport K = proEtaleCohomologicalSupport L := by
  ext r
  exact not_congr ⟨fun h ↦ h.of_iso
    ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) r).mapIso e).symm,
    fun h ↦ h.of_iso
      ((@DerivedCategory.homologyFunctor _ _ _ (HasDerivedCategory.standard _) r).mapIso e)⟩

/-- The system operations `s.left` and `s.exceptional` enlarge the cohomological and Tor
intervals of evaluations of normalized systems by constants independent of the level. -/
theorem exceptionalIntegralSystemUniformBounds
    (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
    [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
    [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (c : Compactification f) (s : Systems l E c) :
    UniformBounds l E (s.left l E c) ∧ UniformBounds l E (s.exceptional l E c) := by
  classical
  constructor
  · let : c.Z.Over (Spec (.of D.k)) := ⟨c.g ≫ (Y ↘ Spec (.of D.k))⟩
    let : LocallyOfFiniteType (c.Z ↘ Spec (.of D.k)) :=
      inferInstanceAs (LocallyOfFiniteType (c.g ≫ (Y ↘ Spec (.of D.k))))
    let : QuasiCompact (c.Z ↘ Spec (.of D.k)) :=
      inferInstanceAs (QuasiCompact (c.g ≫ (Y ↘ Spec (.of D.k))))
    obtain ⟨d, hd⟩ := exists_topologicalKrullDim_le (c.Z ↘ Spec (.of D.k))
    obtain ⟨_, _, hops⟩ := exists_sfFiniteExceptionalOperations D l hl f c d hd
    obtain ⟨d', hsupport⟩ :=
      ProEtale.exists_sfIntrinsicCompactSupport_cohomologicalSupport_subset D l hl c
    refine ⟨0, 2 * (d' : ℤ), 0, 2 * (d : ℤ), ?_, ?_⟩
    · intro N hN n a b h
      obtain ⟨_, _, _, _, _, _, hlev⟩ := hN.2
      obtain ⟨e⟩ := Systems.nonempty_evaluation_left_iso l E c s N hN n
      rw [cohomologicalSupport_eq_of_iso e, add_zero]
      exact hsupport E (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) _ (hlev n).1 a b h
    · intro N hN n a b h
      obtain ⟨_, _, _, _, _, _, hlev⟩ := hN.2
      obtain ⟨F, -, eF, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
        htor, -, -⟩ := hops { carrier := E } ⟨n + 1, Nat.succ_pos n⟩
      let K : finiteTorConstructibleCategory l E (n + 1) (Nat.succ_pos n) X :=
        ⟨(coefficientSequenceDerivedEvaluation l E X n).obj N, (hlev n).1, a, b, h⟩
      obtain ⟨e⟩ := Systems.nonempty_evaluation_left_iso l E c s N hN n
      rw [add_zero]
      exact Scheme.HasProEtaleTorAmplitude.of_iso
        (eqToIso (Functor.congr_obj eF K) ≪≫ e.symm) (htor K a b h)
  · obtain ⟨cMinus, cPlus, hright⟩ := sfFiniteOperations_intrinsicExceptionalBounds D l hl f c
    refine ⟨cMinus, cPlus, cMinus, cPlus, ?_, ?_⟩
    · intro N hN n a b h
      obtain ⟨_, _, a', b', _, _, hlev⟩ := hN.2
      obtain ⟨-, hinterval, -⟩ := hright { carrier := E } ⟨n + 1, Nat.succ_pos n⟩
      obtain ⟨e⟩ := Systems.nonempty_evaluation_exceptional_iso l E c s N n
      let L : finiteTorConstructibleCategory l E (n + 1) (Nat.succ_pos n) Y :=
        ⟨(coefficientSequenceDerivedEvaluation l E Y n).obj N, (hlev n).1, a', b', (hlev n).2.2⟩
      rw [cohomologicalSupport_eq_of_iso e]
      exact (hinterval L a b ⟨(hlev n).1, h⟩).2
    · intro N hN n a b h
      obtain ⟨_, _, _, _, _, _, hlev⟩ := hN.2
      obtain ⟨-, -, htor⟩ := hright { carrier := E } ⟨n + 1, Nat.succ_pos n⟩
      obtain ⟨e⟩ := Systems.nonempty_evaluation_exceptional_iso l E c s N n
      let L : finiteTorConstructibleCategory l E (n + 1) (Nat.succ_pos n) Y :=
        ⟨(coefficientSequenceDerivedEvaluation l E Y n).obj N, (hlev n).1, a, b, h⟩
      exact Scheme.HasProEtaleTorAmplitude.of_iso e.symm (htor L a b h)

end WeilConjectures.ExceptionalIntegralReconstruction
