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
import WeilConjectures.AlgebraicGeometry.ProEtale.ProEtaleTorAmplitudeSupport
import WeilConjectures.AlgebraicGeometry.ProEtale.Bounded.ProEtaleBoundedConstructibleTriangulated
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.FiniteType

/-!
# Uniform bounds for exceptional integral systems

The images of normalized systems under the exceptional operations have common finite
cohomological and Tor intervals.

## Implementation details

At each coefficient exponent, the evaluated outputs are identified with the intrinsic finite
compact-support and exceptional inverse-image functors of the evaluated inputs
(`Systems.nonempty_evaluation_left_iso`, `Systems.nonempty_evaluation_exceptional_iso`). The
finite operations then give Tor intervals that do not depend on the exponent: the compact
support enlarges the upper endpoint by twice a dimension bound of the compactification, and the
uniform exceptional constants are chosen before varying the exponent. The Tor interval also
bounds the cohomological support, so it serves as both intervals. No absolute separatedness of
`X` or `Y` and no flatness of coefficient quotients is used.

## References

* [Zheng, Propositions 2.23, 2.29, 3.16 and 5.24]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralReconstruction
open IntegralSystemRealization

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

private theorem torAmplitude_of_iso (T : Scheme.{u}) (A : Type u) [CommRing A]
    {K L : proEtaleDerivedCategory T A} (e : K ≅ L) (a b : ℤ)
    (h : HasProEtaleTorAmplitude T A K a b) : HasProEtaleTorAmplitude T A L a b :=
  ⟨h.1, fun P Q he f hf hQ M i hi ↦
    h.2 P Q (he.map (fun z ↦ z ≪≫ e.symm)) f hf hQ M i hi⟩

/-- Level bounds from a constructible Tor interval at every level. -/
private theorem levelBounds_of_tor (W : Scheme.{u}) (M : System l E W) (a b : ℤ) (hab : a ≤ b)
    (h : ∀ n : ℕ,
      intrinsicFiniteTorsionConstructible l E (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) W
          ((coefficientSequenceDerivedEvaluation l E W n).obj M) ∧
        HasProEtaleTorAmplitude W (Padic.coefficientExtensionRing l E (n + 1))
          ((coefficientSequenceDerivedEvaluation l E W n).obj M) a b) :
    IntegralSystemRealization.LevelBounds l E W M :=
  ⟨a, b, a, b, hab, hab, fun n ↦ ⟨(h n).1,
    proEtaleCohomologicalSupport_subset_of_hasProEtaleTorAmplitude W _ _ a b (h n).2,
    (h n).2⟩⟩

/-- The images of normalized systems under `s.left` and `s.exceptional` satisfy
`LevelBounds`: they have common finite cohomological and Tor intervals. -/
theorem exceptionalIntegralUniformBounds
    (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
    [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
    [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (c : Compactification f) (s : Systems l E c) :
    (∀ N, normalized l E X N →
      IntegralSystemRealization.LevelBounds l E Y ((s.left l E c).obj N)) ∧
    (∀ N, normalized l E Y N →
      IntegralSystemRealization.LevelBounds l E X ((s.exceptional l E c).obj N)) := by
  classical
  have hclosed (T : Scheme.{u}) (n : ℕ) :
      (intrinsicFiniteTorsionConstructible l E (n + 1) (Nat.succ_le_succ (Nat.zero_le n))
        T).IsClosedUnderIsomorphisms :=
    (proEtale_bounded_constructible_isTriangulated T
      (Padic.coefficientExtensionRing l E (n + 1))).1
  constructor
  · intro N hN
    obtain ⟨a, b, a', b', hab, hab', hlev⟩ := hN.2
    let : c.Z.Over (Spec (.of D.k)) := ⟨c.g ≫ (Y ↘ Spec (.of D.k))⟩
    let : LocallyOfFiniteType (c.Z ↘ Spec (.of D.k)) :=
      inferInstanceAs (LocallyOfFiniteType (c.g ≫ (Y ↘ Spec (.of D.k))))
    let : QuasiCompact (c.Z ↘ Spec (.of D.k)) :=
      inferInstanceAs (QuasiCompact (c.g ≫ (Y ↘ Spec (.of D.k))))
    obtain ⟨d, hd⟩ := exists_topologicalKrullDim_le (c.Z ↘ Spec (.of D.k))
    obtain ⟨_, _, hops⟩ := exists_sfFiniteExceptionalOperations D l hl f c d hd
    refine levelBounds_of_tor l E Y _ a' (b' + 2 * (d : ℤ)) (by omega) fun n ↦ ?_
    obtain ⟨F, -, eF, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      htor, -, -⟩ := hops { carrier := E } ⟨n + 1, Nat.succ_pos n⟩
    let K : finiteTorConstructibleCategory l E (n + 1) (Nat.succ_pos n) X :=
      ⟨(coefficientSequenceDerivedEvaluation l E X n).obj N, (hlev n).1, a', b', (hlev n).2.2⟩
    obtain ⟨e⟩ := Systems.nonempty_evaluation_left_iso l E D hl c s N hN n
    let e' : (F.obj K).obj ≅
        (coefficientSequenceDerivedEvaluation l E Y n).obj ((s.left l E c).obj N) :=
      eqToIso (Functor.congr_obj eF K) ≪≫ e.symm
    let := hclosed Y n
    exact ⟨ObjectProperty.prop_of_iso (intrinsicFiniteTorsionConstructible l E (n + 1)
      (Nat.succ_le_succ (Nat.zero_le n)) Y) e' (F.obj K).property.1,
      torAmplitude_of_iso Y _ e' _ _ (htor K a' b' (hlev n).2.2)⟩
  · intro N hN
    obtain ⟨a, b, a', b', hab, hab', hlev⟩ := hN.2
    obtain ⟨cMinus, cPlus, hright⟩ := sfFiniteOperations_intrinsicExceptionalBounds D l hl f c
    have hbound (n : ℕ) :
        intrinsicFiniteTorsionConstructible l E (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) X
            ((coefficientSequenceDerivedEvaluation l E X n).obj
              ((s.exceptional l E c).obj N)) ∧
          HasProEtaleTorAmplitude X (Padic.coefficientExtensionRing l E (n + 1))
            ((coefficientSequenceDerivedEvaluation l E X n).obj
              ((s.exceptional l E c).obj N)) (a' + cMinus) (b' + cPlus) := by
      obtain ⟨hpres, -, htor⟩ := hright { carrier := E } ⟨n + 1, Nat.succ_pos n⟩
      let L : finiteTorConstructibleCategory l E (n + 1) (Nat.succ_pos n) Y :=
        ⟨(coefficientSequenceDerivedEvaluation l E Y n).obj N, (hlev n).1, a', b', (hlev n).2.2⟩
      obtain ⟨e⟩ := Systems.nonempty_evaluation_exceptional_iso l E D hl c s N hN n
      let := hclosed X n
      exact ⟨ObjectProperty.prop_of_iso (intrinsicFiniteTorsionConstructible l E (n + 1)
        (Nat.succ_le_succ (Nat.zero_le n)) X) e.symm (hpres L).1,
        torAmplitude_of_iso X _ e.symm _ _ (htor L a' b' (hlev n).2.2)⟩
    exact levelBounds_of_tor l E X _ _ _ (hbound 0).2.1 hbound

end WeilConjectures.ExceptionalIntegralReconstruction
