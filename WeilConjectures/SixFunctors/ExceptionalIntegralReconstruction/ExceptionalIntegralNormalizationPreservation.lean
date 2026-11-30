/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralReconstructionInterfaces
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralCoordinateNormalization
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralCoordinateOrigin
import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralEtaleSupportNormalization

/-!
# Normalization preservation for exceptional integral systems

The exceptional operations on integral systems preserve normalized coefficient sequences.

## Implementation details

Both halves pass to the generic quotient presentation, where normalization of a sequence is
normalization of its coordinate system
(`isNormalizedCoefficientSequence_iff_isNormalizedCoefficientSystem`), and normalized systems
have étale origin (`exceptionalIntegralCoordinateOrigin`). For the right image the
normalization clause of the transport data applies directly. For the left image the system is
the site inverse image of its bounded-below étale direct image; étale compact support preserves
normalization (`exceptionalIntegralEtaleSupportNormalization`), the site inverse image
preserves it, and the compactification comparison identifies the result with the proper/open
image.

## References

* [Zheng, Section 5, Construction 4.1, Lemma 5.22 and Proposition 5.24]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme SheafOfModules
namespace WeilConjectures.ExceptionalIntegralReconstruction

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra ℚ_[l] E] [FiniteDimensional ℚ_[l] E]

/-- The exceptional operations `s.left` and `s.exceptional` send normalized coefficient
sequences to normalized coefficient sequences. -/
theorem exceptionalIntegralNormalizationPreservation
    (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
    {X Y : Scheme.{u}} {f : X ⟶ Y}
    [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
    [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
    [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] (c : Compactification f) (s : Systems l E c) (_rX : Reconstruction l E X) :
    (∀ N, normalized l E X N →
      IsNormalizedCoefficientSequence l E Y ((s.left l E c).obj N)) ∧
    (∀ N, normalized l E Y N →
      IsNormalizedCoefficientSequence l E X ((s.exceptional l E c).obj N)) := by
  have hX := s.transport.val.siteX
  have hY := s.transport.val.siteY
  constructor
  · intro N hN
    let M := (coordinates l E X).functor.obj N
    have hM : s.siteX.origin M :=
      exceptionalIntegralCoordinateOrigin l E X s.ordinary.PX s.siteX N hN.2
    have hMn : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ s.siteX.proEvaluation M :=
      (isNormalizedCoefficientSequence_iff_isNormalizedCoefficientSystem l E X
      s.siteX.proEvaluation N).1 hN.1
    obtain ⟨a, ha⟩ := hM.1
    let K := s.siteX.image.system.direct.obj M
    have hK : ∃ b : ℤ, K.IsGE b := ⟨a, hX.directBound a M ha⟩
    have hKn : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ s.ordinary.PX K :=
      hX.directNormalized M hM hMn
    have hFn : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ s.ordinary.PY
        (s.ordinary.functor.obj K) :=
      exceptionalIntegralEtaleSupportNormalization l E D hl c s.ordinary K hK hKn
    have hFb := exists_isGE_etaleCompactSupport_obj l E c s.ordinary K hK
    have hYn : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ s.siteY.proEvaluation
        (s.siteY.image.system.inverse.obj (s.ordinary.functor.obj K)) :=
      hY.inverseNormalized _ hFb hFn
    have := s.transport.property.1 K hK
    have := hX.counit M hM
    let e : s.siteY.image.system.inverse.obj (s.ordinary.functor.obj K) ≅
        (coordinates l E Y).functor.obj ((s.left l E c).obj N) :=
      asIso ((exceptionalSystemComparison s.comparison).app K) ≪≫
        (exceptionalProSupport s.properOpen).mapIso
          (asIso (s.siteX.image.system.adjunction.counit.app M)) ≪≫
        (coordinates l E Y).counitIso.symm.app _
    rw [isNormalizedCoefficientSequence_iff_isNormalizedCoefficientSystem l E Y
      s.siteY.proEvaluation]
    exact isNormalizedCoefficientSystem_of_iso l E Y _ e hYn
  · intro N hN
    have hO : s.siteY.origin ((coordinates l E Y).functor.obj N) :=
      exceptionalIntegralCoordinateOrigin l E Y s.ordinary.PY s.siteY N hN.2
    have hNn : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ s.siteY.proEvaluation
        ((coordinates l E Y).functor.obj N) :=
      (isNormalizedCoefficientSequence_iff_isNormalizedCoefficientSystem l E Y
      s.siteY.proEvaluation N).1 hN.1
    have hR : IsNormalizedCoefficientSystem.{u + 1, u, u + 1, u + 2} _ _ s.siteX.proEvaluation
        ((exceptionalSystemRight s.right s.siteX s.siteY).obj
          ((coordinates l E Y).functor.obj N)) :=
      s.transport.property.2.2.2.2.2.2.2.2.2.2.1 _ hO hNn
    rw [isNormalizedCoefficientSequence_iff_isNormalizedCoefficientSystem l E X
      s.siteX.proEvaluation]
    exact isNormalizedCoefficientSystem_of_iso l E X _
      ((coordinates l E X).counitIso.symm.app _) hR

end WeilConjectures.ExceptionalIntegralReconstruction
