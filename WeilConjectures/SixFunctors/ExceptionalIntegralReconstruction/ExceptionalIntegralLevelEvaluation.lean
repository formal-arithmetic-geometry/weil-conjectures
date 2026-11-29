/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralReconstructionInterfaces
public import WeilConjectures.SixFunctors.Exceptional.ExceptionalFiniteRestrictionAdjunction
public import WeilConjectures.AlgebraicGeometry.Sf.SfIntrinsicCompactSupport

/-!
# Finite evaluations of the exceptional system operations

At each positive coefficient exponent, the evaluations of the exceptional system operations on
normalized systems are the intrinsic finite compact-support and exceptional inverse-image
functors applied to the evaluated inputs.

## Implementation details

For the proper/open word, the finite evaluation `Systems.leftEvaluation` is followed by the
level open comparison of `s.comparison` and the site comparison of the derived proper image;
the coordinate evaluation comparison `integralExceptionalCoordinatesFixed` translates between
the quotient-ring coordinates. For the exceptional operation, `Systems.rightEvaluation` is
compared with the étale right adjoint of compact support, conjugated by the site comparison.
In both cases normalized inputs have finite étale origins at every level.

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

variable (D : FiniteFieldDatum.{u}) (hl : l ≠ D.p)
  {X Y : Scheme.{u}} {f : X ⟶ Y}
  [X.Over (Spec (.of D.k))] [Y.Over (Spec (.of D.k))]
  [LocallyOfFiniteType (X ↘ Spec (.of D.k))] [QuasiCompact (X ↘ Spec (.of D.k))]
  [LocallyOfFiniteType (Y ↘ Spec (.of D.k))] [QuasiCompact (Y ↘ Spec (.of D.k))]
  [f.IsOver (Spec (.of D.k))] [IsSeparated f] [LocallyOfFiniteType f]
  [QuasiCompact f] (c : Compactification f)

include D hl in
/-- At level `n`, the proper/open system word `s.left` evaluates on a normalized system to
the intrinsic finite compact-support functor `Rg_* j_!` of the evaluated system. -/
theorem Systems.nonempty_evaluation_left_iso (s : Systems l E c) (N : System l E X)
    (hN : normalized l E X N) (n : ℕ) :
    letI := Padic.finite_coefficientExtensionRing l E (n + 1) (by omega)
    Nonempty ((coefficientSequenceDerivedEvaluation l E Y n).obj ((s.left l E c).obj N) ≅
      (sfIntrinsicCompactSupport c (Padic.coefficientExtensionRing l E (n + 1))).obj
        ((coefficientSequenceDerivedEvaluation l E X n).obj N)) := by
  sorry

include D hl in
/-- At level `n`, the transported exceptional operation `s.exceptional` evaluates on a
normalized system to the intrinsic finite exceptional inverse image of the evaluated system. -/
theorem Systems.nonempty_evaluation_exceptional_iso (s : Systems l E c) (N : System l E Y)
    (hN : normalized l E Y N) (n : ℕ) :
    Nonempty ((coefficientSequenceDerivedEvaluation l E X n).obj
        ((s.exceptional l E c).obj N) ≅
      (sfFiniteOperationsIntrinsicRight l { carrier := E } ⟨n + 1, Nat.succ_pos n⟩ c).obj
        ((coefficientSequenceDerivedEvaluation l E Y n).obj N)) := by
  sorry

end WeilConjectures.ExceptionalIntegralReconstruction
