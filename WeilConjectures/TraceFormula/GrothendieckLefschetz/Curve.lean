/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.InvertibleExponent
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.DegreeOne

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

open CategoryTheory

namespace AlgebraicGeometry.Etale

open Scheme ProEtale.CondensedRing

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {X : Over (Spec (.of Ω))}

/-- **The trace formula on a proper smooth curve**: for `X` proper and smooth of relative
dimension one over `Ω` with the model Frobenius `Φ` of a model over a finite field, the trace
formula in degree one with finite coefficients holds for `Φ`. -/
theorem traceFormulaHolds_of_smoothOfRelativeDimension_one [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {k₀ : Type u} [Field k₀] [Finite k₀] [Algebra k₀ Ω] {X₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType f₀] {p : X.left ⟶ X₀} {Φ : X ⟶ X}
    (hΦ : IsModelFrobenius Φ f₀ p) [IsProper Φ.left] : TraceFormulaHolds Λ Φ := by
  sorry

end AlgebraicGeometry.Etale
