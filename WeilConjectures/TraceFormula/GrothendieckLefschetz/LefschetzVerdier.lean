/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.Frobenius
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.DegreeOne
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.LocalTerm

/-!
# The Lefschetz–Verdier formula and the Frobenius local terms on a curve, finite coefficients

Let `Ω` be an algebraically closed field, `Λ` a finite ring of exponent invertible in `Ω`, `X` a
proper `Ω`-scheme and `c = (C, c₁, c₂, u)` a cohomological correspondence on `K ∈ Dctf(X, Λ)` with
proper pullback leg `c₂`. This file states:

* **the Lefschetz–Verdier formula for proper pushforward to the point**
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.trace_globalOperator_eq_sum_localTerm`):
  for every finite decomposition `Fix(c) = ∐_β B_β` of the fixed scheme into open and closed
  subschemes, the trace of the global operator `T_c(u)` on `RΓ(X, K)` is the sum of the local terms
  of the trace class,
  ```
  tr_Λ(T_c(u) ∣ RΓ(X, K)) = ∫_Fix(c) Tr_c(u) = ∑_β LT_{B_β}(Tr_c(u));
  ```
  it follows from the formula `tr_Λ(T_c(u) ∣ RΓ(X, K)) = ∫_Fix(c) Tr_c(u)`
  (`CohomologicalCorrespondence.trace_globalOperator_eq_integral_traceClass`)
  and the decomposition of the integral into local terms
  (`AlgebraicGeometry.Etale.BorelMooreSection.integral_eq_sum_localTerm`);
* **the Frobenius local term on a curve**
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.localTerm_traceClass_graph_eq_trace`): for
  `X` a smooth curve over `Ω` with the model Frobenius `Φ` of a model over a finite field, a map
  `ψ : L(Φ^m)^* K ⟶ K`, `m ≥ 1`, and a rational point `x` fixed by `Φ^m`, the local term at the
  open and closed point `{x}` of the fixed scheme of the graph correspondence `(𝟙, Φ^m)` with
  coefficient `ψ` is the trace of the stalk map `ψ_x` on `K_x`.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme ProEtale.CondensedRing _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory'

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

namespace CohomologicalCorrespondence

section Proper

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

/-- The fixed scheme of a correspondence with proper pullback leg on a proper scheme is proper. -/
instance isProper_fixedSchemeHom [IsProper c.c₂] : IsProper c.fixedSchemeHom := by
  rw [fixedSchemeHom, ← fixedSchemeι_comp_snd_assoc]
  infer_instance

/-- **The Lefschetz–Verdier trace formula as an integral**: let `Ω` be algebraically closed, `Λ` a
finite ring of exponent invertible in `Ω`, `X` proper over `Ω`, `K ∈ Dctf(X, Λ)` and
`c = (C, c₁, c₂, u)` a cohomological correspondence on `K` with proper pullback leg `c₂`. The trace
of the global operator `T_c(u)` on `RΓ(X, K)` is the integral of the trace class over the fixed
scheme,
```
tr_Λ(T_c(u) ∣ RΓ(X, K)) = ∫_Fix(c) Tr_c(u).
```
The trace does not depend on the choice of the dual of `RΓ(X, K)`. -/
theorem trace_globalOperator_eq_integral_traceClass [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) [IsProper c.c₂]
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K)] :
    trace c.globalOperator = (c.traceClass hK).integral := by
  sorry

/-- **The Lefschetz–Verdier formula for proper pushforward to the point**: let `Ω` be
algebraically closed, `Λ` a finite ring of exponent invertible in `Ω`, `X` proper over `Ω`,
`K ∈ Dctf(X, Λ)` and `c = (C, c₁, c₂, u)` a cohomological correspondence on `K` with proper
pullback leg `c₂` (so that `C` is proper over `Ω`). For every finite decomposition
`Fix(c) = ∐_β B_β` of the fixed scheme into open and closed subschemes `j_β : B_β ⟶ Fix(c)`, the
trace of the global operator `T_c(u)` on `RΓ(X, K)` is the sum of the local terms of the trace
class `Tr_c(u)`:
```
tr_Λ(T_c(u) ∣ RΓ(X, K)) = ∫_Fix(c) Tr_c(u) = ∑_β LT_{B_β}(Tr_c(u)).
```
The trace does not depend on the choice of the dual of `RΓ(X, K)`. -/
theorem trace_globalOperator_eq_sum_localTerm [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) [IsProper c.c₂]
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K)]
    {ι : Type*} [Fintype ι] (B : ι → Scheme.{u}) (j : ∀ i, B i ⟶ c.fixedScheme)
    [∀ i, IsOpenImmersion (j i)] [∀ i, IsClosedImmersion (j i)]
    (hdisj : Pairwise fun i i' ↦ Disjoint (Set.range (j i).base) (Set.range (j i').base))
    (hcover : ⋃ i, Set.range (j i).base = Set.univ) :
    trace c.globalOperator = ∑ i, (c.traceClass hK).localTerm (j i) := by
  rw [c.trace_globalOperator_eq_integral_traceClass hK,
    BorelMooreSection.integral_eq_sum_localTerm B j hdisj hcover]

end Proper

section Curve

variable {X : Over (Spec (.of Ω))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] {K : DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))}

/-- The point of the fixed scheme of the graph correspondence `(𝟙, h)` given by a rational point
`x` fixed by `h`. -/
noncomputable def graphFixedPoint (h : X ⟶ X)
    (ψ : (L((h.left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) (x : RationalPoint X)
    (hx : x ≫ h = x) : Spec (.of Ω) ⟶ (graphOfLeftDerived h.left (Over.w h) ψ).fixedScheme :=
  fixedSchemeLift X.hom _ _ _ x.left
    ((Category.comp_id _).trans (left_comp_left_eq_of_comp_eq hx).symm)

/-- **The Frobenius local term on a curve**: let `Ω` be algebraically closed, `Λ` a finite ring
of exponent invertible in `Ω`, `X` smooth of relative dimension one over `Ω` with the model
Frobenius `Φ` of a model `X₀` over a finite field `k₀`, `K ∈ Dctf(X, Λ)`, `m ≥ 1` and
`ψ : L(Φ^m)^* K ⟶ K` an arbitrary (not necessarily invertible) map. For a rational point `x` of
`X` fixed by `Φ^m`, that is a point of `X₀` with values in the extension of degree `m` of `k₀`,
and an open and closed subscheme `j : B ⟶ Fix(Φ^m)` of the fixed scheme of the graph
correspondence `(𝟙, Φ^m)` with coefficient `ψ`, proper over `Ω`, with underlying set `{x}`, the
local term of `ψ` along `B` is the trace of the stalk map `ψ_x` on the geometric stalk `K_x`:
```
LT_x(ψ) = tr_Λ(ψ_x ∣ K_x).
```
-/
theorem localTerm_traceClass_graph_eq_trace [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))] [SmoothOfRelativeDimension 1 X.hom]
    {k₀ : Type u} [Field k₀] [Finite k₀] [Algebra k₀ Ω] {X₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType f₀] {p : X.left ⟶ X₀} {Φ : X ⟶ X}
    (hΦ : IsModelFrobenius Φ f₀ p) {m : ℕ} (hm : 1 ≤ m)
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X.left K)
    (ψ : (L(((frobeniusIterate Φ m).left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K)
    (x : RationalPoint X) (hx : x ≫ frobeniusIterate Φ m = x) {B : Scheme.{u}}
    (j : B ⟶ (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).fixedScheme)
    [IsOpenImmersion j] [IsClosedImmersion j]
    [IsProper (j ≫ (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).fixedSchemeHom)]
    (hB : Set.range j.base =
      {graphFixedPoint (frobeniusIterate Φ m) ψ x hx (IsLocalRing.closedPoint Ω)})
    [HasRightDual ((geometricStalk Λ x.left).obj K)] :
    ((graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).traceClass hK).localTerm j =
      trace (X := (geometricStalk Λ x.left).obj K)
        (frobeniusStalkMap (left_comp_left_eq_of_comp_eq hx) ψ) := by
  sorry

end Curve

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
