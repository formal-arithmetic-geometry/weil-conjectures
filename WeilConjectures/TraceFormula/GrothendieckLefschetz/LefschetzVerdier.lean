/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.Frobenius
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.DegreeOne
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClass
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativePullbackBaseChange
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass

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
* **the Frobenius local term on a curve**
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.localTerm_traceClass_graph_eq_trace`): for
  `X` a smooth curve over `Ω` with the model Frobenius `Φ` of a model over a finite field, a map
  `ψ : L(Φ^m)^* K ⟶ K`, `m ≥ 1`, and a rational point `x` fixed by `Φ^m`, the local term at the
  open and closed point `{x}` of the fixed scheme of the graph correspondence `(𝟙, Φ^m)` with
  coefficient `ψ` is the trace of the stalk map `ψ_x` on `K_x`.

## Implementation details

The first formula is deduced from the decomposition of the integral into local terms
(`AlgebraicGeometry.Etale.BorelMooreSection.integral_eq_sum_localTerm`) and from
`tr_Λ(T_c(u)) = ∫_Fix(c) Tr_c(u)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.trace_globalOperator_eq_integral_traceClass`).
The latter pushes `c` forward to the point `s = Spec Ω`: the pushforward
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pushforwardToPoint`) is the graph
correspondence of `𝟙_s` on `Ra_! K` whose coefficient is the global operator before global
sections. Its global operator is `T_c(u)` read through `R(𝟙_s)_! ≅ 𝟭`, the integrands of the two
trace classes agree
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClass_eq_pushforwardToPoint`,
the compatibility of trace classes with proper pushforward to the point), and on the point the
integral of the trace class is the trace
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.trace_globalOperator_graph_id_eq_integral`).

The compatibility with pushforward to the point is not yet proved. As for the pro-étale
`ProEtale.CondensedRing.Correspondence.ProperPushforwardDiagram.traceClassPushforward_eq`, it
needs the pushforward of the trace morphism along the proper maps `C ⟶ s` and `X ⟶ s`: the
exceptional Künneth isomorphism and the evaluation kernel commute with proper pushforward, and
dual base change is compatible with the composition isomorphisms of the lower shriek.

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

/-- The *pushforward to the point* `s = Spec Ω` of a correspondence with proper pullback leg on
a proper scheme: the graph correspondence of `𝟙_s` on `(s, Ra_! K)` whose coefficient is the
global operator before global sections,
`L(𝟙)^* Ra_! K ≅ Ra_! K --T_c(u)--> Ra_! K`. -/
noncomputable abbrev pushforwardToPoint [IsProper c.c₂] :
    CohomologicalCorrespondence Λ (𝟙 (Spec (.of Ω))) ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) :=
  graphOfLeftDerived (𝟙 _) (Category.comp_id _)
    ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) _).hom.app _ ≫ c.lowerShriekOperator)

/-- **Compatibility of the trace class with proper pushforward to the point**: for `X` proper
over `s = Spec Ω`, `K ∈ Dctf(X, Λ)` and a correspondence `c` on `K` with proper pullback leg, the
integrand of the trace class `Tr_c(u)` over the proper fixed scheme `Fix(c)` is the integrand of
the trace class of the pushforward of `c` to the point, the graph correspondence of `𝟙_s` on
`Ra_! K` with coefficient the global operator `T_c(u)` before global sections. -/
theorem integrand_traceClass_eq_pushforwardToPoint
    [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) [IsProper c.c₂] :
    (c.traceClass hK).integrand =
      (c.pushforwardToPoint.traceClass
        (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)).integrand := by
  sorry

/-- The operator of the pushforward to the point, before global sections, is the global
operator of `c` before global sections, read through `R(𝟙_s)_! ≅ 𝟭`. -/
lemma lowerShriekPullback_app_comp_map_pushforwardToPoint [IsProper c.c₂] :
    (lowerShriekPullback Λ (𝟙 (Spec (.of Ω))) (Category.comp_id _)).app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
      (R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).map
        ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) _).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫ c.lowerShriekOperator) ≫
      (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) _).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) =
    (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) _).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫ c.lowerShriekOperator := by
  have h₁ := lowerShriekPullback_app_comp_map_of_eq_id Λ (Category.comp_id (𝟙 (Spec (.of Ω))))
    rfl ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) _).hom.app
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) (by simp)
  have h₂ := (rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) _).hom.naturality
    c.lowerShriekOperator
  rw [Functor.id_map] at h₂
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, h₁, Category.id_comp, h₂]

/-- The global sections of `lowerShriekPullback_app_comp_map_pushforwardToPoint`. -/
lemma map_lowerShriekPullback_app_comp_map_pushforwardToPoint [IsProper c.c₂] :
    (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
        ((lowerShriekPullback Λ (𝟙 (Spec (.of Ω))) (Category.comp_id _)).app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫
        (R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).map
          ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) _).hom.app
            ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫ c.lowerShriekOperator)) ≫
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
        ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) _).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) =
    (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
        ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) _).hom.app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) ≫
      (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map
        c.lowerShriekOperator := by
  rw [← Functor.map_comp, ← Functor.map_comp, Category.assoc,
    c.lowerShriekPullback_app_comp_map_pushforwardToPoint]

/-- The trace of the global operator of `c` is the trace of the global operator of its
pushforward to the point. -/
lemma trace_globalOperator_eq_pushforwardToPoint [IsProper c.c₂]
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K)]
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      (𝟙 (Spec (.of Ω)))).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))] :
    trace c.globalOperator = trace c.pushforwardToPoint.globalOperator := by
  have h₁ : c.pushforwardToPoint.globalOperator = correspondenceOperator Λ (𝟙 (Spec (.of Ω)))
      (Category.comp_id _) ((leftDerivedUpperStarId (ModuleCat.{u + 1} Λ) _).hom.app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K) ≫ c.lowerShriekOperator) :=
    globalOperator_graph _ _ _
  refine (trace_eq_of_iso
    (X := (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) (𝟙 (Spec (.of Ω)))).obj
      ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))
    (X' := (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K)
    ((rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).mapIso
      ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) _).app
        ((R(a)_![ModuleCat.{u + 1} Λ]).obj K))) _ _ ?_).symm
  rw [h₁]
  exact c.map_lowerShriekPullback_app_comp_map_pushforwardToPoint

/-- The integral of the trace class of `c` is the integral of the trace class of its pushforward
to the point. -/
lemma integral_traceClass_eq_pushforwardToPoint [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) [IsProper c.c₂] :
    (c.traceClass hK).integral = (c.pushforwardToPoint.traceClass
      (constructibleFiniteTor_rightDerivedLowerShriek Λ (𝟙 _) a hK)).integral :=
  congrArg (fun φ ↦ (rightDerivedGlobalSectionsUnitIsoOfIsSepClosed Λ Ω).inv ≫
    (rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).map φ ≫
    (rightDerivedGlobalSectionsUnitIsoOfIsSepClosed Λ Ω).hom)
    (c.integrand_traceClass_eq_pushforwardToPoint hK)

/-- **The Lefschetz–Verdier formula for proper pushforward to the point, integral form**: for `Ω`
algebraically closed, `X` proper over `Ω`, `K ∈ Dctf(X, Λ)` and a correspondence `c` on `K` with
proper pullback leg, the trace of the global operator is the integral of the trace class,
`tr_Λ(T_c(u) ∣ RΓ(X, K)) = ∫_Fix(c) Tr_c(u)`. -/
theorem trace_globalOperator_eq_integral_traceClass [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))]
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X K) [IsProper c.c₂]
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K)] :
    trace c.globalOperator = (c.traceClass hK).integral := by
  let : HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ)
      (𝟙 (Spec (.of Ω)))).obj ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)) :=
    hasRightDualOfIso (Q := (compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) a).obj K)
      ((rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).mapIso
        ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) _).app
          ((R(a)_![ModuleCat.{u + 1} Λ]).obj K)))
  rw [c.integral_traceClass_eq_pushforwardToPoint hK,
    c.trace_globalOperator_eq_pushforwardToPoint]
  exact trace_globalOperator_graph_id_eq_integral _ _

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
