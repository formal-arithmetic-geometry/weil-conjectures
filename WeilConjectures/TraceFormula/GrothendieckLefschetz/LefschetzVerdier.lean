/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.Frobenius
public import WeilConjectures.TraceFormula.FixedPointScheme
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.DegreeOne
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.GraphPushforward
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.OpenClosedTraceClass
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.OpenClosedTriangle
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PieceVanishing
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PointTraceClass
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.PushforwardToPoint
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.RelativePullbackBaseChange
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.SupportedRestriction
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.TraceClass
public import WeilConjectures.TraceFormula.IntegralPointThickening
public import WeilConjectures.TraceFormula.PointComplement

import WeilConjectures.TraceFormula.CurveLocal.GraphFixedPointRestrictionZero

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

It also states the steps of the proof of the second formula:

* **additivity of the trace class at the point**
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_graph_eq_add`):
  `Tr(ψ) = Tr(ψ_U) + Tr(ψ_Z)` for the open piece `ψ_U` on `j_! Lj^* K`, `j : X ∖ {x} ⟶ X`,
  and the closed piece `ψ_Z` on `Rx_* Lx^* K`
  (`AlgebraicGeometry.Etale.openPieceCoeff`, `AlgebraicGeometry.Etale.closedPieceCoeff`), hence
  `LT_B(ψ) = LT_B(ψ_U) + LT_B(ψ_Z)`
  (`AlgebraicGeometry.Etale.CohomologicalCorrespondence.localTerm_traceClass_graph_eq_add`);
* **the local term of the closed piece**
  (`Etale.CohomologicalCorrespondence.localTerm_traceClass_graph_closedPieceCoeff_eq_trace`):
  `LT_B(ψ_Z) = tr_Λ(ψ_x ∣ K_x)`;
* **vanishing at a zero stalk**
  (`Etale.CohomologicalCorrespondence.localTerm_traceClass_graph_eq_zero_of_isZero`):
  on a smooth curve, `LT_B(ψ) = 0` for the Frobenius graph when `Lx^* K = 0`, because the
  pullback to the fixed point of the supported restriction `ρ_P` of the fixed square vanishes
  (`Etale.CohomologicalCorrespondence.upperStar_map_exchangeRestriction_graphFixedPoint_eq_zero`).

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

The compatibility with pushforward to the point pushes both trace classes to the kernel sections
on `X ×_s X` and `s ×_s s`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClass_eq_kernelSection`);
what remains, not yet proved, is that the kernel section is compatible with pushforward
along `a × a`, that is, that the exceptional Künneth isomorphism and the evaluation kernel
commute with proper pushforward.

The Frobenius local term follows SGA 5, III B. The model Frobenius `Φ^m` is a universal
homeomorphism, so the open complement `U = X ∖ {x}` of the fixed point satisfies
`(Φ^m)⁻¹(U) = U`, and the square `Φ^m|_U ≫ j = j ≫ Φ^m` is cartesian. This is stronger than the
condition `c₁⁻¹(Z) ⊆ c₂⁻¹(Z)` of a general invariant decomposition, and is what the construction
of the open piece coefficient `ψ_U` uses. The open–closed triangle `j_! Lj^* K ⟶ K ⟶ Rx_* Lx^* K ⟶`
splits `Tr(ψ)` into the trace classes of the pieces `ψ_U` and `ψ_Z`, and the local term is
additive. The open piece has zero stalk at `x`, so its local term vanishes. The closed piece
coefficient is by definition the pushforward along `x` of the point coefficient `ψ_x`
(`AlgebraicGeometry.Etale.closedPieceCoeff_eq_graphPushforwardCoeff`), so by the compatibility
of trace classes with proper pushforward
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.traceClass_graph_graphPushforwardCoeff`)
its local term is the integral of the trace class of `ψ_x` on the point, which is `tr_Λ(ψ_x)`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.integrand_traceClass_graph_id`).
Additivity of the trace class needs the filtered lift of the trace map along the open–closed
triangle; it is not yet proved.

The vanishing at a zero stalk goes through the factorization of the trace class through the
supported restriction `ρ_P : Lι^* Rc^! P ⟶ Rd^! LΔ^* P`, `P = K ⊠ 𝔻_X K`
(`Etale.CohomologicalCorrespondence.localTerm_traceClass_eq_zero_of_exchangeRestriction`).
The fixed scheme of the Frobenius graph is a disjoint union of reduced points, so the point `x` of
the fixed scheme is an open immersion
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.isOpenImmersion_graphFixedPoint`) through
which `B` factors. The pullback of `ρ_P` to this point vanishes on the strictly local model at `x`
(`AlgebraicGeometry.Etale.CurveLocalModel.upperStar_map_exchangeRestriction_eq_zero`): after
reduction to coefficients of prime power order, its stalk at `x` is the classical supported
restriction `ρ_{a,b}` on the strict localization of `X ×_Ω X` at `(x, x)`, with the factors
interchanged, and `ρ_{a,b} = 0`.

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme ProEtale.CondensedRing _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance] _root_.DerivedCategory.braidedCategory'

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]

/-- A model over a finite field of a quasi-compact scheme over `Ω` is quasi-compact. -/
lemma quasiCompact_of_isModelFrobenius {X : Over (Spec (.of Ω))} [QuasiCompact X.hom]
    {k₀ : Type u} [Field k₀] [Algebra k₀ Ω]
    {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} {p : X.left ⟶ X₀} {Φ : X ⟶ X}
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

namespace CohomologicalCorrespondence

section Proper

variable {X : Scheme.{u}} {a : X ⟶ Spec (.of Ω)} [IsProper a]
  {K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
  (c : CohomologicalCorrespondence Λ a K)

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

/-- **Additivity of the trace class along the open–closed decomposition at a fixed rational
point**: let `Λ` be a finite ring of exponent invertible in `Ω`, `K ∈ Dctf(X, Λ)`, `h : X ⟶ X` an
endomorphism over `Ω`, `ψ : Lh^* K ⟶ K` and `x` a rational point fixed by `h`. Let `j_U : U ⟶ X`
be the open complement of `x`, stable under `h` with cartesian square `h_U ≫ j_U = j_U ≫ h`. The
trace class of the graph correspondence `(𝟙, h)` with coefficient `ψ` is the sum of the trace
classes of the open piece coefficient `ψ_U` on `K^U = j_{U!} Lj_U^* K` and of the closed piece
coefficient `ψ_Z` on `K^Z = Rx_* Lx^* K`:
```
Tr(ψ) = Tr(ψ_U) + Tr(ψ_Z).
```
-/
theorem traceClass_graph_eq_add [HasInvertibleExponent Λ (Spec (.of Ω))] {h : X ⟶ X}
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X.left K)
    (ψ : (L((h.left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) (x : RationalPoint X) (hx : x ≫ h = x)
    {U : Scheme.{u}} (jU : U ⟶ X.left) [IsOpenImmersion jU] [QuasiCompact jU]
    (hjU : Set.range jU.base = (Set.range x.left.base)ᶜ) {hU : U ⟶ U}
    (sq : IsPullback hU jU jU h.left) :
    (graphOfLeftDerived h.left (Over.w _) ψ).traceClass hK =
      @HAdd.hAdd (BorelMooreSection Λ (graphOfLeftDerived h.left (Over.w _) ψ).fixedSchemeHom) _ _
        instHAdd ((graphOfLeftDerived h.left (Over.w _) (openPieceCoeff sq ψ)).traceClass
          (constructibleFiniteTor_openPiece jU hK))
        ((graphOfLeftDerived h.left (Over.w _)
          (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ)).traceClass
            (constructibleFiniteTor_closedPiece x.left X.hom hK)) := by
  have hx' := left_comp_left_eq_of_comp_eq hx
  have hjx : Set.range x.left.base = (Set.range jU.base)ᶜ := by rw [hjU, compl_compl]
  have hdisj : Disjoint (Set.range jU.base) (Set.range x.left.base) := by
    rw [hjU]
    exact disjoint_compl_left
  obtain ⟨δ, hT⟩ := exists_distTriang_openPieceCounit_closedPieceUnit jU x.left hjx K
  have hA := constructibleFiniteTor_leftDerivedUpperStar (ModuleCat.{u + 1} Λ) x.left hK
  have hB := constructibleFiniteTor_leftDerivedUpperStar (ModuleCat.{u + 1} Λ) jU hK
  have : HasCompactification (pullback.lift (𝟙 X.left) h.left
      (graphOfLeftDerived h.left (Over.w _) ψ).w) :=
    inferInstanceAs (HasCompactification (graphOfLeftDerived h.left (Over.w _) ψ).support)
  exact traceClass_graphOfLeftDerived_eq_add_of_distTriang h.left (Over.w _) ψ hK
    (constructibleFiniteTor_openPiece jU hK) (constructibleFiniteTor_closedPiece x.left X.hom hK)
    hT (openPieceCoeff sq ψ) (closedPieceCoeff hx' ψ)
    (leftDerivedUpperStar_map_openPieceCounit_comp sq ψ)
    (leftDerivedUpperStar_map_closedPieceUnit_comp hx' ψ)
    (fun φ ↦ eq_zero_of_lowerShriek_graph_closedPiece hdisj _ hx' hA hB φ)
    (fun φ ↦ eq_zero_of_openPiece_closedPiece hdisj hA hB hB hK φ)
    (fun φ ↦ eq_zero_of_closedPiece_closedPiece hdisj hA hA hB hK φ)
    (fun φ ↦ eq_zero_of_openPiece_shift_diagonal hdisj hA hB φ)

/-- **Open–closed additivity of the local term at a fixed rational point**: in the situation of
`traceClass_graph_eq_add`, with `Ω` separably closed, for an open and closed subscheme
`j : B ⟶ Fix(h)` of the fixed scheme of the graph correspondence `(𝟙, h)`, proper over `Ω`, the
local term of `ψ` along `B` is the sum of the local terms of the open piece coefficient `ψ_U` and
of the closed piece coefficient `ψ_Z`:
```
LT_B(ψ) = LT_B(ψ_U) + LT_B(ψ_Z).
```
-/
theorem localTerm_traceClass_graph_eq_add [IsSepClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))] {h : X ⟶ X}
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X.left K)
    (ψ : (L((h.left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) (x : RationalPoint X) (hx : x ≫ h = x)
    {U : Scheme.{u}} (jU : U ⟶ X.left) [IsOpenImmersion jU] [QuasiCompact jU]
    (hjU : Set.range jU.base = (Set.range x.left.base)ᶜ) {hU : U ⟶ U}
    (sq : IsPullback hU jU jU h.left) {B : Scheme.{u}}
    (j : B ⟶ (graphOfLeftDerived h.left (Over.w _) ψ).fixedScheme)
    [IsOpenImmersion j] [IsClosedImmersion j]
    [IsProper (j ≫ (graphOfLeftDerived h.left (Over.w _) ψ).fixedSchemeHom)] :
    ((graphOfLeftDerived h.left (Over.w _) ψ).traceClass hK).localTerm j =
      BorelMooreSection.localTerm (aF := (graphOfLeftDerived h.left (Over.w _) ψ).fixedSchemeHom) j
          ((graphOfLeftDerived h.left (Over.w _) (openPieceCoeff sq ψ)).traceClass
            (constructibleFiniteTor_openPiece jU hK)) +
        BorelMooreSection.localTerm (aF := (graphOfLeftDerived h.left (Over.w _) ψ).fixedSchemeHom)
          j ((graphOfLeftDerived h.left (Over.w _)
            (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ)).traceClass
              (constructibleFiniteTor_closedPiece x.left X.hom hK)) := by
  rw [traceClass_graph_eq_add hK ψ x hx jU hjU sq]
  exact BorelMooreSection.localTerm_add
    (aF := (graphOfLeftDerived h.left (Over.w _) ψ).fixedSchemeHom) j _ _

/-- **The local term of the closed piece at a fixed rational point**: let `Ω` be algebraically
closed, `Λ` a finite ring of exponent invertible in `Ω`, `K ∈ Dctf(X, Λ)`, `h : X ⟶ X` an
endomorphism over `Ω`, `ψ : Lh^* K ⟶ K` and `x` a rational point fixed by `h`. For an open and
closed subscheme `j : B ⟶ Fix(h)` of the fixed scheme of the graph correspondence `(𝟙, h)`, proper
over `Ω`, with underlying set `{x}`, the local term along `B` of the closed piece coefficient
`ψ_Z` on `K^Z = Rx_* Lx^* K` is the trace of the stalk map `ψ_x` on `K_x`:
```
LT_B(ψ_Z) = tr_Λ(ψ_x ∣ K_x).
```
-/
theorem localTerm_traceClass_graph_closedPieceCoeff_eq_trace [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))] {h : X ⟶ X}
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X.left K)
    (ψ : (L((h.left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) (x : RationalPoint X) (hx : x ≫ h = x)
    {B : Scheme.{u}} (j : B ⟶ (graphOfLeftDerived h.left (Over.w _)
      (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ)).fixedScheme)
    [IsOpenImmersion j] [IsClosedImmersion j]
    [IsProper (j ≫ (graphOfLeftDerived h.left (Over.w _)
      (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ)).fixedSchemeHom)]
    (hB : Set.range j.base = {(graphFixedPoint h
      (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ) x hx (IsLocalRing.closedPoint Ω))})
    [HasRightDual ((geometricStalk Λ x.left).obj K)] :
    ((graphOfLeftDerived h.left (Over.w _)
      (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ)).traceClass
        (constructibleFiniteTor_closedPiece x.left X.hom hK)).localTerm j =
      trace (X := (geometricStalk Λ x.left).obj K)
        (frobeniusStalkMap (left_comp_left_eq_of_comp_eq hx) ψ) := by
  have hx' := left_comp_left_eq_of_comp_eq hx
  have w : 𝟙 (Spec (.of Ω)) ≫ x.left = x.left ≫ h.left := (Category.id_comp _).trans hx'.symm
  have hι := (fixedSchemeι X.hom (𝟙 X.left) h.left
    (by rw [Over.w h, Category.id_comp])).isClosedEmbedding.injective
  have hj : Set.range (graphFixedSchemeMap X.hom (𝟙 (Spec (.of Ω))) (Over.w h)
      (Category.comp_id _) w).base ⊆ Set.range j.base := by
    rintro _ ⟨p, rfl⟩
    have hmem : (graphFixedPoint h (closedPieceCoeff hx' ψ) x hx).base
        (IsLocalRing.closedPoint Ω) ∈ Set.range j.base := by
      rw [hB]
      rfl
    obtain ⟨q, hq⟩ := hmem
    refine ⟨q, hq.trans (hι ?_)⟩
    have hgp : graphFixedPoint h (closedPieceCoeff hx' ψ) x hx ≫
        fixedSchemeι X.hom (𝟙 X.left) h.left (by rw [Over.w h, Category.id_comp]) = x.left :=
      fixedSchemeLift_ι _ _ _ _ _ _
    refine ((Scheme.Hom.comp_apply _ _ _).symm.trans ?_).trans (Scheme.Hom.comp_apply _ _ _)
    rw [hgp, graphFixedSchemeMap_ι, Scheme.Hom.comp_apply]
    exact congrArg x.left.base (Subsingleton.elim (α := Spec (.of Ω)) _ _)
  have : @IsOpenImmersion _ (graphOfLeftDerived h.left (Over.w _)
      (graphPushforwardCoeff w (pointCoeff hx' ψ))).fixedScheme j := ‹IsOpenImmersion j›
  have : @IsClosedImmersion _ (graphOfLeftDerived h.left (Over.w _)
      (graphPushforwardCoeff w (pointCoeff hx' ψ))).fixedScheme j := ‹IsClosedImmersion j›
  have : IsProper (@CategoryStruct.comp Scheme _ B (graphOfLeftDerived h.left (Over.w _)
      (graphPushforwardCoeff w (pointCoeff hx' ψ))).fixedScheme _ j (graphOfLeftDerived h.left
        (Over.w _) (graphPushforwardCoeff w (pointCoeff hx' ψ))).fixedSchemeHom) :=
    ‹IsProper (j ≫ _)›
  refine (localTerm_traceClass_graph_graphPushforwardCoeff (aT := 𝟙 (Spec (.of Ω))) (Over.w x)
    (Over.w h) (Category.comp_id _) w (pointCoeff hx' ψ)
    (constructibleFiniteTor_leftDerivedUpperStar _ x.left hK) _ j hj).trans ?_
  let M := (L((x.left)^*[ModuleCat.{u + 1} Λ])).obj K
  let : HasRightDual ((rightDerivedGlobalSections (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).obj M) :=
    ‹HasRightDual ((geometricStalk Λ x.left).obj K)›
  let : HasRightDual M := hasRightDualOfRightDerivedGlobalSections Λ M
  let : HasRightDual ((R(𝟙 (Spec (.of Ω)))_![ModuleCat.{u + 1} Λ]).obj M) :=
    @HasRightDual.mk _ _ _ _ _ (exactPairingCongrLeft (X' := M) (Y := Mᘁ)
      ((rightDerivedLowerShriekIdIso (ModuleCat.{u + 1} Λ) (Spec (.of Ω))).app M))
  rw [BorelMooreSection.integral, integrand_traceClass_graph_id,
    trace_lowerShriekOperator_pointGraph, pointCoeff]
  erw [Iso.inv_hom_id_app_assoc]
  exact (trace_rightDerivedGlobalSections_map_of_isSepClosed Λ (P := M) _
    (rightDerivedGlobalSectionsUnitIsoOfIsSepClosed Λ Ω)).symm

/-- For the model Frobenius `Φ` of a model over a finite field and `m ≥ 1`, the fixed scheme of
the graph correspondence `(𝟙, Φ^m)` is the disjoint union of copies of `Spec Ω` indexed by the
rational points fixed by `Φ^m`, the inclusion of the copy at `x` being the point of the fixed scheme
given by `x`. -/
lemma exists_iso_sigmaPoint_fixedScheme [IsAlgClosed Ω] {k₀ : Type u} [Field k₀] [Finite k₀]
    [Algebra k₀ Ω] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType f₀]
    {p : X.left ⟶ X₀} {Φ : X ⟶ X} (hΦ : IsModelFrobenius Φ f₀ p) {m : ℕ} (hm : 1 ≤ m)
    (ψ : (L(((frobeniusIterate Φ m).left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K) :
    ∃ e : (sigmaPoint Ω (FixedPoint Φ m)).left ≅
        (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).fixedScheme,
      ∀ x : FixedPoint Φ m, (sigmaPointι Ω (FixedPoint Φ m) x).left ≫ e.hom =
        graphFixedPoint (frobeniusIterate Φ m) ψ x.1 x.2 := by
  have := quasiCompact_of_isModelFrobenius hΦ
  have := hΦ.finite_fixedPoint (m := m) (by omega)
  let c := graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ
  obtain ⟨l⟩ := hΦ.nonempty_isLimit_fixedPointsFork hm
  let e : (sigmaPoint Ω (FixedPoint Φ m)).left ≅ c.fixedScheme :=
    IsLimit.conePointUniqueUpToIso (isLimitForkMapOfIsLimit (Over.forget _) _ l)
      (fixedSchemeIsLimit X.hom c.c₁ c.c₂ c.w)
  have he : e.hom ≫ fixedSchemeι X.hom c.c₁ c.c₂ c.w = (fixedPointsι Φ m).left :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  refine ⟨e, fun x ↦ ?_⟩
  rw [← cancel_mono (fixedSchemeι X.hom c.c₁ c.c₂ c.w), graphFixedPoint, fixedSchemeLift_ι,
    Category.assoc, he, ← Over.comp_left, sigmaPointι_fixedPointsι]

/-- For the model Frobenius `Φ` of a model over a finite field and `m ≥ 1`, the point of the fixed
scheme of the graph correspondence `(𝟙, Φ^m)` given by a rational point fixed by `Φ^m` is an open
immersion. -/
lemma isOpenImmersion_graphFixedPoint [IsAlgClosed Ω] {k₀ : Type u} [Field k₀] [Finite k₀]
    [Algebra k₀ Ω] {X₀ : Scheme.{u}} {f₀ : X₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType f₀]
    {p : X.left ⟶ X₀} {Φ : X ⟶ X} (hΦ : IsModelFrobenius Φ f₀ p) {m : ℕ} (hm : 1 ≤ m)
    (ψ : (L(((frobeniusIterate Φ m).left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K)
    (x : RationalPoint X) (hx : x ≫ frobeniusIterate Φ m = x) :
    IsOpenImmersion (graphFixedPoint (frobeniusIterate Φ m) ψ x hx) := by
  have := quasiCompact_of_isModelFrobenius hΦ
  have := hΦ.finite_fixedPoint (m := m) (by omega)
  obtain ⟨e, he⟩ := exists_iso_sigmaPoint_fixedScheme hΦ hm ψ
  rw [← he ⟨x, hx⟩]
  infer_instance


/-- **Vanishing of the supported restriction at a zero stalk**: let `Ω` be algebraically closed,
`Λ` a finite ring of exponent invertible in `Ω`, `X` smooth of relative dimension one over `Ω`
with the model Frobenius `Φ` of a model over a finite field, `K ∈ Dctf(X, Λ)`, `m ≥ 1` and
`x` a rational point fixed by `Φ^m` with `Lx^* K = 0`. Then the pullback along the point
`z : Spec Ω ⟶ Fix(Φ^m)` given by `x` of the exchange restriction
`ρ_P : Lι^* Rc^! P ⟶ Rd^! LΔ^* P` of the fixed square of the graph correspondence `(𝟙, Φ^m)`,
`P = K ⊠ 𝔻_X K`, vanishes. -/
theorem upperStar_map_exchangeRestriction_graphFixedPoint_eq_zero [IsAlgClosed Ω]
    [HasInvertibleExponent Λ (Spec (.of Ω))] [SmoothOfRelativeDimension 1 X.hom]
    {k₀ : Type u} [Field k₀] [Finite k₀] [Algebra k₀ Ω] {X₀ : Scheme.{u}}
    {f₀ : X₀ ⟶ Spec (.of k₀)} [LocallyOfFiniteType f₀] {p : X.left ⟶ X₀} {Φ : X ⟶ X}
    (hΦ : IsModelFrobenius Φ f₀ p) {m : ℕ} (hm : 1 ≤ m)
    (hK : constructibleFiniteTor (ModuleCat.{u + 1} Λ) X.left K)
    (ψ : (L(((frobeniusIterate Φ m).left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K)
    (x : RationalPoint X) (hx : x ≫ frobeniusIterate Φ m = x)
    (hKx : IsZero ((L((x.left)^*[ModuleCat.{u + 1} Λ])).obj K)) :
    (L((graphFixedPoint (frobeniusIterate Φ m) ψ x hx)^*[ModuleCat.{u + 1} Λ])).map
      (exchangeRestriction Λ
        (isPullback_fixedScheme X.hom
          (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).c₁
          (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).c₂
          (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).w)
        (externalProduct (ModuleCat.{u + 1} Λ) X.hom X.hom K
          ((verdierDual Λ X.hom).obj (Opposite.op K)))) = 0 := by
  have : IsClosedImmersion (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).c₁ :=
    inferInstanceAs (IsClosedImmersion (𝟙 X.left))
  have : IsClosedImmersion (fixedSchemeProj X.hom
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).c₁
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).c₂
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).w) := by
    rw [← fixedSchemeι_comp_fst]
    infer_instance
  have hz : graphFixedPoint (frobeniusIterate Φ m) ψ x hx ≫ fixedSchemeProj X.hom
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).c₁
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).c₂
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).w = x.left := by
    rw [← fixedSchemeι_comp_fst, graphFixedPoint, fixedSchemeLift_ι_assoc]
    exact Category.comp_id _
  exact (CurveLocalModel.ofModelFrobenius hΦ hm x hx).upperStar_map_exchangeRestriction_eq_zero
    hK (constructibleFiniteTor_verdierDual Λ X.hom hK) hKx
    (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).w
    (hc := inferInstanceAs (HasCompactification
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).support))
    (isPullback_fixedScheme X.hom
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).c₁
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).c₂
      (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).w) _ hz


/-- **Vanishing of the Frobenius local term at a zero stalk**: let `Ω` be algebraically closed,
`Λ` a finite ring of exponent invertible in `Ω`, `X` smooth of relative dimension one over `Ω`
with the model Frobenius `Φ` of a model over a finite field, `K ∈ Dctf(X, Λ)`, `m ≥ 1` and
`ψ : L(Φ^m)^* K ⟶ K` arbitrary. For a rational point `x` fixed by `Φ^m` with `Lx^* K = 0` and an
open and closed subscheme `j : B ⟶ Fix(Φ^m)` of the fixed scheme of the graph correspondence
`(𝟙, Φ^m)`, proper over `Ω`, with underlying set `{x}`, the local term `LT_B(ψ)` vanishes. -/
theorem localTerm_traceClass_graph_eq_zero_of_isZero [IsAlgClosed Ω]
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
    (hKx : IsZero ((L((x.left)^*[ModuleCat.{u + 1} Λ])).obj K)) :
    ((graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _) ψ).traceClass hK).localTerm j =
      0 := by
  have := isOpenImmersion_graphFixedPoint hΦ hm ψ x hx
  have hj : Set.range j.base ⊆ Set.range (graphFixedPoint (frobeniusIterate Φ m) ψ x hx).base := by
    rw [hB, Set.singleton_subset_iff]
    exact ⟨_, rfl⟩
  refine localTerm_traceClass_eq_zero_of_exchangeRestriction _ hK j ?_
  rw [← IsOpenImmersion.lift_fac _ j hj]
  exact NatIso.map_eq_zero_of_map_eq_zero (leftDerivedUpperStarComp _ _ _).symm
    (by rw [Functor.comp_map, upperStar_map_exchangeRestriction_graphFixedPoint_eq_zero hΦ hm hK ψ
      x hx hKx, Functor.map_zero])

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
  have := hΦ.isUniversalHomeomorphism m
  obtain ⟨hU, sq⟩ := exists_isPullback_pointComplι x (frobeniusIterate Φ m)
    (frobeniusIterate Φ m).left.injective hx
  have sq' : IsPullback hU.left (pointComplι x).left (pointComplι x).left
      (frobeniusIterate Φ m).left := sq.map (Over.forget _)
  have : QuasiCompact ((pointComplι x).left ≫ X.hom) :=
    inferInstanceAs (QuasiCompact (pointCompl x).hom)
  have : QuasiCompact (pointComplι x).left := QuasiCompact.of_comp _ X.hom
  have : @IsOpenImmersion _ (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _)
      (openPieceCoeff sq' ψ)).fixedScheme j := ‹IsOpenImmersion j›
  have : @IsClosedImmersion _ (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _)
      (openPieceCoeff sq' ψ)).fixedScheme j := ‹IsClosedImmersion j›
  have : IsProper (@CategoryStruct.comp Scheme _ B (graphOfLeftDerived (frobeniusIterate Φ m).left
      (Over.w _) (openPieceCoeff sq' ψ)).fixedScheme _ j (graphOfLeftDerived
        (frobeniusIterate Φ m).left (Over.w _) (openPieceCoeff sq' ψ)).fixedSchemeHom) :=
    ‹IsProper (j ≫ _)›
  have h₀ := localTerm_traceClass_graph_eq_zero_of_isZero hΦ hm
    (constructibleFiniteTor_openPiece _ hK) (openPieceCoeff sq' ψ) x hx j hB
    (isZero_leftDerivedUpperStar_openPiece _ x.left (isCompl_range_pointComplι x).disjoint.symm K)
  have : @IsOpenImmersion _ (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _)
      (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ)).fixedScheme j := ‹IsOpenImmersion j›
  have : @IsClosedImmersion _ (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _)
      (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ)).fixedScheme j :=
    ‹IsClosedImmersion j›
  have : IsProper (@CategoryStruct.comp Scheme _ B (graphOfLeftDerived (frobeniusIterate Φ m).left
      (Over.w _) (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ)).fixedScheme _ j
        (graphOfLeftDerived (frobeniusIterate Φ m).left (Over.w _)
          (closedPieceCoeff (left_comp_left_eq_of_comp_eq hx) ψ)).fixedSchemeHom) :=
    ‹IsProper (j ≫ _)›
  have h₁ := localTerm_traceClass_graph_closedPieceCoeff_eq_trace hK ψ x hx j hB
  rw [localTerm_traceClass_graph_eq_add hK ψ x hx _ (range_pointComplι x) sq' j]
  exact (congrArg₂ (· + ·) h₀ h₁).trans (zero_add _)

end Curve

end CohomologicalCorrespondence

end AlgebraicGeometry.Etale
