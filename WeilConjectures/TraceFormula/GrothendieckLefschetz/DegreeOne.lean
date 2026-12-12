/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.AdicSystem
public import WeilConjectures.SixFunctors.Etale.Derived.FrobeniusCorrespondenceOperator
public import WeilConjectures.TraceFormula.FixedPoint

/-!
# The trace formula in degree one with finite coefficients

Let `X` be a separated scheme of finite type over an algebraically closed field `Ω`, `h` a proper
endomorphism of `X` over `Ω` and `Λ` a finite ring. The *trace formula in degree one* for `h`
(`AlgebraicGeometry.Etale.TraceFormulaHolds`) asserts that for every `K ∈ Dctf(X, Λ)` and every
cohomological correspondence `ψ : Lh^* K ⟶ K`, not necessarily invertible,
```
tr_Λ(T(ψ) ∣ RΓ_c(X, K)) = ∑_{x = h(x)} tr_Λ(ψ_x ∣ K_x),
```
the sum running over the rational points of `X` fixed by `h`. For the model Frobenius `Φ` of a
model of `X` over a finite field (`ProEtale.CondensedRing.IsModelFrobenius`) this is the trace
formula for the Frobenius correspondences of that model; the trace formula in degree `m` for `Φ` is
the trace formula in degree one for the model Frobenius `Φ^m` of the model over the extension of
degree `m`. Stating it in degree one for all model Frobenii is what lets the fibres of a morphism of
models, which are defined over extensions of the base field, enter the induction.

## Main definitions

- `AlgebraicGeometry.Etale.TraceFormulaHolds`: the trace formula in degree one for `h`.

-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme ProEtale.CondensedRing

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ] {Ω : Type u} [Field Ω]
  {X : Over (Spec (.of Ω))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

omit [Finite Λ] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] in
/-- A rational point fixed by an endomorphism `h` of `X` over `Ω` is fixed by its underlying
morphism of schemes. -/
lemma left_comp_left_eq_of_comp_eq {h : X ⟶ X} {x : RationalPoint X} (hx : x ≫ h = x) :
    x.left ≫ h.left = x.left :=
  congrArg CommaMorphism.left hx

attribute [local instance] DerivedCategory.braidedCategory'

/-- **The trace formula in degree one** for a proper endomorphism `h` of `X` over `Ω`, with finite
coefficients `Λ`: for every `K ∈ Dctf(X, Λ)` and every, not necessarily invertible, cohomological
correspondence `ψ : Lh^* K ⟶ K`, the trace of the operator `T(ψ) = RΓ_c(X, ψ) ∘ h^♯` on
`RΓ_c(X, K)` is the sum over the rational points `x` fixed by `h` of the traces of the stalk maps
`ψ_x` on `K_x`. The identity is required for all choices of duals. -/
def TraceFormulaHolds (h : X ⟶ X) [IsProper h.left] : Prop :=
  ∀ (K : _root_.DerivedCategory (Sheaf X.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)))
    (_ : DerivedCategory.constructibleFiniteTor (ModuleCat.{u + 1} Λ) X.left K)
    (ψ : (L((h.left)^*[ModuleCat.{u + 1} Λ])).obj K ⟶ K)
    [HasRightDual ((compactlySupportedGlobalSections (ModuleCat.{u + 1} Λ) X.hom).obj K)]
    [∀ x : {x : RationalPoint X // x ≫ h = x},
      HasRightDual ((geometricStalk Λ x.val.left).obj K)],
    trace (correspondenceOperator Λ h.left (Over.w h) ψ) =
      ∑ᶠ x : {x : RationalPoint X // x ≫ h = x},
        trace (X := (geometricStalk Λ x.val.left).obj K)
          (frobeniusStalkMap (left_comp_left_eq_of_comp_eq x.property) ψ)

variable {Λ} in
/-- The trace formula in degree one only depends on the endomorphism. -/
lemma traceFormulaHolds_congr {h h' : X ⟶ X} [IsProper h.left] [IsProper h'.left] (e : h = h') :
    TraceFormulaHolds Λ h ↔ TraceFormulaHolds Λ h' := by
  subst e
  rfl

end AlgebraicGeometry.Etale
