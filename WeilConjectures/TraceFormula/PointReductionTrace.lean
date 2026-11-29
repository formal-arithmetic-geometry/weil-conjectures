/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.IntegralReductionIterate

/-!

# The reduction modulo `ℓⁿ` on the point preserves traces

Let `s = Spec k` with `k` separably closed. The reduction modulo `ℓⁿ` on the point followed by the
derived global sections, `N ↦ RΓ(s, N_{𝒪_E ⧸ ℓⁿ})`
(`ProEtale.CondensedRing.PadicIntegersRingObj.pointReduction`), carries the categorical trace of
an endomorphism of a dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧`, a scalar `a ∈ 𝒪_E`, to the trace of the
corresponding endomorphism in `D(𝒪_E ⧸ ℓⁿ)`, the scalar `a mod ℓⁿ`
(`ProEtale.CondensedRing.PadicIntegersRingObj.trace_eq_algebraMap_of_pointReduction`).

-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : PadicAlgCl.FiniteIntermediateField ℓ) (n : ℕ)
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

attribute [local instance] boundedConstructibleBraiding DerivedCategory.braidedCategory'

/-- **The reduction modulo `ℓⁿ` carries integral traces on the point to traces modulo `ℓⁿ`**: if
an isomorphism `RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ≅ M` intertwines the reduction of an endomorphism `f` of a
dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧` with an endomorphism `g` of a dualizable `M ∈ D(𝒪_E ⧸ ℓⁿ)`, and the
trace of `f` is the scalar `a ∈ 𝒪_E`, then the trace of `g` is the reduction of `a` modulo `ℓⁿ`. -/
theorem trace_eq_algebraMap_of_pointReduction [IsSepClosed k]
    {N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧} [HasRightDual N]
    {M : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))} [HasRightDual M]
    (f : N ⟶ N) (g : M ⟶ M) (e : (pointReduction ℓ k E n).obj N ≅ M)
    (h : (pointReduction ℓ k E n).map f ≫ e.hom = e.hom ≫ g) (a : integers ℓ E.1)
    (ha : trace f = (integersUnitEndRingHom ℓ k E a).asHom) :
    trace g = (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
      (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
      (integersModPowCoeffMk ℓ E n a)).asHom := by
  sorry

/-- If an isomorphism `RΓ(s, N_{𝒪_E ⧸ ℓⁿ}) ≅ M` intertwines the reduction of an endomorphism `f`
of a dualizable `N ∈ Dᵇc(s)⟦𝒪_E⟧` with an endomorphism `g` of a dualizable `M ∈ D(𝒪_E ⧸ ℓⁿ)`,
then the trace of `f` is a scalar `a ∈ 𝒪_E` and the trace of `g` is its reduction modulo `ℓⁿ`. -/
theorem exists_trace_eq_and_trace_eq_of_pointReduction [IsSepClosed k]
    {N : Dᵇc((point k).left)⟦Profinite.padicIntegersRingObj ℓ E.1⟧} [HasRightDual N]
    {M : DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n))} [HasRightDual M]
    (f : N ⟶ N) (g : M ⟶ M) (e : (pointReduction ℓ k E n).obj N ≅ M)
    (h : (pointReduction ℓ k E n).map f ≫ e.hom = e.hom ≫ g) :
    ∃ a : integers ℓ E.1, trace f = (integersUnitEndRingHom ℓ k E a).asHom ∧
      trace g = (algebraMap (integersModPowCoeff.{u} ℓ E.1 n)
        (End (𝟙_ (DerivedCategory (ModuleCat.{u + 1} (integersModPowCoeff.{u} ℓ E.1 n)))))
        (integersModPowCoeffMk ℓ E n a)).asHom := by
  obtain ⟨a, ha⟩ := surjective_integersUnitEndRingHom ℓ k E (End.of (trace f))
  replace ha : trace f = (integersUnitEndRingHom ℓ k E a).asHom := by rw [ha]
  exact ⟨a, ha, trace_eq_algebraMap_of_pointReduction ℓ E n f g e h a ha⟩

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
