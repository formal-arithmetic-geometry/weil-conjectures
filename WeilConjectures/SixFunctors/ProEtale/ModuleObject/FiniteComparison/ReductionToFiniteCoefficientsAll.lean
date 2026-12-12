/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ReductionToFiniteCoefficients

/-!
# Isomorphisms reduce to finite coefficients, for all admissible coefficients

We combine the three reductions of
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ReductionToFiniteCoefficients`:
given transformations `θ_Λ : F_Λ ⟶ G_Λ` of functors `Dᵇc(X)⟦Λ⟧ ⥤ Dᵇc(Y)⟦Λ⟧` for the coefficient
rings `𝒪_E ⧸ ℓⁿ`, `𝒪_E`, `E` and `ℚ̄_ℓ` (with `E` running over the finite subextensions of `ℚ̄_ℓ`),
compatible with the coefficient changes `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`, `𝒪_E ⟶ E` and `E ⟶ ℚ̄_ℓ`, if every
`θ_{𝒪_E ⧸ ℓⁿ}` is an isomorphism then so are `θ_{𝒪_E}`, `θ_E` and `θ_{ℚ̄_ℓ}`.
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale

open Scheme PadicAlgCl

open scoped CondensedRing

variable {X Y : Scheme.{u}} (ℓ : ℕ) [Fact ℓ.Prime] [IsNoetherian X] [IsNoetherian Y]

/-- Isomorphisms reduce to finite coefficients: for every finite subextension `E` of `ℚ̄_ℓ` and
`n : ℕ` let `θA E n : FA E n ⟶ GA E n`, `θO E : FO E ⟶ GO E`, `θE E : FE E ⟶ GE E` and
`θ : F ⟶ G` be transformations of functors `Dᵇc(X)⟦Λ⟧ ⥤ Dᵇc(Y)⟦Λ⟧` for `Λ = 𝒪_E ⧸ ℓⁿ`, `𝒪_E`, `E`
and `ℚ̄_ℓ`, compatible with the coefficient changes `𝒪_E ⟶ 𝒪_E ⧸ ℓⁿ`, `𝒪_E ⟶ E` and `E ⟶ ℚ̄_ℓ`.
If `θA E n` is an isomorphism for all finite coefficient rings `𝒪_E ⧸ ℓⁿ`, then `θO E`, `θE E`
and `θ` are isomorphisms. -/
theorem isIso_app_of_squareCompatible_of_isIso_app_integersModPow
    {FA GA : ∀ (E : FiniteIntermediateField ℓ) (n : ℕ),
      Dᵇc(X)⟦Profinite.integersModPowRingObj ℓ E.val n⟧ ⥤
        Dᵇc(Y)⟦Profinite.integersModPowRingObj ℓ E.val n⟧}
    {FO GO : ∀ E : FiniteIntermediateField ℓ,
      Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.val⟧ ⥤ Dᵇc(Y)⟦Profinite.padicIntegersRingObj ℓ
          E.val⟧}
    {FE GE : ∀ E : FiniteIntermediateField ℓ,
      PadicSubfieldConstructible X ℓ E ⥤ PadicSubfieldConstructible Y ℓ E}
    {F G : PadicAlgClConstructible X ℓ ⥤ PadicAlgClConstructible Y ℓ}
    {θA : ∀ E n, FA E n ⟶ GA E n} {θO : ∀ E, FO E ⟶ GO E} {θE : ∀ E, FE E ⟶ GE E} {θ : F ⟶ G}
    {ιFA : ∀ E n, FO E ⋙ boundedConstructibleIntegersModPowReduction Y ℓ E.val n ≅
      boundedConstructibleIntegersModPowReduction X ℓ E.val n ⋙ FA E n}
    {ιGA : ∀ E n, GO E ⋙ boundedConstructibleIntegersModPowReduction Y ℓ E.val n ≅
      boundedConstructibleIntegersModPowReduction X ℓ E.val n ⋙ GA E n}
    {ιFO : ∀ E, FO E ⋙ boundedConstructibleExtendScalars Y ℓ E ≅
      boundedConstructibleExtendScalars X ℓ E ⋙ FE E}
    {ιGO : ∀ E, GO E ⋙ boundedConstructibleExtendScalars Y ℓ E ≅
      boundedConstructibleExtendScalars X ℓ E ⋙ GE E}
    {ιFE : ∀ E, FE E ⋙ constructibleToPadicAlgCl Y ℓ E ≅ constructibleToPadicAlgCl X ℓ E ⋙ F}
    {ιGE : ∀ E, GE E ⋙ constructibleToPadicAlgCl Y ℓ E ≅ constructibleToPadicAlgCl X ℓ E ⋙ G}
    (hA : ∀ E n, NatTrans.SquareCompatible (ιFA E n) (ιGA E n) (θO E) (θA E n))
    (hO : ∀ E, NatTrans.SquareCompatible (ιFO E) (ιGO E) (θO E) (θE E))
    (hE : ∀ E, NatTrans.SquareCompatible (ιFE E) (ιGE E) (θE E) θ)
    (hθA : ∀ E n K, IsIso ((θA E n).app K)) :
    (∀ E K, IsIso ((θO E).app K)) ∧ (∀ E K, IsIso ((θE E).app K)) ∧ ∀ K, IsIso (θ.app K) := by
  have hθO : ∀ E K, IsIso ((θO E).app K) := fun E ↦
    isIso_app_of_squareCompatible_integersModPowReduction ℓ E.val one_ne_zero (hA E 1)
      fun _ ↦ hθA E 1 _
  have hθE : ∀ E K, IsIso ((θE E).app K) := fun E ↦
    isIso_app_of_squareCompatible_extendScalars ℓ E (hO E) (hθO E)
  exact ⟨hθO, hθE, isIso_app_of_squareCompatible_constructibleToPadicAlgCl ℓ hE hθE⟩

end AlgebraicGeometry.ProEtale
