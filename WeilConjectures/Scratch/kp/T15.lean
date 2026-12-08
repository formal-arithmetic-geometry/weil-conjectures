/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module


public import WeilConjectures.TraceFormula.GrothendieckLefschetz.EvaluationPushforward
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.KunnethVerdierPairing
public import WeilConjectures.SixFunctors.Etale.Derived.Kunneth.RelativeMap
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarMonoidal.Comparison

/-!
# Kernels on `X ×_s X` read through the Künneth–Verdier pairing

Let `Ω` be a field, `Λ` a finite ring, `X` a proper `Ω`-scheme with structure morphism `a`,
`P = X ×_s X` with projections `p₁, p₂` and `K ∈ D(X, Λ)`. A morphism `f : Z ⟶ K ⊠ 𝔻_X K` is
read through the Künneth–Verdier pairing `Lp₂^* K ⊗ (K ⊠ 𝔻_X K) ⟶ Rp₁^! K` and the adjunction
`Rp₁_! ⊣ Rp₁^!` as a morphism `Rp₁_! (Lp₂^* K ⊗ Z) ⟶ K`
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pairingTranspose`).

For `Z = Lq^* Λ`, `q = a × a`, the source is identified with `La^* Ra_! K` by proper base change
(`AlgebraicGeometry.Etale.CohomologicalCorrespondence.pairingIdent`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory
attribute [local instance] _root_.DerivedCategory.braidedCategory' leftDerivedUpperStarMonoidal
variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {S P : Scheme.{u}} (g : S ⟶ P)
set_option pp.explicit true
set_option pp.proofs true
set_option pp.maxSteps 100000000
set_option pp.deepTerms true
#check (L((g)^*[ModuleCat.{u + 1} Λ]))
end AlgebraicGeometry.Etale
