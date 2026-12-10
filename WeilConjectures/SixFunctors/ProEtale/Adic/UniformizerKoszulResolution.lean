/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.DeligneLaumon.PrincipalKoszulStrictReplacement.PrincipalKoszulStrictReplacement

/-!
# Transition maps of the two-term resolutions of the finite quotients of `𝒪_{E,X}`

Let `E` be a finite extension of `ℚ_ℓ` with uniformiser `ϖ`, `X` a scheme and `R = 𝒪_{E,X}` the
completed coefficient sheaf on `X_proét`. For `n : ℕ` write `Bₙ = (𝒪_E / ϖⁿ⁺¹)_X`. The augmentation
`[R --ϖⁿ⁺¹--> R] ⟶ Bₙ[0]` of the two-term Koszul complex in degrees `-1, 0` is a
quasi-isomorphism (`WeilConjectures.PrincipalKoszulStrictReplacement.quasiIso_augmentation`), and
the chain map `(ϖ, id)` from `[R --ϖⁿ⁺²--> R]` to `[R --ϖⁿ⁺¹--> R]` commutes with the augmentations
and the reduction `Bₙ₊₁ ⟶ Bₙ`
(`WeilConjectures.PrincipalKoszulStrictReplacement.principalKoszulTransition_comp_augmentation`).

This file deduces that in the derived category `D(X_proét, 𝒪_E)` the chain map `(ϖ, id)` is the
reduction map (`AlgebraicGeometry.ProEtale.Q_map_uniformizerKoszulTransition`).
-/

@[expose] public section

universe t u

open CategoryTheory Limits WeilConjectures WeilConjectures.PrincipalKoszulStrictReplacement

namespace AlgebraicGeometry.ProEtale

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E] (X : Scheme.{t})

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local instance 20000] principalKoszulHasSheafCompose

/-- **Transition maps of the two-term resolutions**: in `D(X_proét, 𝒪_E)`, the chain map
`(ϖ, id)` from `[𝒪_{E,X} --ϖⁿ⁺²--> 𝒪_{E,X}]` to `[𝒪_{E,X} --ϖⁿ⁺¹--> 𝒪_{E,X}]` is the reduction map
`(𝒪_E / ϖⁿ⁺²)_X ⟶ (𝒪_E / ϖⁿ⁺¹)_X`, transported along the augmentation quasi-isomorphisms. -/
theorem Q_map_uniformizerKoszulTransition [HasDerivedCategory (Modules l E X)] (n : ℕ) :
    (DerivedCategory.Q (C := Modules l E X)).map (principalKoszulTransition
        (completedIntegralCommRingSheafUnrestricted l E X) (uniformizer l E X) n :
          koszul l E X (n + 1) ⟶ koszul l E X n) =
      (DerivedCategory.Q (C := Modules l E X)).map (augmentation l E X (n + 1)) ≫
        (DerivedCategory.Q (C := Modules l E X)).map
          ((CochainComplex.singleFunctor (Modules l E X) 0).map (residueStep l E X n)) ≫
        inv ((DerivedCategory.Q (C := Modules l E X)).map (augmentation l E X n)) := by
  rw [← Category.assoc, ← Functor.map_comp, IsIso.eq_comp_inv, ← Functor.map_comp,
    principalKoszulTransition_comp_augmentation]

end AlgebraicGeometry.ProEtale
