/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.CharP.Algebra
public import WeilConjectures.AlgebraicGeometry.FiniteFieldFiber

/-!
# The characteristic of a finite-field datum

For a finite-field datum `D`, the algebraic closure `D.k` of the finite field `D.k₀` has
characteristic `D.p`.
-/

@[expose] public section

universe u

namespace WeilConjectures.FiniteFieldDatum

/-- The algebraic closure `k` of the finite field `k₀` has characteristic `p`. -/
theorem charP_k (D : FiniteFieldDatum.{u}) : CharP D.k D.p := by
  let : Fintype D.k₀ := Fintype.ofFinite D.k₀
  have : Fact D.p.Prime := ⟨D.prime⟩
  have : CharP D.k₀ D.p := charP_of_card_eq_prime_pow (by
    rw [← Nat.card_eq_fintype_card, D.card_base, D.cardinality_eq])
  exact charP_of_injective_algebraMap (algebraMap D.k₀ D.k).injective D.p

end WeilConjectures.FiniteFieldDatum
