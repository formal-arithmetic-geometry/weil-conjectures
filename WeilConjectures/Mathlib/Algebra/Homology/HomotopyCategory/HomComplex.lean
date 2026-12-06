/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex

/-!
# Complements on the hom complex

The type `CochainComplex.HomComplex.Triplet n` of pairs of integers `(p, q)` with
`p + n = q` is countable, since `p` determines `q`. A cochain out of a degreewise projective
complex lifts along a degreewise epimorphism
(`CochainComplex.HomComplex.Cochain.exists_comp_ofHom_eq_of_epi`).
-/

@[expose] public section

namespace CochainComplex.HomComplex

instance (n : ℤ) : Countable (Triplet n) :=
  Function.Injective.countable (f := Triplet.p) fun ⟨_, _, h⟩ ⟨_, _, h'⟩ e ↦ by
    subst e h h'
    rfl

namespace Cochain

open CategoryTheory

variable {C : Type*} [CategoryTheory.Category C] [CategoryTheory.Preadditive C]

/-- A cochain with values in the target of a degreewise epimorphism `g`, out of a degreewise
projective complex, lifts along `g`. -/
lemma exists_comp_ofHom_eq_of_epi {P X Y : CochainComplex C ℤ} [∀ n, Projective (P.X n)]
    (g : X ⟶ Y) [∀ n, Epi (g.f n)] {n : ℤ} (y : Cochain P Y n) :
    ∃ x : Cochain P X n, x.comp (Cochain.ofHom g) (add_zero n) = y :=
  ⟨Cochain.mk fun p q hpq ↦ Projective.factorThru (y.v p q hpq) (g.f q), by
    ext p q hpq
    simp⟩

end Cochain

end CochainComplex.HomComplex
