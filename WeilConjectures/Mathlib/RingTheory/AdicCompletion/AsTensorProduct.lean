/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.Algebra.Module.Projective

/-!
# Finiteness of adic completions

If `M ⧸ I M` is a finite `R`-module, then the `I`-adic completion of `M` is a finite module over
the `I`-adic completion of `R` (`AdicCompletion.finite_of_finite_quotient`): lift generators of
`M ⧸ I M` to a map from a finite free module, whose completion is then surjective.
-/

@[expose] public section

set_option autoImplicit false

namespace AdicCompletion

variable {R : Type*} [CommRing R] (I : Ideal R) {M : Type*} [AddCommGroup M] [Module R M]

/-- If `M ⧸ I M` is finite over `R`, then the `I`-adic completion of `M` is finite over the
`I`-adic completion of `R`. -/
theorem finite_of_finite_quotient (h : Module.Finite R (M ⧸ (I • ⊤ : Submodule R M))) :
    Module.Finite (AdicCompletion I R) (AdicCompletion I M) := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R (M ⧸ (I • ⊤ : Submodule R M))
  obtain ⟨f, hf⟩ := Module.projective_lifting_property (I • ⊤ : Submodule R M).mkQ g
    (Submodule.mkQ_surjective _)
  have : Module.Finite (AdicCompletion I R) (AdicCompletion I (Fin n → R)) :=
    Module.Finite.of_surjective _ (ofTensorProduct_surjective_of_finite I (Fin n → R))
  exact Module.Finite.of_surjective _ (map_surjective_of_mkQ_comp_surjective (hf ▸ hg))

end AdicCompletion
