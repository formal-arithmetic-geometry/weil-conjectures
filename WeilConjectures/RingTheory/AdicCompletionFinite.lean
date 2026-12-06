/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Complete modules with finite reduction as finite modules over the completion

An `I`-adically complete `A`-module `N` with `N ⧸ I N` finite is, as an `A`-module, the
restriction of scalars of a finite module over `AdicCompletion I A`, namely its own completion
(`ModuleCat.exists_finite_adicCompletion_iso`).
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace ModuleCat

/-- An `I`-adically complete `A`-module `N` with `N ⧸ I N` finite is isomorphic to the restriction
of scalars of a finite `AdicCompletion I A`-module. -/
theorem exists_finite_adicCompletion_iso {A : Type u} [CommRing A] (I : Ideal A)
    (N : ModuleCat.{u} A) (hN : IsAdicComplete I N)
    (hfin : Module.Finite A (N ⧸ (I • ⊤ : Submodule A N))) :
    ∃ N' : ModuleCat.{u} (AdicCompletion I A), Module.Finite (AdicCompletion I A) N' ∧
      Nonempty (N ≅ (ModuleCat.restrictScalars (algebraMap A (AdicCompletion I A))).obj N') := by
  exact ⟨ModuleCat.of _ (AdicCompletion I N), AdicCompletion.finite_of_finite_quotient I hfin,
    ⟨LinearEquiv.toModuleIso
      { AdicCompletion.ofLinearEquiv I N with
        map_smul' a x := ((AdicCompletion.ofLinearEquiv I N).map_smul a x).trans
          (algebraMap_smul (AdicCompletion I A) a _).symm }⟩⟩

end ModuleCat
