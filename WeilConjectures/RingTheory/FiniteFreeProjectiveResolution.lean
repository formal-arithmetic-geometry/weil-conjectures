/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.RingTheory.FiniteFreeResolution
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution

/-!
# Projective resolutions by finite free modules

Every finite module over a Noetherian ring has a projective resolution whose terms are finite
free modules `R^{⊕ r}` (`ModuleCat.exists_projectiveResolution_finite_free`). This packages
`Module.exists_finite_free_resolution` as a `ProjectiveResolution` in `ModuleCat R`.
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory

namespace ModuleCat

/-- Every finite module over a Noetherian ring has a projective resolution whose terms are finite
free modules `R^{⊕ r}`. -/
theorem exists_projectiveResolution_finite_free {R : Type u} [CommRing R] [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    ∃ P : ProjectiveResolution M, ∀ i : ℕ, ∃ r : ℕ,
      Nonempty (P.complex.X i ≅ ModuleCat.of R (Fin r → R)) := by
  obtain ⟨n, ε, d, hε, h₀, hd⟩ := Module.exists_finite_free_resolution R M
  let K : ChainComplex (ModuleCat.{u} R) ℕ :=
    ChainComplex.of (fun i ↦ ModuleCat.of R (Fin (n i) → R)) (fun i ↦ ModuleCat.ofHom (d i))
      (fun i ↦ by
        ext1
        exact LinearMap.range_le_ker_iff.mp (hd i).ge)
  have hK₁₀ : K.d 1 0 ≫ ModuleCat.ofHom ε = 0 := by
    ext1
    exact LinearMap.range_le_ker_iff.mp h₀.ge
  let P : ProjectiveResolution M :=
    { complex := K
      projective i := projective_of_free (Pi.basisFun R (Fin (n i)))
      π := (ChainComplex.toSingle₀Equiv _ _).symm ⟨ModuleCat.ofHom ε, hK₁₀⟩
      quasiIso := ⟨fun i ↦ by
        cases i with
        | zero =>
          rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros']
          · refine ⟨?_, ?_⟩
            · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
              exact h₀.symm
            · rw [ModuleCat.epi_iff_surjective]
              exact hε
          all_goals rfl
        | succ i =>
          rw [quasiIsoAt_iff_exactAt']
          · rw [HomologicalComplex.exactAt_iff' _ (i + 1 + 1) (i + 1) i (by simp) (by simp),
              ShortComplex.moduleCat_exact_iff_range_eq_ker]
            simpa [K] using (hd i).symm
          · apply ChainComplex.exactAt_succ_single_obj⟩ }
  exact ⟨P, fun i ↦ ⟨n i, ⟨Iso.refl _⟩⟩⟩

end ModuleCat
