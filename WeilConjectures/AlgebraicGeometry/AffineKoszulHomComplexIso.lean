/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import WeilConjectures.Algebra.Homology.HomComplex
public import WeilConjectures.RingTheory.KoszulDualComplex
public import Mathlib.AlgebraicGeometry.Modules.Tilde
import WeilConjectures.AlgebraicGeometry.AffineFiniteFreeDualComplexComparison
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-! # Complex comparison in finite free affine Koszul coordinates

## References

* Stacks Project, Tag 0BQZ
-/

@[expose] public section

universe u
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry

/-- Hom from the sheafified Koszul complex into the structure sheaf is
isomorphic to the sheafified integer-indexed signed dual Koszul complex
(Stacks, Tags 0BQZ and 01HV). -/
theorem affine_koszul_hom_complex_iso
    {Y : Scheme.{u}} (U : Y.affineOpens) (n : ℕ) (f : Fin n → Γ(Y, U.val)) :
    let T := tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom
    let E := (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      ((ExteriorAlgebra.koszulComplex (Γ(Y, U.val) : Type u) n f).extend
        ComplexShape.embeddingDownNat)
    Nonempty (homComplex (R := U.val.toScheme.toRingedSpace.sheaf) E
      ((CochainComplex.singleFunctor U.val.toScheme.Modules 0).obj
        (SheafOfModules.unit U.val.toScheme.ringCatSheaf)) ≅
      (T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (ExteriorAlgebra.koszulDualCochainComplex
          (Γ(Y, U.val) : Type u) n f)) := by
  classical
  let T := tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom
  let K := ExteriorAlgebra.koszulComplex (Γ(Y, U.val) : Type u) n f
  have hfree (q : ℕ) : Module.Free Γ(Y, U.val) (K.X q) := by
    exact Module.Free.of_basis
      ((Finsupp.basisSingleOne : Module.Basis (Fin n) Γ(Y, U.val)
        (Fin n →₀ Γ(Y, U.val))).exteriorPower q)
  have hfinite (q : ℕ) : Module.Finite Γ(Y, U.val) (K.X q) := by
    exact Module.Finite.of_basis
      ((Finsupp.basisSingleOne : Module.Basis (Fin n) Γ(Y, U.val)
        (Fin n →₀ Γ(Y, U.val))).exteriorPower q)
  obtain ⟨a⟩ := homComplex_to_single_iso (R := U.val.toScheme.toRingedSpace.sheaf)
    ((T.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (K.extend ComplexShape.embeddingDownNat))
    (SheafOfModules.unit U.val.toScheme.ringCatSheaf)
  obtain ⟨b⟩ := affine_finite_free_dual_complex_comparison U K hfree hfinite
  exact ⟨a ≪≫ b⟩

end AlgebraicGeometry
