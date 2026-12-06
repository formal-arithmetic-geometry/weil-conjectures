/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Semilinear.SemilinearSingletonEvaluationMate

/-!
# Naturality of the reduction maps of strict semilinear systems

For strict semilinear systems, the reduction map `ρ(C) : A.T (C_n) ⟶ C_m` (for `m ≤ n`) is
natural in `C` (`SemilinearSections.reduction_naturality`), invertible on objects `L P` for any
left adjoint `L` of level `n` evaluation with invertible unit, and an arrow which is invertible
at level `n` between two objects with invertible reductions is invertible at level `m`.
-/

@[expose] public noncomputable section

set_option autoImplicit false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall
set_option synthInstance.maxSize 4096

universe c v r

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.SemilinearSections

variable {C : Type c} [Category.{v} C] (J : GrothendieckTopology C)
  [EssentiallySmall.{max c v r} C]
  (B : ℕ → Sheaf J CommRingCat.{max c v r}) (τ : ∀ n : ℕ, B (n + 1) ⟶ B n)

set_option backward.isDefEq.respectTransparency true in
set_option backward.defeqAttrib.useBackward true in
/-- The reduction maps of strict semilinear systems are natural. -/
theorem reduction_naturality {m n : ℕ} (h : n ≤ m)
    (A : ScalarData.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h))
    {M N : DS.{c, v, max c v r} J B τ} (f : M ⟶ N) :
    A.T.map ((e.{c, v, max c v r} J B τ m).map f) ≫
        reduction.{c, v, max c v r} J B τ h A N =
      reduction.{c, v, max c v r} J B τ h A M ≫
        (e.{c, v, max c v r} J B τ n).map f := by
  apply (A.adjunction.homEquiv _ _).injective
  rw [A.adjunction.homEquiv_naturality_left, A.adjunction.homEquiv_naturality_right]
  simp only [reduction, Equiv.apply_symm_apply]
  exact (derivedTransition.{c, v, max c v r} J B τ h).naturality f

/-- Invertibility of the reduction map is invariant under isomorphism of systems. -/
theorem isIso_reduction_iff_of_iso {m n : ℕ} (h : n ≤ m)
    (A : ScalarData.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h))
    {M N : DS.{c, v, max c v r} J B τ} (i : M ≅ N) :
    IsIso (reduction.{c, v, max c v r} J B τ h A M) ↔
      IsIso (reduction.{c, v, max c v r} J B τ h A N) := by
  have w := reduction_naturality.{c, v, r} J B τ h A i.hom
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : IsIso (A.T.map ((e.{c, v, max c v r} J B τ m).map i.hom) ≫
        reduction.{c, v, max c v r} J B τ h A N) := by
      rw [w]
      infer_instance
    exact IsIso.of_isIso_comp_left (A.T.map ((e.{c, v, max c v r} J B τ m).map i.hom)) _
  · have : IsIso (reduction.{c, v, max c v r} J B τ h A M ≫
        (e.{c, v, max c v r} J B τ n).map i.hom) := by
      rw [← w]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((e.{c, v, max c v r} J B τ n).map i.hom)

/-- For a left adjoint `L` of level `n` evaluation with invertible unit, the reduction map
of `L P` is invertible. -/
theorem isIso_reduction_obj_of_isIso_unit {m n : ℕ} (h : m ≤ n)
    (A : ScalarData.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h))
    {L : D.{c, v, max c v r} J (B n) ⥤ DS.{c, v, max c v r} J B τ}
    (adj : L ⊣ e.{c, v, max c v r} J B τ n) [IsIso adj.unit]
    (P : D.{c, v, max c v r} J (B n)) :
    IsIso (reduction.{c, v, max c v r} J B τ h A (L.obj P)) := by
  have := semilinearSingletonEvaluationMate_isIso.{c, v, r} J B τ n m h A L adj P
  exact IsIso.of_isIso_comp_left (A.T.map (adj.unit.app P)) _

/-- An arrow of strict semilinear systems which is invertible at level `n`, between two
systems whose reduction maps from `n` to `m` are invertible, is invertible at level `m`. -/
theorem isIso_e_map_of_isIso_reduction {m n : ℕ} (h : m ≤ n)
    (A : ScalarData.{c, v, max c v r} (coefficientMap.{c, v, max c v r} J B τ h))
    {M N : DS.{c, v, max c v r} J B τ} (f : M ⟶ N)
    [IsIso ((e.{c, v, max c v r} J B τ n).map f)]
    [IsIso (reduction.{c, v, max c v r} J B τ h A M)]
    [IsIso (reduction.{c, v, max c v r} J B τ h A N)] :
    IsIso ((e.{c, v, max c v r} J B τ m).map f) := by
  have : IsIso (reduction.{c, v, max c v r} J B τ h A M ≫
      (e.{c, v, max c v r} J B τ m).map f) := by
    rw [← reduction_naturality.{c, v, r} J B τ h A f]
    infer_instance
  exact IsIso.of_isIso_comp_left (reduction.{c, v, max c v r} J B τ h A M) _

end WeilConjectures.SemilinearSections
