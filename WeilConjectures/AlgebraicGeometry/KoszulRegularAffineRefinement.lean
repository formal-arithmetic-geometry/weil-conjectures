/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.RingTheory.KoszulRegularSequence
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module

import WeilConjectures.RingTheory.KoszulRegularFlatBaseChange
import Mathlib.RingTheory.Flat.Localization

/-! # Refining regular affine charts

## References

* Stacks Project, Tags 062H and 01I1.
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory
namespace AlgebraicGeometry

/-- A regular affine chart can be refined inside another affine neighborhood. -/
theorem koszulRegularImmersion_affine_refinement
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    (U U' : Y.affineOpens) (z : Z) (hz : i z ∈ U.val) (hz' : i z ∈ U'.val)
    (hU : ∃ (m : ℕ) (f : Fin m → Γ(Y, U.val)),
      Ideal.span (Set.range f) = i.ker.ideal U ∧
        RingTheory.Sequence.IsKoszulRegular f) :
    ∃ U₀ : Y.affineOpens, i z ∈ U₀.val ∧ U₀.val ≤ U.val ∧ U₀.val ≤ U'.val ∧
      ∃ (m : ℕ) (f : Fin m → Γ(Y, U₀.val)),
        Ideal.span (Set.range f) = i.ker.ideal U₀ ∧
          RingTheory.Sequence.IsKoszulRegular f := by
  obtain ⟨m, f, hf, hreg⟩ := hU
  obtain ⟨s, hs, hzs⟩ := U.property.exists_basicOpen_le ⟨i z, hz'⟩ hz
  let U₀ : Y.affineOpens := Y.affineBasicOpen s
  let A := (Γ(Y, U.val) : Type u)
  let S := (Γ(Y, U₀.val) : Type u)
  let : Algebra A S := (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op).hom.toAlgebra
  have : IsLocalization.Away s S := U.property.isLocalization_basicOpen s
  have : Module.Flat A S := IsLocalization.flat S (Submonoid.powers s)
  refine ⟨U₀, hzs, Y.basicOpen_le s, hs, m, algebraMap A S ∘ f, ?_,
    RingTheory.Sequence.isKoszulRegular_of_flat A S m f hreg⟩
  rw [← i.ker.map_ideal (U := U₀) (V := U) (Y.basicOpen_le s), ← hf,
    Ideal.map_span]
  congr 1
  exact Set.range_comp _ _

end AlgebraicGeometry
