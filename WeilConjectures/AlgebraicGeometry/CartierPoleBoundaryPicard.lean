/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module
public import WeilConjectures.AlgebraicGeometry.CartierReductionData
import WeilConjectures.AlgebraicGeometry.SupportedDivisorTorsorClass

/-!
# The pole boundary of a Cartier divisor is the class of `O(D)`

For a closed immersion `i : D ⟶ T` with invertible ideal, the pole extension
`0 → 𝔾ₘ → E → i_* ℤ → 0` has class `β`, and pulling `β` back along the supported integral
unit `ℤ ⟶ i_* ℤ` gives the class of `O(D)`, the dual of the ideal, in `H¹(T, 𝔾ₘ)`.

## Main statements

* `AlgebraicGeometry.Etale.supportedIntegralUnit_comp_cartierPoleBoundary`: the supported unit
  followed by the pole boundary is the class of `O(D)` in the cohomological Picard group.

## References

* [Stacks, Tag 0A45]
-/

@[expose] public noncomputable section
set_option autoImplicit false
universe u
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.Etale

/-- The supported integral unit followed by the pole boundary of a Cartier divisor `D` is the
class of `O(D)` in `H¹(T, 𝔾ₘ)`. -/
theorem supportedIntegralUnit_comp_cartierPoleBoundary {D T : Scheme.{u}} (i : D ⟶ T)
    [IsClosedImmersion i] (hI : i.ker.IsInvertible) :
    (Ext.mk₀ (supportedIntegralUnit i)).comp (cartierPoleBoundary i hI) (zero_add 1) =
      Scheme.Pic.toCohomologicalPicardGroup T (@Scheme.Pic.ofIsInvertible _
        (Scheme.Modules.dual i.ker.toModules) hI.isInvertible_dual_toModules) := by
  let := hI.isInvertible_dual_toModules
  let := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible
    (Scheme.Modules.dual i.ker.toModules)
  let W : T.Opens :=
    ⟨(Set.range i.base)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  obtain ⟨τ, E, a, b, hab, hE, f, hτ, hf, hb, hzero, hext⟩ :=
    (Classical.choose_spec (cartierPoleBoundary_existsUnique i hI)).1 W rfl
  have hβ : cartierPoleBoundary i hI = hE.extClass := hext
  rw [hβ]
  exact (toCohomologicalPicardGroup_dual_eq_comp_extClass i hE f hf hb).symm

end AlgebraicGeometry.Etale
