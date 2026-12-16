/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.EllAdicRationalization
public import WeilConjectures.TateTwist.Integral

/-!
# The inclusion `𝒪̲_E ⟶ ℚ̲̄_ℓ` factors through `E̲`

For a finite subextension `E ⊆ ℚ̄_ℓ` of `ℚ_ℓ`, the inclusions `𝒪̲_E ⟶ E̲ ⟶ ℚ̲̄_ℓ` of condensed
ring objects compose to the inclusion `𝒪̲_E ⟶ ℚ̲̄_ℓ`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace Profinite

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : PadicAlgCl.FiniteIntermediateField ℓ)

/-- The inclusions `𝒪̲_E ⟶ E̲ ⟶ ℚ̲̄_ℓ` compose to the inclusion `𝒪̲_E ⟶ ℚ̲̄_ℓ`. -/
lemma padicIntegersRingObjToContinuousMapRingObj_comp_padicSubfieldRingObjToPadicAlgCl :
    AlgebraicGeometry.ProEtale.padicIntegersRingObjToContinuousMapRingObj.{u} ℓ E ≫
        padicSubfieldRingObjToPadicAlgCl ℓ E =
      padicIntegersRingObjToPadicAlgCl ℓ E.val := by
  rw [AlgebraicGeometry.ProEtale.padicIntegersRingObjToContinuousMapRingObj,
    padicSubfieldRingObjToPadicAlgCl, padicIntegersRingObjToPadicAlgCl, ← Functor.map_comp]
  rfl

end Profinite
