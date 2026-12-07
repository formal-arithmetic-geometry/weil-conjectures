/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit

/-!
# The rotated short complex of a mapping cone is short exact

The degreewise split short complex `0 → L → Cone(γ) → K⟦1⟧ → 0` attached to `γ : K ⟶ L` is short
exact (`CochainComplex.mappingCone.shortExact_triangleRotateShortComplex`).
-/

@[expose] public section

open CategoryTheory

namespace CochainComplex.mappingCone

variable {C : Type*} [Category* C] [Abelian C]

/-- The short complex `0 → L → Cone(γ) → K⟦1⟧ → 0` is short exact. -/
lemma shortExact_triangleRotateShortComplex {K L : CochainComplex C ℤ} (γ : K ⟶ L) :
    (triangleRotateShortComplex γ).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    (triangleRotateShortComplexSplitting γ n).shortExact

end CochainComplex.mappingCone
