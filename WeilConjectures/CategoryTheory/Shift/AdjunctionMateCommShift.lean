/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# The mate of the commutation of a left adjoint with shifts

For an adjunction `F ⊣ G` commuting with shifts, the mate of the commutation
`shift a ⋙ F ≅ F ⋙ shift a` of the left adjoint with the shift is the inverse of the commutation
`shift a ⋙ G ≅ G ⋙ shift a` of the right adjoint (`Adjunction.mateEquiv_commShiftIso_hom`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open Category

variable {C D A : Type*} [Category* C] [Category* D] [AddMonoid A] [HasShift C A]
  [HasShift D A] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift A] [G.CommShift A]
  [adj.CommShift A]

/-- For an adjunction commuting with shifts, the mate of the commutation of the left adjoint with
the shift by `a` is the inverse of the commutation of the right adjoint with the shift. -/
theorem mateEquiv_commShiftIso_hom (a : A) :
    mateEquiv adj adj (F.commShiftIso a).hom = (G.commShiftIso a).inv := by
  ext Y
  simp [mateEquiv, shift_counit_app]

end CategoryTheory.Adjunction
