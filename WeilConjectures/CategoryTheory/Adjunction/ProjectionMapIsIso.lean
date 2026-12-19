/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMap

/-!
# Invertibility of the right adjoint projection map

For an adjunction `F ⊣ G` whose counit is invertible (`G` is fully faithful) and an invertible
comparison `φ : F (T_D a b) ⟶ T_C (F a) (F b)`, the right adjoint projection map
`T_D (G M) L ⟶ G (T_C M (F L))` is invertible at `(M, L)` as soon as the unit of the adjunction
is invertible at `T_D (G M) L`. This is the formal part of the projection formula for a closed
immersion.

## Main statements

* `CategoryTheory.Adjunction.isIso_rightAdjointProjectionMap_app_app_of_isIso_unit`
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

open CategoryTheory Functor

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] {F : D ⥤ C} {G : C ⥤ D}
  (adj : F ⊣ G) {T_C : C ⥤ C ⥤ C} {T_D : D ⥤ D ⥤ D}
  (φ : (postcompose₂.obj F).obj T_D ⟶ (((whiskeringLeft₂ C).obj F).obj F).obj T_C)

/-- If the counit of `F ⊣ G` and the comparison `φ` are invertible, the right adjoint projection
map `T_D (G M) L ⟶ G (T_C M (F L))` is invertible at `(M, L)` as soon as the unit is invertible at
`T_D (G M) L`. -/
theorem isIso_rightAdjointProjectionMap_app_app_of_isIso_unit [IsIso adj.counit] [IsIso φ]
    (M : C) (L : D) [IsIso (adj.unit.app ((T_D.obj (G.obj M)).obj L))] :
    IsIso (((adj.rightAdjointProjectionMap φ).app M).app L) := by
  rw [rightAdjointProjectionMap_app_app, homEquiv_unit]
  infer_instance

end CategoryTheory.Adjunction
