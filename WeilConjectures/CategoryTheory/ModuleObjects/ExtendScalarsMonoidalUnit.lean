/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsMonoidal

/-!
# The unit map of the extension of scalars of module objects

For a morphism `φ : R ⟶ S` of commutative algebra objects, the unit of `S ⊗_R - ⊣ Res` at the
unit, followed by `Res` of the unit comparison `S ⊗_R R ≅ S`, is `φ` as a morphism of
`R`-modules `R ⟶ Res S` (`CategoryTheory.Mod.extendRestrictAdjunction_unit_app_comp_map_η`).
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {R S : C} [MonObj R] [MonObj S] [IsCommMonObj R] [IsCommMonObj S] (φ : R ⟶ S) [IsMonHom φ]

/-- The unit of `S ⊗_R - ⊣ Res` at the unit, followed by `Res` of the unit comparison
`S ⊗_R R ≅ S`, is `φ` as a morphism of `R`-modules `R ⟶ Res S`. -/
lemma extendRestrictAdjunction_unit_app_comp_map_η :
    letI := extendScalarsMonoidal φ
    (extendRestrictAdjunction φ).unit.app (𝟙_ _) ≫
      (comap φ).map (Functor.OplaxMonoidal.η (extendScalars φ)) = comapUnitHom φ := by
  let := comapLaxMonoidal φ
  have h := ((extendRestrictAdjunction φ).homEquiv _ _).apply_symm_apply (comapUnitHom φ)
  rw [Adjunction.homEquiv_unit] at h
  exact h

end CategoryTheory.Mod
