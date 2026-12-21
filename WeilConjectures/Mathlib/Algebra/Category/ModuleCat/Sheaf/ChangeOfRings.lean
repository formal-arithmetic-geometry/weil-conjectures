/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Sections of a restriction of scalars

A section of the restriction of scalars of a sheaf of modules is literally a section of the
original sheaf of modules (`SheafOfModules.restrictScalarsSection`). Restriction of scalars is
faithful (`SheafOfModules.restrictScalars_faithful`).
-/

@[expose] public section

universe w₁ w₂ w₃ w₄

open CategoryTheory

namespace SheafOfModules

/-- A section of a restriction of scalars, viewed as a section of the original module. -/
def restrictScalarsSection {C : Type w₁} [Category.{w₂} C] {J : GrothendieckTopology C}
    {R S : Sheaf J RingCat.{w₃}} (φ : R ⟶ S) (M : SheafOfModules.{w₄} S) (U : Cᵒᵖ)
    (x : ((restrictScalars φ).obj M).val.obj U) : M.val.obj U :=
  x

/-- `restrictScalarsSection` does not change the section. -/
theorem restrictScalarsSection_heq {C : Type w₁} [Category.{w₂} C] {J : GrothendieckTopology C}
    {R S : Sheaf J RingCat.{w₃}} (φ : R ⟶ S) (M : SheafOfModules.{w₄} S) (U : Cᵒᵖ)
    (x : ((restrictScalars φ).obj M).val.obj U) : restrictScalarsSection φ M U x ≍ x :=
  HEq.rfl

/-- Restriction of scalars of sheaves of modules is faithful: it does not change the underlying
morphisms of sheaves. -/
instance restrictScalars_faithful {C : Type w₁} [Category.{w₂} C] {J : GrothendieckTopology C}
    {R S : Sheaf J RingCat.{w₃}} (φ : R ⟶ S) : (restrictScalars.{w₄} φ).Faithful where
  map_injective {_ _} f g h := by
    ext U x
    exact congrArg (fun k ↦ k.val.app U x) h

end SheafOfModules
