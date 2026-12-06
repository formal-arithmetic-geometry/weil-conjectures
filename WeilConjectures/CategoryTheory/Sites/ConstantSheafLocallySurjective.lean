/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Ring.Basic

/-!
# Constant sheaves of surjective ring maps

The constant sheaf functor sends a surjective map of commutative rings to a locally surjective
morphism of sheaves.
-/

@[expose] public section

set_option autoImplicit false

universe u

open CategoryTheory

namespace CategoryTheory

/-- The image of a surjective ring map under the constant sheaf functor is locally
surjective. -/
theorem constantSheaf_map_isLocallySurjective {C : Type*} [Category C]
    (J : GrothendieckTopology C) [HasWeakSheafify J CommRingCat.{u}]
    [J.WEqualsLocallyBijective CommRingCat.{u}] {A B : CommRingCat.{u}} (q : A ⟶ B)
    (hq : Function.Surjective q) :
    Presheaf.IsLocallySurjective J ((constantSheaf J CommRingCat.{u}).map q).hom := by
  have : Presheaf.IsLocallySurjective J ((Functor.const Cᵒᵖ).map q) :=
    Presheaf.isLocallySurjective_of_surjective J _ (fun _ ↦ hq)
  exact Presheaf.isLocallySurjective_of_isLocallySurjective_fac J
    (f₁ := toSheafify J ((Functor.const Cᵒᵖ).obj A))
    (f₃ := (Functor.const Cᵒᵖ).map q ≫ toSheafify J ((Functor.const Cᵒᵖ).obj B))
    ((sheafificationAdjunction J CommRingCat.{u}).unit.naturality _).symm

end CategoryTheory
