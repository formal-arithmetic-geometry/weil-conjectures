/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf

/-!
# Sections of maps of sheaves of modules

Small lemmas for computing maps of sheaves of modules on sections: the transport along an equality
of objects is the identity on sections up to `HEq`, and composites are computed map by map.
-/

@[expose] public section

universe v u w

open CategoryTheory

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- The transport along an equality of sheaves of modules is the identity on sections, up to
`HEq`. -/
theorem eqToHom_val_app_heq {A B : SheafOfModules.{w} R} (e : A = B) (U : Cᵒᵖ)
    (z : A.val.obj U) : HEq ((eqToHom e).val.app U z) z := by
  subst e
  rfl

/-- A composite of four maps of sheaves of modules on a section, computed map by map. -/
theorem comp₄_val_app {A B D F G : SheafOfModules.{w} R} (a : A ⟶ B) (b : B ⟶ D) (c : D ⟶ F)
    (d : F ⟶ G) {V : Cᵒᵖ} {s : A.val.obj V} {s₁ : B.val.obj V} {s₂ : D.val.obj V}
    {s₃ : F.val.obj V} {t : G.val.obj V} (ha : a.val.app V s = s₁) (hb : b.val.app V s₁ = s₂)
    (hc : c.val.app V s₂ = s₃) (hd : d.val.app V s₃ = t) :
    (a ≫ b ≫ c ≫ d).val.app V s = t := by
  subst ha hb hc hd
  rfl

/-- A composite of five maps of sheaves of modules on a section, computed map by map. -/
theorem comp₅_val_app {A B D F G H : SheafOfModules.{w} R} (a : A ⟶ B) (b : B ⟶ D)
    (c : D ⟶ F) (d : F ⟶ G) (e : G ⟶ H) {V : Cᵒᵖ} {s : A.val.obj V} {s₁ : B.val.obj V}
    {s₂ : D.val.obj V} {s₃ : F.val.obj V} {s₄ : G.val.obj V} {t : H.val.obj V}
    (ha : a.val.app V s = s₁) (hb : b.val.app V s₁ = s₂) (hc : c.val.app V s₂ = s₃)
    (hd : d.val.app V s₃ = s₄) (he : e.val.app V s₄ = t) :
    (a ≫ b ≫ c ≫ d ≫ e).val.app V s = t := by
  subst ha hb hc hd he
  rfl

end SheafOfModules
