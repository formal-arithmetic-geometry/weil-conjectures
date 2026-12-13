/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Functor.Category

/-!
# The two routes through a square of mates

Given the component data of a rectangle of mates, `CategoryTheory.mateRouteLeft` and
`CategoryTheory.mateRouteRight` are the two composite routes `cb T₀ rf J ⟶ rgb T₃ a J`. Each route
is a composite of three maps; it is invertible when its three maps are
(`CategoryTheory.isIso_mateRouteLeft`, `CategoryTheory.isIso_mateRouteRight`), and if a route
and its two outer maps are invertible, so is its middle map
(`CategoryTheory.isIso_of_isIso_mateRouteLeft`, `CategoryTheory.isIso_of_isIso_mateRouteRight`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory

section Left

variable {A₀ A₁ A₃ B₀ B₁ B₂ B₃ : Type*}
  [Category* A₀] [Category* A₁] [Category* A₃]
  [Category* B₀] [Category* B₁] [Category* B₂] [Category* B₃]
  {rf : A₁ ⥤ A₀} {T₀ : A₀ ⥤ B₀} {T₁ : A₁ ⥤ B₁}
  {rfb : B₁ ⥤ B₀} {ab : B₁ ⥤ B₃} {rgb : B₃ ⥤ B₂}
  {a : A₁ ⥤ A₃} {T₃ : A₃ ⥤ B₃}

/-- The left route in a square of mates, with endpoint types kept abstract. -/
def mateRouteLeft (cb : B₀ ⥤ B₂) (r : rf ⋙ T₀ ⟶ T₁ ⋙ rfb)
    (eb : rfb ⋙ cb ⟶ ab ⋙ rgb) (la : T₁ ⋙ ab ⟶ a ⋙ T₃) (J : A₁) :
    cb.obj (T₀.obj (rf.obj J)) ⟶ rgb.obj (T₃.obj (a.obj J)) :=
  cb.map (r.app J) ≫ eb.app (T₁.obj J) ≫ rgb.map (la.app J)

/-- The left route is invertible when its three maps are. -/
theorem isIso_mateRouteLeft (cb : B₀ ⥤ B₂) (r : rf ⋙ T₀ ⟶ T₁ ⋙ rfb)
    (eb : rfb ⋙ cb ⟶ ab ⋙ rgb) (la : T₁ ⋙ ab ⟶ a ⋙ T₃) (J : A₁)
    (hr : IsIso (r.app J)) (he : IsIso (eb.app (T₁.obj J)))
    (hl : IsIso (la.app J)) : IsIso (mateRouteLeft cb r eb la J) := by
  unfold mateRouteLeft
  infer_instance

/-- The left route detects invertibility of its middle map. -/
theorem isIso_of_isIso_mateRouteLeft (cb : B₀ ⥤ B₂) (r : rf ⋙ T₀ ⟶ T₁ ⋙ rfb)
    (eb : rfb ⋙ cb ⟶ ab ⋙ rgb) (la : T₁ ⋙ ab ⟶ a ⋙ T₃) (J : A₁)
    (h : IsIso (mateRouteLeft cb r eb la J)) (hr : IsIso (r.app J))
    (hl : IsIso (la.app J)) : IsIso (eb.app (T₁.obj J)) := by
  unfold mateRouteLeft at h
  have : IsIso (eb.app (T₁.obj J) ≫ rgb.map (la.app J)) :=
    IsIso.of_isIso_comp_left (cb.map (r.app J)) _
  exact IsIso.of_isIso_comp_right _ (rgb.map (la.app J))

end Left

section Right

variable {A₀ A₁ A₂ A₃ B₀ B₂ B₃ : Type*}
  [Category* A₀] [Category* A₁] [Category* A₂] [Category* A₃]
  [Category* B₀] [Category* B₂] [Category* B₃]
  {rf : A₁ ⥤ A₀} {c : A₀ ⥤ A₂} {rg : A₃ ⥤ A₂}
  {a : A₁ ⥤ A₃} {T₀ : A₀ ⥤ B₀} {T₃ : A₃ ⥤ B₃}
  {cb : B₀ ⥤ B₂} {rgb : B₃ ⥤ B₂}

/-- The right route in a square of mates, with endpoint types kept abstract. -/
def mateRouteRight (T₂ : A₂ ⥤ B₂) (lc : T₀ ⋙ cb ⟶ c ⋙ T₂)
    (e : rf ⋙ c ⟶ a ⋙ rg) (t : rg ⋙ T₂ ⟶ T₃ ⋙ rgb) (J : A₁) :
    cb.obj (T₀.obj (rf.obj J)) ⟶ rgb.obj (T₃.obj (a.obj J)) :=
  lc.app (rf.obj J) ≫ T₂.map (e.app J) ≫ t.app (a.obj J)

/-- The right route is invertible when its three maps are. -/
theorem isIso_mateRouteRight (T₂ : A₂ ⥤ B₂) (lc : T₀ ⋙ cb ⟶ c ⋙ T₂)
    (e : rf ⋙ c ⟶ a ⋙ rg) (t : rg ⋙ T₂ ⟶ T₃ ⋙ rgb) (J : A₁)
    (hlc : IsIso (lc.app (rf.obj J))) (he : IsIso (e.app J)) (ht : IsIso (t.app (a.obj J))) :
    IsIso (mateRouteRight T₂ lc e t J) := by
  unfold mateRouteRight
  infer_instance

/-- The right route detects invertibility of the image of its middle map. -/
theorem isIso_of_isIso_mateRouteRight (T₂ : A₂ ⥤ B₂) (lc : T₀ ⋙ cb ⟶ c ⋙ T₂)
    (e : rf ⋙ c ⟶ a ⋙ rg) (t : rg ⋙ T₂ ⟶ T₃ ⋙ rgb) (J : A₁)
    (h : IsIso (mateRouteRight T₂ lc e t J)) (hlc : IsIso (lc.app (rf.obj J)))
    (ht : IsIso (t.app (a.obj J))) : IsIso (T₂.map (e.app J)) := by
  unfold mateRouteRight at h
  have : IsIso (T₂.map (e.app J) ≫ t.app (a.obj J)) :=
    IsIso.of_isIso_comp_left (lc.app (rf.obj J)) _
  exact IsIso.of_isIso_comp_right _ (t.app (a.obj J))

end Right

end CategoryTheory
