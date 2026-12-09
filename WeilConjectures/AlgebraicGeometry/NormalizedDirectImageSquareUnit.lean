/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module
public import WeilConjectures.AlgebraicGeometry.DerivedDirectImageSquareMate
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Comp
import WeilConjectures.AlgebraicGeometry.NormalizedDirectImageSquarePaste
/-! # Right-derived unit normalization of direct-image squares

## References

* [Stacks, Tag 0D5T]
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option cleanup.letToHave false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option synthInstance.maxSize 2048
universe u w
open CategoryTheory CategoryTheory.Limits
namespace AlgebraicGeometry

/-- A square of natural transformations out of a whiskered unit commutes as soon as it
commutes componentwise. It is stated over abstract functors, so that applying it compares
the concrete derived functors only at the level of functors and never unfolds `eqToHom`. -/
private theorem whiskerLeft_square_of_app {A B D E : Type*} [Category A] [Category B]
    [Category D] [Category E] {M₁ M₂ : A ⥤ B} {QA : A ⥤ D} {QB : B ⥤ E}
    {R₁ R₂ S₁ S₂ : D ⥤ E} (U₁ : M₁ ⋙ QB ⟶ QA ⋙ R₁) (U₂ : M₂ ⋙ QB ⟶ QA ⋙ R₂)
    (c₁ : R₁ ≅ S₁) (p : S₁ = S₂) (c₂ : R₂ ≅ S₂) (θ : M₁ ⟶ M₂)
    (H : ∀ K, U₁.app K ≫ c₁.hom.app (QA.obj K) ≫ eqToHom (Functor.congr_obj p (QA.obj K)) ≫
      c₂.inv.app (QA.obj K) = QB.map (θ.app K) ≫ U₂.app K) :
    U₁ ≫ Functor.whiskerLeft QA (c₁ ≪≫ eqToIso p ≪≫ c₂.symm).hom =
      Functor.whiskerRight θ QB ≫ U₂ := by
  ext K
  simpa only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.trans_hom,
    Iso.symm_hom, eqToIso.hom, eqToHom_app] using H K

variable [∀ Z : Scheme.{u},
  HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Z.toRingedSpace))]
local instance (Z : Scheme.{u}) : Category Z.Modules :=
  inferInstanceAs (Category (SheafOfModules.{u} (moduleRings Z.toRingedSpace)))
local instance (Z : Scheme.{u}) : Abelian Z.Modules :=
  inferInstanceAs (Abelian (SheafOfModules.{u} (moduleRings Z.toRingedSpace)))
local instance (Z : Scheme.{u}) : HasDerivedCategory.{w} Z.Modules :=
  inferInstanceAs (HasDerivedCategory.{w}
    (SheafOfModules.{u} (moduleRings Z.toRingedSpace)))

local instance (Z : Scheme.{u}) : IsGrothendieckAbelian.{u} Z.Modules :=
  SheafOfModules.isGrothendieckAbelian _
local instance (Z : Scheme.{u}) : Abelian.HasKInjectiveResolutions Z.Modules :=
  Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local irreducible] Functor.rightDerivedFunctor Functor.rightDerivedFunctorUnit
  DerivedCategory.Qh

/-- The normalized right-adjoint square is determined by the pasted right-derived
units of its two ordinary direct-image paths (Stacks, Tag 0D5T). -/
theorem normalizedDirectImageSquare_unit
    {X Y X' Y' : Scheme.{u}}
    (f : X ⟶ Y) (f' : X' ⟶ Y') (g : Y' ⟶ Y) (gX : X' ⟶ X)
    (h : gX ≫ f = f' ≫ g) :
    let e₀ := Scheme.Modules.pushforwardComp gX f ≪≫
      Scheme.Modules.pushforwardCongr h ≪≫ (Scheme.Modules.pushforwardComp f' g).symm
    let e := schemeNormalizedDirectImageCompIso gX f ≪≫
      eqToIso (congrArg (fun t ↦ schemeDerivedDirectImage t) h) ≪≫
      (schemeNormalizedDirectImageCompIso f' g).symm
    Functor.rightDerivedFunctorCompUnit (Scheme.Modules.pushforward gX)
      (Scheme.Modules.pushforward f) ≫
      Functor.whiskerLeft DerivedCategory.Qh e.hom =
    Functor.whiskerRight (NatTrans.mapHomotopyCategory e₀.hom (.up ℤ))
      DerivedCategory.Qh ≫
      Functor.rightDerivedFunctorCompUnit (Scheme.Modules.pushforward f')
        (Scheme.Modules.pushforward g) := by
  -- Rewrite `(eqToHom _).app _` away before matching: comparing it across the two spellings
  -- of the derived categories makes the kernel unfold `eqToHom`.
  have H := fun K ↦ normalizedDirectImageSquare_component f f' g gX h K
    (normalizedDirectImageCompUnit gX f K) (normalizedDirectImageCompUnit f' g K)
    (directImageSquare_unit_transport gX f f' g h K)
  simp only [eqToHom_app] at H
  exact (whiskerLeft_square_of_app _ _ _ _ _ _ H :)


end AlgebraicGeometry
