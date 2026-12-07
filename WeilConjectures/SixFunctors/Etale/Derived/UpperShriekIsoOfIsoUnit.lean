/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekIsoCounit
public import WeilConjectures.SixFunctors.Etale.Derived.UpperStarLowerStarIsoUnit

/-!
# `Re^! ≅ Le^*` and the units of `Re_! ⊣ Re^!` and `Le^* ⊣ Re_*`

For an isomorphism of schemes `e : X ≅ Y`, the identification `Re^! ≅ Le^*`
(`AlgebraicGeometry.Etale.rightDerivedUpperShriekIsoOfIso`) carries the unit of `Re_! ⊣ Re^!`,
read through `Re_! ≅ Re_*`, to the inverse of the counit of `Le^* ⊣ Re_*`
(`AlgebraicGeometry.Etale.unit_app_comp_rightDerivedUpperShriekIsoOfIso_hom_app_comp_counit_app`).
-/

@[expose] public section

universe u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable (Λ : Type (u + 1)) [CommRing Λ] [Finite Λ]

/-- For an isomorphism of schemes `e : X ≅ Y`, the identification `Re^! ≅ Le^*` at `Re_* N`
followed by the counit of `Le^* ⊣ Re_*`, transported along `Re_* ≅ L(e⁻¹)^*`. -/
lemma rightDerivedUpperShriekIsoOfIso_hom_app_comp_counit_app {X Y : Scheme.{u}}
    (e : X ≅ Y) (N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekIsoOfIso Λ e).hom.app
        ((R((e.hom)_*[ModuleCat.{u + 1} Λ])).obj N) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.hom).counit.app N =
      (R(e.hom)^![Λ]).map
        ((rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e).hom.app N) ≫
      (rightDerivedUpperShriekIsoOfIso Λ e).hom.app _ ≫
      (L((e.hom)^*[ModuleCat.{u + 1} Λ])).map
        ((rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e).inv.app N) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.hom).counit.app N := by
  simp

/-- For an isomorphism of schemes `e : X ≅ Y`, the composite
`N ⟶ Re^! Re_! N ≅ Re^! Re_* N ≅ Le^* Re_* N ⟶ N` of the unit of `Re_! ⊣ Re^!`, the
identification `Re_! ≅ Re_*`, the identification `Re^! ≅ Le^*` and the counit of `Le^* ⊣ Re_*` is
the identity. -/
lemma unit_app_comp_rightDerivedUpperShriekIsoOfIso_hom_app_comp_counit_app {X Y : Scheme.{u}}
    (e : X ≅ Y) (N : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedUpperShriekAdjunction Λ e.hom).unit.app N ≫
      (R(e.hom)^![Λ]).map
        ((rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) e.hom).hom.app N) ≫
      (rightDerivedUpperShriekIsoOfIso Λ e).hom.app ((R((e.hom)_*[ModuleCat.{u + 1} Λ])).obj N) ≫
      (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.hom).counit.app N = 𝟙 N := by
  have h := Adjunction.unit_rightAdjointUniq_hom_app
    ((rightDerivedUpperShriekAdjunction Λ e.hom).ofNatIsoLeft
      (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) e.hom ≪≫
        rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e))
    ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.inv).ofNatIsoRight
      (rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e.symm)) N
  simp only [Adjunction.ofNatIsoLeft_unit, Adjunction.ofNatIsoRight_unit, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.trans_hom,
    Functor.map_comp, Category.assoc] at h
  have hl := rightDerivedLowerStarIsoLeftDerivedUpperStarInv_hom_app_comp_counit_comp_unit
    (ModuleCat.{u + 1} Λ) e.symm N
  have hn := (rightDerivedUpperShriekIsoOfIso Λ e).hom.naturality
    ((rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e).hom.app N)
  have hr := derivedUpperStarLowerStarAdjunction_unit_app_comp_of_iso Λ e.symm N
  have hJ : rightDerivedUpperShriekIsoOfIso Λ e =
      ((rightDerivedUpperShriekAdjunction Λ e.hom).ofNatIsoLeft
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) e.hom ≪≫
          rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e)).rightAdjointUniq
      ((derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) e.inv).ofNatIsoRight
        (rightDerivedLowerStarIsoLeftDerivedUpperStarInv (ModuleCat.{u + 1} Λ) e.symm)) := rfl
  rw [← hJ] at h
  clear hJ
  simp only [Iso.symm_hom, Iso.symm_inv, Iso.symm_symm_eq] at hl hr
  have aux {A B C D : _root_.DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))}
      (f : A ⟶ B) (g₁ : B ⟶ C) (g₂ : C ⟶ D) (g₃ : D ⟶ A) (k : B ⟶ A)
      (hg : g₁ ≫ g₂ ≫ g₃ ≫ f = 𝟙 B) (hk : f ≫ k = 𝟙 A) : f ≫ g₁ ≫ g₂ ≫ g₃ = 𝟙 A := by
    rw [← Category.comp_id (f ≫ g₁ ≫ g₂ ≫ g₃), ← hk]
    simp only [Category.assoc]
    rw [reassoc_of% hg, hk]
  have key := aux _ _ _ _ _ hl hr
  rw [rightDerivedUpperShriekIsoOfIso_hom_app_comp_counit_app, reassoc_of% h, key]
  rfl

end AlgebraicGeometry.Etale
