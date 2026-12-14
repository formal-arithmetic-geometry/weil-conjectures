/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import WeilConjectures.AlgebraicGeometry.Modules.FlatPullbackStalk

/-! # Scalar compatibility of the explicit affine stalk transport

## References

* Stacks Project, Tags 01BH and 01HV
-/

@[expose] public section

set_option autoImplicit false
universe u
open CategoryTheory
namespace AlgebraicGeometry


set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The inverse stalk ring map acts on germs through the inverse section-ring map. -/
private theorem inverse_stalkMap_germ
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (x : X)
    (U : X.Opens) (hx : x ∈ U) (r : Γ(X, U)) :
    (inv (j.stalkMap x)) (X.presheaf.germ U x hx r) =
      Y.presheaf.germ (j ''ᵁ U) (j x) (by simpa) ((j.appIso U).inv r) := by
  apply (ConcreteCategory.bijective_of_isIso (j.stalkMap x)).1
  simp only [IsIso.inv_hom_id_apply]
  rw [Scheme.Hom.germ_stalkMap_apply]
  change X.presheaf.germ U x hx r =
    ((j.appIso U).inv ≫ j.app _ ≫ X.presheaf.germ _ x _) r
  rw [Scheme.Hom.appIso_inv_app_assoc]
  exact (X.presheaf.germ_res_apply (eqToHom (j.preimage_image_eq U)) x
    (by simpa) r).symm

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The additive restriction-stalk comparison is semilinear over the inverse stalk map. -/
private theorem restriction_stalk_smul
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (x : X) (M : Y.Modules)
    (r : X.presheaf.stalk x)
    (m : ((Scheme.Modules.restrictFunctor j).obj M).presheaf.stalk x) :
    (Scheme.Modules.restrictStalkNatIso j x).hom.app M (r • m) =
      (inv (j.stalkMap x)) r •
        (show M.presheaf.stalk (j x) from
          (Scheme.Modules.restrictStalkNatIso j x).hom.app M m) := by
  let N := (Scheme.Modules.restrictFunctor j).obj M
  obtain ⟨U, hxU, r, rfl⟩ := X.presheaf.exists_germ_eq r
  obtain ⟨V, hxV, m, rfl⟩ := N.presheaf.exists_germ_eq m
  have hx : x ∈ U ⊓ V := ⟨hxU, hxV⟩
  rw [← X.presheaf.germ_res_apply (homOfLE inf_le_left : U ⊓ V ⟶ U) x hx r,
    ← N.presheaf.germ_res_apply (homOfLE inf_le_right : U ⊓ V ⟶ V) x hx m]
  erw [← PresheafOfModules.germ_smul (R := X.presheaf) N.val]
  rw [inverse_stalkMap_germ]
  have hg (s : Γ(N, U ⊓ V)) :
      (Scheme.Modules.restrictStalkNatIso j x).hom.app M
        (N.presheaf.germ (U ⊓ V) x hx s) =
        M.presheaf.germ (j ''ᵁ (U ⊓ V)) (j x) (by simpa) s :=
    ConcreteCategory.congr_hom
      (Scheme.Modules.germ_restrictStalkNatIso_hom_app j x M hx) s
  erw [hg, hg]
  exact PresheafOfModules.germ_smul (R := Y.presheaf) M.val _ _ _ _ _

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- Inverting the additive comparison gives semilinearity over the stalk ring map. -/
private theorem restriction_stalk_inv_smul
    {X Y : Scheme.{u}} (j : X ⟶ Y) [IsOpenImmersion j] (x : X) (M : Y.Modules)
    (r : Y.presheaf.stalk (j x)) (m : M.presheaf.stalk (j x)) :
    (Scheme.Modules.restrictStalkNatIso j x).inv.app M (r • m) =
      j.stalkMap x r • (show ((Scheme.Modules.restrictFunctor j).obj M).presheaf.stalk x from
        (Scheme.Modules.restrictStalkNatIso j x).inv.app M m) := by
  apply (ConcreteCategory.bijective_of_isIso
    ((Scheme.Modules.restrictStalkNatIso j x).hom.app M)).1
  rw [restriction_stalk_smul]
  have h (t : M.presheaf.stalk (j x)) :
      (Scheme.Modules.restrictStalkNatIso j x).hom.app M
        ((Scheme.Modules.restrictStalkNatIso j x).inv.app M t) = t :=
    ConcreteCategory.congr_hom
      ((Scheme.Modules.restrictStalkNatIso j x).app M).inv_hom_id t
  rw [h, h]
  simp only [IsIso.hom_inv_id_apply]

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The composite chart and inclusion ring maps recover the germ of an affine section. -/
private theorem chart_scalar_germ
    {Y : Scheme.{u}} (x : Y) (U : Y.affineOpens) (hx : x ∈ U.val) (a : Γ(Y, U.val)) :
    (inv (U.val.ι.stalkMap ⟨x, hx⟩))
      (U.property.isoSpec.hom.stalkMap ⟨x, hx⟩
        (StructureSheaf.toStalk Γ(Y, U.val) (U.property.primeIdealOf ⟨x, hx⟩) a)) =
      Y.presheaf.germ U.val x hx a := by
  apply (ConcreteCategory.bijective_of_isIso (U.val.ι.stalkMap ⟨x, hx⟩)).1
  simp only [IsIso.inv_hom_id_apply]
  change U.property.isoSpec.hom.stalkMap ⟨x, hx⟩
      ((Spec Γ(Y, U.val)).presheaf.germ ⊤ _ trivial ((Scheme.ΓSpecIso _).inv a)) = _
  rw [Scheme.Hom.germ_stalkMap_apply]
  change U.val.toScheme.presheaf.germ ⊤ ⟨x, hx⟩ trivial
    (U.property.isoSpec.hom.appTop ((Scheme.ΓSpecIso _).inv a)) = _
  rw [U.property.isoSpec_hom_appTop, CommRingCat.comp_apply, Iso.inv_hom_id_apply]
  erw [Scheme.Hom.germ_stalkMap_apply U.val.ι U.val ⟨x, hx⟩ hx a]
  have h := U.val.toScheme.presheaf.germ_res_apply
    (eqToHom U.val.ι_preimage_self : U.val.ι ⁻¹ᵁ U.val ⟶ ⊤)
    (⟨x, hx⟩ : U.val.toScheme) hx (U.val.topIso.inv a)
  rw [← h]
  congr 1
  change (U.val.topIso.inv ≫ U.val.toScheme.presheaf.map (eqToHom U.val.ι_preimage_self).op) a =
    U.val.ι.app U.val a
  rw [Scheme.Opens.topIso_inv, Scheme.Opens.ι_app_self, Scheme.Opens.toScheme_presheaf_map,
    ← Y.presheaf.map_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The additive stalk transport, constructed from the chart, model, and open restriction.
-/
noncomputable def affineModelStalkAddEquiv
    {Y : Scheme.{u}} (x : Y) (U : Y.affineOpens) (hx : x ∈ U.val)
    (F : Y.Modules) (M : ModuleCat.{u} Γ(Y, U.val))
    (e : (Scheme.Modules.restrictFunctor U.val.ι).obj F ≅
      (Scheme.Modules.restrictFunctor U.property.isoSpec.hom).obj (tilde M)) :
    (tilde M).presheaf.stalk (U.property.primeIdealOf ⟨x, hx⟩) ≃+ F.presheaf.stalk x :=
  (((Scheme.Modules.restrictStalkNatIso U.property.isoSpec.hom ⟨x, hx⟩).app
      (tilde M)).symm ≪≫
    (Scheme.Modules.toPresheaf U.val.toScheme ⋙
      TopCat.Presheaf.stalkFunctor Ab.{u} (⟨x, hx⟩ : U.val.toScheme)).mapIso e.symm ≪≫
    (Scheme.Modules.restrictStalkNatIso U.val.ι ⟨x, hx⟩).app F).addCommGroupIsoToAddEquiv

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.isDefEq.respectTransparency false in
/-- The explicitly constructed additive transport respects the coordinate-ring action
(Stacks, Tags 01BH and 01HV). -/
theorem affineModelStalkAddEquiv_smul
    {Y : Scheme.{u}} (x : Y) (U : Y.affineOpens) (hx : x ∈ U.val)
    (F : Y.Modules) (M : ModuleCat.{u} Γ(Y, U.val))
    (e : (Scheme.Modules.restrictFunctor U.val.ι).obj F ≅
      (Scheme.Modules.restrictFunctor U.property.isoSpec.hom).obj (tilde M))
    (a : Γ(Y, U.val)) (m : (tilde M).presheaf.stalk (U.property.primeIdealOf ⟨x, hx⟩)) :
    affineModelStalkAddEquiv x U hx F M e (a • m) =
      Y.presheaf.germ U.val x hx a • affineModelStalkAddEquiv x U hx F M e m := by
  let z : U.val.toScheme := ⟨x, hx⟩
  let r : (Spec Γ(Y, U.val)).presheaf.stalk (U.property.primeIdealOf z) :=
    StructureSheaf.toStalk Γ(Y, U.val) (U.property.primeIdealOf z) a
  have ha : a • m = r • m := rfl
  change (Scheme.Modules.restrictStalkNatIso U.val.ι z).hom.app F
      ((e.inv.stalkLinearMap z)
        ((Scheme.Modules.restrictStalkNatIso U.property.isoSpec.hom z).inv.app (tilde M)
          (a • m))) = _
  rw [ha, restriction_stalk_inv_smul, map_smul, restriction_stalk_smul]
  rw [chart_scalar_germ]
  rfl

end AlgebraicGeometry
