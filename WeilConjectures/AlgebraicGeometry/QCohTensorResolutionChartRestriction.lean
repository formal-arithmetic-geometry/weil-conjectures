/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module
public import WeilConjectures.AlgebraicGeometry.QCohTensorResolutionSemilinear

@[expose] public section
universe u
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace AlgebraicGeometry
open Scheme.Modules
set_option synthInstance.maxSize 2048
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

instance tensorResolutionAffineInclusionOpen (Y : Scheme.{u})
    (V U : Y.affineOpens) (h : V.val ≤ U.val) :
    IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE h).op)) := by
  have : IsOpenImmersion (Spec.map (Y.presheaf.map (homOfLE h).op) ≫ U.property.fromSpec) := by
    rw [U.property.map_fromSpec V.property (homOfLE h).op]
    infer_instance
  exact IsOpenImmersion.of_comp _ U.property.fromSpec

/-- The canonical identification of successive chart restrictions. -/
noncomputable def tensorResolutionChartRestrictionIso (Y : Scheme.{u})
    (V U : Y.affineOpens) (h : V.val ≤ U.val) :
    restrictFunctor U.property.fromSpec ⋙
      restrictFunctor (Spec.map (Y.presheaf.map (homOfLE h).op)) ≅
        restrictFunctor V.property.fromSpec :=
  (restrictFunctorComp _ _).symm ≪≫
    restrictFunctorCongr (U.property.map_fromSpec V.property (homOfLE h).op)

/-- The chart restriction identification induces the original restriction of sections. -/
theorem tensorResolutionChartRestriction_sections (Y : Scheme.{u})
    (M : Y.Modules) (V U : Y.affineOpens) (h : V.val ≤ U.val)
    (z : (moduleSpecΓFunctor (R := Γ(Y, U.val))).obj (M.restrict U.property.fromSpec)) :
    sectionsRestrictFromSpecLinearEquiv M V.property
      (((tensorResolutionChartRestrictionIso Y V U h).hom.app M).app ⊤
        (((restrictAdjunction (Spec.map (Y.presheaf.map (homOfLE h).op))).unit.app
          (M.restrict U.property.fromSpec)).app ⊤ z)) =
    M.val.map (homOfLE h).op (sectionsRestrictFromSpecLinearEquiv M U.property z) := by
  simp only [tensorResolutionChartRestrictionIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Hom.comp_app, ConcreteCategory.comp_apply,
    restrictFunctorComp_inv_app_app, restrictFunctorCongr_hom_app_app,
    restrictAdjunction_unit_app_app,
    sectionsRestrictFromSpecLinearEquiv, LinearEquiv.coe_mk,
    LinearMap.coe_mk, AddHom.coe_mk]
  change M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _ (M.presheaf.map _ z))) =
    M.presheaf.map _ (M.presheaf.map _ z)
  simp only [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  congr 1

/-- The affine coefficient model has the chosen section coordinates. -/
theorem tensorResolutionChartModel_toOpen {Y : Scheme.{u}} (M : Y.Modules)
    [M.IsQuasicoherent] (U : Y.affineOpens)
    (MA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (s : MA ≃ₗ[Γ(Y, U.val)] M.val.obj (op U.val)) (m : MA) :
    (tensorResolutionChartModel M U MA s).hom.app ⊤ (tilde.toOpen MA ⊤ m) =
      (sectionsRestrictFromSpecLinearEquiv M U.property).symm (s m) := by
  let e := s.trans (sectionsRestrictFromSpecLinearEquiv M U.property).symm
  change (M.restrict U.property.fromSpec).fromTildeΓ.app ⊤
    ((tilde.map e.toModuleIso.hom).app ⊤ (tilde.toOpen MA ⊤ m)) = e m
  have hm := congr($(tilde.toOpen_map_app e.toModuleIso.hom ⊤) m)
  change (tilde.map e.toModuleIso.hom).app ⊤ (tilde.toOpen MA ⊤ m) =
    tilde.toOpen (moduleSpecΓFunctor.obj (M.restrict U.property.fromSpec)) ⊤ (e m) at hm
  rw [hm]
  exact fromTildeΓ_app_toOpen _ _

/-- A semilinear map with the chosen section formula induces the canonical
restriction of the coefficient sheaf. -/
theorem tensorResolutionChartModel_naturality {Y : Scheme.{u}} (M : Y.Modules)
    [M.IsQuasicoherent] (V U : Y.affineOpens) (h : V.val ≤ U.val)
    (MA : ModuleCat.{u} (Γ(Y, U.val) : Type u))
    (MB : ModuleCat.{u} (Γ(Y, V.val) : Type u))
    (sA : MA ≃ₗ[Γ(Y, U.val)] M.val.obj (op U.val))
    (sB : MB ≃ₗ[Γ(Y, V.val)] M.val.obj (op V.val))
    (a : MA ⟶ (ModuleCat.restrictScalars
      (Y.presheaf.map (homOfLE h).op).hom).obj MB)
    (ha : ∀ x, sB (a x) = M.val.map (homOfLE h).op (sA x)) :
    (restrictFunctor (Spec.map (Y.presheaf.map (homOfLE h).op))).map
        (tensorResolutionChartModel M U MA sA).hom ≫
        (tensorResolutionChartRestrictionIso Y V U h).hom.app M =
      tensorResolutionSemilinearMap (Y.presheaf.map (homOfLE h).op) a ≫
        (tensorResolutionChartModel M V MB sB).hom := by
  let φ := Y.presheaf.map (homOfLE h).op
  let eA := tensorResolutionChartModel M U MA sA
  let eB := tensorResolutionChartModel M V MB sB
  apply ((tensorResolutionSemilinearAdjunction φ).homEquiv MA
    (M.restrict V.property.fromSpec)).injective
  apply ModuleCat.hom_ext
  ext m
  change ((tensorResolutionChartRestrictionIso Y V U h).hom.app M).app ⊤
      (((restrictFunctor (Spec.map φ)).map eA.hom).app ⊤
        (((restrictAdjunction (Spec.map φ)).unit.app (tilde MA)).app ⊤
          (tilde.toOpen MA ⊤ m))) =
    eB.hom.app ⊤ ((tensorResolutionSemilinearMap φ a).app ⊤
      (((restrictAdjunction (Spec.map φ)).unit.app (tilde MA)).app ⊤
        (tilde.toOpen MA ⊤ m)))
  have hu := congrArg (fun f ↦ f.app ⊤ (tilde.toOpen MA ⊤ m))
    ((restrictAdjunction (Spec.map φ)).unit.naturality eA.hom)
  change ((restrictAdjunction (Spec.map φ)).unit.app (M.restrict U.property.fromSpec)).app ⊤
      (eA.hom.app ⊤ (tilde.toOpen MA ⊤ m)) =
    (((restrictFunctor (Spec.map φ)).map eA.hom).app ⊤
      (((restrictAdjunction (Spec.map φ)).unit.app (tilde MA)).app ⊤
        (tilde.toOpen MA ⊤ m))) at hu
  rw [← hu, tensorResolutionSemilinearMap_unit]
  apply (sectionsRestrictFromSpecLinearEquiv M V.property).injective
  rw [tensorResolutionChartRestriction_sections]
  dsimp only [eA, eB]
  rw [tensorResolutionChartModel_toOpen, tensorResolutionChartModel_toOpen,
    LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  exact (ha m).symm

end AlgebraicGeometry
