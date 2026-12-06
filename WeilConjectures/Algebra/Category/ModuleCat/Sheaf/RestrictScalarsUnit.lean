/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Restriction of scalars and the unit module

For a morphism `α : R ⟶ R'` of sheaves of rings, the unit module of `R` maps to the restriction
of scalars of the unit module of `R'`. A left adjoint of restriction of scalars sends the unit
module to the unit module, and restriction of scalars along an isomorphism of sheaves of rings
sends the unit module to the unit module.

## Main definitions

- `SheafOfModules.unitToRestrictScalarsObjUnit`: the map `unit R ⟶ α^* (unit R')`, which is
  `α` on sections.
- `SheafOfModules.unitToUnitOfAdjunction`: for a left adjoint `E` of restriction of scalars,
  the map `E (unit R) ⟶ unit R'`; it is an isomorphism.
- `SheafOfModules.restrictScalarsUnitIso`: restriction of scalars along an isomorphism sends
  the unit module to the unit module.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe v u₁ u

open CategoryTheory CategoryTheory.Limits Opposite

namespace SheafOfModules

variable {C : Type u₁} [Category.{v} C] {J : GrothendieckTopology C}
  {R R' : Sheaf J RingCat.{u}}

/-- The map out of the unit module attached to a section is multiplication by the section. -/
theorem unitHomEquiv_symm_val_app (M : SheafOfModules.{u} R) (s : M.sections) (U : Cᵒᵖ)
    (r : R.obj.obj U) :
    (M.unitHomEquiv.symm s).val.app U r = r • PresheafOfModules.sections.eval s U :=
  rfl

/-- The canonical map from the unit module to the restriction of scalars of the unit. -/
def unitToRestrictScalarsObjUnit (α : R ⟶ R') :
    unit R ⟶ (restrictScalars α).obj (unit R') where
  val :=
    { app X := ModuleCat.ofHom (Y := ((restrictScalars α).obj (unit R')).val.obj X)
        { toFun := α.hom.app X
          map_add' := map_add (α.hom.app X).hom
          map_smul' := map_mul (α.hom.app X).hom }
      naturality {_ _} f := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact ConcreteCategory.congr_hom (α.hom.naturality f) x }

/-- Global sections of a module are global sections of its restriction of scalars. -/
def restrictScalarsSections (α : R ⟶ R') {M : SheafOfModules.{u} R'} (s : M.sections) :
    ((restrictScalars α).obj M).sections :=
  ⟨s.val, s.property⟩

lemma bijective_restrictScalarsSections (α : R ⟶ R') (M : SheafOfModules.{u} R') :
    Function.Bijective (restrictScalarsSections α (M := M)) :=
  ⟨fun _ _ h ↦ Subtype.ext (congrArg Subtype.val h),
    fun s ↦ ⟨⟨s.val, s.property⟩, rfl⟩⟩

/-- A left adjoint of restriction of scalars sends the unit to the unit. -/
def unitToUnitOfAdjunction (α : R ⟶ R') {E : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R'}
    (adj : E ⊣ restrictScalars α) : E.obj (unit R) ⟶ unit R' :=
  (adj.homEquiv _ _).symm (unitToRestrictScalarsObjUnit α)

/-- The unit of the adjunction followed by `unitToUnitOfAdjunction` is the canonical map
`unit R ⟶ α^* (unit R')`. -/
@[reassoc]
theorem unit_app_unit_comp_map_unitToUnitOfAdjunction (α : R ⟶ R')
    {E : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R'} (adj : E ⊣ restrictScalars α) :
    adj.unit.app (unit R) ≫ (restrictScalars α).map (unitToUnitOfAdjunction α adj) =
      unitToRestrictScalarsObjUnit α :=
  ((adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _))

instance isIso_unitToUnitOfAdjunction (α : R ⟶ R')
    {E : SheafOfModules.{u} R ⥤ SheafOfModules.{u} R'} (adj : E ⊣ restrictScalars α) :
    IsIso (unitToUnitOfAdjunction α adj) := by
  rw [isIso_iff_coyoneda_map_bijective]
  intro M
  rw [← (adj.homEquiv _ _).bijective.of_comp_iff', ← (unitHomEquiv _).bijective.of_comp_iff']
  convert (bijective_restrictScalarsSections α M).comp (unitHomEquiv _).bijective
  ext f X
  simp only [Functor.comp_obj, PresheafOfModules.presheaf_obj_coe, unitToUnitOfAdjunction,
    Function.comp_apply, Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply,
    unitHomEquiv_apply_coe, comp_val, restrictScalars_map_val]
  exact congrArg (f.val.app X) (map_one (α.hom.app X).hom)

/-- Restriction of scalars along an isomorphism of ring sheaves sends the unit to the unit. -/
def restrictScalarsUnitIso (e : R ≅ R') :
    (restrictScalars e.hom).obj (unit R') ≅ unit R :=
  (fullyFaithfulForget R).preimageIso (PresheafOfModules.isoMk (fun X ↦
    { hom := ModuleCat.ofHom (X := ((restrictScalars e.hom).obj (unit R')).val.obj X)
        (Y := (unit R).val.obj X)
        { toFun := e.inv.hom.app X
          map_add' := map_add (e.inv.hom.app X).hom
          map_smul' := fun r x ↦ (map_mul (e.inv.hom.app X).hom (e.hom.hom.app X r) x).trans
            (congrArg (· * e.inv.hom.app X x) (ConcreteCategory.congr_hom
              (NatTrans.congr_app (congrArg (fun g ↦ g.hom) e.hom_inv_id) X) r)) }
      inv := ModuleCat.ofHom (X := (unit R).val.obj X)
        (Y := ((restrictScalars e.hom).obj (unit R')).val.obj X)
        { toFun := e.hom.hom.app X
          map_add' := map_add (e.hom.hom.app X).hom
          map_smul' := map_mul (e.hom.hom.app X).hom }
      hom_inv_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun g ↦ g.hom) e.inv_hom_id) X) x
      inv_hom_id := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg (fun g ↦ g.hom) e.hom_inv_id) X) x })
    (fun {_ _} f ↦ by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      exact ConcreteCategory.congr_hom (e.inv.hom.naturality f) x))

end SheafOfModules
