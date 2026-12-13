/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.AlgebraicGeometry.Modules.Tilde

/-! # Normalized sections of an associated affine chart

## References

* [Stacks, Tag 01I7]
* [Stacks, Tag 01HV]
* [Stacks, Tag 01I9]
* [Stacks, Tag 0096]
* [Stacks, Tag 0097]
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

-- The chart restriction scalar structures require extra elaboration fuel.
/-- The chart-associated module has its original module as sections on the chart. -/
theorem exists_selfTor_affine_chart_sections
    {Y : Scheme.{u}} (U : Y.affineOpens)
    (M : ModuleCat.{u} (Γ(Y, U.val) : Type u)) :
    let L := (tilde.functor Γ(Y, U.val)).obj M
    let C := (Scheme.Modules.pushforward U.val.ι).obj
      ((Scheme.Modules.restrictFunctor U.property.isoSpec.hom).obj L)
    ∃ e : M ≃ₗ[Γ(Y, U.val)] C.val.obj (op U.val),
      (C.restrict U.val.ι).IsQuasicoherent ∧ ∀ m : M,
        e m = (Scheme.Modules.restrictAppIso U.property.isoSpec.hom L
          (U.val.ι ⁻¹ᵁ U.val)).inv
          (L.val.map (homOfLE le_top).op ((tilde.adjunction.unit.app M) m)) := by
  classical
  dsimp only
  let L := (tilde.functor Γ(Y, U.val)).obj M
  let W := U.val.ι ⁻¹ᵁ U.val
  let B := (Scheme.Modules.restrictFunctor U.property.isoSpec.hom).obj L
  let C := (Scheme.Modules.pushforward U.val.ι).obj B
  let q (m : M) : C.val.obj (op U.val) :=
    (Scheme.Modules.restrictAppIso U.property.isoSpec.hom L W).inv
      (L.val.map (homOfLE le_top).op ((tilde.adjunction.unit.app M) m))
  have hqadd (m n : M) : q (m + n) = q m + q n := by
    dsimp only [q]
    simp only [map_add]
  have hscalar (a : Γ(Y, U.val)) :
      (U.property.isoSpec.hom.appIso W).hom
        ((Spec Γ(Y, U.val)).presheaf.map (homOfLE le_top).op
          ((Scheme.ΓSpecIso Γ(Y, U.val)).inv a)) = (U.val.ι.app U.val).hom a := by
    change ((Scheme.ΓSpecIso Γ(Y, U.val)).inv ≫
      (Spec Γ(Y, U.val)).presheaf.map (homOfLE le_top).op ≫
      (U.property.isoSpec.hom.appIso W).hom).hom a = _
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.map_appLE]
    change ((Scheme.ΓSpecIso Γ(Y, U.val)).inv ≫
      U.property.isoSpec.hom.appTop ≫ U.val.toScheme.presheaf.map (homOfLE le_top).op).hom a = _
    rw [U.property.isoSpec_hom_appTop, ← Category.assoc, Iso.inv_hom_id_assoc]
    simp only [Scheme.Opens.topIso_inv, Scheme.Opens.toScheme_presheaf_map,
      ← Functor.map_comp]
    rfl
  have hqsmul (a : Γ(Y, U.val)) (m : M) : q (a • m) = a • q m := by
    dsimp only [q]
    rw [(tilde.adjunction.unit.app M).hom.map_smul]
    erw [Scheme.Modules.map_smul_Spec (M := L)]
    rw [Scheme.Modules.smul_Spec_def]
    have hs := Scheme.Modules.smul_restrictAppIso_inv_apply U.property.isoSpec.hom L W
      ((Spec Γ(Y, U.val)).presheaf.map (homOfLE le_top).op
        ((Scheme.ΓSpecIso Γ(Y, U.val)).inv a))
      (L.val.map (homOfLE le_top).op ((tilde.adjunction.unit.app M) m))
    refine hs.trans ?_
    rw [hscalar]
    rfl
  have hqbij : Function.Bijective q := by
    have hW : W = ⊤ := by simp [W]
    have htop : U.property.isoSpec.hom ''ᵁ W = ⊤ := by simp [hW, Scheme.Hom.opensRange_of_isIso]
    let hi : IsIso (homOfLE (show U.property.isoSpec.hom ''ᵁ W ≤ ⊤ from le_top)) := by
      rw [htop]
      exact ⟨⟨𝟙 _, by rfl, by rfl⟩⟩
    exact (ConcreteCategory.bijective_of_isIso
      (Scheme.Modules.restrictAppIso U.property.isoSpec.hom L W).inv).comp
      ((ConcreteCategory.bijective_of_isIso
        (L.presheaf.map (homOfLE (show U.property.isoSpec.hom ''ᵁ W ≤ ⊤ from le_top)).op)).comp
        (ConcreteCategory.bijective_of_isIso (tilde.adjunction.unit.app M)))
  let e := LinearEquiv.ofBijective
    (show M →ₗ[Γ(Y, U.val)] C.val.obj (op U.val) from
      { toFun := q, map_add' := hqadd, map_smul' := hqsmul }) hqbij
  refine ⟨e, ?_, fun _ ↦ rfl⟩
  have : L.IsQuasicoherent := inferInstanceAs
    (((tilde.functor Γ(Y, U.val)).obj M).IsQuasicoherent)
  have : B.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor U.property.isoSpec.hom L
  exact (SheafOfModules.isQuasicoherent U.val.toScheme.ringCatSheaf).prop_of_iso
    ((Scheme.Modules.restrictFunctorAdjCounitIso U.val.ι).app B).symm
    (show B.IsQuasicoherent from ‹B.IsQuasicoherent›)

end AlgebraicGeometry
