/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.TensorProduct
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.Algebra.Category.Grp.EpiMono

/-!
# Change of rings along a sectionwise flat morphism

Let `α : R₁ ⟶ R₂` be a morphism of sheaves of commutative rings such that every `R₂(U)` is a flat
`R₁(U)`-module. Then change of rings along `α` preserves monomorphisms of sheaves of modules.

## Main statements

* `SheafOfModules.mono_changeOfRingsHom`: change of rings along a sectionwise flat morphism
  preserves monomorphisms.
-/

@[expose] public section

universe v₀ u₀ u

open CategoryTheory CategoryTheory.Limits

/-- Extension of scalars along a flat ring map preserves injectivity. -/
theorem ModuleCat.extendScalars_map_injective {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) [Module.Flat R ((ModuleCat.restrictScalars f).obj (ModuleCat.of S S))]
    {M N : ModuleCat.{u} R} (g : M ⟶ N) (hg : Function.Injective g) :
    Function.Injective ((ModuleCat.extendScalars f).map g) :=
  Module.Flat.lTensor_preserves_injective_linearMap
    (M := (ModuleCat.restrictScalars f).obj (ModuleCat.of S S)) g.hom hg

namespace SheafOfModules

set_option hygiene false in
local notation "𝓡" R => (sheafCompose J (forget₂ CommRingCat.{u} RingCat.{u})).obj R

variable {C : Type u₀} [Category.{v₀} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}] [HasWeakSheafify J AddCommGrpCat.{u}]

omit [J.HasSheafCompose (forget₂ CommRingCat RingCat)] [J.WEqualsLocallyBijective AddCommGrpCat]
  in
/-- A monomorphism of sheaves of modules is injective on sections. -/
theorem injective_app_of_mono {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R}
    (a : M ⟶ N) [Mono a] (U : Cᵒᵖ) : Function.Injective (a.val.app U) := by
  have : Mono ((SheafOfModules.toSheaf R).map a) := inferInstance
  have : Mono ((sheafToPresheaf J AddCommGrpCat.{u}).map ((SheafOfModules.toSheaf R).map a)) :=
    inferInstance
  have : Mono (((sheafToPresheaf J AddCommGrpCat.{u}).map
      ((SheafOfModules.toSheaf R).map a)).app U) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).1 this

variable {R₁ R₂ : Sheaf J CommRingCat.{u}} (α : R₁ ⟶ R₂)

/-- Change of rings along a sectionwise flat morphism preserves monomorphisms. -/
theorem mono_changeOfRingsHom [HasSheafify J AddCommGrpCat.{u}]
    (hflat : ∀ U : Cᵒᵖ, Module.Flat (R₁.obj.obj U)
      ((ModuleCat.restrictScalars (α.hom.app U).hom).obj (ModuleCat.of _ (R₂.obj.obj U))))
    {M N : SheafOfModules.{u} (𝓡 R₁)} (a : M ⟶ N) [Mono a] :
    Mono (changeOfRingsHom α M a) := by
  let p : changeOfRingsPresheaf α M ⟶ changeOfRingsPresheaf α N :=
    { app := fun U ↦ (ModuleCat.extendScalars (α.hom.app U).hom).map (a.val.app U)
      naturality := changeOfRingsHom_naturality α M a }
  have hp (U : Cᵒᵖ) : Function.Injective (p.app U) := by
    have := hflat U
    exact ModuleCat.extendScalars_map_injective (α.hom.app U).hom (a.val.app U)
      (injective_app_of_mono a U)
  have : Mono ((PresheafOfModules.toPresheaf _).map p) := by
    rw [NatTrans.mono_iff_mono_app]
    intro U
    rw [AddCommGrpCat.mono_iff_injective]
    exact hp U
  have : Mono p := Functor.mono_of_mono_map (PresheafOfModules.toPresheaf _) this
  have : Mono ((presheafToSheaf J AddCommGrpCat.{u}).map
      ((PresheafOfModules.toPresheaf _).map p)) := inferInstance
  exact Functor.mono_of_mono_map (SheafOfModules.toSheaf _) this

end SheafOfModules
