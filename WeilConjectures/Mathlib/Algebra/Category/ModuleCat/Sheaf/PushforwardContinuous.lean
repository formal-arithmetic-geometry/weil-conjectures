/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu, Claude
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings

/-!
# Pushforward and restriction of scalars

Pushforward of sheaves of modules along a continuous functor commutes with restriction of
scalars along a commutative square of morphisms of sheaves of rings, objectwise
(`SheafOfModules.pushforwardRestrictScalarsIso`) and naturally
(`SheafOfModules.pushforwardRestrictScalarsNatIso`). The isomorphisms are the identity on
sections.
-/

@[expose] public section

universe v u

open CategoryTheory Opposite

namespace SheafOfModules

variable {C D : Type*} [Category C] [Category D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {F : C ⥤ D} [F.IsContinuous J K]

/-- Pushforward commutes with restriction of scalars along a commutative square of
ring maps; both modules have the same sections. -/
noncomputable def pushforwardRestrictScalarsIso {S S' : Sheaf J RingCat.{u}}
    {R R' : Sheaf K RingCat.{u}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R')
    (α : R ⟶ R') (β : S ⟶ S')
    (h : φ ≫ (F.sheafPushforwardContinuous RingCat.{u} J K).map α = β ≫ φ')
    (M : SheafOfModules.{v} R') :
    (pushforward φ).obj ((restrictScalars α).obj M) ≅
      (restrictScalars β).obj ((pushforward φ').obj M) := by
  let L := (forget S).obj ((pushforward φ).obj ((restrictScalars α).obj M))
  let Q := (forget S).obj ((restrictScalars β).obj ((pushforward φ').obj M))
  let g (U : Cᵒᵖ) : L.obj U ≃ₗ[S.obj.obj U] Q.obj U :=
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        have hh := congrArg (fun t ↦ (t.hom.app U).hom r) h
        exact congrArg (fun q ↦ q • (show M.val.obj (op (F.obj U.unop)) from m)) hh }
  exact (fullyFaithfulForget S).preimageIso (PresheafOfModules.isoMk
    (fun U ↦ (g U).toModuleIso) (fun _ _ _ ↦ by ext; rfl))

/-- Pushforward commutes with restriction of scalars along a commutative square
`α ≫ φ = φ' ≫ F_* β` of morphisms of sheaves of rings, naturally in the module: the components
are `pushforwardRestrictScalarsIso`. -/
noncomputable def pushforwardRestrictScalarsNatIso {S S' : Sheaf J RingCat.{u}}
    {R R' : Sheaf K RingCat.{u}}
    (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
    (φ' : S' ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R')
    (α : S' ⟶ S) (β : R' ⟶ R)
    (h : α ≫ φ = φ' ≫ (F.sheafPushforwardContinuous RingCat.{u} J K).map β) :
    pushforward.{v} φ ⋙ restrictScalars α ≅ restrictScalars β ⋙ pushforward.{v} φ' :=
  NatIso.ofComponents (fun M ↦ (pushforwardRestrictScalarsIso φ' φ β α h.symm M).symm)
    fun _ ↦ rfl

end SheafOfModules
