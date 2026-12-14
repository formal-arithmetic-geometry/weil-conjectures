/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module
public import WeilConjectures.RingTheory.ConormalExteriorModule

/-! # Constant affine sections followed by tensor pullback

## References

* [Stacks, Tag 01I6]
* [Stacks, Tag 0096]
* [Stacks, Tag 01R3]
* [Stacks, Tag 09PQ]
-/

@[expose] public section
set_option autoImplicit false
universe u
open CategoryTheory Opposite
namespace AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

-- Explicit restriction and tensor-pullback objects require more elaboration fuel.
/-- Send an algebraic element to the associated sheaf on its chart, extend it by
pushforward, and apply the canonical tensor-pullback unit. -/
noncomputable def selfTorAffineSection {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    (U : Y.affineOpens) (M : ModuleCat.{u} (Γ(Y, U.val) : Type u)) (m : M) :
    (((tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom ⋙
      Scheme.Modules.pushforward U.val.ι ⋙ Scheme.Modules.tensorPullback i).obj M).val.obj
        (op (i ⁻¹ᵁ U.val))) := by
  let L := (tilde.functor Γ(Y, U.val)).obj M
  let W := U.val.ι ⁻¹ᵁ U.val
  let B := (Scheme.Modules.restrictFunctor U.property.isoSpec.hom).obj L
  let C := (Scheme.Modules.pushforward U.val.ι).obj B
  let a : L.val.obj (op (U.property.isoSpec.hom ''ᵁ W)) :=
    L.val.map (homOfLE le_top).op ((tilde.adjunction.unit.app M) m)
  exact ((Classical.choose (Scheme.Modules.exists_tensorPullbackAdjunction i)).unit.app
    C).val.app (op U.val) ((Scheme.Modules.restrictAppIso U.property.isoSpec.hom L W).inv a)

/-- The ideal element represented by a kernel section on an affine chart. -/
noncomputable def selfTorIdealSection {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    (U : Y.affineOpens) (b : i.ker.toModules.val.obj (op U.val)) : i.ker.ideal U :=
  ⟨i.ker.toModulesι.app U.val b, by
    have hm : i.ker.toModulesι.app U.val b ∈ Set.range (i.ker.toModulesι.app U.val) :=
      ⟨b, rfl⟩
    rw [i.ker.range_toModulesι_app U] at hm
    exact hm⟩

/-- The pure conormal wedge of a tuple of actual ideal sections. -/
noncomputable def selfTorIdealWedge {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    (U : Y.affineOpens) (n : ℕ) (b : Fin n → i.ker.toModules.val.obj (op U.val)) :
    conormalExteriorModule (Γ(Y, U.val) : Type u) (i.ker.ideal U) n :=
  exteriorPower.ιMulti ((Γ(Y, U.val) : Type u) ⧸ i.ker.ideal U) n
    (fun j ↦ (i.ker.ideal U).toCotangent (selfTorIdealSection i U (b j)))

/-- Applying an affine module map to its constant section gives the constant section
of the image element. -/
theorem selfTorAffineSection_map {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    (U : Y.affineOpens) {M P : ModuleCat.{u} (Γ(Y, U.val) : Type u)}
    (a : M ⟶ P) (m : M) :
    ((tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom ⋙
      Scheme.Modules.pushforward U.val.ι ⋙ Scheme.Modules.tensorPullback i).map a).val.app
        (op (i ⁻¹ᵁ U.val)) (selfTorAffineSection i U M m) =
      selfTorAffineSection i U P (a m) := by
  let L := tilde.functor Γ(Y, U.val)
  let F := L ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom ⋙
    Scheme.Modules.pushforward U.val.ι
  let η := (Classical.choose (Scheme.Modules.exists_tensorPullbackAdjunction i)).unit
  have hη := congrArg (fun q ↦ q.val.app (op U.val)) (η.naturality (F.map a))
  have ht := congrArg (fun q ↦ q m) (tilde.adjunction.unit.naturality a)
  have hn := PresheafOfModules.naturality_apply (L.map a).val
    (homOfLE (show U.property.isoSpec.hom ''ᵁ (U.val.ι ⁻¹ᵁ U.val) ≤ ⊤ from le_top)).op
    ((tilde.adjunction.unit.app M) m)
  change (tilde.adjunction.unit.app P) (a m) =
    (L.map a).val.app (op ⊤) ((tilde.adjunction.unit.app M) m) at ht
  let x := (L.obj M).val.map
    (homOfLE (show U.property.isoSpec.hom ''ᵁ (U.val.ι ⁻¹ᵁ U.val) ≤ ⊤ from le_top)).op
    ((tilde.adjunction.unit.app M) m)
  have hη' := congrArg (fun q ↦ q x) hη
  change (η.app (F.obj P)).val.app (op U.val) ((F.map a).val.app (op U.val) x) =
    ((Scheme.Modules.tensorPullback i).map (F.map a)).val.app (op (i ⁻¹ᵁ U.val))
      ((η.app (F.obj M)).val.app (op U.val) x) at hη'
  dsimp only [selfTorAffineSection]
  change ((Scheme.Modules.tensorPullback i).map (F.map a)).val.app
      (op (i ⁻¹ᵁ U.val)) ((η.app (F.obj M)).val.app (op U.val) x) = _
  rw [← hη']
  apply congrArg ((η.app (F.obj P)).val.app (op U.val))
  change (L.map a).val.app (op (U.property.isoSpec.hom ''ᵁ (U.val.ι ⁻¹ᵁ U.val))) x = _
  exact hn.trans (congrArg ((L.obj P).val.map (homOfLE le_top).op) ht.symm)

end AlgebraicGeometry
