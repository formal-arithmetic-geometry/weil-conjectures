/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.AlgebraicGeometry.TensorPullback
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module
public import WeilConjectures.AlgebraicGeometry.DerivedTensorStructure
public import WeilConjectures.RingTheory.SelfTorConormalComparison
public import Mathlib.AlgebraicGeometry.Modules.Tilde

public import WeilConjectures.AlgebraicGeometry.TensorPullbackAdjunction

public import WeilConjectures.AlgebraicGeometry.SelfTorAffineSection

import WeilConjectures.AlgebraicGeometry.SelfTorTargetRestrictionCoordinates
import WeilConjectures.RingTheory.SelfTorRestrictionConormalWedge

/-! # Target self-Tor coordinates and principal localization of algebraic wedge images

Tor-to-derived-homology coordinates on affine charts, compatible with principal localization
of the images of algebraic ideal wedges.

## References

* [Stacks, Tag 09PQ]
* [Stacks, Tag 06YH]
-/

@[expose] public section
set_option autoImplicit false
universe u w
open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
namespace AlgebraicGeometry

/-- Tor-to-derived-homology coordinates on affine charts whose values on the associated
algebraic Tor elements of ideal wedges are compatible with principal localization. -/
theorem exists_selfTor_target_basic_localization
    {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))]
    [IsClosedImmersion i] (n : ℕ) :
    let B := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
    let S := DerivedCategory.singleFunctor
      (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) 0
    let Q := (Scheme.Modules.tensorPullback i).obj
      ((DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) (-(n : ℤ))).obj
          (S.obj B ⊗ S.obj B))
    let T := fun U : Y.affineOpens ↦
      tilde.functor Γ(Y, U.val) ⋙ Scheme.Modules.restrictFunctor U.property.isoSpec.hom ⋙
        Scheme.Modules.pushforward U.val.ι ⋙ Scheme.Modules.tensorPullback i
    let c := fun U : Y.affineOpens ↦
      selfTorConormalComparison (Γ(Y, U.val) : Type u) (i.ker.ideal U) n
    ∃ t : ∀ U : Y.affineOpens,
        ((T U).obj _).over (i ⁻¹ᵁ U.val) ≅ Q.over (i ⁻¹ᵁ U.val),
      ∀ (V U : Y.affineOpens) (h : V.val ≤ U.val)
        (_hbasic : ∃ f : Γ(Y, U.val), Y.basicOpen f = V.val)
        (b : Fin n → i.ker.toModules.val.obj (op U.val)),
        (t U).hom.val.app (op (Over.mk (homOfLE (i.preimage_mono h))))
            (((T U).obj _).val.map (homOfLE (i.preimage_mono h)).op
              (selfTorAffineSection i U _ ((c U) (selfTorIdealWedge i U n b)))) =
          (t V).hom.val.app (op (Over.mk (𝟙 (i ⁻¹ᵁ V.val))))
            (selfTorAffineSection i V _ ((c V) (selfTorIdealWedge i V n
              (fun j ↦ i.ker.toModules.val.map (homOfLE h).op (b j))))) := by
  classical
  dsimp only
  obtain ⟨t, ht⟩ := exists_selfTor_target_restriction_coordinates.{u, w} i n
  refine ⟨t, ?_⟩
  intro V U h hbasic b
  obtain ⟨q, hq, hx⟩ := ht V U h hbasic
  have hg (j : Fin n) :
      (Y.presheaf.map (homOfLE h).op).hom (selfTorIdealSection i U (b j)) =
        selfTorIdealSection i V (i.ker.toModules.val.map (homOfLE h).op (b j)) := by
    exact (PresheafOfModules.naturality_apply i.ker.toModulesι.val
      (homOfLE h).op (b j)).symm
  have hw := selfTor_restriction_conormal_wedge
    (Γ(Y, U.val) : Type u) (Γ(Y, V.val) : Type u) (i.ker.ideal U) (i.ker.ideal V)
    (Y.presheaf.map (homOfLE h).op).hom n q hq
    (fun j ↦ selfTorIdealSection i U (b j))
    (fun j ↦ selfTorIdealSection i V (i.ker.toModules.val.map (homOfLE h).op (b j))) hg
  change q (selfTorConormalComparison _ _ n (selfTorIdealWedge i U n b)) =
    selfTorConormalComparison _ _ n (selfTorIdealWedge i V n
      (fun j ↦ i.ker.toModules.val.map (homOfLE h).op (b j))) at hw
  exact (hx (selfTorConormalComparison _ _ n (selfTorIdealWedge i U n b))).trans
    (congrArg (fun x ↦ (t V).hom.val.app (op (Over.mk (𝟙 (i ⁻¹ᵁ V.val))))
      (selfTorAffineSection i V _ x)) hw)

end AlgebraicGeometry
