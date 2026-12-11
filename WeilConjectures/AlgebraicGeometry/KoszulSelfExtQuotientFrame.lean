/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import WeilConjectures.RingTheory.KoszulRegularSequence
public import WeilConjectures.AlgebraicGeometry.DerivedCategory
public import WeilConjectures.Algebra.Homology.DerivedInternalHom
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module

public import Mathlib.Data.Set.PowersetCard

import WeilConjectures.AlgebraicGeometry.KoszulExtCoefficientAffineModel
import WeilConjectures.AlgebraicGeometry.KoszulQuotientHomologyFrame

/-! # Affine zero-differential self Ext calculation

## References

* Stacks Project, Tag 0BQY, Lemma 48.15.4.
-/

@[expose] public section
set_option autoImplicit false
universe u w
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry

/-- Self Ext before pullback is a finite coproduct of the quotient structure module. -/
theorem koszul_self_ext_quotient_frame
    {Z Y : Scheme.{u}} (i : Z ⟶ Y)
    [HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))]
    [IsClosedImmersion i] (U : Y.affineOpens) (n : ℕ)
    (m : ℕ) (f : Fin m → Γ(Y, U.val))
    (hf : Ideal.span (Set.range f) = i.ker.ideal U)
    (hreg : RingTheory.Sequence.IsKoszulRegular f) :
    let B := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
    let S := DerivedCategory.singleFunctor
      (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) 0
    let H := derivedInternalHom (Opens.grothendieckTopology Y) Y.toRingedSpace.sheaf
    let G := (DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) (n : ℤ)).obj
        (H.obj (op (S.obj B), S.obj B))
    Nonempty (G.over U.val ≅
      (∐ fun _ : ULift.{u} (Set.powersetCard (Fin m) n) ↦ B).over U.val) := by
  classical
  dsimp only
  let B := (Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf)
  let a : SheafOfModules.unit Y.ringCatSheaf ⟶ B :=
    (Scheme.Modules.pullbackPushforwardAdjunction i).unit.app _ ≫
      (Scheme.Modules.pushforward i).map (Scheme.Modules.pullbackObjUnitIso i).hom
  obtain ⟨_, eG, _⟩ := koszulExtCoefficient_affine_model i m n U f hf hreg a rfl
  obtain ⟨eQ⟩ := koszul_quotient_homology_frame i U n m f hf
  let E := Scheme.Modules.overEquiv U.val
  let eR := Scheme.Modules.overFunctorEquiv U.val
  exact ⟨E.functor.preimageIso
    (eR.app _ ≪≫ eG ≪≫ eQ ≪≫ (eR.app _).symm)⟩

end AlgebraicGeometry
