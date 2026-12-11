/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/

module

public import Mathlib.Topology.LocallyConstant.Basic
public import WeilConjectures.RingTheory.KoszulRegularSequence
public import WeilConjectures.AlgebraicGeometry.TensorPullback
public import WeilConjectures.AlgebraicGeometry.DerivedCategory
public import WeilConjectures.Algebra.Homology.DerivedInternalHom
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Module
public import WeilConjectures.Algebra.Homology.ModuleStalkFunctor
public import Mathlib.LinearAlgebra.Dimension.Finrank

import WeilConjectures.RingTheory.KoszulRegularSequenceDualComplex
import WeilConjectures.RingTheory.KoszulConormalBasis
import WeilConjectures.AlgebraicGeometry.AffineConormalFrame
import WeilConjectures.AlgebraicGeometry.AffineKoszulScalarExtComparison
import WeilConjectures.AlgebraicGeometry.Modules.TensorPullbackStalk

/-! # Off-rank vanishing of pulled-back Koszul Ext stalks

## References

* Stacks Project, Tag 0BQZ.
-/

@[expose] public section

universe u w

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

private theorem stalk_isZero_of_zero_over (X : Scheme.{u}) (U : X.Opens)
    (M : X.Modules) (hM : IsZero (M.over U)) (x : X) (hx : x ∈ U) :
    IsZero ((RingedSpace.moduleStalkFunctor X.toRingedSpace x).obj M) := by
  have hz (a : ↑(TopCat.Presheaf.stalk M.val.presheaf x)) : a = 0 := by
    obtain ⟨V, hxV, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf a
    have hres : M.val.presheaf.map
        (homOfLE inf_le_left : V ⊓ U ⟶ V).op s = 0 := by
      have hid := (IsZero.iff_id_eq_zero _).mp hM
      exact congrArg (fun g ↦ g.val.app
        (op (Over.mk (homOfLE inf_le_right : V ⊓ U ⟶ U)))
        (M.val.presheaf.map (homOfLE inf_le_left : V ⊓ U ⟶ V).op s)) hid
    rw [← TopCat.Presheaf.germ_res_apply M.val.presheaf
      (homOfLE inf_le_left : V ⊓ U ⟶ V) x ⟨hxV, hx⟩ s, hres]
    exact map_zero _
  have : Subsingleton (↑(TopCat.Presheaf.stalk M.val.presheaf x)) :=
    ⟨fun a b ↦ (hz a).trans (hz b).symm⟩
  change IsZero (ModuleCat.of (X.presheaf.stalk x)
    (↑(TopCat.Presheaf.stalk M.val.presheaf x)))
  exact ModuleCat.isZero_of_subsingleton _

/-- The pulled-back scalar Ext stalk vanishes when its degree differs from conormal rank. -/
theorem koszulRegularImmersion_ext_offRank_stalk
    {Z Y : Scheme.{u}} (i : Z ⟶ Y) [IsClosedImmersion i]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (moduleRings Y.toRingedSpace))]
    (hregular : ∀ z : Z, ∃ U : Y.affineOpens, i z ∈ U.val ∧
      ∃ (n : ℕ) (f : Fin n → Γ(Y, U.val)),
        Ideal.span (Set.range f) = i.ker.ideal U ∧
          RingTheory.Sequence.IsKoszulRegular f)
    (r : LocallyConstant Z ℕ)
    (hr : ∀ z : Z, r z = Module.finrank (Z.presheaf.stalk z)
      ((RingedSpace.moduleStalkFunctor Z.toRingedSpace z).obj
        ((Scheme.Modules.tensorPullback i).obj i.ker.toModules)))
    (q : ℤ) (z : Z) (hq : q ≠ (r z : ℤ)) :
    let F : Y.Modules := (DerivedCategory.homologyFunctor
      (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) q).obj
        ((derivedInternalHom (Opens.grothendieckTopology Y) Y.toRingedSpace.sheaf).obj
          (op ((DerivedCategory.singleFunctor
            (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) 0).obj
              ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))),
            (DerivedCategory.singleFunctor
              (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) 0).obj
                (SheafOfModules.unit Y.ringCatSheaf)))
    IsZero ((RingedSpace.moduleStalkFunctor Z.toRingedSpace z).obj
      ((Scheme.Modules.tensorPullback i).obj F)) := by
  obtain ⟨U, hzU, n, f, hf, hreg⟩ := hregular z
  obtain ⟨b, _⟩ := ExteriorAlgebra.exists_koszul_conormal_basis
    (Γ(Y, U.val) : Type u) (i.ker.ideal U) n f hreg hf
  have hrn : r z = n := (hr z).trans ((affine_conormal_frame i U n b).2 z hzU)
  have hqn : q ≠ (n : ℤ) := by simpa only [hrn] using hq
  let := HasDerivedCategory.standard (ModuleCat.{u} (Γ(Y, U.val) : Type u))
  obtain ⟨φ, hφ, _⟩ := ExteriorAlgebra.exists_unique_koszul_conormal_comparison
    (Γ(Y, U.val) : Type u) (i.ker.ideal U) n f hreg hf
  have hdual := (ExteriorAlgebra.koszul_conormal_comparison_cohomology
    (Γ(Y, U.val) : Type u) (i.ker.ideal U) n f hreg hf φ hφ.1).2.1 q hqn
  obtain ⟨e⟩ := affine_koszul_scalar_ext_comparison i U n f hf hreg q
  let F : Y.Modules := (DerivedCategory.homologyFunctor
    (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) q).obj
      ((derivedInternalHom (Opens.grothendieckTopology Y) Y.toRingedSpace.sheaf).obj
        (op ((DerivedCategory.singleFunctor
          (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) 0).obj
            ((Scheme.Modules.pushforward i).obj (SheafOfModules.unit Z.ringCatSheaf))),
          (DerivedCategory.singleFunctor
            (SheafOfModules.{u} (moduleRings Y.toRingedSpace)) 0).obj
              (SheafOfModules.unit Y.ringCatSheaf)))
  have : (Scheme.Modules.overEquiv U.val).inverse.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_isLeftAdjoint _
  have hF : IsZero (F.over U.val) :=
    ((Scheme.Modules.overEquiv U.val).inverse.map_isZero
      ((Scheme.Modules.restrictFunctor U.property.isoSpec.hom).map_isZero
        ((tilde.functor Γ(Y, U.val)).map_isZero hdual))).of_iso e
  have hs := stalk_isZero_of_zero_over Y U.val F hF (i z) hzU
  obtain ⟨t, _⟩ := Scheme.Modules.exists_tensorPullback_stalk_iso i z
  exact ((ModuleCat.extendScalars (i.stalkMap z).hom).map_isZero hs).of_iso (t.app F)


end AlgebraicGeometry
