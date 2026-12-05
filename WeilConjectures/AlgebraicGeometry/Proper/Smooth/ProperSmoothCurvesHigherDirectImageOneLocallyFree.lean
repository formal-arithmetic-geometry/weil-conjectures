/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Geometrically.Connected
public import Mathlib.AlgebraicGeometry.Geometrically.Reduced
public import Mathlib.Topology.KrullDimension
public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Basic
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.FiniteFreeComplex
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.CechResolutionDerived
import WeilConjectures.AlgebraicGeometry.Cohomology.RelativeSerre
import WeilConjectures.AlgebraicGeometry.Modules.FreeComplexHomologyOne
import WeilConjectures.AlgebraicGeometry.Modules.FiniteDescent
import WeilConjectures.AlgebraicGeometry.FieldBaseChangeDimension
import WeilConjectures.AlgebraicGeometry.TensorPullbackStructureSheaf
import WeilConjectures.AlgebraicGeometry.Proper.Flat.ProperFlatGlobalSections
import WeilConjectures.AlgebraicGeometry.Proper.Smooth.ProperSmoothCurvesGaHigherDirectImageVanishing
import WeilConjectures.Mathlib.AlgebraicGeometry.Geometrically.Reduced

/-!
# Local freeness of `R¹f_* 𝒪` for a family of curves

For a proper smooth morphism `f : C ⟶ S` with geometrically connected fibres of dimension at
most one, the higher direct image `R¹f_* 𝒪_C` is a finite locally free `𝒪_S`-module
(`AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFree_higherDirectImage_one_unit`). No
hypothesis on the base `S` is needed.

## Implementation details

Locally on `S`, `R f_* 𝒪_C` is computed by a bounded complex `P` of finite free modules,
compatibly with every base change. Since `𝒪_T → f_{T*} 𝒪_{C_T}` is an isomorphism for every
base change `f_T` of `f` (Stacks, Tag 0E0L), `H⁰(g^* P) ≅ 𝒪` for every `g`; since the fibres
have dimension at most one, the fibres `P ⊗ κ(s)` are exact in degrees `≥ 2`. The algebraic
statement `IsFiniteFreeComplex.isFiniteLocallyFree_homology_one` then shows that `H¹(P)` is
finite locally free.

## References

* Stacks Project, Tags 0BDJ and 0E0L
* [R. Hartshorne, *Algebraic Geometry*, III.12.11]
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry

/-- The fibres of a base change of a morphism locally of finite type have dimension at most `d`
if the fibres of the morphism do. -/
theorem topologicalKrullDim_fiber_pullback_snd_le {X S T : Scheme.{u}} (f : X ⟶ S)
    [LocallyOfFiniteType f] (g : T ⟶ S) {d : ℕ}
    (hd : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ d) (t : T) :
    topologicalKrullDim ((pullback.snd f g).fiber t) ≤ d := by
  have H := isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g) t
  refine (IsHomeomorph.topologicalKrullDim_eq _
    H.isoPullback.hom.homeomorph.isHomeomorph).le.trans ?_
  have : LocallyOfFiniteType (f.fiberToSpecResidueField (g t)) := by
    unfold Scheme.Hom.fiberToSpecResidueField
    infer_instance
  exact (topologicalKrullDim_pullback_le_of_field _ _).trans (hd _)

namespace Scheme.Modules

/-- For `f : X ⟶ S` proper, flat, of finite presentation, with geometrically reduced and
geometrically connected fibres, the direct image of `𝒪` along every base change `f_T` of `f`
is `𝒪_T`. -/
theorem nonempty_higherDirectImage_zero_pullback_unit_iso {X S T : Scheme.{u}} (f : X ⟶ S)
    [IsProper f] [Flat f] [LocallyOfFinitePresentation f]
    (hred : ∀ s : S, GeometricallyReduced (f.fiberToSpecResidueField s))
    (hconn : ∀ s : S, GeometricallyConnected (f.fiberToSpecResidueField s)) (g : T ⟶ S)
    [HasInjectiveResolutions (Limits.pullback f g).Modules] :
    Nonempty ((higherDirectImage (pullback.snd f g) 0).obj
        ((Modules.pullback (pullback.fst f g)).obj (SheafOfModules.unit X.ringCatSheaf)) ≅
      SheafOfModules.unit T.ringCatSheaf) := by
  have hu := (isIso_structureSheafMap_of_proper_flat_geometricallyReduced_connected_fibers
    f hred hconn).2 g
  obtain ⟨hiso, hcomp⟩ := tensorPullbackObjUnitToUnit_isIso (pullback.snd f g)
  have : IsIso (SheafOfModules.unitToPushforwardObjUnit
      (pullback.snd f g).toRingCatSheafHom) := by
    rw [← hcomp]
    infer_instance
  exact ⟨(pushforward (pullback.snd f g)).rightDerivedZeroIsoSelf.app _ ≪≫
    (pushforward (pullback.snd f g)).mapIso (pullbackObjUnitIso _) ≪≫
    (asIso (SheafOfModules.unitToPushforwardObjUnit
      (pullback.snd f g).toRingCatSheafHom)).symm⟩

/-- **`R¹f_* 𝒪` of a family of curves is finite locally free.** For a proper smooth morphism
`f : C ⟶ S` with geometrically connected fibres of dimension at most one, the higher direct
image `R¹f_* 𝒪_C` is a finite locally free `𝒪_S`-module. -/
@[stacks 0BDJ]
theorem isFiniteLocallyFree_higherDirectImage_one_unit {C S : Scheme.{u}} (f : C ⟶ S)
    [IsProper f] [Smooth f] [GeometricallyConnected f] [HasInjectiveResolutions C.Modules]
    (h_dim : ∀ s : S, topologicalKrullDim (f.fiber s) ≤ 1) :
    ((higherDirectImage f 1).obj (SheafOfModules.unit C.ringCatSheaf)).IsFiniteLocallyFree := by
  have := Smooth.geometricallyReduced f
  have : SheafOfModules.IsInvertible.{u, u, u} (SheafOfModules.unit C.ringCatSheaf) :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u}
  have : SheafOfModules.IsFinitePresentation.{u, u, u} (SheafOfModules.unit C.ringCatSheaf) :=
    SheafOfModules.IsFiniteLocallyFree.isFinitePresentation.{u, u, u} _
  have hflat := isFlatOver_of_isInvertible f (SheafOfModules.unit C.ringCatSheaf)
  have key (s : S) : ∃ U : S.Opens, s ∈ U ∧ ((Modules.pullback U.ι).obj
      ((higherDirectImage f 1).obj (SheafOfModules.unit C.ringCatSheaf))).IsFiniteLocallyFree := by
    obtain ⟨U, P, d, hsU, hP, hbc⟩ :=
      exists_isFiniteFreeComplex_higherDirectImage f _ hflat s
    refine ⟨U, hsU, ?_⟩
    have hP1 : (P.homology 1).IsFiniteLocallyFree := by
      refine hP.isFiniteLocallyFree_homology_one (fun {Z} g ↦ ?_) (fun y q hq ↦ ?_)
      · have := isGrothendieckAbelian (Limits.pullback f (g ≫ U.ι))
        obtain ⟨e⟩ := hbc g _ _ (IsPullback.of_hasPullback f (g ≫ U.ι)) 0
        obtain ⟨e'⟩ := nonempty_higherDirectImage_zero_pullback_unit_iso f
          (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (g ≫ U.ι)
        exact ⟨e ≪≫ e'⟩
      · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ q)
        set h := U.toScheme.fromSpecResidueField y ≫ U.ι
        have := isGrothendieckAbelian (Limits.pullback f h)
        obtain ⟨e⟩ := hbc _ _ _ (IsPullback.of_hasPullback f h) n
        refine IsZero.of_iso ?_ (e ≪≫ (higherDirectImage _ n).mapIso (pullbackObjUnitIso _))
        have : (SheafOfModules.unit (Limits.pullback f h).ringCatSheaf).IsQuasicoherent :=
          SheafOfModules.isQuasicoherent_unit (R := (Limits.pullback f h).ringCatSheaf)
        exact isZero_higherDirectImage_of_subsingleton_H _ _ n
          (subsingleton_H_unit_of_topologicalKrullDim_fiber_le (pullback.snd f h) (d := 1)
            (topologicalKrullDim_fiber_pullback_snd_le f h h_dim) (by omega))
    have := isGrothendieckAbelian (f ⁻¹ᵁ U).toScheme
    have sq : IsPullback (f ⁻¹ᵁ U).ι (f ∣_ U) f (𝟙 U.toScheme ≫ U.ι) := by
      rw [Category.id_comp]
      exact (isPullback_morphismRestrict f U).flip
    obtain ⟨e₁⟩ := nonempty_higherDirectImage_iso_restrict f _ U.ι _ _
      (isPullback_morphismRestrict f U).flip 1
    obtain ⟨e₂⟩ := hbc (𝟙 _) _ _ sq 1
    let e₃ : ((Modules.pullback (𝟙 U.toScheme)).mapHomologicalComplex _).obj P ≅ P :=
      HomologicalComplex.Hom.isoOfComponents (fun n ↦ (Modules.pullbackId _).app (P.X n))
        (fun i j _ ↦ ((Modules.pullbackId _).hom.naturality (P.d i j)).symm)
    exact isFiniteLocallyFree_of_iso ((HomologicalComplex.homologyMapIso e₃ 1).symm ≪≫ e₂ ≪≫
      e₁ ≪≫ (restrictFunctorIsoPullback U.ι).app _)
  choose U hU h using key
  refine isFiniteLocallyFree_of_isOpenImmersion _ (fun s ↦ (U s).ι) ?_ h
  refine eq_top_iff.2 fun s _ ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨s, ?_⟩
  rw [Scheme.Opens.opensRange_ι]
  exact hU s

end Scheme.Modules

end AlgebraicGeometry
