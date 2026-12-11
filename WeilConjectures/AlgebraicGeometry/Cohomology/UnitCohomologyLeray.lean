/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.AlgebraicGeometry.ResolutionSectionClassOpenRestriction
public import WeilConjectures.AlgebraicGeometry.Module.ModuleCohomologyExtHMap
public import WeilConjectures.AlgebraicGeometry.Cohomology.UnitCohomologyFunctor
public import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.Basic
public import WeilConjectures.AlgebraicGeometry.RestrictedResolutionSectionsExist
import WeilConjectures.AlgebraicGeometry.AffineResolutionSectionBijective
import WeilConjectures.AlgebraicGeometry.ResolutionSectionScalarMap

/-!
# The Leray map for the cohomology of the structure sheaf

For a morphism of schemes `h : Y ⟶ T` and an open `U` of `T`, the Leray map
`Hᵠ(h⁻¹ U, 𝒪) ⟶ Γ(U, Rᵠh_* 𝒪_Y)` sends a cohomology class to the section of the higher direct
image it defines. It is bijective when `h` is quasi-compact and quasi-separated and `U` is
affine, it commutes with restriction to smaller opens, and it is linear over `Γ(U, 𝒪)`.

## Main definitions

- `AlgebraicGeometry.Scheme.Modules.unitLerayMap`: the Leray map.

## Main statements

- `AlgebraicGeometry.Scheme.Modules.unitLerayMap_bijective`: bijectivity over affine opens.
- `AlgebraicGeometry.Scheme.Modules.unitLerayMap_restrict`: compatibility with restriction.
- `AlgebraicGeometry.Scheme.Modules.unitLerayMap_smul`: linearity.

## References

* Stacks Project, Tags 01E4, 01F4 and 01XJ
-/

@[expose] public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Modules

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] enoughInjectives cohomologyHasSheafify cohomologyHasExt
attribute [local irreducible] moduleCohomologyFMap sectionCohomologyTheta resolutionSectionClass

variable {Y T : Scheme.{u}}

/-- The chosen injective resolution of the structure sheaf used to define the Leray map. -/
def unitInjectiveResolution (Y : Scheme.{u}) :
    InjectiveResolution (C := Y.Modules) (SheafOfModules.unit Y.ringCatSheaf) :=
  injectiveResolution _

/-- The chosen restriction of `unitInjectiveResolution` to an open. -/
def unitRestrictedResolution (Y : Scheme.{u}) (U : Y.Opens) :
    RestrictedResolutionSections (unitInjectiveResolution Y) U :=
  Classical.choice (restrictedResolutionSections_exists _ U)

/-- The class map of resolutions underlying the Leray map. -/
def unitLerayClass (h : Y ⟶ T) (q : ℕ) (U : T.Opens) :=
  resolutionSectionClass (unitRestrictedResolution Y (h ⁻¹ᵁ U)).resolution
      (((pushforward h).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (unitInjectiveResolution Y).cocomplex)
      U (unitRestrictedResolution Y (h ⁻¹ᵁ U)).sections q ≫
    Hom.app ((unitInjectiveResolution Y).isoRightDerivedObj (pushforward h) q).inv U

/-- The **Leray map** `Hᵠ(h⁻¹ U, 𝒪) ⟶ Γ(U, Rᵠh_* 𝒪_Y)`. -/
def unitLerayMap (h : Y ⟶ T) (q : ℕ) (U : T.Opens) :
    H (SheafOfModules.unit (h ⁻¹ᵁ U).toScheme.ringCatSheaf) q →+
      Γ((higherDirectImage h q).obj (SheafOfModules.unit Y.ringCatSheaf), U) :=
  (unitLerayClass h q U).hom.comp
    ((moduleCohomologyExtResolutionEquiv (h ⁻¹ᵁ U).toScheme
      ((restrictFunctor (h ⁻¹ᵁ U).ι).obj
        (SheafOfModules.unit Y.ringCatSheaf)) q).symm.toAddMonoidHom.comp
      (H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q))

/-- Evaluation of a composite through `forget₂ (ModuleCat R) AddCommGrpCat`, for an arbitrary
module `M`: at concrete cohomology modules the kernel would otherwise unfold the coercions. -/
private lemma forget₂_comp_symm_apply {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    (Z : AddCommGrpCat.{u}) (f : (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}).obj M ⟶ Z)
    {A B : Type u} [AddCommGroup A] [AddCommGroup B] (e : M ≃+ B) (g : A →+ B) (y : A) :
    (f.hom.comp (e.symm.toAddMonoidHom.comp g)) y = f (e.symm (g y)) :=
  rfl

/-- The Leray map applied to a class, unfolded. -/
theorem unitLerayMap_apply (h : Y ⟶ T) (q : ℕ) (U : T.Opens)
    (y : H (SheafOfModules.unit (h ⁻¹ᵁ U).toScheme.ringCatSheaf) q) :
    unitLerayMap h q U y = unitLerayClass h q U
      ((moduleCohomologyExtResolutionEquiv (h ⁻¹ᵁ U).toScheme
        ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)) q).symm
          (H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q y)) := by
  delta unitLerayMap
  -- `congr 1` makes the kernel compare the coercions argument by argument; comparing them as a
  -- whole unfolds the higher direct image.
  refine Eq.trans ?_ ((forget₂_comp_symm_apply _ _ (unitLerayClass h q U)
    (moduleCohomologyExtResolutionEquiv (h ⁻¹ᵁ U).toScheme
      ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)) q)
    (H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q) y).trans ?_)
  · congr 1
  · congr 1

/-- The Leray map is bijective over affine opens (Stacks, Tags 01XJ and 01E4). -/
theorem unitLerayMap_bijective (h : Y ⟶ T) [QuasiCompact h] [QuasiSeparated h] (q : ℕ)
    (U : T.Opens) (hU : IsAffineOpen U) : Function.Bijective (unitLerayMap h q U) := by
  have : (SheafOfModules.unit Y.ringCatSheaf).IsQuasicoherent :=
    SheafOfModules.isQuasicoherent_unit (R := Y.ringCatSheaf)
  have hc :=
    affine_resolutionSectionClass_bijective h (SheafOfModules.unit Y.ringCatSheaf)
    (unitInjectiveResolution Y) q U hU (unitRestrictedResolution Y (h ⁻¹ᵁ U))
  have hm : Function.Bijective (H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q) :=
    (H.mapLinearEquiv (restrictUnitIso (h ⁻¹ᵁ U).ι).symm q).bijective
  exact hc.comp ((AddEquiv.bijective (moduleCohomologyExtResolutionEquiv _ _ q).symm).comp hm)

/-- The Leray map is linear over `Γ(U, 𝒪)`. -/
theorem unitLerayMap_smul (h : Y ⟶ T) (q : ℕ) (U : T.Opens) (a : Γ(T, U))
    (y : H (SheafOfModules.unit (h ⁻¹ᵁ U).toScheme.ringCatSheaf) q) :
    unitLerayMap h q U
        ((h.resLE U (h ⁻¹ᵁ U) le_rfl ≫ U.toSpecΓ).appTop ((Scheme.ΓSpecIso Γ(T, U)).inv a) • y) =
      a • unitLerayMap h q U y := by
  let E := moduleCohomologyExtResolutionEquiv (h ⁻¹ᵁ U).toScheme
    ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)) q
  let b := (h.resLE U (h ⁻¹ᵁ U) le_rfl ≫ U.toSpecΓ).appTop ((Scheme.ΓSpecIso Γ(T, U)).inv a)
  have h₁ : H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q (b • y) =
      b • H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q y :=
    H.map_smul _ q b y
  have h₂ (w : H ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)) q) :
      E.symm (b • w) = ((RingedSpace.moduleCohomology (h ⁻¹ᵁ U).toScheme.toRingedSpace q).map
        (((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)).smulHom
          b)).hom (E.symm w) := by
    apply E.injective
    rw [E.apply_symm_apply, moduleCohomologyExtResolutionEquiv_naturality, E.apply_symm_apply]
    rfl
  have h₃ := resolutionSectionClass_map_smulHom h (SheafOfModules.unit Y.ringCatSheaf)
    (unitInjectiveResolution Y) q U (unitRestrictedResolution Y (h ⁻¹ᵁ U)) a
    (E.symm (H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q y))
  rw [unitLerayMap_apply, unitLerayMap_apply]
  exact (congrArg (unitLerayClass h q U) ((congrArg E.symm h₁).trans (h₂ _))).trans h₃

/-- The unit-module identifications of restrictions to two nested opens intertwine the
structural map `𝒪_U ⟶ j_* 𝒪_L` of the inclusion `j` with the restriction unit. -/
theorem restrictUnitIso_hom_comp_unitToPushforwardObjUnit {Y : Scheme.{u}} {U L : Y.Opens}
    (e : L ≤ U) :
    (restrictUnitIso U.ι).hom ≫
        SheafOfModules.unitToPushforwardObjUnit (Y.homOfLE e).toRingCatSheafHom =
      ((restrictAdjunction (Y.homOfLE e)).unit.app
          ((restrictFunctor U.ι).obj (SheafOfModules.unit Y.ringCatSheaf)) ≫
        (pushforward (Y.homOfLE e)).map
          ((restrictFunctorComp (Y.homOfLE e) U.ι).symm.app
              (SheafOfModules.unit Y.ringCatSheaf) ≪≫
            (restrictFunctorCongr (Y.homOfLE_ι e)).app
              (SheafOfModules.unit Y.ringCatSheaf)).hom) ≫
        (pushforward (Y.homOfLE e)).map (restrictUnitIso L.ι).hom := by
  ext V x
  change (Y.homOfLE e).app V ((U.ι.appIso V).hom x) =
    (L.ι.appIso _).hom (Y.presheaf.map _ (Y.presheaf.map _ (Y.presheaf.map _ x)))
  rw [Scheme.Opens.ι_appIso, Scheme.Opens.ι_appIso, Scheme.homOfLE_app]
  simp only [Iso.refl_hom, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The class map underlying the Leray map commutes with restriction to a smaller open. -/
theorem unitLerayClass_open_restriction (h : Y ⟶ T) (q : ℕ) {U U' : T.Opens} (e : U' ≤ U)
    (x : (RingedSpace.moduleCohomology (h ⁻¹ᵁ U).toScheme.toRingedSpace q).obj
      ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf))) :
    unitLerayClass h q U' (cohomologyOpenRestriction (SheafOfModules.unit Y.ringCatSheaf)
        (h ⁻¹ᵁ U) (h ⁻¹ᵁ U') (h.preimage_mono e) q x) =
      ((higherDirectImage h q).obj (SheafOfModules.unit Y.ringCatSheaf)).presheaf.map
        (homOfLE e).op (unitLerayClass h q U x) := by
  have hr := resolutionSectionClass_open_restriction h (SheafOfModules.unit Y.ringCatSheaf)
    (unitInjectiveResolution Y) q U U' e (h ⁻¹ᵁ U) rfl (unitRestrictedResolution Y (h ⁻¹ᵁ U))
    (unitRestrictedResolution Y (h ⁻¹ᵁ U')) x
  have hs : (unitRestrictedResolution Y (h ⁻¹ᵁ U)).sections ≪≫ eqToIso (congrArg (fun T ↦
      ((RingedSpace.openModuleSections Y.toRingedSpace T).mapHomologicalComplex
        (ComplexShape.up ℕ)).obj (unitInjectiveResolution Y).cocomplex)
          (rfl : h ⁻¹ᵁ U = h ⁻¹ᵁ U)) = (unitRestrictedResolution Y (h ⁻¹ᵁ U)).sections := by
    rw [eqToIso_refl, Iso.trans_refl]
  rw [hs] at hr
  exact hr

/-- The pullback along the inclusion of nested opens, transported along `restrictUnitIso`. -/
theorem unitCohomologyPullback_restrictUnitIso (h : Y ⟶ T) (q : ℕ) {U U' : T.Opens}
    (e : U' ≤ U)
    (w : H ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)) q) :
    unitCohomologyPullback (Y.homOfLE (h.preimage_mono e)) q
        (H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).hom q w) =
      H.map (restrictUnitIso (h ⁻¹ᵁ U').ι).hom q
        (Sheaf.H.map (coeff (Y.homOfLE (h.preimage_mono e))
          ((restrictAdjunction (Y.homOfLE (h.preimage_mono e))).unit.app
              ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)) ≫
            (pushforward (Y.homOfLE (h.preimage_mono e))).map
              ((restrictFunctorComp (Y.homOfLE (h.preimage_mono e)) (h ⁻¹ᵁ U).ι).symm.app
                  (SheafOfModules.unit Y.ringCatSheaf) ≪≫
                (restrictFunctorCongr (Y.homOfLE_ι (h.preimage_mono e))).app
                  (SheafOfModules.unit Y.ringCatSheaf)).hom)) q
          (Sheaf.H.mapFunctor (invImage (Y.homOfLE (h.preimage_mono e)))
            (constIso (Y.homOfLE (h.preimage_mono e))).symm
            ((SheafOfModules.toSheaf _).obj
              ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf))) q w)) := by
  rw [unitCohomologyPullback_apply]
  simp only [H.map]
  exact sheafComparison_naturality _ _ _ _ _ _ (coeff_naturality _ _ _ _ _
    (restrictUnitIso_hom_comp_unitToPushforwardObjUnit (h.preimage_mono e))) q w

/-- The pullback along nested opens corresponds to `cohomologyOpenRestriction` under the
module/Ext comparison. -/
theorem moduleCohomologyExtResolutionEquiv_symm_unitCohomologyPullback (h : Y ⟶ T) (q : ℕ)
    {U U' : T.Opens} (e : U' ≤ U)
    (y : H (SheafOfModules.unit (h ⁻¹ᵁ U).toScheme.ringCatSheaf) q) :
    (moduleCohomologyExtResolutionEquiv (h ⁻¹ᵁ U').toScheme
      ((restrictFunctor (h ⁻¹ᵁ U').ι).obj (SheafOfModules.unit Y.ringCatSheaf)) q).symm
        (H.map (restrictUnitIso (h ⁻¹ᵁ U').ι).inv q
          (unitCohomologyPullback (Y.homOfLE (h.preimage_mono e)) q y)) =
      cohomologyOpenRestriction (SheafOfModules.unit Y.ringCatSheaf) (h ⁻¹ᵁ U) (h ⁻¹ᵁ U')
        (h.preimage_mono e) q ((moduleCohomologyExtResolutionEquiv (h ⁻¹ᵁ U).toScheme
          ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)) q).symm
            (H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q y)) := by
  have hpull := unitCohomologyPullback_restrictUnitIso h q e
    (H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q y)
  rw [← H.map_comp_apply, Iso.inv_hom_id, H.map_id_apply] at hpull
  have hm := moduleCohomologyExtResolutionEquiv_hmap (Y.homOfLE (h.preimage_mono e))
    ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf))
    ((restrictFunctor (h ⁻¹ᵁ U').ι).obj (SheafOfModules.unit Y.ringCatSheaf))
    ((restrictAdjunction (Y.homOfLE (h.preimage_mono e))).unit.app
        ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)) ≫
      (pushforward (Y.homOfLE (h.preimage_mono e))).map
        ((restrictFunctorComp (Y.homOfLE (h.preimage_mono e)) (h ⁻¹ᵁ U).ι).symm.app
            (SheafOfModules.unit Y.ringCatSheaf) ≪≫
          (restrictFunctorCongr (Y.homOfLE_ι (h.preimage_mono e))).app
            (SheafOfModules.unit Y.ringCatSheaf)).hom) q
    ((moduleCohomologyExtResolutionEquiv (h ⁻¹ᵁ U).toScheme
        ((restrictFunctor (h ⁻¹ᵁ U).ι).obj (SheafOfModules.unit Y.ringCatSheaf)) q).symm
          (H.map (restrictUnitIso (h ⁻¹ᵁ U).ι).inv q y))
  refine (AddEquiv.symm_apply_eq _).mpr (((congrArg (H.map (restrictUnitIso
    (h ⁻¹ᵁ U').ι).inv q) hpull).trans ?_).trans hm.symm)
  simp only [← H.map_comp_apply, Iso.hom_inv_id, H.map_id_apply, AddEquiv.apply_symm_apply]
  rfl

/-- The Leray map commutes with restriction to a smaller open. -/
theorem unitLerayMap_restrict (h : Y ⟶ T) (q : ℕ) {U U' : T.Opens} (e : U' ≤ U)
    (y : H (SheafOfModules.unit (h ⁻¹ᵁ U).toScheme.ringCatSheaf) q) :
    unitLerayMap h q U' (unitCohomologyPullback (Y.homOfLE (h.preimage_mono e)) q y) =
      ((higherDirectImage h q).obj (SheafOfModules.unit Y.ringCatSheaf)).presheaf.map
        (homOfLE e).op (unitLerayMap h q U y) := by
  rw [unitLerayMap_apply, unitLerayMap_apply]
  exact (congrArg (unitLerayClass h q U')
    (moduleCohomologyExtResolutionEquiv_symm_unitCohomologyPullback h q e y)).trans
      (unitLerayClass_open_restriction h q e _)

end

end AlgebraicGeometry.Scheme.Modules
