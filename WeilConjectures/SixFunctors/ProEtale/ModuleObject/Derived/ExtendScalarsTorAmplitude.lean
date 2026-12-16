/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.FlatModel
public import WeilConjectures.CategoryTheory.ModuleObjects.SixFunctors.ScalarTensorCancellation
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.TorAmplitude

/-!
# Derived extension of scalars preserves Tor amplitude

Let `φ : R ⟶ S` be a morphism of commutative ring objects of pro-étale sheaves of abelian groups
on a scheme `X`. If a complex `K` of `R`-modules has Tor amplitude in `[a, b]`, so has
`S ⊗ᴸ_R K` (`ProEtale.torAmplitudeIn_leftDerivedExtendScalars_obj`): `K` is represented by a
complex `P` of flat `R`-modules in degrees `[a, b]`, which is K-flat, so `S ⊗ᴸ_R K` is represented
by the complex `S ⊗_R P` of flat `S`-modules in degrees `[a, b]`.
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable {X : Scheme.{u}} {R S : Sheaf (ProEt.topology X) Ab.{u + 1}} [MonObj R] [IsCommMonObj R]
  [MonObj S] [IsCommMonObj S] (φ : R ⟶ S) [IsMonHom φ]

/-- **Derived extension of scalars preserves Tor amplitude.** If `K` has Tor amplitude in
`[a, b]` over `R`, then `S ⊗ᴸ_R K` has Tor amplitude in `[a, b]` over `S`. -/
theorem torAmplitudeIn_leftDerivedExtendScalars_obj {a b : ℤ}
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) R)}
    (hK : _root_.DerivedCategory.torAmplitudeIn _ a b K) :
    _root_.DerivedCategory.torAmplitudeIn _ a b ((L(Mod.extendScalars φ)).obj K) := by
  obtain ⟨P, _, _, hP, ⟨e⟩⟩ := _root_.DerivedCategory.exists_iso_Q_obj_flat_of_torAmplitudeIn hK
  let E := Mod.extendScalars φ
  have hPk := CochainComplex.kFlat_of_bounded_of_flat P a b hP
  have := E.isIso_leftDerivedFunctorCounit_app_of_kFlat P hPk
  let eL : (L(E)).obj K ≅
      _root_.DerivedCategory.Q.obj ((E.mapHomologicalComplex (.up ℤ)).obj P) :=
    (L(E)).mapIso (e.symm ≪≫ ((_root_.DerivedCategory.quotientCompQhIso _).app P).symm) ≪≫
      asIso (E.leftDerivedFunctorCounit.app ((HomotopyCategory.quotient _ _).obj P)) ≪≫
      _root_.DerivedCategory.Qh.mapIso ((E.mapHomotopyCategoryFactors (.up ℤ)).app P) ≪≫
      (_root_.DerivedCategory.quotientCompQhIso _).app ((E.mapHomologicalComplex (.up ℤ)).obj P)
  have : CochainComplex.IsStrictlyGE ((E.mapHomologicalComplex (.up ℤ)).obj P) a := by
    rw [CochainComplex.isStrictlyGE_iff]
    exact fun i hi ↦ E.map_isZero (CochainComplex.isZero_of_isStrictlyGE P a i hi)
  have : CochainComplex.IsStrictlyLE ((E.mapHomologicalComplex (.up ℤ)).obj P) b := by
    rw [CochainComplex.isStrictlyLE_iff]
    exact fun i hi ↦ E.map_isZero (CochainComplex.isZero_of_isStrictlyLE P b i hi)
  exact (_root_.DerivedCategory.torAmplitudeIn _ a b).prop_of_iso eL.symm
    (_root_.DerivedCategory.torAmplitudeIn_Q_obj_of_flat _ a b fun n ↦
      (Mod.extendScalars_preservesFlat φ).flat_obj (hP n))

/-- **Derived extension of scalars preserves finite Tor amplitude.** -/
theorem finiteTorAmplitude_leftDerivedExtendScalars_obj
    {K : DerivedCategory (Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) R)}
    (hK : _root_.DerivedCategory.finiteTorAmplitude _ K) :
    _root_.DerivedCategory.finiteTorAmplitude _ ((L(Mod.extendScalars φ)).obj K) :=
  let ⟨a, b, h⟩ := hK
  ⟨a, b, torAmplitudeIn_leftDerivedExtendScalars_obj φ h⟩

end AlgebraicGeometry.ProEtale
