/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.TraceFormula.GrothendieckLefschetz.DerivedHomIsoTranspose
public import WeilConjectures.SixFunctors.Etale.Derived.SmoothDuality.LowerShriekTraceCounitBaseChange
public import WeilConjectures.CategoryTheory.Adjunction.SectionIntegralTranspose
public import WeilConjectures.TraceFormula.GrothendieckLefschetz.KernelPoint

/-!
# The integral of a transposed coefficient as a trace

Let `f : Y ⟶ T` be a proper morphism, `Λ` a finite ring, `A, B ∈ D(T_ét, Λ)` and
`v : Lf^* A ⟶ Rf^! B`. The integral `Λ_T ⟶ RHom(A, B)` of the transpose
`Λ_Y ⟶ RHom(Lf^* A, Rf^! B) ≅ Rf^! RHom(A, B)` of `v` is, after uncurrying, the *trace* of `v`,
`A ⊗ Λ_T ≅ A ⟶ Rf_* Lf^* A ≅ Rf_! Lf^* A ⟶ Rf_! Rf^! B ⟶ B`
(`AlgebraicGeometry.Etale.derivedTensor_map_sectionIntegral_comp_counit`).
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory Opposite

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme _root_.AlgebraicGeometry.Etale.DerivedCategory

-- As in `WeilConjectures.SixFunctors.Etale.Derived.UpperShriekDerivedHomIsoOfIso`.
attribute [local instance 10000]
  CategoryTheory.Abelian.hasKInjectiveResolutions_of_isGrothendieckAbelian
  AlgebraicGeometry.Etale.lowerStar_additive CategoryTheory.Sheaf.instHasColimitsOfShape
  CategoryTheory.Limits.hasExactColimitsOfShape_int AlgebraicGeometry.Etale.additive_upperStar
  AlgebraicGeometry.Etale.hasFunctorialFlatResolution_sheaf

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ] {Y T : Scheme.{u}} (f : Y ⟶ T)

set_option hygiene false in
/-- `Rf_!`. -/
local notation "𝔖" => R(f)_![ModuleCat.{u + 1} Λ]
set_option hygiene false in
/-- `Rf^!`. -/
local notation "𝔑" => R(f)^![Λ]
set_option hygiene false in
/-- `Rf_! ⊣ Rf^!`. -/
local notation "𝔞" => rightDerivedUpperShriekAdjunction Λ f
set_option hygiene false in
/-- `Rf_! ≅ Rf_*`. -/
local notation "𝔠" => rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) f
set_option hygiene false in
/-- `Lf^* ⊣ Rf_*`. -/
local notation "𝔭" => derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) f
set_option hygiene false in
/-- `Rf_*`. -/
local notation "𝔔" => R((f)_*[ModuleCat.{u + 1} Λ])
set_option hygiene false in
/-- `Lf^*`. -/
local notation "𝔏" => L((f)^*[ModuleCat.{u + 1} Λ])
set_option hygiene false in
/-- The symmetry of `⊗ᴸ` on `T`. -/
local notation "βT" => derivedTensorBraiding (ModuleCat.{u + 1} Λ) T
set_option hygiene false in
/-- The symmetry of `⊗ᴸ` on `Y`. -/
local notation "βY" => derivedTensorBraiding (ModuleCat.{u + 1} Λ) Y
set_option hygiene false in
/-- The tensor comparison of `Lf^*`. -/
local notation "𝔱" => leftDerivedUpperStarTensorComparison (ModuleCat.{u + 1} Λ) f

omit [Finite Λ] in
/-- The unit constraint of `Lf^*` read through the symmetries of `⊗ᴸ`:
`Lf^*(A ⊗ Λ) ⟶ Lf^*(Λ ⊗ A) ⟶ Lf^* Λ ⊗ Lf^* A ≅ Λ ⊗ Lf^* A ⟶ Lf^* A ⊗ Λ ≅ Lf^* A` is
`Lf^*` of the right unitor. -/
lemma leftDerivedUpperStar_map_derivedTensorBraiding_comp_unit
    (A : _root_.DerivedCategory (Sheaf T.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (𝔏).map (((βT).hom.app A).app (𝟙_ _)) ≫ ((𝔱).app (𝟙_ _)).app A ≫
        ((-⊗ᴸ-(Y)[ModuleCat.{u + 1} Λ]).map
          (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom).app ((𝔏).obj A) ≫
        ((βY).inv.app ((𝔏).obj A)).app (𝟙_ _) ≫ (ρ_ ((𝔏).obj A)).hom =
      (𝔏).map (ρ_ A).hom := by
  have h₁ := ((βY).hom.app ((𝔏).obj A)).naturality
    (leftDerivedUpperStarUnitIso (ModuleCat.{u + 1} Λ) f).hom
  rw [Functor.flip_obj_map] at h₁
  rw [reassoc_of% (leftDerivedUpperStar_map_derivedTensorBraiding_comp_tensorComparison f A
    (𝟙_ _)), reassoc_of% h₁.symm, Iso.hom_inv_id_app_app_assoc]
  exact leftDerivedUpperStarTensorComparison_rightUnitor_hom _ f A

end AlgebraicGeometry.Etale
