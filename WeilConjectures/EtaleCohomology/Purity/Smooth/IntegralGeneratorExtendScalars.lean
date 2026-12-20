/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.EtaleCohomology.TateTwist.KummerClass.ConstantSheafExtendScalarsInt
public import WeilConjectures.EtaleCohomology.Purity.Smooth.ExtendScalarsCohomologyPullback
public import WeilConjectures.AlgebraicGeometry.OrdinaryFiniteP1Kummer
import all WeilConjectures.AlgebraicGeometry.SupportedDerivedUnitForget
import all WeilConjectures.AlgebraicGeometry.FiniteP1ChernMapBaseChange

/-!
# The integral generator of the constant sheaf `Λ`

Two maps `ℤ_X ⟶ Λ_X` from the constant sheaf `ℤ` to the constant sheaf `Λ` (viewed as an abelian
sheaf) are used to read classes with coefficients in `Λ` as abelian cohomology classes:
`AlgebraicGeometry.Etale.ordinaryFiniteIntegralGenerator` (the section `1`) and
`AlgebraicGeometry.Etale.unitIntToExtendScalars` (the unit `ℤ_X ⟶ Λ ⊗ ℤ_X`). They agree under the
identifications `Λ ⊗ ℤ_X ≅ Λ_X`: `extendScalarsConstantZModIso`
(`ordinaryFiniteIntegralGenerator_comp_extendScalarsConstantZModIso_inv`)
and the identification `constantSheafIsoExtendScalarsInt` pulled back from `Spec ℤ[1/n]`
(`ordinaryFiniteIntegralGenerator_comp_constantSheafIsoExtendScalarsInt_hom`).
-/

@[expose] public section

universe u

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry.Etale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ]

/-- The identification `Λ ⊗ ℤ ≅ Λ` sends `1 ⊗ 1` to `1`, in adjoint form. -/
theorem extendScalarsAddCommGrpAdj_homEquiv_zmodIso_one :
    ((ModuleCat.extendScalarsAddCommGrpAdj Λ).homEquiv _ _
      (ModuleCat.extendScalarsAddCommGrpZModIso (Λ := Λ) (n := 0) (by simp)).hom).hom
        (ULift.up 1) = (1 : Λ) := by
  have hM : ∀ a : (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj (ModuleCat.of Λ Λ),
      (0 : ℕ) • a = 0 := fun a ↦ zero_nsmul a
  have h : (ModuleCat.extendScalarsAddCommGrpZModIso (Λ := Λ) (n := 0) (by simp)).hom =
      ((ModuleCat.extendScalarsAddCommGrpAdj Λ).homEquiv _ _).symm
        ((AddCommGrpCat.zmodHomEquiv _ hM).symm (1 : Λ)) := rfl
  rw [h, Equiv.apply_symm_apply]
  exact (AddCommGrpCat.zmodHomEquiv _ hM).apply_symm_apply (1 : Λ)

/-- The identification `Λ ⊗ ℤ ≅ Λ` sends `1 ⊗ 1` to `1`. -/
theorem extendScalarsAddCommGrpAdj_unit_comp_zmodIso_one :
    ((ModuleCat.extendScalarsAddCommGrpAdj Λ).unit.app
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod 0))) ≫
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
        (ModuleCat.extendScalarsAddCommGrpZModIso (Λ := Λ) (n := 0) (by simp)).hom).hom
      (ULift.up 1) = (1 : Λ) := by
  erw [← Adjunction.homEquiv_unit]
  exact extendScalarsAddCommGrpAdj_homEquiv_zmodIso_one Λ

/-- The composite `ℤ ⟶ Λ ⊗ ℤ ≅ Λ` is the canonical map `k ↦ k • 1`. -/
theorem ulift_comp_extendScalarsAddCommGrpAdj_unit_comp_zmodIso :
    (AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of (ULift.{u + 1} ℤ))
      (Y := AddCommGrpCat.of (ULift.{u + 1} (ZMod 0)))
      (AddEquiv.ulift.trans (AddEquiv.ulift (α := ZMod 0)).symm)).hom ≫
      (ModuleCat.extendScalarsAddCommGrpAdj Λ).unit.app
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod 0))) ≫
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
        (ModuleCat.extendScalarsAddCommGrpZModIso (Λ := Λ) (n := 0) (by simp)).hom =
      AddCommGrpCat.ofHom ((Int.castAddHom Λ).comp AddEquiv.ulift.toAddMonoidHom) := by
  ext ⟨a⟩
  have ha : (AddEquiv.toAddCommGrpIso (X := AddCommGrpCat.of (ULift.{u + 1} ℤ))
      (Y := AddCommGrpCat.of (ULift.{u + 1} (ZMod 0)))
      (AddEquiv.ulift.trans (AddEquiv.ulift (α := ZMod 0)).symm)).hom.hom (ULift.up a) =
      (a • ULift.up (1 : ZMod 0) : ULift.{u + 1} (ZMod 0)) := by
    apply ULift.ext
    change (a : ZMod 0) = a • (1 : ZMod 0)
    simp
  have h1 := extendScalarsAddCommGrpAdj_unit_comp_zmodIso_one Λ
  rw [AddCommGrpCat.hom_comp, AddMonoidHom.coe_comp, Function.comp_apply, ha, map_zsmul]
  erw [h1]
  simp
  rfl

/-- The integral generator `ℤ_Y ⟶ Λ_Y` is the constant sheaf on `k ↦ k • 1`, read through
`forget₂ ∘ constantSheaf ≅ constantSheaf ∘ forget₂`. -/
theorem ordinaryFiniteIntegralGenerator_eq (Y : Scheme.{u}) :
    ordinaryFiniteIntegralGenerator Λ Y =
      (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).map
          (AddCommGrpCat.ofHom ((Int.castAddHom Λ).comp AddEquiv.ulift.toAddMonoidHom)) ≫
        (constantSheafSheafComposeForget₂Iso Λ).inv.app (ModuleCat.of Λ Λ) := by
  let adjA := constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1} terminalIsTerminal
  let adjΛ := constantSheafAdj Y.smallEtaleTopology (ModuleCat.{u + 1} Λ) terminalIsTerminal
  have hU := forget₂_map_constantSheafAdj_unit_app Λ Y (ModuleCat.of Λ Λ)
  apply (adjA.homEquiv _ _).injective
  have hUA (M : AddCommGrpCat.{u + 1}) : adjA.unit.app M =
      (toSheafify Y.smallEtaleTopology ((Functor.const _).obj M)).app (op (⊤_ Y.Etale)) := by
    rw [← Adjunction.homEquiv_id, constantSheafAdj_homEquiv_apply]
    rfl
  have hUΛ : adjΛ.unit.app (ModuleCat.of Λ Λ) =
      (toSheafify Y.smallEtaleTopology ((Functor.const _).obj (ModuleCat.of Λ Λ))).app
        (op (⊤_ Y.Etale)) := by
    rw [← Adjunction.homEquiv_id, constantSheafAdj_homEquiv_apply]
    rfl
  have hinv : (toSheafify Y.smallEtaleTopology ((Functor.const _).obj
      ((forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).obj (ModuleCat.of Λ Λ)))).app
        (op (⊤_ Y.Etale)) ≫
      ((constantSheafSheafComposeForget₂Iso Λ).inv.app (ModuleCat.of Λ Λ)).hom.app
        (op (⊤_ Y.Etale)) =
      (forget₂ (ModuleCat.{u + 1} Λ) AddCommGrpCat.{u + 1}).map
        ((toSheafify Y.smallEtaleTopology ((Functor.const _).obj (ModuleCat.of Λ Λ))).app
          (op (⊤_ Y.Etale))) := by
    rw [← hUA, ← hUΛ, ← hU, Category.assoc, ← NatTrans.comp_app,
      ← ObjectProperty.FullSubcategory.comp_hom, Iso.hom_inv_id_app]
    simp
    rfl
  rw [Adjunction.homEquiv_naturality_left, constantSheafAdj_homEquiv_apply,
    constantSheafAdj_homEquiv_apply]
  erw [hinv]
  ext r
  exact generator_apply Λ Y (⊤_ Y.Etale) r

/-- The integral generator `ℤ_Y ⟶ Λ_Y` is the unit `ℤ_Y ⟶ Λ ⊗ ℤ_Y` of extension of scalars, under
`Λ ⊗ ℤ_Y ≅ Λ_Y`. -/
theorem ordinaryFiniteIntegralGenerator_comp_extendScalarsConstantZModIso_inv (Y : Scheme.{u}) :
    ordinaryFiniteIntegralGenerator Λ Y ≫
      (moduleAbelianForget Λ Y).map (extendScalarsConstantZModIso Y (n := 0) (by simp)).inv =
    unitIntToExtendScalars Λ Y := by
  rw [← cancel_mono ((moduleAbelianForget Λ Y).map
    (extendScalarsConstantZModIso Y (n := 0) (by simp)).hom), Category.assoc,
    ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.comp_id]
  have hu : (extendScalarsAdjunction Λ Y).unit.app
        ((constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
          (AddCommGrpCat.of (ULift.{u + 1} (ZMod 0)))) ≫
      (forget₂Sheaf Λ Y).map ((constantSheafCompExtendScalarsIso Λ Y).hom.app
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod 0)))) =
      (constantSheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}).map
        ((ModuleCat.extendScalarsAddCommGrpAdj Λ).unit.app
          (AddCommGrpCat.of (ULift.{u + 1} (ZMod 0)))) ≫
        (constantSheafSheafComposeForget₂Iso Λ).inv.app _ := by
    rw [← unit_comp_constantSheafCompExtendScalarsIso Λ Y]
    simp
  have hn := (constantSheafSheafComposeForget₂Iso Λ (Y := Y)).inv.naturality
    (ModuleCat.extendScalarsAddCommGrpZModIso (Λ := Λ) (n := 0) (by simp)).hom
  simp only [Functor.comp_map] at hn
  simp only [unitIntToExtendScalars, extendScalarsConstantZModIso, constantSheafULiftIntIso,
    Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  erw [reassoc_of% hu, ← hn]
  rw [ordinaryFiniteIntegralGenerator_eq, ← ulift_comp_extendScalarsAddCommGrpAdj_unit_comp_zmodIso]
  simp only [Functor.map_comp, Category.assoc]

variable (X : Scheme.{u}) [HasInvertibleExponent Λ X]

/-- The integral generator `ℤ_X ⟶ Λ_X` is the unit `ℤ_X ⟶ Λ ⊗ ℤ_X` of extension of scalars, under
the identification `constantSheafIsoExtendScalarsInt` pulled back from `Spec ℤ[1/n]`. -/
theorem ordinaryFiniteIntegralGenerator_comp_constantSheafIsoExtendScalarsInt_hom :
    ordinaryFiniteIntegralGenerator Λ X ≫
      (moduleAbelianForget Λ X).map (constantSheafIsoExtendScalarsInt Λ X).hom =
    unitIntToExtendScalars Λ X := by
  rw [constantSheafIsoExtendScalarsInt]
  set π := toInvertibleExponentBase (Λ := Λ) X
  have hp := integralGenerator_pullback Λ π
  simp only [Iso.app_hom] at hp
  have hg : ordinaryFiniteIntegralGenerator Λ X ≫ (moduleAbelianForget Λ X).map
      ((upperStarConstantSheafIso (ModuleCat.{u + 1} Λ) π).inv.app (ModuleCat.of Λ Λ)) =
      ((upperStarConstantSheafIso AddCommGrpCat.{u + 1} π).inv.app
        (AddCommGrpCat.of (ULift.{u + 1} ℤ))) ≫
        (π)^*[AddCommGrpCat.{u + 1}].map (ordinaryFiniteIntegralGenerator Λ _) ≫
          upperStarForget₂Comparison Λ π _ := by
    rw [← cancel_epi ((upperStarConstantSheafIso AddCommGrpCat.{u + 1} π).hom.app _),
      ← reassoc_of% hp]
    simp only [Iso.hom_inv_id_app_assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    rfl
  have hn := upperStarForget₂Comparison_naturality Λ π
    (extendScalarsConstantZModIso (invertibleExponentBase.{u} Λ) (n := 0) (by simp)).inv
  rw [← cancel_mono ((moduleAbelianForget Λ X).map
    (upperStarExtendScalarsConstantSheafIntIso Λ π).inv),
    unitIntToExtendScalars_comp_upperStarExtendScalarsConstantSheafIntIso_inv]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Category.assoc,
    ← Functor.map_comp, Iso.hom_inv_id, Category.comp_id]
  rw [Functor.map_comp, reassoc_of% hg]
  erw [← hn]
  rw [← Functor.map_comp_assoc,
    ordinaryFiniteIntegralGenerator_comp_extendScalarsConstantZModIso_inv]
  rfl

end AlgebraicGeometry.Etale
