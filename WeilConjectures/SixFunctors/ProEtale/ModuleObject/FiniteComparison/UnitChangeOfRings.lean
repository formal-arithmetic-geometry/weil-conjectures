/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.ReductionExtendScalarsUnit
public import WeilConjectures.CategoryTheory.ModuleObjects.ConstantRingSheafTensorProj
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsMonoidalUnit
public import WeilConjectures.CategoryTheory.ModuleObjects.ExtendScalarsUnit
public import WeilConjectures.PoincareDuality.Biduality.EtaleReductionDualizingUnit
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.FiniteComparison.ChangeOfRings

/-!
# The unit identifications of the finite-coefficient models and the change of rings

Let `ρ : T →+* T'` be a morphism of finite discrete commutative rings and
`E_T : Mod(T̲_X) ≌ Sh(X_proét, T)` the comparison of the two models of pro-étale sheaves with
finite coefficients (`ProEtale.finiteCoefficientModEquivalence`), with unit identification
`U_T : E_T(T̲_X) ≅ T_X` (`ProEtale.finiteCoefficientModEquivalenceUnitIso`).

* On underlying abelian sheaves, `U_T` carries the unit `ℤ ⟶ T̲_X` of the ring object to the unit
  `ℤ ⟶ T_X` (`ProEtale.one_comp_map_finiteCoefficientModEquivalenceUnitIso_hom`), and the same
  holds for the unit identification of `Sheaf.modToSheafModule`
  (`CategoryTheory.Sheaf.one_comp_map_modToSheafModuleUnitIso_hom`).
* **The unit identifications are compatible with the change of rings**: `U_T` followed by the
  unit `T_X ⟶ Res T'_X` is `E_T` of the unit `T̲_X ⟶ Res T̲'_X`, followed by the commutation of
  the equivalences with the restrictions of scalars and `Res(U_{T'})`
  (`ProEtale.finiteCoefficientModEquivalenceUnitIso_hom_comp_ε_restrictScalars`); in the form of
  the units of the extensions of scalars, this is
  `ProEtale.finiteCoefficientModEquivalenceUnitIso_hom_comp_unit_app_comp_map_η`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory MonObj Opposite Limits Functor.LaxMonoidal
open scoped CategoryTheory.Obj

namespace CategoryTheory.Sheaf

variable {C : Type (u + 1)} [Category.{u} C] [EssentiallySmall.{u + 1} C]
  (J : GrothendieckTopology C) (T : Type (u + 1)) [CommRing T]

attribute [local instance] Sheaf.monoidalCategory

/-- On underlying abelian sheaves, the identification of the sheaf of `T`-modules of the unit
module object over the constant ring sheaf `T` with the unit sheaf
(`CategoryTheory.Sheaf.modToSheafModuleUnitIso`) carries the unit `ℤ ⟶ T` of the ring object to
the unit `ℤ ⟶ T` of the forgetful functor. -/
lemma one_comp_map_modToSheafModuleUnitIso_hom :
    (MonObj.one : 𝟙_ _ ⟶ constRingSheaf J T) ≫
      (sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})).map
        (modToSheafModuleUnitIso J T).hom =
      ε (sheafCompose J (forget₂ (ModuleCat.{u + 1} T) Ab.{u + 1})) := by
  have hη : Functor.OplaxMonoidal.η (presheafToSheaf J (ModuleCat.{u + 1} T)) = 𝟙 _ := rfl
  have hε : ε (presheafToSheaf J Ab.{u + 1}) = 𝟙 _ := rfl
  have hone : (MonObj.one : 𝟙_ _ ⟶ constRingSheaf J T) =
      ε (presheafToSheaf J Ab.{u + 1}) ≫ (presheafToSheaf J Ab.{u + 1}).map MonObj.one := rfl
  apply ((sheafificationAdjunction J Ab.{u + 1}).homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, sheafificationAdjunction_unit_app]
  rw [← ε_sheafToPresheaf_eq_toSheafify, ε_sheafToPresheaf_comp_map_ε_sheafCompose,
    ε_sheafToPresheaf_eq_toSheafify, ε_sheafToPresheaf_eq_toSheafify]
  simp only [modToSheafModuleUnitIso, Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom,
    Functor.Monoidal.εIso_inv, Functor.map_comp, hη, hone, hε, Category.comp_id,
    Category.id_comp, sheafCompose_map_modToSheafModule_map]
  erw [show (presheafToSheaf J Ab.{u + 1}).mapModUnitIso.hom.hom = 𝟙 _ from rfl]
  simp only [Functor.mapMod_map_hom]
  rw [← sheafificationAdjunction_unit_app]
  erw [Functor.map_id, Category.id_comp]
  simp only [Category.assoc]
  rw [Adjunction.unit_naturality_assoc, Adjunction.unit_naturality_assoc,
    Adjunction.unit_naturality_assoc, sheafificationAdjunction_unit_app]
  erw [toSheafify_comp_sheafifyModuleCompIso_hom_app]
  rw [← Category.assoc]
  congr 1
  ext U ⟨n⟩
  exact ((zsmul_one n).symm : (n : T) = n • (1 : T))

end CategoryTheory.Sheaf

namespace AlgebraicGeometry.ProEtale

open Scheme

attribute [local instance] Sheaf.monoidalCategory

variable (X : Scheme.{u}) {T T' : Type} [TopologicalSpace T] [CommRing T] [IsTopologicalRing T]
  [DiscreteTopology T] [Finite T] [TopologicalSpace T'] [CommRing T'] [IsTopologicalRing T']
  [DiscreteTopology T'] [Finite T'] (ρ : T →+* T')

variable (T) in
/-- On underlying abelian sheaves, the unit identification `E_T(T̲_X) ≅ T_X`
(`finiteCoefficientModEquivalenceUnitIso`) carries the unit `ℤ ⟶ T̲_X` of the ring object to the
unit `ℤ ⟶ T_X` of the forgetful functor. -/
lemma one_comp_map_finiteCoefficientModEquivalenceUnitIso_hom :
    (MonObj.one : 𝟙_ _ ⟶ condensedRingObj (Profinite.continuousMapRingObj T) X) ≫
      (sheafCompose (Scheme.ProEt.topology X)
        (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
        (finiteCoefficientModEquivalenceUnitIso X T).hom =
      ε (sheafCompose (Scheme.ProEt.topology X)
        (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})) := by
  rw [finiteCoefficientModEquivalenceUnitIso, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp]
  rw [Sheaf.sheafCompose_map_modToSheafModule_map]
  have h : (MonObj.one : 𝟙_ _ ⟶ condensedRingObj (Profinite.continuousMapRingObj T) X) ≫
      (Mod.comapUnitIso (constRingSheafToCondensedRingObj X T)).symm.hom.hom =
        (MonObj.one : 𝟙_ _ ⟶ Sheaf.constRingSheaf (Scheme.ProEt.topology X) (ULift.{u + 1} T)) := by
    change _ ≫ CategoryTheory.inv (constRingSheafToCondensedRingObj X T) = _
    rw [IsIso.comp_inv_eq, IsMonHom.one_hom]
  rw [reassoc_of% h]
  exact Sheaf.one_comp_map_modToSheafModuleUnitIso_hom _ _

/-- **The unit identifications of the finite-coefficient models are compatible with the change
of rings.** The identification `E_T(T̲_X) ≅ T_X` (`finiteCoefficientModEquivalenceUnitIso`),
followed by the unit `T_X ⟶ Res T'_X` of the restriction of scalars along `ρ`, is `E_T` of the
unit `T̲_X ⟶ Res T̲'_X` of the restriction of scalars of module objects, followed by the commutation
of the equivalences with the restrictions of scalars (`finiteCoefficientModEquivalenceComapIso`)
and `Res(E_{T'}(T̲'_X) ≅ T'_X)`. -/
theorem finiteCoefficientModEquivalenceUnitIso_hom_comp_ε_restrictScalars :
    (finiteCoefficientModEquivalenceUnitIso X T).hom ≫
        ε (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift) =
      (finiteCoefficientModEquivalence X T).functor.map
          (Mod.comapUnitHom (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
            continuous_of_discreteTopology) X)) ≫
        (finiteCoefficientModEquivalenceComapIso X ρ).hom.app (𝟙_ _) ≫
        (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
          (finiteCoefficientModEquivalenceUnitIso X T').hom := by
  have hfull := (finiteCoefficientModEquivalence X T).fullyFaithfulFunctor
  have h₁ : (sheafCompose (Scheme.ProEt.topology X)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
      ((finiteCoefficientModEquivalenceComapIso X ρ).hom.app (𝟙_ _)) = 𝟙 _ :=
    by simp [finiteCoefficientModEquivalenceComapIso]
  have hc : (sheafCompose (Scheme.ProEt.topology X)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
      ((finiteCoefficientModEquivalenceComapIso X ρ).inv.app (𝟙_ _)) = 𝟙 _ := by
    rw [← cancel_epi ((sheafCompose (Scheme.ProEt.topology X)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
      ((finiteCoefficientModEquivalenceComapIso X ρ).hom.app (𝟙_ _))),
      ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, h₁]
    rfl
  set g := (finiteCoefficientModEquivalenceUnitIso X T).hom ≫
    ε (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift) ≫
    (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
      (finiteCoefficientModEquivalenceUnitIso X T').inv ≫
    (finiteCoefficientModEquivalenceComapIso X ρ).inv.app (𝟙_ _) with hg
  suffices hk : g = (finiteCoefficientModEquivalence X T).functor.map
      (Mod.comapUnitHom (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
        continuous_of_discreteTopology) X)) by
    rw [← hk, hg]
    simp only [Category.assoc, Iso.inv_hom_id_app_assoc, ← CategoryTheory.Functor.map_comp,
      Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← hfull.map_preimage g]
  congr 1
  apply Mod.regular_hom_ext
  rw [Mod.comapUnitHom_hom]
  change _ ≫ (sheafCompose (Scheme.ProEt.topology X)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T)) Ab.{u + 1})).map
      ((finiteCoefficientModEquivalence X T).functor.map (hfull.preimage g)) = _
  rw [hfull.map_preimage, hg]
  simp only [CategoryTheory.Functor.map_comp, hc]
  rw [reassoc_of% one_comp_map_finiteCoefficientModEquivalenceUnitIso_hom,
    reassoc_of% Sheaf.ε_sheafCompose_forget₂_comp_map_ε_restrictScalars]
  erw [Category.comp_id]
  refine Eq.trans ?_ (IsMonHom.one_hom (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
    continuous_of_discreteTopology) X)).symm
  change _ ≫ (sheafCompose (Scheme.ProEt.topology X)
      (forget₂ (ModuleCat.{u + 1} (ULift.{u + 1} T')) Ab.{u + 1})).map
      (finiteCoefficientModEquivalenceUnitIso X T').inv = _
  rw [← one_comp_map_finiteCoefficientModEquivalenceUnitIso_hom X T', Category.assoc,
    ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
  erw [Category.comp_id]

/-- `finiteCoefficientModEquivalenceUnitIso_hom_comp_ε_restrictScalars`, with the units of the
restrictions of scalars written as the units of the extensions of scalars at the unit, followed
by the unit comparisons of the extensions of scalars. -/
theorem finiteCoefficientModEquivalenceUnitIso_hom_comp_unit_app_comp_map_η :
    letI := Mod.extendScalarsMonoidal (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
      continuous_of_discreteTopology) X)
    (finiteCoefficientModEquivalenceUnitIso X T).hom ≫
        (Sheaf.extendScalarsAdjunction (Scheme.ProEt.topology X) ρ.ulift).unit.app (𝟙_ _) ≫
        (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
          (Functor.OplaxMonoidal.η (Sheaf.extendScalars (Scheme.ProEt.topology X) ρ.ulift)) =
      (finiteCoefficientModEquivalence X T).functor.map
          ((Mod.extendRestrictAdjunction (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
              continuous_of_discreteTopology) X)).unit.app (𝟙_ _) ≫
            (Mod.comap (coefficientMap (Profinite.continuousMapRingObjMap.{u} ρ
              continuous_of_discreteTopology) X)).map
              (Functor.OplaxMonoidal.η (Mod.extendScalars (coefficientMap
                (Profinite.continuousMapRingObjMap.{u} ρ continuous_of_discreteTopology) X)))) ≫
        (finiteCoefficientModEquivalenceComapIso X ρ).hom.app (𝟙_ _) ≫
        (Sheaf.restrictScalars (Scheme.ProEt.topology X) ρ.ulift).map
          (finiteCoefficientModEquivalenceUnitIso X T').hom := by
  rw [Sheaf.extendScalarsAdjunction_unit_app_comp_map_η,
    Mod.extendRestrictAdjunction_unit_app_comp_map_η]
  exact finiteCoefficientModEquivalenceUnitIso_hom_comp_ε_restrictScalars X ρ

end AlgebraicGeometry.ProEtale
