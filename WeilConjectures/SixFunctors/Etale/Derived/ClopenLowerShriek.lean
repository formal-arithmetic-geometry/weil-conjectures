/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.MapDerivedCategoryNatIso
public import WeilConjectures.SixFunctors.Etale.Derived.CompactificationRefinementLowerStar
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekCompIsoUnit
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekTensorRightMate
public import WeilConjectures.SixFunctors.Etale.Derived.UpperShriekLocality

/-!
# `Rj_!` of an open and closed immersion

For an immersion `j` that is both open and closed, the derived lower shriek `Rj_!` is identified
both with the extension by zero `j_!`
(`AlgebraicGeometry.Etale.rightDerivedLowerShriekIsoOfIsOpenImmersion`)
and with `Rj_*` (`AlgebraicGeometry.Etale.rightDerivedLowerShriekIsoRightDerivedLowerStar`). This
file relates the two identifications: through them, the canonical map `j_! ⟶ Rj_*` is the
forget-supports map (independence of the forget-supports maps of the compactification), and it is
adjoint to the inverse of the unit of `j_! ⊣ Lj^*`.

## Main statements

- `AlgebraicGeometry.Etale.conjugateEquiv_rightDerivedLowerShriekIsoOfIsOpenImmersion`
- `rightDerivedLowerShriekIsoOfIsOpenImmersion_inv_app_comp_isoRightDerivedLowerStar`
- `AlgebraicGeometry.Etale.unit_app_comp_map_comp_counit_app_eq_id`
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {Λ : Type (u + 1)} [CommRing Λ] [Finite Λ]

section Clopen

variable {F B : Scheme.{u}} (j : B ⟶ F) [IsOpenImmersion j] [IsClosedImmersion j]

instance : IsIso
    (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).unit := by
  have : IsIso (derivedOpenImmersionLowerShriekUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).unit :=
    inferInstance
  rw [NatTrans.isIso_iff_isIso_app] at this ⊢
  intro K
  simp only [openImmersionLowerShriekLeftDerivedUpperStarAdjunction, Adjunction.ofNatIsoRight_unit,
    NatTrans.comp_app, Functor.whiskerLeft_app]
  infer_instance

/-- The conjugate `Lj^* ⟶ Rj^!` of `Rj_! ≅ j_!` is `Lj^* ≅ D(j^*) ≅ Rj^!`. -/
lemma conjugateEquiv_rightDerivedLowerShriekIsoOfIsOpenImmersion :
    conjugateEquiv (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j)
      (rightDerivedUpperShriekAdjunction Λ j)
      (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).hom =
      (leftDerivedUpperStarIsoMapDerivedCategory (ModuleCat.{u + 1} Λ) j ≪≫
        (rightDerivedUpperShriekOpenImmersionIso Λ j).symm).hom := by
  ext K
  apply ((rightDerivedUpperShriekAdjunction Λ j).homEquiv _ _).symm.injective
  rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, conjugateEquiv_counit, Iso.trans_hom,
    Iso.symm_hom, NatTrans.comp_app, Functor.map_comp, Category.assoc,
    rightDerivedUpperShriekOpenImmersionIso, Adjunction.rightAdjointUniq_inv_app,
    Adjunction.rightAdjointUniq_hom_app_counit]
  simp only [openImmersionLowerShriekLeftDerivedUpperStarAdjunction,
    rightDerivedLowerShriekOpenImmersionAdjunction, Adjunction.ofNatIsoRight_counit,
    Adjunction.ofNatIsoLeft_counit, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Iso.symm_inv, NatTrans.comp_app]
  exact ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).hom.naturality_assoc _ _).symm

omit [Finite Λ] in
/-- The identity isomorphism `R(𝟙)_* ≅ 𝟭` is the identification of `R(𝟙)_*` with `D(𝟙_*)`, followed
by `D(𝟙_*) ≅ D(𝟭) ≅ 𝟭`. -/
lemma rightDerivedLowerStarIdNatIso_eq (X : Scheme.{u}) :
    rightDerivedLowerStarIdNatIso Λ X =
      (lowerStar (ModuleCat.{u + 1} Λ) (𝟙 X)).rightDerivedFunctorIsoMapDerivedCategory ≪≫
        Functor.mapDerivedCategoryNatIso (lowerStarId (ModuleCat.{u + 1} Λ) X) ≪≫
        Functor.mapDerivedCategoryIdIso _ := by
  ext1
  simp only [rightDerivedLowerStarIdNatIso, Iso.trans_hom, ← Category.assoc,
    Functor.rightDerivedFunctorNatIso_hom_comp_rightDerivedFunctorIsoMapDerivedCategory_hom]

omit [Finite Λ] [IsOpenImmersion j] [IsClosedImmersion j] in
/-- The composition map `Rj_* ⋙ R(𝟙)_* ⟶ Rj_*` is the identity isomorphism of `R(𝟙)_*`. -/
lemma rightDerivedLowerStarIdNatIso_inv_app_comp_rightDerivedLowerStarCompHom_app
    (M : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerStarIdNatIso Λ F).inv.app ((R((j)_*[ModuleCat.{u + 1} Λ])).obj M) ≫
      (rightDerivedLowerStarCompHom (ModuleCat.{u + 1} Λ) j (𝟙 F) j
        (Category.comp_id j).symm).app M = 𝟙 _ := by
  apply Adjunction.ext_of_comp_counit
    (adj := derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j)
  rw [Functor.map_comp, Category.assoc, map_rightDerivedLowerStarCompHom_app_counit,
    derivedUpperStarLowerStarAdjunction_id_counit_app]
  simp only [Functor.map_comp, Category.assoc, leftDerivedUpperStarComp_id_right_hom_app_assoc]
  rw [← Functor.map_comp_assoc, Iso.inv_hom_id_app]

/-- For an open and closed immersion `j`, the identification `Rj_! ≅ Rj_*` of the proper `j`,
composed with the inverse of `Rj_! ≅ j_!`, is the canonical map `j_! ⟶ Rj_*`. -/
lemma rightDerivedLowerShriekIsoOfIsOpenImmersion_inv_app_comp_isoRightDerivedLowerStar
    (M : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).inv.app M ≫
        (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j).hom.app M =
      (derivedOpenImmersionLowerShriekToLowerStar _ j).app M := by
  have hind := rightDerivedLowerShriekOfCompactificationIso_hom_app_comp_toLowerStar Λ
    (Compactification.ofIsOpenImmersion j) (HasCompactification.compactification j) M
  rw [rightDerivedLowerShriekIsoRightDerivedLowerStar_hom_app_eq]
  simp only [rightDerivedLowerShriekIsoOfIsOpenImmersion, rightDerivedLowerShriekIso,
    Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app, Functor.rightUnitor_inv_app,
    Functor.isoWhiskerLeft_inv, Functor.whiskerLeft_app, Category.id_comp, Category.assoc]
  rw [hind]
  change _ ≫ _ ≫ _ ≫ R((𝟙 F)_*[ModuleCat.{u + 1} Λ]).map
    ((derivedOpenImmersionLowerShriekToLowerStar _ j).app M) ≫
      (rightDerivedLowerStarCompHom (ModuleCat.{u + 1} Λ) j (𝟙 F) j
        (Category.comp_id j).symm).app M = _
  have e := congrArg (fun φ ↦ φ.inv.app (D((j)_!open[ModuleCat.{u + 1} Λ]).obj M))
    (rightDerivedLowerStarIdNatIso_eq (Λ := Λ) F)
  simp only [Iso.trans_inv, NatTrans.comp_app, Category.assoc] at e
  rw [← reassoc_of% e, ← (rightDerivedLowerStarIdNatIso Λ F).inv.naturality_assoc,
    rightDerivedLowerStarIdNatIso_inv_app_comp_rightDerivedLowerStarCompHom_app]
  exact Category.comp_id _

/-- The canonical map `j_! ⟶ Rj_*` of an open and closed immersion, read through `Rj_! ≅ j_!`
and `Rj_! ≅ Rj_*`, is adjoint to the inverse of the unit of `j_! ⊣ Lj^*`. -/
lemma unit_app_comp_map_comp_counit_app_eq_id
    (M : DerivedCategory (Sheaf B.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (openImmersionLowerShriekLeftDerivedUpperStarAdjunction (ModuleCat.{u + 1} Λ) j).unit.app M ≫
        L((j)^*[ModuleCat.{u + 1} Λ]).map
          ((rightDerivedLowerShriekIsoOfIsOpenImmersion Λ j).inv.app M ≫
            (rightDerivedLowerShriekIsoRightDerivedLowerStar (ModuleCat.{u + 1} Λ) j).hom.app M) ≫
        (derivedUpperStarLowerStarAdjunction (ModuleCat.{u + 1} Λ) j).counit.app M = 𝟙 M := by
  rw [rightDerivedLowerShriekIsoOfIsOpenImmersion_inv_app_comp_isoRightDerivedLowerStar,
    map_derivedOpenImmersionLowerShriekToLowerStar_app_counit]
  simp [openImmersionLowerShriekLeftDerivedUpperStarAdjunction, Adjunction.ofNatIsoRight_unit]


end Clopen

end AlgebraicGeometry.Etale
