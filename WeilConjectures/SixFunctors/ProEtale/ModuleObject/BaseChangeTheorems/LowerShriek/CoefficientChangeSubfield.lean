/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangeComponents
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangePasting
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.PushforwardDataRings
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsMate
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.SubfieldLowerShriekCompatibility

/-!
# The extension of scalars `E ⟶ F` as a coefficient change

Let `ℓ` be a prime and `E ≤ F` finite subextensions of `ℚ̄_ℓ / ℚ_ℓ`. This file shows that the
extension of scalars `T_X : Dᵇc(X)⟦E⟧ ⥤ Dᵇc(X)⟦F⟧`, with the comparisons (Pull), (Shriek) for
open immersions and (Push) of
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.SubfieldLowerShriekCompatibility`, is
a coefficient change of the bounded constructible six functors
(`ProEtale.CondensedRing.extendScalarsSubfieldCoefficientChange`), and that (Shriek) along the
chosen compactification is the comparison pasted from (Shriek) for the open immersion and (Push)
for the proper part
(`boundedConstructibleLowerShriekExtendScalarsSubfieldIso_eq_shriekOfCompactification`).
The required compatibilities are restrictions of those on the ambient derived categories
(`WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsMate`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {E F : FiniteIntermediateField ℓ} (h : E ≤ F)

/-- The underlying complex of the extension of scalars `E ⟶ F` of a bounded constructible
complex. -/
lemma boundedConstructibleExtendScalarsSubfield_obj_obj (X : Scheme.{u})
    (K : Dᵇc(X)⟦Profinite.continuousMapRingObj E⟧) :
    ((boundedConstructibleExtendScalarsSubfield X ℓ h).obj K).obj =
      (derivedExtendScalarsSubfield X ℓ h).obj K.obj :=
  rfl

/-- The underlying morphism of the extension of scalars `E ⟶ F` of a morphism of bounded
constructible complexes. -/
lemma boundedConstructibleExtendScalarsSubfield_map_hom (X : Scheme.{u})
    {K L : Dᵇc(X)⟦Profinite.continuousMapRingObj E⟧} (φ : K ⟶ L) :
    ((boundedConstructibleExtendScalarsSubfield X ℓ h).map φ).hom =
      (derivedExtendScalarsSubfield X ℓ h).map φ.hom :=
  rfl

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

section Components

variable (f : X ⟶ Y)

/-- The components of (Pull) for `E ⟶ F` on bounded constructible complexes are those of (Pull) on
the ambient derived categories. -/
lemma boundedConstructibleUpperStarExtendScalarsSubfieldIso_hom_app_hom
    (K : Dᵇc(Y.left)⟦Profinite.continuousMapRingObj E⟧) :
    ((boundedConstructibleUpperStarExtendScalarsSubfieldIso ℓ h f).hom.app K).hom =
      (derivedPullIso (Profinite.padicSubfieldRingObjMap ℓ h) f.left).hom.app K.obj := by
  delta boundedConstructibleUpperStarExtendScalarsSubfieldIso
  simp only [Functor.comp_obj, boundedConstructibleExtendScalarsSubfield_obj_obj,
    boundedConstructibleUpperStar_obj_obj,
    Functor.whiskeringRight_obj_obj, boundedConstructibleExtendScalarsSubfieldCompatibility,
    ObjectProperty.liftCompιIso, boundedConstructibleUpperStarCompatibility,
    Functor.FullyFaithful.preimageIso_hom, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.refl_hom,
    Iso.symm_hom, Functor.isoWhiskerRight_hom, Iso.refl_inv,
    Functor.FullyFaithful.whiskeringRight_preimage_app, NatTrans.comp_app, ObjectProperty.ι_obj,
    Functor.associator_hom_app, Functor.whiskerLeft_app, NatTrans.id_app,
    ObjectProperty.lift_obj_obj, Functor.associator_inv_app, Functor.whiskerRight_app,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, ObjectProperty.homMk_hom]

/-- The components of the inverse of (Pull) for `E ⟶ F` on bounded constructible complexes are
those of the inverse of (Pull) on the ambient derived categories. -/
lemma boundedConstructibleUpperStarExtendScalarsSubfieldIso_inv_app_hom
    (K : Dᵇc(Y.left)⟦Profinite.continuousMapRingObj E⟧) :
    ((boundedConstructibleUpperStarExtendScalarsSubfieldIso ℓ h f).inv.app K).hom =
      (derivedPullIso (Profinite.padicSubfieldRingObjMap ℓ h) f.left).inv.app K.obj := by
  delta boundedConstructibleUpperStarExtendScalarsSubfieldIso
  simp only [Functor.comp_obj, boundedConstructibleUpperStar_obj_obj,
    boundedConstructibleExtendScalarsSubfield_obj_obj,
    Functor.whiskeringRight_obj_obj, boundedConstructibleExtendScalarsSubfieldCompatibility,
    ObjectProperty.liftCompιIso, boundedConstructibleUpperStarCompatibility,
    Functor.FullyFaithful.preimageIso_inv, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv,
    Iso.refl_hom, Category.assoc, Functor.isoWhiskerRight_inv, Iso.refl_inv,
    Functor.FullyFaithful.whiskeringRight_preimage_app, NatTrans.comp_app, ObjectProperty.ι_obj,
    Functor.associator_hom_app, Functor.whiskerLeft_app, NatTrans.id_app,
    ObjectProperty.lift_obj_obj, Functor.associator_inv_app, Functor.whiskerRight_app,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, ObjectProperty.homMk_hom]

end Components

section OpenImmersion

variable (j : X ⟶ Y) [IsOpenImmersion j.left]

/-- The components of the inverse of (Shriek) for `E ⟶ F` and an open immersion on bounded
constructible complexes are those on the ambient derived categories. -/
lemma boundedConstructibleOpenImmersionLowerShriekExtendScalarsSubfieldIso_inv_app_hom
    (K : Dᵇc(X.left)⟦Profinite.continuousMapRingObj E⟧) :
    ((boundedConstructibleOpenImmersionLowerShriekExtendScalarsSubfieldIso ℓ h j).inv.app K).hom =
      (derivedOpenImmersionShriekIso (Profinite.padicSubfieldRingObjMap ℓ h)
        j.left).inv.app K.obj := by
  delta boundedConstructibleOpenImmersionLowerShriekExtendScalarsSubfieldIso
  simp only [Functor.comp_obj, boundedConstructibleOpenImmersionLowerShriek_obj_obj,
    boundedConstructibleExtendScalarsSubfield_obj_obj,
    Functor.whiskeringRight_obj_obj, boundedConstructibleExtendScalarsSubfieldCompatibility,
    ObjectProperty.liftCompιIso, boundedConstructibleOpenImmersionLowerShriekCompatibility,
    Functor.FullyFaithful.preimageIso_inv, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv,
    Iso.refl_hom, Category.assoc, Functor.isoWhiskerRight_inv, Iso.refl_inv,
    Functor.FullyFaithful.whiskeringRight_preimage_app, NatTrans.comp_app, ObjectProperty.ι_obj,
    Functor.associator_hom_app, Functor.whiskerLeft_app, NatTrans.id_app,
    ObjectProperty.lift_obj_obj, Functor.associator_inv_app, Functor.whiskerRight_app,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, ObjectProperty.homMk_hom]

end OpenImmersion

variable (k) in
/-- The extension of scalars along finite subextensions `E ≤ F` as a coefficient change of the
bounded constructible six functors. -/
noncomputable def extendScalarsSubfieldCoefficientChange :
    BoundedConstructibleCoefficientChange (Profinite.continuousMapRingObj E)
      (Profinite.continuousMapRingObj F) ℓ (continuousMapPushforwardData ℓ k E)
      (continuousMapPushforwardData ℓ k F)
      (fun X _ _ _ ↦ boundedConstructibleExtendScalarsSubfield X.left ℓ h)
      (fun f ↦ boundedConstructibleUpperStarExtendScalarsSubfieldIso ℓ h f) where
  pull_comp f g := by
    intro K
    ext1
    have H := squareCompatible_leftDerivedUpperStarComp
      (Profinite.padicSubfieldRingObjMap ℓ h) f.left g.left K.obj
    simp only [Functor.pasteSquareIso_hom_app] at H
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.pasteSquareIso_hom_app,
      boundedConstructibleUpperStarComp_hom_app_hom, boundedConstructibleUpperStar_map_hom,
      boundedConstructibleUpperStarExtendScalarsSubfieldIso_hom_app_hom,
      boundedConstructibleExtendScalarsSubfield_map_hom,
      boundedConstructibleExtendScalarsSubfield_obj_obj,
      boundedConstructibleUpperStar_obj_obj, Over.comp_left]
    dsimp only [Functor.comp_obj] at H ⊢
    with_reducible exact H
  shriek j _ := boundedConstructibleOpenImmersionLowerShriekExtendScalarsSubfieldIso ℓ h j
  isMateSquare_shriek_pull j _ := by
    intro K
    ext1
    have H := isMateSquare_derivedOpenImmersionShriekIso_derivedPullIso
      (Profinite.padicSubfieldRingObjMap ℓ h) j.left K.obj
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      boundedConstructibleUpperStarExtendScalarsSubfieldIso_hom_app_hom,
      boundedConstructibleOpenImmersionLowerShriekExtendScalarsSubfieldIso_inv_app_hom,
      boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction_unit_app_hom,
      boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction_counit_app_hom,
      boundedConstructibleUpperStar_map_hom, boundedConstructibleExtendScalarsSubfield_map_hom,
      boundedConstructibleExtendScalarsSubfield_obj_obj, boundedConstructibleUpperStar_obj_obj,
      boundedConstructibleOpenImmersionLowerShriek_obj_obj]
    dsimp only [Functor.comp_obj] at H ⊢
    with_reducible exact H
  push p _ := asIso (boundedConstructibleLowerStarExtendScalarsSubfield ℓ h p)
  isMateSquare_pull_push p _ := by
    intro K
    ext1
    have H := NatTrans.congr_app (derivedPushHom_eq_mateEquiv
      (Profinite.padicSubfieldRingObjMap ℓ h) p.left) K.obj
    simp only [mateEquiv_apply, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app, Category.id_comp,
      Category.comp_id, Functor.comp_obj, Functor.comp_map, Functor.id_obj] at H
    simp only [continuousMapPushforwardData, ObjectProperty.FullSubcategory.comp_hom, asIso_hom,
      boundedConstructibleLowerStarExtendScalarsSubfield_app_hom,
      boundedConstructibleUpperStarExtendScalarsSubfieldIso_inv_app_hom,
      ContinuousMapRingObj.boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom',
      ContinuousMapRingObj.boundedConstructibleUpperStarLowerStarAdjunction_counit_app_hom',
      ContinuousMapRingObj.boundedConstructibleLowerStar_map_hom,
      boundedConstructibleExtendScalarsSubfield_map_hom,
      boundedConstructibleExtendScalarsSubfield_obj_obj, boundedConstructibleUpperStar_obj_obj,
      ContinuousMapRingObj.boundedConstructibleLowerStar_obj_obj]
    dsimp only [Functor.comp_obj] at H ⊢
    with_reducible exact H

variable (k) in
/-- (Shriek) along the chosen compactification is the comparison pasted from (Shriek) for the open
immersion and (Push) for the proper morphism of the coefficient change `E ⟶ F`. -/
lemma boundedConstructibleLowerShriekExtendScalarsSubfieldIso_eq_shriekOfCompactification
    (f : X ⟶ Y) :
    boundedConstructibleLowerShriekExtendScalarsSubfieldIso ℓ h f =
      (extendScalarsSubfieldCoefficientChange ℓ h k).shriekOfCompactification
        (compactificationOverField f) := by
  dsimp only [boundedConstructibleLowerShriekExtendScalarsSubfieldIso,
    boundedConstructibleLowerShriekOfCompactificationExtendScalarsSubfieldIso,
    BoundedConstructibleCoefficientChange.shriekOfCompactification, Functor.pasteSquareIso,
    extendScalarsSubfieldCoefficientChange, continuousMapPushforwardData]
  rfl

end AlgebraicGeometry.ProEtale.CondensedRing
