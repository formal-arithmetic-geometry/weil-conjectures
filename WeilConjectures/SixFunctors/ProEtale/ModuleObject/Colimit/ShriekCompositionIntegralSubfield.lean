/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.IntegralSubfieldLowerShriekCompatibility
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Colimit.ShriekCompositionExtendScalars
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CoefficientChangeComponentsIntegral
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ChangeOfCoefficientsMate

/-!
# The coefficient comparisons along `𝒪_E ⟶ 𝒪_F` and the composition of morphisms

Let `E ≤ F` be finite subextensions of `ℚ̄_ℓ / ℚ_ℓ`, with rings of integers `𝒪_E ⊆ 𝒪_F`, and
`T : Dᵇc(-)⟦𝒪_E⟧ ⥤ Dᵇc(-)⟦𝒪_F⟧` the extension of scalars
(`ProEtale.CondensedRing.boundedConstructibleExtendScalarsIntegralSubfield`).

* With the comparisons (Pull), (Shriek) for open immersions and (Push), `T` is a coefficient change
  of the bounded constructible six functors
  (`ProEtale.CondensedRing.integralSubfieldCoefficientChange`); the compatibilities are the
  restrictions of those on the ambient derived categories.
* Hence the (Shriek) comparisons `Rf_! ⋙ T ≅ T ⋙ Rf_!` are compatible with the composition
  isomorphisms `R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!`
  (`ProEtale.CondensedRing.squareCompatible_boundedConstructibleLowerShriekComp_integralSubfield`).
* Consequently, the `f^!` comparisons `f^! ⋙ T ⟶ T ⋙ f^!`, the mates of the inverses of (Shriek),
  are compatible with the composition isomorphisms `R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!`
  (`ProEtale.CondensedRing.boundedConstructibleUpperShriekComp_integralSubfield`).
-/

@[expose] public section

universe u

open CategoryTheory Limits

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme PadicAlgCl

variable (ℓ : ℕ) [Fact ℓ.Prime] {E F : FiniteIntermediateField ℓ} (h : E ≤ F)

/-! ### Components on the ambient derived categories -/

/-- The underlying complex of the extension of scalars `𝒪_E ⟶ 𝒪_F` of a bounded constructible
complex. -/
lemma boundedConstructibleExtendScalarsIntegralSubfield_obj_obj (X : Scheme.{u})
    (K : Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    ((boundedConstructibleExtendScalarsIntegralSubfield X ℓ h).obj K).obj =
      (Mod.extendScalars (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)
        ).leftDerivedFunctor.obj K.obj :=
  rfl

/-- The underlying morphism of the extension of scalars `𝒪_E ⟶ 𝒪_F` of a morphism of bounded
constructible complexes. -/
lemma boundedConstructibleExtendScalarsIntegralSubfield_map_hom (X : Scheme.{u})
    {K L : Dᵇc(X)⟦Profinite.padicIntegersRingObj ℓ E.val⟧} (φ : K ⟶ L) :
    ((boundedConstructibleExtendScalarsIntegralSubfield X ℓ h).map φ).hom =
      (Mod.extendScalars (coefficientMap (finiteCoefficientIntegersPointMap ℓ h) X)
        ).leftDerivedFunctor.map φ.hom :=
  rfl

variable {k : Type u} [Field k] [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]

omit [Fact (ringChar k).Prime] in
/-- The underlying complex of `Rf_* K` for a bounded constructible complex `K` with coefficients
`𝒪_G`. -/
lemma boundedConstructibleLowerStar_padicIntegers_obj_obj (G : FiniteIntermediateField ℓ)
    (f : X ⟶ Y) (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ G.val⟧) :
    ((PadicIntegersRingObj.boundedConstructibleLowerStar ℓ G.val f).obj K).obj =
      (lowerStar (Profinite.padicIntegersRingObj ℓ G.val) f.left).rightDerivedFunctor.obj K.obj :=
  rfl

omit [Fact (ringChar k).Prime] in
/-- The underlying morphism of `Rf_* φ` for a morphism `φ` of bounded constructible complexes with
coefficients `𝒪_G`. -/
lemma boundedConstructibleLowerStar_padicIntegers_map_hom (G : FiniteIntermediateField ℓ)
    (f : X ⟶ Y) {K L : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ G.val⟧} (φ : K ⟶ L) :
    ((PadicIntegersRingObj.boundedConstructibleLowerStar ℓ G.val f).map φ).hom =
      (lowerStar (Profinite.padicIntegersRingObj ℓ G.val) f.left).rightDerivedFunctor.map φ.hom :=
  rfl

section Components

variable (f : X ⟶ Y)

/-- The components of (Pull) for `𝒪_E ⟶ 𝒪_F` on bounded constructible complexes are those of
(Pull) on the ambient derived categories. -/
lemma boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso_hom_app_hom
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    ((boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso ℓ h f).hom.app K).hom =
      (derivedPullIso (finiteCoefficientIntegersPointMap ℓ h) f.left).hom.app K.obj := by
  delta boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso
  simp only [Functor.comp_obj, boundedConstructibleExtendScalarsIntegralSubfield_obj_obj,
    boundedConstructibleUpperStar_obj_obj,
    Functor.whiskeringRight_obj_obj, boundedConstructibleExtendScalarsIntegralSubfieldCompatibility,
    ObjectProperty.liftCompιIso, boundedConstructibleUpperStarCompatibility,
    Functor.FullyFaithful.preimageIso_hom, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.refl_hom,
    Iso.symm_hom, Functor.isoWhiskerRight_hom, Iso.refl_inv,
    Functor.FullyFaithful.whiskeringRight_preimage_app, NatTrans.comp_app, ObjectProperty.ι_obj,
    Functor.associator_hom_app, Functor.whiskerLeft_app, NatTrans.id_app,
    ObjectProperty.lift_obj_obj, Functor.associator_inv_app, Functor.whiskerRight_app,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, ObjectProperty.homMk_hom]

/-- The components of the inverse of (Pull) for `𝒪_E ⟶ 𝒪_F` on bounded constructible complexes
are those of the inverse of (Pull) on the ambient derived categories. -/
lemma boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso_inv_app_hom
    (K : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    ((boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso ℓ h f).inv.app K).hom =
      (derivedPullIso (finiteCoefficientIntegersPointMap ℓ h) f.left).inv.app K.obj := by
  delta boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso
  simp only [Functor.comp_obj, boundedConstructibleUpperStar_obj_obj,
    boundedConstructibleExtendScalarsIntegralSubfield_obj_obj,
    Functor.whiskeringRight_obj_obj, boundedConstructibleExtendScalarsIntegralSubfieldCompatibility,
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

/-- The components of (Shriek) for `𝒪_E ⟶ 𝒪_F` and an open immersion on bounded constructible
complexes are those on the ambient derived categories. -/
lemma boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso_hom_app_hom
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    ((boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso ℓ h j).hom.app
        K).hom =
      (derivedOpenImmersionShriekIso (finiteCoefficientIntegersPointMap ℓ h) j.left).hom.app
        K.obj := by
  delta boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso
  simp only [Functor.comp_obj, boundedConstructibleExtendScalarsIntegralSubfield_obj_obj,
    boundedConstructibleOpenImmersionLowerShriek_obj_obj,
    Functor.whiskeringRight_obj_obj, boundedConstructibleExtendScalarsIntegralSubfieldCompatibility,
    ObjectProperty.liftCompιIso, boundedConstructibleOpenImmersionLowerShriekCompatibility,
    Functor.FullyFaithful.preimageIso_hom, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Iso.refl_hom,
    Iso.symm_hom, Functor.isoWhiskerRight_hom, Iso.refl_inv,
    Functor.FullyFaithful.whiskeringRight_preimage_app, NatTrans.comp_app, ObjectProperty.ι_obj,
    Functor.associator_hom_app, Functor.whiskerLeft_app, NatTrans.id_app,
    ObjectProperty.lift_obj_obj, Functor.associator_inv_app, Functor.whiskerRight_app,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, ObjectProperty.homMk_hom]

/-- The components of the inverse of (Shriek) for `𝒪_E ⟶ 𝒪_F` and an open immersion on bounded
constructible complexes are those on the ambient derived categories. -/
lemma boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso_inv_app_hom
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    ((boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso ℓ h j).inv.app
        K).hom =
      (derivedOpenImmersionShriekIso (finiteCoefficientIntegersPointMap ℓ h) j.left).inv.app
        K.obj := by
  delta boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso
  simp only [Functor.comp_obj, boundedConstructibleOpenImmersionLowerShriek_obj_obj,
    boundedConstructibleExtendScalarsIntegralSubfield_obj_obj,
    Functor.whiskeringRight_obj_obj, boundedConstructibleExtendScalarsIntegralSubfieldCompatibility,
    ObjectProperty.liftCompιIso, boundedConstructibleOpenImmersionLowerShriekCompatibility,
    Functor.FullyFaithful.preimageIso_inv, Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerLeft_inv,
    Iso.refl_hom, Category.assoc, Functor.isoWhiskerRight_inv, Iso.refl_inv,
    Functor.FullyFaithful.whiskeringRight_preimage_app, NatTrans.comp_app, ObjectProperty.ι_obj,
    Functor.associator_hom_app, Functor.whiskerLeft_app, NatTrans.id_app,
    ObjectProperty.lift_obj_obj, Functor.associator_inv_app, Functor.whiskerRight_app,
    CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp, ObjectProperty.homMk_hom]

end OpenImmersion

/-! ### The coefficient change -/

variable (k) in
/-- The extension of scalars `𝒪_E ⟶ 𝒪_F` as a coefficient change of the bounded constructible six
functors. -/
noncomputable def integralSubfieldCoefficientChange :
    BoundedConstructibleCoefficientChange (Profinite.padicIntegersRingObj ℓ E.val)
      (Profinite.padicIntegersRingObj ℓ F.val) ℓ (padicIntegersPushforwardData ℓ k E.val)
      (padicIntegersPushforwardData ℓ k F.val)
      (fun X _ _ _ ↦ boundedConstructibleExtendScalarsIntegralSubfield X.left ℓ h)
      (fun f ↦ boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso ℓ h f) where
  pull_comp f g := by
    intro K
    ext1
    have H := squareCompatible_leftDerivedUpperStarComp
      (finiteCoefficientIntegersPointMap ℓ h) f.left g.left K.obj
    simp only [Functor.pasteSquareIso_hom_app] at H
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.pasteSquareIso_hom_app,
      boundedConstructibleUpperStarComp_hom_app_hom, boundedConstructibleUpperStar_map_hom,
      boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso_hom_app_hom,
      boundedConstructibleExtendScalarsIntegralSubfield_map_hom,
      boundedConstructibleExtendScalarsIntegralSubfield_obj_obj,
      boundedConstructibleUpperStar_obj_obj, Over.comp_left]
    dsimp only [Functor.comp_obj] at H ⊢
    with_reducible exact H
  shriek j _ := boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso ℓ h j
  isMateSquare_shriek_pull j _ := by
    intro K
    ext1
    have H := isMateSquare_derivedOpenImmersionShriekIso_derivedPullIso
      (finiteCoefficientIntegersPointMap ℓ h) j.left K.obj
    simp only [ObjectProperty.FullSubcategory.comp_hom,
      boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso_hom_app_hom,
      boundedConstructibleOpenImmersionLowerShriekExtendScalarsIntegralSubfieldIso_inv_app_hom,
      boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction_unit_app_hom,
      boundedConstructibleOpenImmersionLowerShriekUpperStarAdjunction_counit_app_hom,
      boundedConstructibleUpperStar_map_hom,
      boundedConstructibleExtendScalarsIntegralSubfield_map_hom,
      boundedConstructibleExtendScalarsIntegralSubfield_obj_obj,
      boundedConstructibleUpperStar_obj_obj, boundedConstructibleOpenImmersionLowerShriek_obj_obj]
    dsimp only [Functor.comp_obj] at H ⊢
    with_reducible exact H
  push p _ := asIso (boundedConstructibleLowerStarExtendScalarsIntegralSubfield ℓ h p)
  isMateSquare_pull_push p _ := by
    intro K
    ext1
    have H := NatTrans.congr_app (derivedPushHom_eq_mateEquiv
      (finiteCoefficientIntegersPointMap ℓ h) p.left) K.obj
    simp only [mateEquiv_apply, NatTrans.comp_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.rightUnitor_inv_app, Functor.leftUnitor_hom_app, Category.id_comp,
      Category.comp_id, Functor.comp_obj, Functor.comp_map, Functor.id_obj] at H
    simp only [padicIntegersPushforwardData, asIso_hom,
      ObjectProperty.FullSubcategory.comp_hom,
      boundedConstructibleLowerStarExtendScalarsIntegralSubfield_app_hom,
      boundedConstructibleUpperStarExtendScalarsIntegralSubfieldIso_inv_app_hom,
      PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction_unit_app_hom',
      PadicIntegersRingObj.boundedConstructibleUpperStarLowerStarAdjunction_counit_app_hom',
      boundedConstructibleLowerStar_padicIntegers_map_hom,
      boundedConstructibleExtendScalarsIntegralSubfield_map_hom,
      boundedConstructibleExtendScalarsIntegralSubfield_obj_obj,
      boundedConstructibleUpperStar_obj_obj, boundedConstructibleLowerStar_padicIntegers_obj_obj]
    dsimp only [Functor.comp_obj] at H ⊢
    with_reducible exact H

variable (k) in
/-- (Shriek) along the chosen compactification is the comparison pasted from (Shriek) for the open
immersion and (Push) for the proper morphism of the coefficient change `𝒪_E ⟶ 𝒪_F`. -/
lemma boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso_eq_shriekOfCompactification
    (f : X ⟶ Y) :
    boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso ℓ h f =
      (integralSubfieldCoefficientChange ℓ h k).shriekOfCompactification
        (compactificationOverField f) := by
  dsimp only [boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso,
    boundedConstructibleLowerShriekOfCompactificationExtendScalarsIntegralSubfieldIso,
    BoundedConstructibleCoefficientChange.shriekOfCompactification, Functor.pasteSquareIso,
    integralSubfieldCoefficientChange, padicIntegersPushforwardData,
    PadicIntegersRingObj.boundedConstructibleLowerStarOfIsProper_eq]

/-- The exchange for `f^!` along `𝒪_E ⟶ 𝒪_F` as the mate of a two-square. -/
lemma boundedConstructibleUpperShriekExtendScalarsIntegralSubfield_eq_mateEquiv (f : X ⟶ Y) :
    boundedConstructibleUpperShriekExtendScalarsIntegralSubfield ℓ h f =
      mateEquiv (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
        (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ F.val f)
        (TwoSquare.mk _ _ _ _
          (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso ℓ h f).inv) :=
  rfl

/-! ### Compatibility with the composition of morphisms -/

section Comp

variable {S : Over (Spec (.of k))} [LocallyOfFiniteType S.hom] [QuasiCompact S.hom]
  [IsSeparated S.hom] (f : X ⟶ Y) (g : Y ⟶ S)

/-- **The (Shriek) comparison for `𝒪_E ⟶ 𝒪_F` is compatible with the composition of morphisms.**
For the extension of scalars `T` along `𝒪_E ⟶ 𝒪_F`, the comparison
`R(f ≫ g)_! ⋙ T ≅ T ⋙ R(f ≫ g)_!` corresponds, under the composition isomorphisms
`R(f ≫ g)_! ≅ Rf_! ⋙ Rg_!` over `𝒪_E` and over `𝒪_F`, to the comparison pasted from those for `f`
and for `g`. -/
theorem squareCompatible_boundedConstructibleLowerShriekComp_integralSubfield :
    NatTrans.SquareCompatible
      (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso ℓ h (f ≫ g))
      (Functor.pasteSquareIso
        (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso ℓ h f)
        (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso ℓ h g))
      (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g).hom
      (boundedConstructibleLowerShriekComp_padicIntegers ℓ F.val f g).hom := by
  have := isIso_padicIntegersPushforwardData_lowerStarOpenImmersionLowerShriekExchange ℓ E k
    (Compactification.exists_isPullback_overG_overI (compactificationOverField f)
      (compactificationOverField g)).choose_spec
  have := isIso_padicIntegersPushforwardData_lowerStarOpenImmersionLowerShriekExchange ℓ F k
    (Compactification.exists_isPullback_overG_overI (compactificationOverField f)
      (compactificationOverField g)).choose_spec
  have H :=
    (integralSubfieldCoefficientChange ℓ h k).squareCompatible_lowerShriekCompOfCompactifications
    (isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k E.val)
    (isIsoRefinementPushforward_padicIntegersPushforwardData ℓ k F.val) _ _ _
    (Compactification.exists_isPullback_overG_overI (compactificationOverField f)
      (compactificationOverField g)).choose_spec
  refine NatTrans.SquareCompatible.of_eq_natTrans (NatTrans.SquareCompatible.of_eq H
    (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso_eq_shriekOfCompactification
      ℓ h k (f ≫ g)).symm
    (congrArg₂ Functor.pasteSquareIso
      (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso_eq_shriekOfCompactification
        ℓ h k f).symm
      (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso_eq_shriekOfCompactification
        ℓ h k g).symm))
    (congrArg Iso.hom
      (boundedConstructibleLowerShriekComp_padicIntegers_eq_pushforwardData ℓ E k f g).symm)
    (congrArg Iso.hom
      (boundedConstructibleLowerShriekComp_padicIntegers_eq_pushforwardData ℓ F k f g).symm)

/-- **The `f^!` comparison for `𝒪_E ⟶ 𝒪_F` is compatible with the composition of morphisms.**
For the extension of scalars `T` along `𝒪_E ⟶ 𝒪_F`, the comparison
`R(f ≫ g)^! ⋙ T ⟶ T ⋙ R(f ≫ g)^!` followed by the composition isomorphism
`R(f ≫ g)^! ≅ Rg^! ⋙ Rf^!` over `𝒪_F` equals the composition isomorphism over `𝒪_E` followed by
the comparisons for `g` and for `f`. -/
theorem boundedConstructibleUpperShriekComp_integralSubfield
    (K : Dᵇc(S.left)⟦Profinite.padicIntegersRingObj ℓ E.val⟧) :
    (boundedConstructibleExtendScalarsIntegralSubfield X.left ℓ h).map
        ((boundedConstructibleUpperShriekComp_padicIntegers ℓ E.val f g).hom.app K) ≫
      (boundedConstructibleUpperShriekExtendScalarsIntegralSubfield ℓ h f).app
        ((PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ E.val g).obj K) ≫
      (PadicIntegersRingObj.boundedConstructibleUpperShriek ℓ F.val f).map
        ((boundedConstructibleUpperShriekExtendScalarsIntegralSubfield ℓ h g).app K) =
    (boundedConstructibleUpperShriekExtendScalarsIntegralSubfield ℓ h (f ≫ g)).app K ≫
      (boundedConstructibleUpperShriekComp_padicIntegers ℓ F.val f g).hom.app
        ((boundedConstructibleExtendScalarsIntegralSubfield S.left ℓ h).obj K) :=
  mateEquiv_inv_app_comp_conjugateIsoEquiv'
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val f)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val g)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ E.val (f ≫ g))
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ F.val f)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ F.val g)
    (PadicIntegersRingObj.boundedConstructibleUpperShriekAdjunction ℓ F.val (f ≫ g))
    (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso ℓ h f)
    (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso ℓ h g)
    (boundedConstructibleLowerShriekExtendScalarsIntegralSubfieldIso ℓ h (f ≫ g))
    (boundedConstructibleLowerShriekComp_padicIntegers ℓ E.val f g)
    (boundedConstructibleLowerShriekComp_padicIntegers ℓ F.val f g)
    (squareCompatible_boundedConstructibleLowerShriekComp_integralSubfield ℓ h f g)
    (boundedConstructibleUpperShriekExtendScalarsIntegralSubfield_eq_mateEquiv ℓ h f)
    (boundedConstructibleUpperShriekExtendScalarsIntegralSubfield_eq_mateEquiv ℓ h g)
    (boundedConstructibleUpperShriekExtendScalarsIntegralSubfield_eq_mateEquiv ℓ h (f ≫ g))
    rfl rfl K

end Comp

end AlgebraicGeometry.ProEtale.CondensedRing
