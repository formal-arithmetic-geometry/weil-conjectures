/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpShriekTransition.ShriekNormalizedTransitionData
public import WeilConjectures.CategoryTheory.Adjunction.MateWhiskering

/-!
# Coefficient mates normalized by the restriction comparison

A coefficient pullback comparison `T_Y ⋙ p^*_m ≅ p^*_n ⋙ T_Z` whose inverse is the scalar
transpose of the canonical restriction/pullback comparison has, as its mate under the
direct-image adjunctions, the finite proper coefficient-change comparison up to the canonical
scalar coordinates. In particular the two mates are invertible at the same objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme WeilConjectures

namespace AlgebraicGeometry.ProEtale.SpShriekTransition

variable (l : ℕ) [Fact l.Prime] (E : Type u) [Field E]
  [Algebra (Padic l) E] [FiniteDimensional (Padic l) E]

/-- The canonical ordinary restriction/pullback comparison, in sequence-site coefficient
coordinates. -/
def restrictionPullbackIso {Z Y : Scheme.{u}} (p : Z ⟶ Y) {m n : ℕ} (h : m ≤ n) :
    SemilinearSections.res (SemilinearSections.coefficientMap (ProEt.topology Y)
        (SpTowerShriek.B l E Y) (SpTowerShriek.tau l E Y) h) ⋙
        proEtaleConstantRingPullback (SpTowerShriek.R l E n) p ≅
      proEtaleConstantRingPullback (SpTowerShriek.R l E m) p ⋙
        SemilinearSections.res (SemilinearSections.coefficientMap (ProEt.topology Z)
          (SpTowerShriek.B l E Z) (SpTowerShriek.tau l E Z) h) :=
  Functor.isoWhiskerRight (eqToIso (congrArg (fun a ↦ SemilinearSections.res a)
      (coefficientMap_eq l E Y h))) _ ≪≫
    @asIso _ _ _ _ (proEtaleRingRestrictionPullbackInv p
      (proEtaleConstantRing Y (SpTowerShriek.R l E n))
      (proEtaleConstantRing Y (SpTowerShriek.R l E m))
      (proEtaleConstantRing Z (SpTowerShriek.R l E n))
      (proEtaleConstantRing Z (SpTowerShriek.R l E m))
      (proEtaleConstantRingMap (quotientMap l E h)) (proEtaleConstantRingMap (quotientMap l E h))
      (proEtaleConstantRingComparison p (SpTowerShriek.R l E n))
      (proEtaleConstantRingComparison p (SpTowerShriek.R l E m))
      (proEtaleConstantInverseImageMap_naturality p
        (CommRingCat.ofHom (RingHom.ulift (quotientMap l E h)))).symm)
      (proEtaleRingRestrictionPullbackInv_isIso _ _ _ _ _ _ _ _ _ _) ≪≫
    Functor.isoWhiskerLeft _ (eqToIso (congrArg (fun a ↦ SemilinearSections.res a)
      (coefficientMap_eq l E Z h))).symm

/-- The localized restriction/pullback comparison, transported along equalities of
coefficient maps, is the inverse of the derived comparison
`proEtaleRingRestrictionDerivedPullback`, up to the induced equalities of derived restriction
functors. -/
theorem restrictionDerivedPullback_inv_eq_of_eq {U V : Scheme.{u}} (f : U ⟶ V)
    (RV SV : Sheaf (ProEt.topology V) CommRingCat.{u + 1})
    (RU SU : Sheaf (ProEt.topology U) CommRingCat.{u + 1})
    (aV : RV ⟶ SV) (aU : RU ⟶ SU)
    (cR : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj RV ≅ RU)
    (cS : (proEtaleSheafInverseImage f CommRingCat.{u + 1}).obj SV ≅ SU)
    (comm : cR.hom ≫ aU = (proEtaleSheafInverseImage f CommRingCat.{u + 1}).map aV ≫ cS.hom)
    {cV : RV ⟶ SV} {cU : RU ⟶ SU} (hV : cV = aV) (hU : cU = aU) :
    Functor.whiskerRight (eqToIso (congrArg (fun a ↦ SemilinearSections.resD a) hV)).symm.hom
        (proEtaleRingDerivedPullback f RV RU cR) ≫
      (Functor.mapDerivedCategoryCompIso _ _ ≪≫
        Functor.mapDerivedCategoryNatIso
          (Functor.isoWhiskerRight
              (eqToIso (congrArg (fun a ↦ SemilinearSections.res a) hV)) _ ≪≫
            @asIso _ _ _ _ (proEtaleRingRestrictionPullbackInv f RV SV RU SU aV aU cR cS comm)
              (proEtaleRingRestrictionPullbackInv_isIso _ _ _ _ _ _ _ _ _ _) ≪≫
            Functor.isoWhiskerLeft _
              (eqToIso (congrArg (fun a ↦ SemilinearSections.res a) hU)).symm) ≪≫
          (Functor.mapDerivedCategoryCompIso _ _).symm).hom =
      (proEtaleRingRestrictionDerivedPullback f RV SV RU SU aV aU cR cS comm).inv ≫
        Functor.whiskerLeft (proEtaleRingDerivedPullback f SV SU cS)
          (eqToIso (congrArg (fun a ↦ SemilinearSections.resD a) hU)).symm.hom := by
  subst hV hU
  simp only [eqToIso_refl, Iso.refl_symm, Iso.refl_hom, Functor.whiskerRight_id',
    Functor.whiskerLeft_id', Category.id_comp, Category.comp_id]
  have hr : Functor.isoWhiskerRight (Iso.refl (SemilinearSections.res cV))
      (proEtaleRingModulePullback f RV RU cR) ≪≫
        @asIso _ _ _ _ (proEtaleRingRestrictionPullbackInv f RV SV RU SU cV cU cR cS comm)
          (proEtaleRingRestrictionPullbackInv_isIso _ _ _ _ _ _ _ _ _ _) ≪≫
        Functor.isoWhiskerLeft (proEtaleRingModulePullback f SV SU cS)
          (Iso.refl (SemilinearSections.res cU)) =
      @asIso _ _ _ _ (proEtaleRingRestrictionPullbackInv f RV SV RU SU cV cU cR cS comm)
          (proEtaleRingRestrictionPullbackInv_isIso _ _ _ _ _ _ _ _ _ _) := by
    ext M
    simp
  rw [hr, proEtaleRingRestrictionDerivedPullback, Iso.trans_hom, Iso.trans_hom, Iso.trans_inv,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, ← Functor.mapDerivedCategoryNatIso_symm,
    Iso.symm_symm_eq, Category.assoc]

/-- A coefficient pullback comparison normalized by restriction is the canonical comparison
`directImageScalarPullbackIso` in the scalar coordinates `scalarCoordinates`. -/
theorem coefficientPullback_hom_eq_of_restrictionPullback (b : SpTowerShriek.Base l E)
    {Z Y : Scheme.{u}} (p : Z ⟶ Y) {m n : ℕ} (h : m ≤ n)
    (cP : ((b.calculus Y).scalar h).T ⋙ SemilinearSections.derivedExact (ProEt.topology Y)
        (ProEt.topology Z) (SpTowerShriek.B l E Y m) (SpTowerShriek.B l E Z m)
        (proEtaleConstantRingPullback (SpTowerShriek.R l E m) p) ≅
      SemilinearSections.derivedExact (ProEt.topology Y) (ProEt.topology Z)
        (SpTowerShriek.B l E Y n) (SpTowerShriek.B l E Z n)
        (proEtaleConstantRingPullback (SpTowerShriek.R l E n) p) ⋙
        ((b.calculus Z).scalar h).T)
    (hcP : ∀ P, ((b.calculus Z).scalar h).adjunction.homEquiv _ _ (cP.inv.app P) =
      (SemilinearSections.derivedExact (ProEt.topology Y) (ProEt.topology Z)
        (SpTowerShriek.B l E Y n) (SpTowerShriek.B l E Z n)
        (proEtaleConstantRingPullback (SpTowerShriek.R l E n) p)).map
          (((b.calculus Y).scalar h).adjunction.unit.app P) ≫
        (Functor.mapDerivedCategoryCompIso _ _ ≪≫
          Functor.mapDerivedCategoryNatIso (restrictionPullbackIso l E p h) ≪≫
            (Functor.mapDerivedCategoryCompIso _ _).symm).hom.app
          (((b.calculus Y).scalar h).T.obj P)) :
    cP.hom = (Functor.isoWhiskerRight (scalarCoordinates l E b Y h) _ ≪≫
      directImageScalarPullbackIso (quotientMap l E h) p ≪≫
        Functor.isoWhiskerLeft _ (scalarCoordinates l E b Z h).symm).hom := by
  have hinv : cP.inv = Functor.whiskerLeft _ (scalarCoordinates l E b Z h).hom ≫
      (directImageScalarPullbackIso (quotientMap l E h) p).inv ≫
        Functor.whiskerRight (scalarCoordinates l E b Y h).inv _ := by
    refine Adjunction.eq_whisker_leftAdjointUniq_mateEquiv_symm
      ((b.calculus Y).scalar h).adjunction ((b.calculus Z).scalar h).adjunction
      (proEtaleRingDerivedExtensionAdjunction
        (proEtaleConstantRingMap (T := Y) (quotientMap l E h)))
      (proEtaleRingDerivedExtensionAdjunction
        (proEtaleConstantRingMap (T := Z) (quotientMap l E h)))
      (eqToIso (congrArg (fun a ↦ SemilinearSections.resD a) (coefficientMap_eq l E Y h))).symm
      (eqToIso (congrArg (fun a ↦ SemilinearSections.resD a) (coefficientMap_eq l E Z h))).symm
      (proEtaleRingRestrictionDerivedPullback p
        (proEtaleConstantRing Y (SpTowerShriek.R l E n))
        (proEtaleConstantRing Y (SpTowerShriek.R l E m))
        (proEtaleConstantRing Z (SpTowerShriek.R l E n))
        (proEtaleConstantRing Z (SpTowerShriek.R l E m))
        (proEtaleConstantRingMap (quotientMap l E h)) (proEtaleConstantRingMap (quotientMap l E h))
        (proEtaleConstantRingComparison p (SpTowerShriek.R l E n))
        (proEtaleConstantRingComparison p (SpTowerShriek.R l E m))
        (proEtaleConstantInverseImageMap_naturality p
          (CommRingCat.ofHom (RingHom.ulift (quotientMap l E h)))).symm).inv
      _ ?_ cP.inv hcP
    exact restrictionDerivedPullback_inv_eq_of_eq p _ _ _ _ _ _ _ _ _
      (coefficientMap_eq l E Y h) (coefficientMap_eq l E Z h)
  refine (Iso.inv_eq_inv _ _).1 (hinv.trans ?_)
  exact (Category.assoc _ _ _).symm

/-- **Coefficient mates normalized by restriction.** -/
theorem isIso_mateEquiv_app_of_restrictionPullback (b : SpTowerShriek.Base l E)
    {Z Y : Scheme.{u}} (p : Z ⟶ Y) {m n : ℕ} (h : m ≤ n)
    (cP : ((b.calculus Y).scalar h).T ⋙ SemilinearSections.derivedExact (ProEt.topology Y)
        (ProEt.topology Z) (SpTowerShriek.B l E Y m) (SpTowerShriek.B l E Z m)
        (proEtaleConstantRingPullback (SpTowerShriek.R l E m) p) ≅
      SemilinearSections.derivedExact (ProEt.topology Y) (ProEt.topology Z)
        (SpTowerShriek.B l E Y n) (SpTowerShriek.B l E Z n)
        (proEtaleConstantRingPullback (SpTowerShriek.R l E n) p) ⋙
        ((b.calculus Z).scalar h).T)
    (hcP : ∀ P, ((b.calculus Z).scalar h).adjunction.homEquiv _ _ (cP.inv.app P) =
      (SemilinearSections.derivedExact (ProEt.topology Y) (ProEt.topology Z)
        (SpTowerShriek.B l E Y n) (SpTowerShriek.B l E Z n)
        (proEtaleConstantRingPullback (SpTowerShriek.R l E n) p)).map
          (((b.calculus Y).scalar h).adjunction.unit.app P) ≫
        (Functor.mapDerivedCategoryCompIso _ _ ≪≫
          Functor.mapDerivedCategoryNatIso (restrictionPullbackIso l E p h) ≪≫
            (Functor.mapDerivedCategoryCompIso _ _).symm).hom.app
          (((b.calculus Y).scalar h).T.obj P))
    (K : proEtaleDerivedCategory Z (SpTowerShriek.R l E n))
    (hχ : IsIso ((directImageScalarComparison (quotientMap l E h) p).app K)) :
    IsIso ((mateEquiv
      (Adjunction.mapDerivedCategoryRightDerivedAdjunction
        (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p))
      (Adjunction.mapDerivedCategoryRightDerivedAdjunction
        (proEtaleConstantRingAdjunction (SpTowerShriek.R l E m) p))
      (TwoSquare.mk _ _ _ _ cP.hom)).app K) := by
  have hhom := coefficientPullback_hom_eq_of_restrictionPullback l E b p h cP hcP
  have e := mateEquiv_app_of_eq_whisker
    (Adjunction.mapDerivedCategoryRightDerivedAdjunction
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p))
    (Adjunction.mapDerivedCategoryRightDerivedAdjunction
      (proEtaleConstantRingAdjunction (SpTowerShriek.R l E m) p))
    (scalarCoordinates l E b Y h) (scalarCoordinates l E b Z h) cP.hom
    _ hhom K
  rw [e]
  have : IsIso ((mateEquiv
      (Adjunction.mapDerivedCategoryRightDerivedAdjunction
        (proEtaleConstantRingAdjunction (SpTowerShriek.R l E n) p))
      (Adjunction.mapDerivedCategoryRightDerivedAdjunction
        (proEtaleConstantRingAdjunction (SpTowerShriek.R l E m) p))
      (TwoSquare.mk _ _ _ _ (directImageScalarPullbackIso (quotientMap l E h) p).hom)).app K) :=
    hχ
  refine IsIso.comp_isIso' inferInstance (IsIso.comp_isIso' ?_ inferInstance)
  unfold scalarExtensionFunctor
  exact this

end AlgebraicGeometry.ProEtale.SpShriekTransition
