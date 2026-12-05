/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
public import WeilConjectures.SixFunctors.Etale.Derived.LowerShriekTensorRightMate
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ComparisonUpperStarCoherence
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.LowerShriekComparison
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.OpenLowerShriekBaseChangeMate

/-!
# The comparison of extensions by zero is a mate

For an open immersion `j : U ⟶ X`, the commutation `ν_X^* ∘ j_! ≅ j_! ∘ ν_U^*` of the extensions
by zero with the comparison pullbacks
(`AlgebraicGeometry.ProEtale.openImmersionLowerShriekComparisonUpperStarIso`) is, under the
adjunctions `j_! ⊣ j^*`, the mate of the commutation `ν_X^* ⋙ j^* ≅ j^* ⋙ ν_U^*` of the pullbacks
(`AlgebraicGeometry.ProEtale.comparisonUpperStarUpperStarIso`), and the same holds on derived
categories.
-/

@[expose] public section

universe u' u

open CategoryTheory

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  {U X : Scheme.{u}} (j : U ⟶ X) [IsOpenImmersion j]

omit [Abelian A] [IsGrothendieckAbelian.{u + 1} A] in
set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- The commutation of the comparison restrictions with the restrictions along `j` is, under the
adjunctions `j^* ⊣ j_*`, the commutation of the comparison restrictions with the direct images. -/
lemma mateEquiv_comparisonLowerStarOpenImmersionRestrictionIso_hom :
    mateEquiv (ProEtale.openImmersionRestrictionLowerStarAdjunction A j)
      (Etale.openImmersionRestrictionLowerStarAdjunction A j)
      (comparisonLowerStarOpenImmersionRestrictionIso A j).hom =
      (lowerStarComparisonLowerStarIso A j).hom := by
  ext F : 2
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun W ↦ ?_)
  simp only [Functor.comp_obj, mateEquiv_apply, NatTrans.comp_app, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp,
    ObjectProperty.FullSubcategory.comp_hom]
  erw [Category.id_comp]
  simp only [comparisonLowerStar, Functor.sheafPushforwardContinuous_obj_obj_obj, Etale.lowerStar,
    Etale.openImmersionRestrictionLowerStarAdjunction,
    Etale.localizationRestrictionLowerStarAdjunction, Adjunction.sheafPushforwardContinuous,
    Functor.id_obj, Functor.comp_obj,
    Adjunction.whiskerLeft_unit_app_app, Functor.op_obj, Adjunction.op_unit_app,
    MorphismProperty.Over.mapPullbackAdj_counit_app, Functor.sheafPushforwardContinuous_obj_obj_map,
    Quiver.Hom.unop_op, openImmersionRestrictionLowerStarAdjunction,
    localizationRestrictionLowerStarAdjunction, Functor.sheafPushforwardContinuous_map_hom,
    Functor.whiskerLeft_twice, NatTrans.comp_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Adjunction.whiskerLeft_counit_app_app, Adjunction.op_counit_app,
    MorphismProperty.Over.mapPullbackAdj_unit_app, Scheme.toProEt_obj_toComma,
    MorphismProperty.Over.pullback_obj_left, MorphismProperty.Over.pullback_obj_hom,
    Functor.associator_hom_app, Category.comp_id, Category.id_comp, lowerStarComparisonLowerStarIso,
    Iso.refl_hom, NatTrans.id_app, ObjectProperty.FullSubcategory.id_hom]
  simp only [ProEtale.lowerStar, Functor.sheafPushforwardContinuous_obj_obj_map]
  rw [← Functor.map_comp]
  erw [← F.obj.map_id]
  congr 1
  apply Quiver.Hom.unop_inj
  ext
  apply CategoryTheory.Limits.pullback.hom_ext <;> simp

/-- **The comparison of extensions by zero is a mate.** The commutation
`ν_X^* ∘ j_! ≅ j_! ∘ ν_U^*` is, under the adjunctions `j_! ⊣ j^*`, the mate of the commutation
`ν_X^* ⋙ j^* ≅ j^* ⋙ ν_U^*` of the pullbacks. -/
theorem mateEquiv_openImmersionLowerShriekComparisonUpperStarIso_inv :
    mateEquiv (Etale.openImmersionLowerShriekUpperStarAdjunction A j)
      (ProEtale.openImmersionLowerShriekUpperStarAdjunction A j)
      (openImmersionLowerShriekComparisonUpperStarIso A j).inv =
      (comparisonUpperStarUpperStarIso A j).inv := by
  -- the restriction and the pullback along `j` are both left adjoint to `j_*`
  set uE := Etale.upperStarIsoOpenImmersionRestriction A j
  set uP := ProEtale.upperStarIsoOpenImmersionRestriction A j
  set nX := comparisonAdjunction A X
  set nU := comparisonAdjunction A U
  set bE := Etale.upperStarLowerStarAdjunction A j
  set bP := ProEtale.upperStarLowerStarAdjunction A j
  set rE := Etale.openImmersionRestrictionLowerStarAdjunction A j
  set rP := ProEtale.openImmersionRestrictionLowerStarAdjunction A j
  set σ := mateEquiv (Etale.openImmersionLowerShriekAdjunction A j)
    (ProEtale.openImmersionLowerShriekAdjunction A j)
    (openImmersionLowerShriekComparisonUpperStarIso A j).inv
  have h₁ : mateEquiv (Etale.openImmersionLowerShriekUpperStarAdjunction A j)
      (ProEtale.openImmersionLowerShriekUpperStarAdjunction A j)
      (openImmersionLowerShriekComparisonUpperStarIso A j).inv =
      Functor.whiskerRight uE.hom _ ≫ σ ≫ Functor.whiskerLeft _ uP.inv :=
    mateEquiv_ofNatIsoRight _ _ uE.symm uP.symm _
  have h₂ : mateEquiv nX nU σ = (comparisonLowerStarOpenImmersionRestrictionIso A j).hom := by
    rw [iterated_mateEquiv_conjugateEquiv]
    exact (conjugateEquiv _ _).apply_symm_apply _
  have h₃ : conjugateEquiv (nX.comp rP) (rE.comp nU) σ =
      (lowerStarComparisonLowerStarIso A j).hom := by
    rw [← iterated_mateEquiv_conjugateEquiv, h₂]
    exact mateEquiv_comparisonLowerStarOpenImmersionRestrictionIso_hom A j
  have hE : conjugateEquiv rE bE uE.hom = 𝟙 _ := (conjugateEquiv _ _).apply_symm_apply _
  have hP : conjugateEquiv bP rP uP.inv = 𝟙 _ := (conjugateEquiv _ _).apply_symm_apply _
  apply (conjugateEquiv (nX.comp bP) (bE.comp nU)).injective
  rw [h₁, ← conjugateEquiv_comp (nX.comp bP) (rE.comp nU) (bE.comp nU),
    ← conjugateEquiv_comp (nX.comp bP) (nX.comp rP) (rE.comp nU),
    conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerRight, hE, hP, h₃,
    Functor.whiskerRight_id', Functor.whiskerLeft_id', Category.id_comp, Category.comp_id]
  exact ((conjugateEquiv _ _).apply_symm_apply _).symm

variable [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

/-- **The comparison of derived extensions by zero is a mate.** The commutation
`D(ν_X^*) ∘ D(j_!) ≅ D(j_!) ∘ D(ν_U^*)` is, under the derived adjunctions `D(j_!) ⊣ Lj^*`, the
mate of the commutation `D(ν_X^*) ⋙ Lj^* ≅ Lj^* ⋙ D(ν_U^*)` of the derived pullbacks. -/
theorem mateEquiv_mapDerivedCategorySquareIso_openImmersionLowerShriekComparisonUpperStarIso :
    mateEquiv (Etale.openImmersionLowerShriekLeftDerivedUpperStarAdjunction A j)
      (derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction A j)
      (Functor.mapDerivedCategorySquareIso
        (openImmersionLowerShriekComparisonUpperStarIso A j).symm).hom =
      (derivedComparisonUpperStarUpperStarIso A j).inv := by
  have hU := mateEquiv_openImmersionLowerShriekComparisonUpperStarIso_inv A j
  have h := Adjunction.mapDerivedCategoryAdjunction_mate
    (Etale.openImmersionLowerShriekUpperStarAdjunction A j)
    (ProEtale.openImmersionLowerShriekUpperStarAdjunction A j)
    (u := ν^*(U)[A]) (v := ν^*(X)[A]) (comparisonUpperStarUpperStarIso A j).symm
    (openImmersionLowerShriekComparisonUpperStarIso A j).symm (fun K ↦ by
      have := unit_mateEquiv (Etale.openImmersionLowerShriekUpperStarAdjunction A j)
        (ProEtale.openImmersionLowerShriekUpperStarAdjunction A j)
        (openImmersionLowerShriekComparisonUpperStarIso A j).inv K
      rw [hU] at this
      exact this.symm)
  have hm := mateEquiv_eq_of_unit
    (Etale.openImmersionLowerShriekUpperStarAdjunction A j).mapDerivedCategoryAdjunction
    (ProEtale.openImmersionLowerShriekUpperStarAdjunction A j).mapDerivedCategoryAdjunction
    (Functor.mapDerivedCategorySquareIso
      (openImmersionLowerShriekComparisonUpperStarIso A j).symm).hom
    (Functor.mapDerivedCategorySquareIso (comparisonUpperStarUpperStarIso A j).symm).hom
    (fun K ↦ (h K).symm)
  rw [Etale.openImmersionLowerShriekLeftDerivedUpperStarAdjunction,
    derivedOpenImmersionLowerShriekLeftDerivedUpperStarAdjunction,
    Etale.derivedOpenImmersionLowerShriekUpperStarAdjunction,
    ProEtale.derivedOpenImmersionLowerShriekUpperStarAdjunction, mateEquiv_ofNatIsoRight, hm]
  ext K
  simp [derivedComparisonUpperStarUpperStarIso, Functor.mapDerivedCategoryNatIso_symm]

end AlgebraicGeometry.ProEtale
