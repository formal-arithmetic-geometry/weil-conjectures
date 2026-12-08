/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
public import WeilConjectures.SixFunctors.Etale.Derived.EtaleLowerShriekBaseChange
public import WeilConjectures.SixFunctors.Etale.LowerShriek.EtaleMap
public import WeilConjectures.SixFunctors.ProEtale.BaseChange.WeaklyEtaleDerived
public import WeilConjectures.SixFunctors.ProEtale.Comparison.UpperStar
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.UpperLowerStar
import WeilConjectures.Mathlib.CategoryTheory.Adjunction.Unique

/-!
# The comparison `ν^*` and extension by zero along an étale morphism

Let `e : X ⟶ Y` be étale, hence weakly étale. On both the étale and the pro-étale sites the
extension by zero `e_!` is the left adjoint of the restriction `e^*` along the localization functor
`X_? ⥤ Y_?`, and the comparison restrictions `ν_*` commute with these restrictions on the nose.
Taking conjugates gives the isomorphism `ν_Y^* ∘ e^{ét}_! ≅ e^{proét}_! ∘ ν_X^*`. This generalizes
`AlgebraicGeometry.ProEtale.openImmersionLowerShriekComparisonUpperStarIso` from open immersions
to étale morphisms.

We then normalize the units: `ν_X^*` of the étale unit `F ⟶ e^* e_! F`, followed by the pullback
comparison `ν_X^* e^* ≅ e^* ν_Y^*` (`AlgebraicGeometry.ProEtale.comparisonUpperStarUpperStarIso`)
and `e^*` of the above isomorphism, is the pro-étale unit `ν_X^* F ⟶ e^* e_! ν_X^* F`; and the
same holds for the levelwise derived adjunctions on the unbounded derived categories.

## Main definitions

- `AlgebraicGeometry.ProEtale.comparisonLowerStarLocalizationRestrictionIso`: the restrictions
  along an étale morphism commute with `ν_*`.
- `AlgebraicGeometry.ProEtale.etaleLowerShriekComparisonUpperStarIso`: the extensions by zero
  along an étale morphism commute with `ν^*`, `ν_Y^* ∘ e^{ét}_! ≅ e^{proét}_! ∘ ν_X^*`.
- `AlgebraicGeometry.ProEtale.comparisonUpperStarLocalizationRestrictionIso`: the pullback
  comparison `ν_X^* e^* ≅ e^* ν_Y^*`, written with the localization restrictions.

## Main statements

- `AlgebraicGeometry.ProEtale.comparisonUpperStar_map_unit_etaleLowerShriek`: the unit
  normalization for the adjunctions `e_! ⊣ e^*`.
- `AlgebraicGeometry.ProEtale.comparisonUpperStar_mapDerivedCategory_unit_etaleLowerShriek`:
  its derived version for the adjunctions `D(e_!) ⊣ D(e^*)`.
-/

@[expose] public section

universe u' u

open CategoryTheory Limits

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (A : Type u') [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]

section Underived

variable {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e]

/-- The adjunction `e_! ⊣ e^*` on étale sheaves for an étale `e : X ⟶ Y`, with `e^*` the
restriction `Etale.localizationRestriction` along the localization functor `X_ét ⥤ Y_ét`. -/
noncomputable def etaleLowerShriekLocalizationRestrictionAdjunction :
    Etale.etaleLowerShriek A e inferInstance ⊣ Etale.localizationRestriction A e inferInstance :=
  have : (MorphismProperty.Over.map ⊤ (inferInstance : Etale e)).IsContinuous
      X.smallEtaleTopology Y.smallEtaleTopology :=
    inferInstanceAs ((MorphismProperty.Over.map ⊤ (inferInstance : Etale e)).IsContinuous
      (X.smallGrothendieckTopology @Etale) (Y.smallGrothendieckTopology @Etale))
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (MorphismProperty.Over.map ⊤ (inferInstance : Etale e)) A X.smallEtaleTopology
    Y.smallEtaleTopology

/-- The adjunction `e_! ⊣ e^*` on pro-étale sheaves for an étale `e : X ⟶ Y`, with `e^*` the
restriction `ProEtale.localizationRestriction` along the localization functor
`X_proét ⥤ Y_proét`. -/
noncomputable def weaklyEtaleLowerShriekLocalizationRestrictionAdjunction :
    weaklyEtaleLowerShriek A e ⊣ ProEtale.localizationRestriction A e inferInstance :=
  Functor.sheafPullbackConstruction.sheafAdjunctionContinuous
    (MorphismProperty.Over.map ⊤ (inferInstance : WeaklyEtale e)) A
    (Scheme.ProEt.topology X) (Scheme.ProEt.topology Y)

/-- The restriction along an étale morphism `e : X ⟶ Y` commutes with the comparison
restriction `ν_*`: `e^{ét,*} ∘ ν_{Y,*} ≅ ν_{X,*} ∘ e^{proét,*}`, both being restriction along
the same composite `X_ét ⥤ Y_proét`. -/
noncomputable def comparisonLowerStarLocalizationRestrictionIso :
    ν_*(Y)[A] ⋙ Etale.localizationRestriction A e inferInstance ≅
      ProEtale.localizationRestriction A e inferInstance ⋙ ν_*(X)[A] :=
  Iso.refl _

/-- Comparison of extension by zero with the site morphism. The extension by zero along an étale
morphism `e : X ⟶ Y` commutes with the comparison `ν^*`: `ν_Y^* ∘ e^{ét}_! ≅ e^{proét}_! ∘ ν_X^*`,
the conjugate of `AlgebraicGeometry.ProEtale.comparisonLowerStarLocalizationRestrictionIso`. -/
noncomputable def etaleLowerShriekComparisonUpperStarIso :
    Etale.etaleLowerShriek A e inferInstance ⋙ ν^*(Y)[A] ≅
      ν^*(X)[A] ⋙ weaklyEtaleLowerShriek A e :=
  ((conjugateIsoEquiv
    ((etaleLowerShriekLocalizationRestrictionAdjunction A e).comp (comparisonAdjunction A Y))
    ((comparisonAdjunction A X).comp
      (weaklyEtaleLowerShriekLocalizationRestrictionAdjunction A e))).symm
      (comparisonLowerStarLocalizationRestrictionIso A e)).symm

/-- The pullback comparison `ν_X^* e^* ≅ e^* ν_Y^*` along an étale `e : X ⟶ Y`, with both
pullbacks written as localization restrictions: it is
`AlgebraicGeometry.ProEtale.comparisonUpperStarUpperStarIso` transported along the identifications
`e^* ≅ Etale.localizationRestriction` and `e^* ≅ ProEtale.localizationRestriction`. -/
noncomputable def comparisonUpperStarLocalizationRestrictionIso :
    Etale.localizationRestriction A e inferInstance ⋙ ν^*(X)[A] ≅
      ν^*(Y)[A] ⋙ ProEtale.localizationRestriction A e inferInstance :=
  Functor.isoWhiskerRight (Etale.upperStarIsoLocalizationRestriction A e inferInstance).symm _ ≪≫
    (comparisonUpperStarUpperStarIso A e).symm ≪≫
    Functor.isoWhiskerLeft _ (ProEtale.upperStarIsoLocalizationRestriction A e inferInstance)

/-- The conjugate of the pullback comparison in restriction form is the identification
`ν_{Y,*} e_* = e_* ν_{X,*}` of the direct images. -/
lemma comparisonUpperStarLocalizationRestrictionIso_conjugate :
    conjugateEquiv
      ((comparisonAdjunction A Y).comp
        (ProEtale.localizationRestrictionLowerStarAdjunction A e inferInstance))
      ((Etale.localizationRestrictionLowerStarAdjunction A e inferInstance).comp
        (comparisonAdjunction A X))
      (comparisonUpperStarLocalizationRestrictionIso A e).hom =
        (lowerStarComparisonLowerStarIso A e).hom := by
  let r₀ := Etale.upperStarLowerStarAdjunction A e
  let r := Etale.localizationRestrictionLowerStarAdjunction A e inferInstance
  let s₀ := ProEtale.upperStarLowerStarAdjunction A e
  let s := ProEtale.localizationRestrictionLowerStarAdjunction A e inferInstance
  let cX := comparisonAdjunction A X
  let cY := comparisonAdjunction A Y
  rw [comparisonUpperStarLocalizationRestrictionIso, Iso.trans_hom, Iso.trans_hom,
    ← conjugateEquiv_comp (cY.comp s) (r₀.comp cX) (r.comp cX),
    ← conjugateEquiv_comp (cY.comp s) (cY.comp s₀) (r₀.comp cX),
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom,
    conjugateEquiv_whiskerLeft s s₀ cY,
    conjugateEquiv_whiskerRight r₀ r cX,
    Iso.symm_hom]
  have hE :
      conjugateEquiv r₀ r (Etale.upperStarIsoLocalizationRestriction A e inferInstance).inv =
        𝟙 _ :=
    conjugateEquiv_leftAdjointUniq_inv _ _
  have hP :
      conjugateEquiv s s₀ (ProEtale.upperStarIsoLocalizationRestriction A e inferInstance).hom =
        𝟙 _ :=
    conjugateEquiv_leftAdjointUniq_hom _ _
  have hC :
      conjugateEquiv (cY.comp s₀) (r₀.comp cX) (comparisonUpperStarUpperStarIso A e).inv =
        (lowerStarComparisonLowerStarIso A e).hom :=
    congrArg Iso.inv ((conjugateIsoEquiv (r₀.comp cX) (cY.comp s₀)).apply_symm_apply
      (lowerStarComparisonLowerStarIso A e).symm)
  rw [hE, hP, hC]
  simp

omit [Abelian A] [IsGrothendieckAbelian.{u + 1} A] in
/-- The mate of the identification of the restrictions with `ν_*`, for the adjunctions
`e^* ⊣ e_*` given by the localization restrictions, is the identification of the direct images. -/
lemma comparisonLowerStarLocalizationRestrictionIso_mate :
    mateEquiv (ProEtale.localizationRestrictionLowerStarAdjunction A e inferInstance)
      (Etale.localizationRestrictionLowerStarAdjunction A e inferInstance)
      (TwoSquare.mk _ _ _ _ (comparisonLowerStarLocalizationRestrictionIso A e).hom) =
        (lowerStarComparisonLowerStarIso A e).hom := by
  ext M : 2
  apply Sheaf.hom_ext
  refine NatTrans.ext (funext fun W ↦ ?_)
  simp only [Functor.comp_obj, mateEquiv_apply, NatTrans.comp_app, Functor.id_obj,
    Functor.rightUnitor_inv_app, Functor.whiskerLeft_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerRight_app, Functor.comp_map,
    Functor.leftUnitor_hom_app, Category.comp_id, Category.id_comp,
    ObjectProperty.FullSubcategory.comp_hom]
  dsimp [Etale.localizationRestrictionLowerStarAdjunction,
    ProEtale.localizationRestrictionLowerStarAdjunction, Adjunction.sheafPushforwardContinuous,
    comparisonLowerStarLocalizationRestrictionIso, lowerStarComparisonLowerStarIso]
  simp only [Adjunction.whiskerLeft_unit_app_app, Functor.op_obj, Adjunction.op_unit_app,
    Functor.comp_obj, Functor.id_obj, MorphismProperty.Over.mapPullbackAdj_counit_app,
    CategoryTheory.Functor.map_id, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app,
    Category.id_comp]
  change M.obj.map _ ≫ (𝟙 _ ≫ M.obj.map _ ≫ 𝟙 _) = 𝟙 _
  rw [Category.id_comp, Category.comp_id, ← Functor.map_comp, ← M.obj.map_id]
  congr 1
  apply Quiver.Hom.unop_inj
  apply MorphismProperty.Over.Hom.ext
  apply Limits.pullback.hom_ext <;>
    simp only [Functor.op_obj, Functor.id_obj, Functor.const_obj_obj, Functor.op_map,
      Quiver.Hom.unop_op, Adjunction.op_counit_app, Functor.comp_obj,
      MorphismProperty.Over.mapPullbackAdj_unit_app, unop_comp, MorphismProperty.Comma.comp_hom,
      MorphismProperty.Over.homMk_hom, Comma.comp_left, Over.homMk_left,
      MorphismProperty.Over.pullback_map_left, toProEt_map_hom, Category.assoc, limit.lift_π,
      PullbackCone.mk_pt, PullbackCone.mk_π_app, unop_id, MorphismProperty.Comma.id_hom,
      Comma.id_left, Category.id_comp]
  · exact (pullback.lift_fst_assoc _ _ _ _).trans (Category.id_comp _)
  · exact pullback.lift_snd _ _ _

/-- The unit normalization in restriction form: `ν_X^*` of the étale unit, followed by the
pullback comparison and `e^*` of `etaleLowerShriekComparisonUpperStarIso`, is the pro-étale
unit. -/
lemma comparisonUpperStar_map_unit_localizationRestriction
    (F : Sheaf X.smallEtaleTopology A) :
    ν^*(X)[A].map ((etaleLowerShriekLocalizationRestrictionAdjunction A e).unit.app F) ≫
        (comparisonUpperStarLocalizationRestrictionIso A e).hom.app
          ((Etale.etaleLowerShriek A e inferInstance).obj F) ≫
        (ProEtale.localizationRestriction A e inferInstance).map
          ((etaleLowerShriekComparisonUpperStarIso A e).hom.app F) =
      (weaklyEtaleLowerShriekLocalizationRestrictionAdjunction A e).unit.app
        (ν^*(X)[A].obj F) := by
  let cX := comparisonAdjunction A X
  let cY := comparisonAdjunction A Y
  let a := etaleLowerShriekLocalizationRestrictionAdjunction A e
  let d := weaklyEtaleLowerShriekLocalizationRestrictionAdjunction A e
  let r := Etale.localizationRestrictionLowerStarAdjunction A e inferInstance
  let s := ProEtale.localizationRestrictionLowerStarAdjunction A e inferInstance
  let α := TwoSquare.mk _ _ _ _ (comparisonUpperStarLocalizationRestrictionIso A e).hom
  let β := TwoSquare.mk _ _ _ _ (etaleLowerShriekComparisonUpperStarIso A e).inv
  let θ := TwoSquare.mk _ _ _ _ (comparisonLowerStarLocalizationRestrictionIso A e).hom
  have ha : mateEquiv cY cX α = θ := by
    apply (mateEquiv s r).injective
    rw [iterated_mateEquiv_conjugateEquiv]
    exact (comparisonUpperStarLocalizationRestrictionIso_conjugate A e).trans
      (comparisonLowerStarLocalizationRestrictionIso_mate A e).symm
  have hb : mateEquiv cY cX (mateEquiv a d β) = θ := by
    rw [iterated_mateEquiv_conjugateEquiv]
    exact congrArg Iso.hom
      ((conjugateIsoEquiv (a.comp cY) (cX.comp d)).apply_symm_apply
        (comparisonLowerStarLocalizationRestrictionIso A e))
  have h : mateEquiv a d β = α := (mateEquiv cY cX).injective (hb.trans ha.symm)
  have hu := unit_mateEquiv a d β F
  rw [h] at hu
  rw [← Category.assoc, hu, Category.assoc, ← Functor.map_comp]
  simp [β, d]

/-- **Unit normalization** for the étale extension by zero: `ν_X^*` of the unit `F ⟶ e^* e_! F`
of `Etale.etaleLowerShriekUpperStarAdjunction`, followed by the pullback comparison
`ν_X^* e^* ≅ e^* ν_Y^*` and `e^*` of `etaleLowerShriekComparisonUpperStarIso`, is the unit of
`weaklyEtaleLowerShriekAdjunction` at `ν_X^* F`. -/
lemma comparisonUpperStar_map_unit_etaleLowerShriek (F : Sheaf X.smallEtaleTopology A) :
    ν^*(X)[A].map ((Etale.etaleLowerShriekUpperStarAdjunction A e inferInstance).unit.app F) ≫
        (comparisonUpperStarUpperStarIso A e).inv.app
          ((Etale.etaleLowerShriek A e inferInstance).obj F) ≫
        (e)^*[A].map ((etaleLowerShriekComparisonUpperStarIso A e).hom.app F) =
      (weaklyEtaleLowerShriekAdjunction A e).unit.app (ν^*(X)[A].obj F) := by
  rw [← cancel_mono ((ProEtale.upperStarIsoLocalizationRestriction A e inferInstance).hom.app _),
    Category.assoc, Category.assoc,
    (ProEtale.upperStarIsoLocalizationRestriction A e inferInstance).hom.naturality]
  have h := comparisonUpperStar_map_unit_localizationRestriction A e F
  simp only [comparisonUpperStarLocalizationRestrictionIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Iso.symm_hom,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc] at h
  simpa [weaklyEtaleLowerShriekAdjunction, Etale.etaleLowerShriekUpperStarAdjunction,
    etaleLowerShriekLocalizationRestrictionAdjunction,
    weaklyEtaleLowerShriekLocalizationRestrictionAdjunction] using h

end Underived

section Derived

variable (Λ : Type (u + 1)) [CommRing Λ] {X Y : Scheme.{u}} (e : X ⟶ Y) [Etale e]

/-- **Derived unit normalization** for the étale extension by zero, for the levelwise derived
adjunctions `D(e_!) ⊣ D(e^*)` on the unbounded derived categories: the derived isomorphism induced
by `etaleLowerShriekComparisonUpperStarIso` is the mate of the one induced by the pullback
comparison. -/
lemma comparisonUpperStar_mapDerivedCategory_unit_etaleLowerShriek
    (K : DerivedCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))) :
    (weaklyEtaleLowerShriekAdjunction (ModuleCat.{u + 1} Λ)
        e).mapDerivedCategoryAdjunction.unit.app
        (D(ν^*(X)[ModuleCat.{u + 1} Λ]).obj K) ≫
      D((e)^*[ModuleCat.{u + 1} Λ]).map ((Functor.mapDerivedCategorySquareIso
        (etaleLowerShriekComparisonUpperStarIso (ModuleCat.{u + 1} Λ) e).symm).hom.app K) =
    D(ν^*(X)[ModuleCat.{u + 1} Λ]).map ((Etale.etaleLowerShriekUpperStarAdjunction
        (ModuleCat.{u + 1} Λ) e inferInstance).mapDerivedCategoryAdjunction.unit.app K) ≫
      (Functor.mapDerivedCategorySquareIso
        (comparisonUpperStarUpperStarIso (ModuleCat.{u + 1} Λ) e).symm).hom.app
        (D(Etale.etaleLowerShriek (ModuleCat.{u + 1} Λ) e inferInstance).obj K) :=
  Adjunction.mapDerivedCategoryAdjunction_mate _ _ _ _ (fun F ↦ by
    rw [← comparisonUpperStar_map_unit_etaleLowerShriek]
    simp) K

end Derived

end AlgebraicGeometry.ProEtale
