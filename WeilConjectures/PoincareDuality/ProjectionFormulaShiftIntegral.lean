/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.PoincareDuality.ProjectionFormulaShift
public import WeilConjectures.PoincareDuality.ProjectionFormula
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.IntegralShift

/-!
# The integral exceptional projection morphism commutes with the shifts

The exceptional projection morphism `PF^!_{f,K,B} : Rf_! K ⊗ᴸ B ⟶ Rf_! (K ⊗ᴸ Lf^* B)` on bounded
constructible `𝒪_E`-complexes commutes with the shifts in `B`
(`commShift_boundedConstructibleExceptionalProjectionOfCompactificationNatTrans`):
through the fully faithful inclusions it is the exceptional projection morphism of the ambient
derived categories, which does
(`ProEtale.CondensedRing.commShift_exceptionalProjectionMorphismOfCompactificationNatTrans`).
This is the `𝒪_E`-analogue of
`WeilConjectures.PoincareDuality.ProjectionFormulaShiftBoundedConstructible`.
-/

@[expose] public section

universe u

open CategoryTheory MonoidalCategory

open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj

open Scheme

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]
  [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

variable {X Y : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {f : X ⟶ Y}

/-- The exceptional projection morphism `PF^!_{c,K,-}` of a compactification `c` of `f` on
bounded constructible `𝒪_E`-complexes, as a natural transformation
`Rf_!^c K ⊗ᴸ - ⟶ Rf_!^c (K ⊗ᴸ Lf^* -)`. -/
@[simps]
noncomputable def boundedConstructibleExceptionalProjectionOfCompactificationNatTrans
    (c : Compactification f.left) (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    (curriedTensor _).obj ((boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K) ⟶
      (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f ⋙
          (curriedTensor _).obj K) ⋙
        boundedConstructibleLowerShriekOfCompactification ℓ E c where
  app B := ObjectProperty.homMk
    (X := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K ⊗ B)
    (Y := (boundedConstructibleLowerShriekOfCompactification ℓ E c).obj
      (K ⊗ (boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f).obj B))
    (exceptionalProjectionMorphismOfCompactification (Profinite.padicIntegersRingObj ℓ E) c K.obj
      B.obj)
  naturality _ _ h :=
    boundedConstructibleExceptionalProjectionMorphismOfCompactification_natural_right ℓ E f c K h

set_option synthInstance.maxSize 4096 in
-- the instance problems for the composite functors are large
/-- The exceptional projection morphism of a compactification on bounded constructible
`𝒪_E`-complexes commutes with the shifts in its second variable. -/
instance commShift_boundedConstructibleExceptionalProjectionOfCompactificationNatTrans
    (c : Compactification f.left) (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) :
    NatTrans.CommShift
      (boundedConstructibleExceptionalProjectionOfCompactificationNatTrans ℓ E c K) ℤ := by
  let := commShiftTensorLeftFamily (Profinite.padicIntegersRingObj ℓ E) X.left
  let := commShiftTensorLeftFamily (Profinite.padicIntegersRingObj ℓ E) Y.left
  let := commShiftTensorRightFamily (Profinite.padicIntegersRingObj ℓ E) X.left
  let := commShiftTensorRightFamily (Profinite.padicIntegersRingObj ℓ E) Y.left
  have : (boundedConstructible
      (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y.left)).ι.Faithful :=
    ObjectProperty.faithful_ι _
  let e₂ : ((boundedConstructibleUpperStar (Profinite.padicIntegersRingObj ℓ E) ℓ f ⋙
      (curriedTensor _).obj K) ⋙ boundedConstructibleLowerShriekOfCompactification ℓ E c) ⋙
        (boundedConstructible
          (condensedRingObj (Profinite.padicIntegersRingObj ℓ E) Y.left)).ι ≅
      (boundedConstructible _).ι ⋙ ((L((f.left)^*⟦Profinite.padicIntegersRingObj ℓ E⟧) ⋙
          (curriedTensor _).obj K.obj) ⋙ Rf_!(c)⟦Profinite.padicIntegersRingObj ℓ E⟧) :=
    Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (boundedConstructibleLowerShriekOfCompactificationCompatibility
        ℓ E c) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (ObjectProperty.tensorLeftCompιIso _ K) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (boundedConstructibleUpperStarCompatibility
            (Profinite.padicIntegersRingObj ℓ E) ℓ f) _ ≪≫
        Functor.associator _ _ _) _ ≪≫
      Functor.associator _ _ _
  have : NatTrans.CommShift e₂.hom ℤ := by
    dsimp only [e₂, Iso.trans_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
      Iso.symm_hom]
    infer_instance
  refine NatTrans.CommShift.of_whiskerRight_eq _ (boundedConstructible _).ι
    (ObjectProperty.tensorLeftCompιIso _
      ((boundedConstructibleLowerShriekOfCompactification ℓ E c).obj K)) e₂
    (Functor.whiskerLeft (boundedConstructible _).ι
      (exceptionalProjectionMorphismOfCompactificationNatTrans
        (Profinite.padicIntegersRingObj ℓ E) c K.obj)) ?_
  refine NatTrans.ext (funext fun B ↦ ?_)
  simp only [Functor.comp_obj, curriedTensor_obj_obj, ObjectProperty.ι_obj,
    ObjectProperty.tensorObj_obj, Functor.whiskerRight_app,
    boundedConstructibleExceptionalProjectionOfCompactificationNatTrans_app,
    ObjectProperty.ι_map, ObjectProperty.homMk_hom, ObjectProperty.tensorLeftCompιIso,
    ObjectProperty.tensorLeftIsoLift, ObjectProperty.liftFullSubcategoryCompιIso, Iso.trans_refl,
    Functor.isoWhiskerRight_hom, Iso.symm_hom,
    boundedConstructibleLowerShriekOfCompactificationCompatibility, Compactification.overObj_left,
    boundedConstructibleLowerStarOfIsProper_eq, Compactification.overG_left,
    boundedConstructibleLowerStarOfIsProperCompatibility, Compactification.overI_left,
    boundedConstructibleOpenImmersionLowerShriekCompatibility, Functor.isoWhiskerLeft_trans,
    Functor.isoWhiskerLeft_twice, Iso.trans_assoc, boundedConstructibleUpperStarCompatibility,
    Functor.isoWhiskerRight_trans, Functor.isoWhiskerRight_twice, Iso.trans_inv,
    Functor.isoWhiskerRight_inv, Iso.symm_inv, Category.assoc, Functor.isoWhiskerLeft_inv,
    NatTrans.comp_app, NatIso.ofComponents_inv_app, Iso.refl_inv,
    ObjectProperty.FullSubcategory.id_hom, Functor.whiskerLeft_app,
    exceptionalProjectionMorphismOfCompactificationNatTrans_app, Functor.associator_inv_app,
    Functor.comp_map, CategoryTheory.Functor.map_id, Functor.associator_hom_app,
    boundedConstructibleUpperStar_obj_obj, ObjectProperty.liftCompιIso_inv_app,
    curriedTensor_obj_map, whiskerLeft_id, NatIso.ofComponents_hom_app, Iso.refl_hom,
    Category.comp_id, Category.id_comp, e₂]
  erw [Category.id_comp, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
    Category.comp_id]

/-- The exceptional projection morphism of the canonical compactification of `f` on bounded
constructible `𝒪_E`-complexes is an isomorphism at every object. -/
instance isIso_boundedConstructibleExceptionalProjectionOfCompactificationNatTrans_app
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧)
    (B : Dᵇc(Y.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (f : X ⟶ Y) :
    IsIso ((boundedConstructibleExceptionalProjectionOfCompactificationNatTrans ℓ E
      (compactificationOverField f) K).app B) :=
  isIso_boundedConstructibleExceptionalProjectionMorphism ℓ E f K B

/-- The exceptional projection morphism of the canonical compactification of `f` on bounded
constructible `𝒪_E`-complexes is a natural isomorphism. -/
instance isIso_boundedConstructibleExceptionalProjectionOfCompactificationNatTrans
    (K : Dᵇc(X.left)⟦Profinite.padicIntegersRingObj ℓ E⟧) (f : X ⟶ Y) :
    IsIso (boundedConstructibleExceptionalProjectionOfCompactificationNatTrans ℓ E
      (compactificationOverField f) K) :=
  NatIso.isIso_of_isIso_app _

end AlgebraicGeometry.ProEtale.CondensedRing.PadicIntegersRingObj
