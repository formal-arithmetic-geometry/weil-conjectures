/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralReconstruction.ExceptionalIntegralInverseLevelNat
import all WeilConjectures.SmoothPurity.Exceptional.ExceptionalProEtaleRealization
import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate

/-!
# Representatives of the pro-étale level realization of sequence pullback

The natural transformation `derivedInverseLevelNat` is computed on cochain representatives and
compared with the cochain normalization of `pullbackTensorDerivedEvaluation`
(`derivedInverseLevelNat_eq`). This file contains the general lemmas computing derived functors
on representatives and the notations for the representatives of the constituents.

## Implementation details

Each constituent isomorphism is computed on the image of a cochain complex through its
factorization through `DerivedCategory.Q`. The chases are done through abstract lemmas whose
hypotheses are the library equations, so that the unifier, rather than rewriting, identifies the
various presentations of the same objects.

The representatives are notations rather than definitions: the value of a definition has its
nested proofs abstracted into auxiliary theorems while its type keeps them, and the kernel then
compares the two at every use. The constituents are computed in
`ExceptionalIntegralInverseLevelCoordinates`, `ExceptionalIntegralInverseLevelBridge` and
`ExceptionalIntegralInverseLevelPullback`, and assembled in `ExceptionalIntegralInverseLevelChase`.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [local semireducible] AlgebraicGeometry.exceptionalProSystemDerived
  AlgebraicGeometry.exceptionalProLevelDerived AlgebraicGeometry.strictEtaleLevelDerived

universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Opposite

namespace CategoryTheory.Equivalence

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]

/-- The counit of `e.mapDerivedCategory` on the image of a cochain complex. -/
theorem mapDerivedCategory_counitIso_hom_app_Q (e : C ≌ D) [e.functor.Additive]
    [e.inverse.Additive] (K : CochainComplex D ℤ) :
    e.mapDerivedCategory.counitIso.hom.app (DerivedCategory.Q.obj K) =
      e.functor.mapDerivedCategory.map (e.inverse.mapDerivedCategoryFactors.hom.app K) ≫
        e.functor.mapDerivedCategoryFactors.hom.app ((e.inverse.mapHomologicalComplex _).obj K) ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.counit (.up ℤ)).app K) := by
  simp only [mapDerivedCategory, Equivalence.mk, Iso.trans_hom, NatTrans.comp_app,
    Functor.mapDerivedCategoryCompIso_hom_app_Q_obj, Category.assoc]
  rw [Functor.mapHomologicalComplexCompIso_refl_hom_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [Functor.mapDerivedCategoryIdIso_hom_app,
    Functor.mapDerivedCategoryNatIso_fac_assoc, Iso.inv_hom_id_app_assoc, ← Functor.map_comp]
  congr 3
  ext i
  simp

/-- The inverse counit of `e.mapDerivedCategory`, through representatives. -/
theorem mapDerivedCategory_counitIso_inv_app_rep (e : C ≌ D) [e.functor.Additive]
    [e.inverse.Additive] {O : DerivedCategory D} {K : CochainComplex D ℤ}
    (c : O ⟶ DerivedCategory.Q.obj K) :
    e.mapDerivedCategory.counitIso.inv.app O ≫
      e.functor.mapDerivedCategory.map (e.inverse.mapDerivedCategory.map c ≫
        e.inverse.mapDerivedCategoryFactors.hom.app K) ≫
      e.functor.mapDerivedCategoryFactors.hom.app ((e.inverse.mapHomologicalComplex _).obj K) =
      c ≫ DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.counitInv (.up ℤ)).app K) := by
  have hn := e.mapDerivedCategory.counitIso.inv.naturality c
  dsimp only [Functor.comp_map, Functor.id_map] at hn
  rw [Functor.map_comp, Category.assoc]
  erw [← reassoc_of% hn]
  congr 1
  rw [← cancel_epi (e.mapDerivedCategory.counitIso.hom.app (DerivedCategory.Q.obj K)),
    Iso.hom_inv_id_app_assoc, mapDerivedCategory_counitIso_hom_app_Q, Category.assoc,
    Category.assoc, ← DerivedCategory.Q.map_comp, ← NatTrans.comp_app,
    ← NatTrans.mapHomologicalComplex_comp]
  simp only [Iso.hom_inv_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

end CategoryTheory.Equivalence

namespace CategoryTheory.Functor

/-- The composite of a composition isomorphism with the inverse of the identity one. -/
theorem Q_map_mapHomologicalComplexCompIso {C₁ C₂ C₃ : Type*} [Category C₁]
    [Category C₂] [Category C₃] [Abelian C₁] [Abelian C₂] [Abelian C₃] [HasDerivedCategory C₃]
    {C₂' : Type*} [Category C₂'] [Abelian C₂'] {F : C₁ ⥤ C₂} {G : C₂ ⥤ C₃}
    {F' : C₁ ⥤ C₂'} {G' : C₂' ⥤ C₃} [F.Additive] [G.Additive] [F'.Additive] [G'.Additive]
    (e : F ⋙ G ≅ F' ⋙ G') (K : CochainComplex C₁ ℤ) :
    DerivedCategory.Q.map ((mapHomologicalComplexCompIso e (.up ℤ)).hom.app K ≫
      (mapHomologicalComplexCompIso (Iso.refl (F' ⋙ G')) (.up ℤ)).inv.app K) =
    DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex e.hom (.up ℤ)).app K) := by
  have h : (mapHomologicalComplexCompIso (Iso.refl (F' ⋙ G')) (.up ℤ)).inv.app K = 𝟙 _ := by
    ext n
    simp
  rw [h, Category.comp_id]
  rfl

end CategoryTheory.Functor

namespace WeilConjectures.ExceptionalIntegralReconstruction

set_option hygiene false in
/-- The representative of the evaluation of sequence pullback. -/
scoped notation "canEvT" => ((coefficientSequenceDerivedEvaluation l E T n).map
      ((pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.hom.app X) ≫
    (coefficientSequenceEvaluation l E T n).mapDerivedCategoryFactors.hom.app _ :
    (coefficientSequenceDerivedEvaluation l E T n).obj ((pull l E g).obj
      (DerivedCategory.Q.obj X)) ⟶
      DerivedCategory.Q.obj (((coefficientSequenceEvaluation l E T n).mapHomologicalComplex
        (.up ℤ)).obj (((pullbackTensorSequenceInverse l E g).mapHomologicalComplex
          (.up ℤ)).obj X)))

set_option hygiene false in
/-- The representative of the fixed realization of the evaluation of sequence pullback. -/
scoped notation "canFixT" =>
  (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
      canEvT ≫
    (sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapDerivedCategoryFactors.hom.app _

set_option hygiene false in
/-- The representative of `ι ι⁻¹` of the evaluation of sequence pullback. -/
scoped notation "canIotaT" =>
  (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
      canFixT ≫
    (sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).functor.mapDerivedCategoryFactors.hom.app _

set_option hygiene false in
/-- The representative of the coordinate realization of sequence pullback. -/
scoped notation "canCoordT" =>
  (integralExceptionalProRealization l E T n).mapDerivedCategory.map ((PT.evaluation n).map
      ((integralExceptionalCoordinates l E T).mapDerivedCategory.map
        ((pullbackTensorSequenceInverse l E g).mapDerivedCategoryFactors.hom.app X) ≫
      (integralExceptionalCoordinates l E T).mapDerivedCategoryFactors.hom.app _) ≫
      (PT.evaluationFactors n).hom.app _) ≫
    (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app _

set_option hygiene false in
/-- The representative of the inverse image of the coordinates of a complex. -/
scoped notation "canInvT" =>
  (integralExceptionalProRealization l E T n).mapDerivedCategory.map ((PT.evaluation n).map
      (PD.system.inverse.map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
      PD.system.inverseFactors.hom.app _) ≫
      (PT.evaluationFactors n).hom.app _) ≫
    (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app _

set_option hygiene false in
/-- The representative of the level evaluation of the coordinates of a complex. -/
scoped notation "canLevT" =>
  (integralExceptionalProRealization l E T n).mapDerivedCategory.map
      ((PD.level n).inverse.map ((PS.evaluation n).map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
        (PS.evaluationFactors n).hom.app _) ≫
      (PD.level n).inverseFactors.hom.app _) ≫
    (integralExceptionalProRealization l E T n).mapDerivedCategoryFactors.hom.app _

set_option hygiene false in
/-- The representative of the pullback of the realized evaluation of the coordinates. -/
scoped notation "canUpS" =>
  (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
      ((integralExceptionalProRealization l E S n).mapDerivedCategory.map ((PS.evaluation n).map
        ((integralExceptionalCoordinates l E S).mapDerivedCategoryFactors.hom.app X) ≫
        (PS.evaluationFactors n).hom.app _) ≫
      (integralExceptionalProRealization l E S n).mapDerivedCategoryFactors.hom.app _) ≫
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E
        (n + 1)))) g).mapDerivedCategoryFactors.hom.app
        _

set_option hygiene false in
/-- The representative of the pullback of the fixed realization of the evaluation. -/
scoped notation "canUpFixS" =>
  (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E (n + 1)))) g).mapDerivedCategory.map
      ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
        ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app X) ≫
      (sfIntrinsicModuleEquivalence S
        (Padic.coefficientExtensionRing l E (n + 1))).inverse.mapDerivedCategoryFactors.hom.app _) ≫
    (ProEtale.upperStar (ModuleCat.{u + 1}
      (ULift.{u + 1} (Padic.coefficientExtensionRing l E
        (n + 1)))) g).mapDerivedCategoryFactors.hom.app
        _

set_option hygiene false in
/-- The representative of `ι_T` applied to the pullback of the fixed realization. -/
scoped notation "canIotaUp" =>
  (sfIntrinsicDerivedEquivalence T (Padic.coefficientExtensionRing l E (n + 1))).functor.map
      canUpFixS ≫
    (sfIntrinsicModuleEquivalence T
      (Padic.coefficientExtensionRing l E (n + 1))).functor.mapDerivedCategoryFactors.hom.app _

set_option hygiene false in
/-- The representative of the intrinsic pullback of `ι_S ι_S⁻¹` of the evaluation. -/
scoped notation "canPullIota" =>
  (sfIntrinsicPullback (Padic.coefficientExtensionRing l E (n + 1)) g).mapDerivedCategory.map
      ((sfIntrinsicModuleEquivalence S
        (Padic.coefficientExtensionRing l E (n + 1))).functor.mapDerivedCategory.map
        ((sfIntrinsicDerivedEquivalence S (Padic.coefficientExtensionRing l E (n + 1))).inverse.map
          ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app X) ≫
        (sfIntrinsicModuleEquivalence S
          (Padic.coefficientExtensionRing l E
            (n + 1))).inverse.mapDerivedCategoryFactors.hom.app _) ≫
      (sfIntrinsicModuleEquivalence S
        (Padic.coefficientExtensionRing l E (n + 1))).functor.mapDerivedCategoryFactors.hom.app _) ≫
    (sfIntrinsicPullback (Padic.coefficientExtensionRing l E
      (n + 1)) g).mapDerivedCategoryFactors.hom.app
      _

set_option hygiene false in
/-- The representative of the intrinsic pullback of the evaluation. -/
scoped notation "canEnd" =>
  (sfIntrinsicPullback (Padic.coefficientExtensionRing l E (n + 1)) g).mapDerivedCategory.map
      ((coefficientSequenceEvaluation l E S n).mapDerivedCategoryFactors.hom.app X) ≫
    (sfIntrinsicPullback (Padic.coefficientExtensionRing l E
      (n + 1)) g).mapDerivedCategoryFactors.hom.app
      _

end WeilConjectures.ExceptionalIntegralReconstruction
