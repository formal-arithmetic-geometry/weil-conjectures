/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.RegularQuotientScalarRightAdjoint
import WeilConjectures.CategoryTheory.Adjunction.MateSymmCounit

/-! # The counit of the reverse regular-quotient adjunction

The counit of the reverse adjunction `Res ⋙ [-1] ⊣ Ext` along the regular quotient
`A → A/π^(n+1)` is the shifted Koszul boundary `Res (Ext K) ⟶ K[1]`
(`regularQuotientReverseAdjunction_counit_app`).

## Main definitions

* `regularQuotientBoundary`: the Koszul boundary `Res (Ext K) ⟶ K[1]`, i.e. the boundary of the
  triangle `K → K → K/π^(n+1) → K[1]`, written with the project's derived extension.

## References

* [Stacks, Tag 0A70], [Stacks, Tag 0A71]
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace WeilConjectures.ExceptionalIntegralScalar
open ConstructibleExceptionalCoefficients

attribute [-instance] PrincipalKoszulStrictReplacement.siteSmall
  PrincipalKoszulStrictReplacement.abSheafify PrincipalKoszulStrictReplacement.abLocallyBijective
  integralCoefficientAbSheafify integralCoefficientAbLocallyBijective
  scalarReductionSourceDerived scalarReductionTargetDerived
  GrothendieckTopology.hasSheafify_of_essentiallySmall
attribute [local instance] HasDerivedCategory.standard
attribute [local irreducible] HasDerivedCategory.standard

private local instance (T : Scheme.{u}) : EssentiallySmall.{u + 1} T.ProEt :=
  essentiallySmallSelf.{0, u, u + 1} _
private local instance (T : Scheme.{u}) :
    HasSheafify (Scheme.ProEt.topology T) AddCommGrpCat.{u + 1} :=
  integralCoefficientAbSheafify.{u, u} T
private local instance (T : Scheme.{u}) :
    (Scheme.ProEt.topology T).WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
  integralCoefficientAbLocallyBijective.{u, u} T
attribute [local instance] scalarReductionRestrictionLimits scalarReductionRestrictionColimits

variable (l : ℕ) [Fact l.Prime] (E : FieldStage.{u} l) (n : ℕ) (T : Scheme.{u})

/-- The Koszul boundary `Res (Ext K) ⟶ K[1]` of the regular quotient `A → A/π^(n+1)`: the
normalized cone boundary, transported to the project's derived extension `pbcDerivedExtend`. -/
def regularQuotientBoundary :
    pbcDerivedExtend.{u} ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T) ⋙
        scalarReductionDerivedRestriction.{u, u} l E.carrier T n ⟶
      shiftFunctor (DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)) (1 : ℤ) :=
  Functor.whiskerRight (reductionCochainModelIso l E.carrier T n ≪≫
      (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv
      (scalarReductionDerivedRestriction.{u, u} l E.carrier T n) ≫
    Functor.whiskerLeft (reductionCochainModel l E.carrier T n).T
      (reductionAugmentationRestrictionIso l E.carrier T n).inv ≫
    (reductionAugmentation l E.carrier T n).boundary

/-- The counit of the reverse regular-quotient adjunction is the shifted Koszul boundary. -/
theorem regularQuotientReverseAdjunction_counit_app
    (M : DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)) :
    (regularQuotientReverseAdjunction l E n T).counit.app M =
      ((regularQuotientBoundary l E n T).app M)⟦(-1 : ℤ)⟧' ≫
        (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).hom.app M := by
  have hθ (X : DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)) :
      (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
          ((reductionCoinductionTrace l E.carrier T n).app X) ≫
        (scalarReductionDerivedCoinductionAdjunction l E.carrier T n).counit.app X =
      (reductionAugmentationRestrictionIso l E.carrier T n).inv.app _ ≫
        (reductionAugmentation l E.carrier T n).traceCounit.app X := by
    have h := (reductionAugmentationCoinductionAdjunction l E.carrier T n).homEquiv_counit
      (g := (reductionCoinductionTrace l E.carrier T n).app X)
    have hc : (reductionAugmentationCoinductionAdjunction l E.carrier T n).counit.app X =
        (reductionAugmentationRestrictionIso l E.carrier T n).hom.app _ ≫
          (scalarReductionDerivedCoinductionAdjunction l E.carrier T n).counit.app X := by
      have h' := Adjunction.homEquiv_ofNatIsoLeft_symm_apply
        (scalarReductionDerivedCoinductionAdjunction l E.carrier T n)
        (reductionAugmentationRestrictionIso l E.carrier T n).symm (Y := X) (𝟙 _)
      rw [Adjunction.homEquiv_symm_id, Adjunction.homEquiv_symm_id] at h'
      exact h'
    have ht : ((reductionAugmentationCoinductionAdjunction l E.carrier T n).homEquiv _ _).symm
        ((reductionCoinductionTrace l E.carrier T n).app X) =
          (reductionAugmentation l E.carrier T n).traceCounit.app X :=
      ((reductionAugmentationCoinductionAdjunction l E.carrier T n).homEquiv _ _).symm_apply_apply _
    rw [h, hc] at ht
    rw [← ht, ← Category.assoc, ← (reductionAugmentationRestrictionIso l E.carrier T n).inv.naturality,
      Category.assoc, Iso.inv_hom_id_app_assoc]
  have key : (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
        ((reductionCochainModel l E.carrier T n).T.map
          ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).inv.app M)) ≫
      (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
        ((reductionCoinductionTrace l E.carrier T n).app (M⟦(1 : ℤ)⟧)) ≫
      (scalarReductionDerivedCoinductionAdjunction l E.carrier T n).counit.app (M⟦(1 : ℤ)⟧) =
      (reductionAugmentationRestrictionIso l E.carrier T n).inv.app _ ≫
        (reductionAugmentation l E.carrier T n).boundary.app M := by
    rw [hθ]
    simp only [SheafOfModules.RegularQuotientCone.Augmentation.traceCounit, NatTrans.comp_app,
      Functor.associator_hom_app, Functor.whiskerLeft_app, Category.id_comp]
    have h₁ := (reductionAugmentationRestrictionIso l E.carrier T n).inv.naturality
      ((reductionCochainModel l E.carrier T n).T.map
        ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).inv.app M))
    have h₂ := (reductionAugmentation l E.carrier T n).boundary.naturality
      ((shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).inv.app M)
    have h₃ := shift_shiftFunctorCompIsoId_inv_app
      (C := DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)) (1 : ℤ) (-1) (by omega) M
    dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
    erw [reassoc_of% h₁, reassoc_of% h₂, h₃, Iso.inv_hom_id_app, Category.comp_id]
  refine (Adjunction.ofNatIsoRight_counit_app _ _ M).trans ?_
  simp only [Adjunction.comp_counit_app, Equivalence.toAdjunction_counit,
    regularQuotientCoinductionShiftIso, Iso.trans_inv, Iso.symm_inv, NatTrans.comp_app,
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv, Functor.associator_inv_app,
    Functor.leftUnitor_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, asIso_hom,
    Functor.comp_map, Category.id_comp, Functor.map_comp, Category.assoc]
  simp only [regularQuotientBoundary, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.trans_inv, Iso.symm_inv]
  rw [← key]
  simp only [Functor.map_comp, Category.assoc, Functor.associator_hom_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

end WeilConjectures.ExceptionalIntegralScalar
