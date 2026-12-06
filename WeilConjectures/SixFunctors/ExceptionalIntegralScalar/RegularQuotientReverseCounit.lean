/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.RegularQuotientScalarRightAdjoint
import WeilConjectures.CategoryTheory.Adjunction.MateSymmCounit
public import WeilConjectures.Algebra.Homology.RegularQuotientCone.Augmentation.RegularQuotientConeBoundaryShortExact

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
    pbcDerivedExtend.{u}
        ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T) ⋙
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
    rw [← ht, ← Category.assoc,
      ← (reductionAugmentationRestrictionIso l E.carrier T n).inv.naturality,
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
    Functor.isoWhiskerLeft_inv, Functor.isoWhiskerRight_inv,
    Functor.leftUnitor_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app, asIso_hom,
    Functor.comp_map, Category.id_comp, Functor.map_comp, Category.assoc]
  simp only [regularQuotientBoundary, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.trans_inv, Iso.symm_inv]
  rw [← key]
  simp only [Functor.map_comp, Category.assoc, Functor.associator_hom_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

set_option maxHeartbeats 1000000 in
-- The defeq checks between the presentations of the module categories are expensive.
open SheafOfModules.RegularQuotientCone CochainComplex.mappingCone in
/-- The Koszul boundary on a short exact sequence `0 ⟶ A ⟶ X ⟶ X ⟶ 0` of multiplication by
`π^(n+1)` with `A[1]` restricted from `N`: it is minus the transpose of the cone projection. -/
theorem regularQuotientBoundary_app_Q_of_shortExact
    {A X : CochainComplex (scalarReductionSource.{u, u} l E.carrier T) ℤ} (ε : A ⟶ X)
    (hε : ε ≫ (complexScalar (completedIntegralCommRingSheafUnrestricted l E.carrier T)
      (reductionScalarSection l E.carrier T n)).app X = 0)
    (hS : (ShortComplex.mk ε
      ((complexScalar (completedIntegralCommRingSheafUnrestricted l E.carrier T)
        (reductionScalarSection l E.carrier T n)).app X) hε).ShortExact)
    {N : CochainComplex (scalarReductionTarget.{u, u} l E.carrier T n) ℤ}
    (e : A⟦(1 : ℤ)⟧ ≅
      ((scalarReductionRestriction.{u, u} l E.carrier T n).mapHomologicalComplex (.up ℤ)).obj N) :
    haveI : QuasiIso (descShortComplex (ShortComplex.mk ε
        ((complexScalar (completedIntegralCommRingSheafUnrestricted l E.carrier T)
          (reductionScalarSection l E.carrier T n)).app X) hε)) :=
      quasiIso_descShortComplex hS
    (regularQuotientBoundary l E n T).app (DerivedCategory.Q.obj X) =
      -((scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
          ((pbcDerivedExtend.{u}
            ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T)).map
            (inv (DerivedCategory.Q.map (descShortComplex (ShortComplex.mk ε
              ((complexScalar (completedIntegralCommRingSheafUnrestricted l E.carrier T)
                (reductionScalarSection l E.carrier T n)).app X) hε))))) ≫
        (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
          (((pbcDerivedScalarAdjunction
            ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T)).homEquiv
              _ _).symm (DerivedCategory.Q.map ((triangle ε).mor₃ ≫ e.hom) ≫
                (scalarReductionRestriction.{u, u} l E.carrier T
                  n).mapDerivedCategoryFactors.inv.app N)) ≫
        (scalarReductionRestriction.{u, u} l E.carrier T n).mapDerivedCategoryFactors.hom.app N ≫
        DerivedCategory.Q.map (e.inv ≫ ε⟦(1 : ℤ)⟧') ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app X) := by
  have := quasiIso_descShortComplex hS
  have hb := (reductionAugmentation l E.carrier T n).boundary_app_Q_of_shortExact
    (reductionScalar_zero l E.carrier T n) ε hε hS e
  let b := reductionAugmentation l E.carrier T n
  let ri := reductionAugmentationRestrictionIso l E.carrier T n
  let ER := pbcDerivedScalarAdjunction
    ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T)
  let rf := (scalarReductionRestriction.{u, u} l E.carrier T n).mapDerivedCategoryFactors
  have hri (K : CochainComplex (scalarReductionTarget.{u, u} l E.carrier T n) ℤ) :
      ri.hom.app (DerivedCategory.Q.obj K) = b.restriction_factor.hom.app K ≫ rf.inv.app K := by
    simp [ri, b, rf, reductionAugmentationRestrictionIso, Localization.liftNatIso,
      Localization.liftNatTrans_app]
  have UC (Y : DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)) :
      ER.unit.app Y ≫ (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
        ((reductionCochainModelIso l E.carrier T n ≪≫
          (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.app Y) =
        b.adjunction.unit.app Y ≫ ri.hom.app _ := by
    have h₁ := Adjunction.unit_leftAdjointUniq_hom_app ER
      (derivedScalarExtensionRestrictionAdjunction l E.carrier T n).choose Y
    have h₂ := Adjunction.unit_leftAdjointUniq_hom_app (b.adjunction.ofNatIsoRight ri)
      (derivedScalarExtensionRestrictionAdjunction l E.carrier T n).choose Y
    have h₃ := Adjunction.ofNatIsoRight_unit_app b.adjunction ri Y
    have e : (reductionCochainModelIso l E.carrier T n ≪≫
        (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.app Y =
        (PurCompactSupport.finiteReductionIso l E.carrier T n).hom.app Y ≫
          (reductionCochainModelIso l E.carrier T n).inv.app Y := rfl
    rw [e, Functor.map_comp, ← Category.assoc]
    erw [h₁, ← h₂, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
      CategoryTheory.Functor.map_id, Category.comp_id, h₃]
  have hri' : ri.inv.app (DerivedCategory.Q.obj N) ≫ b.restriction_factor.hom.app N =
      rf.hom.app N := by
    rw [← cancel_epi (ri.hom.app (DerivedCategory.Q.obj N)), Iso.hom_inv_id_app_assoc, hri,
      Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
  let σ0 := (b.adjunction.homEquiv _ _).symm (DerivedCategory.Q.map
    ((triangle ε).mor₃ ≫ e.hom) ≫ b.restriction_factor.inv.app N)
  have hσ : (reductionCochainModelIso l E.carrier T n ≪≫
      (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.app _ ≫ σ0 =
      (ER.homEquiv _ _).symm
        (DerivedCategory.Q.map ((triangle ε).mor₃ ≫ e.hom) ≫ rf.inv.app N) := by
    apply (ER.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
    erw [UC]
    rw [Category.assoc]
    have hn := ri.hom.naturality σ0
    erw [← hn, ← Category.assoc]
    have hu : b.adjunction.unit.app _ ≫ b.V.map σ0 =
        DerivedCategory.Q.map ((triangle ε).mor₃ ≫ e.hom) ≫ b.restriction_factor.inv.app N := by
      exact (b.adjunction.homEquiv_unit (f := σ0)).symm.trans
        ((b.adjunction.homEquiv _ _).apply_symm_apply _)
    erw [hu, Category.assoc, hri, Iso.inv_hom_id_app_assoc]
  erw [← hσ]
  simp only [regularQuotientBoundary, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  erw [hb]
  simp only [Preadditive.comp_neg, Category.assoc,
    Functor.map_comp (scalarReductionDerivedRestriction.{u, u} l E.carrier T n)]
  congr 1
  have n₁ := (reductionCochainModelIso l E.carrier T n ≪≫
    (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.naturality
      (inv (DerivedCategory.Q.map (descShortComplex (ShortComplex.mk ε
        ((complexScalar (completedIntegralCommRingSheafUnrestricted l E.carrier T)
          (reductionScalarSection l E.carrier T n)).app X) hε))))
  have n₂ := ri.inv.naturality ((reductionCochainModel l E.carrier T n).T.map
      (inv (DerivedCategory.Q.map (descShortComplex (ShortComplex.mk ε
        ((complexScalar (completedIntegralCommRingSheafUnrestricted l E.carrier T)
          (reductionScalarSection l E.carrier T n)).app X) hε)))))
  have n₃ := ri.inv.naturality σ0
  erw [← reassoc_of% n₂, ← Functor.map_comp_assoc, ← n₁, Functor.map_comp_assoc,
    ← reassoc_of% n₃, reassoc_of% hri']
  rfl

end WeilConjectures.ExceptionalIntegralScalar
