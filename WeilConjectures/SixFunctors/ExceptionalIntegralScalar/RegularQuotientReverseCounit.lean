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

/-- On a complex, the restriction realization isomorphism is the restriction factor of the
augmentation followed by the factorization of derived restriction. -/
private theorem reductionAugmentationRestrictionIso_hom_app_Q
    (K : CochainComplex (scalarReductionTarget.{u, u} l E.carrier T n) ℤ) :
    (reductionAugmentationRestrictionIso l E.carrier T n).hom.app (DerivedCategory.Q.obj K) =
      (reductionAugmentation l E.carrier T n).restriction_factor.hom.app K ≫
        (scalarReductionRestriction.{u, u} l E.carrier T n).mapDerivedCategoryFactors.inv.app
          K := by
  simp [reductionAugmentationRestrictionIso, Localization.liftNatIso,
    Localization.liftNatTrans_app]

/-- The inverse form of `reductionAugmentationRestrictionIso_hom_app_Q`. -/
private theorem reductionAugmentationRestrictionIso_inv_app_Q_comp
    (K : CochainComplex (scalarReductionTarget.{u, u} l E.carrier T n) ℤ) :
    (reductionAugmentationRestrictionIso l E.carrier T n).inv.app (DerivedCategory.Q.obj K) ≫
        (reductionAugmentation l E.carrier T n).restriction_factor.hom.app K =
      (scalarReductionRestriction.{u, u} l E.carrier T n).mapDerivedCategoryFactors.hom.app K := by
  rw [← cancel_epi ((reductionAugmentationRestrictionIso l E.carrier T n).hom.app
      (DerivedCategory.Q.obj K)), Iso.hom_inv_id_app_assoc,
    reductionAugmentationRestrictionIso_hom_app_Q, Category.assoc, Iso.inv_hom_id_app,
    Category.comp_id]

/-- The units of the derived scalar adjunction and of the augmentation's adjunction agree. -/
private theorem pbcDerivedScalarAdjunction_unit_app_comp
    (Y : DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)) :
    (pbcDerivedScalarAdjunction
        ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T)).unit.app Y ≫
      (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
        ((reductionCochainModelIso l E.carrier T n ≪≫
          (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.app Y) =
      (reductionAugmentation l E.carrier T n).adjunction.unit.app Y ≫
        (reductionAugmentationRestrictionIso l E.carrier T n).hom.app _ := by
  have h₁ := Adjunction.unit_leftAdjointUniq_hom_app (pbcDerivedScalarAdjunction
      ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T))
    (derivedScalarExtensionRestrictionAdjunction l E.carrier T n).choose Y
  have h₂ := Adjunction.unit_leftAdjointUniq_hom_app
    ((reductionAugmentation l E.carrier T n).adjunction.ofNatIsoRight
      (reductionAugmentationRestrictionIso l E.carrier T n))
    (derivedScalarExtensionRestrictionAdjunction l E.carrier T n).choose Y
  have h₃ := Adjunction.ofNatIsoRight_unit_app (reductionAugmentation l E.carrier T n).adjunction
    (reductionAugmentationRestrictionIso l E.carrier T n) Y
  have e : (reductionCochainModelIso l E.carrier T n ≪≫
      (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.app Y =
      (PurCompactSupport.finiteReductionIso l E.carrier T n).hom.app Y ≫
        (reductionCochainModelIso l E.carrier T n).inv.app Y := rfl
  rw [e, Functor.map_comp, ← Category.assoc]
  erw [h₁, ← h₂, Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.comp_id, h₃]

/-- The adjoint transposes for the augmentation's adjunction and for the derived scalar
adjunction agree through `reductionCochainModelIso`. -/
private theorem reductionCochainModelIso_inv_app_comp_homEquiv_symm
    {Y : DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)}
    {N : CochainComplex (scalarReductionTarget.{u, u} l E.carrier T n) ℤ}
    (g : Y ⟶ DerivedCategory.Q.obj
      (((scalarReductionRestriction.{u, u} l E.carrier T n).mapHomologicalComplex (.up ℤ)).obj N)) :
    (reductionCochainModelIso l E.carrier T n ≪≫
        (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.app Y ≫
      ((reductionAugmentation l E.carrier T n).adjunction.homEquiv _ _).symm
        (g ≫ (reductionAugmentation l E.carrier T n).restriction_factor.inv.app N) =
      ((pbcDerivedScalarAdjunction
        ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T)).homEquiv
          _ _).symm
        (g ≫ (scalarReductionRestriction.{u, u} l E.carrier T n).mapDerivedCategoryFactors.inv.app
          N) := by
  let b := reductionAugmentation l E.carrier T n
  let ri := reductionAugmentationRestrictionIso l E.carrier T n
  let ER := pbcDerivedScalarAdjunction
    ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T)
  let σ0 := (b.adjunction.homEquiv _ _).symm (g ≫ b.restriction_factor.inv.app N)
  apply (ER.homEquiv _ _).injective
  rw [Equiv.apply_symm_apply, Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc]
  erw [pbcDerivedScalarAdjunction_unit_app_comp]
  rw [Category.assoc]
  have hn := ri.hom.naturality σ0
  erw [← hn, ← Category.assoc]
  have hu : b.adjunction.unit.app _ ≫ b.V.map σ0 = g ≫ b.restriction_factor.inv.app N :=
    (b.adjunction.homEquiv_unit (f := σ0)).symm.trans
      ((b.adjunction.homEquiv _ _).apply_symm_apply _)
  erw [hu, Category.assoc, reductionAugmentationRestrictionIso_hom_app_Q,
    Iso.inv_hom_id_app_assoc]

/-- Commuting the restriction realization isomorphism and `reductionCochainModelIso` past a
morphism `q` and an adjoint transpose `σ`. -/
private theorem reductionAugmentationRestrictionIso_inv_naturality_comp
    {Y Y' : DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)} (q : Y ⟶ Y')
    {N : CochainComplex (scalarReductionTarget.{u, u} l E.carrier T n) ℤ}
    (σ : (reductionCochainModel l E.carrier T n).T.obj Y' ⟶ DerivedCategory.Q.obj N)
    {Z : DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)}
    (t : DerivedCategory.Q.obj
      (((scalarReductionRestriction.{u, u} l E.carrier T n).mapHomologicalComplex (.up ℤ)).obj N) ⟶
        Z) :
    (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
        ((reductionCochainModelIso l E.carrier T n ≪≫
          (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.app Y) ≫
      (reductionAugmentationRestrictionIso l E.carrier T n).inv.app
        ((reductionCochainModel l E.carrier T n).T.obj Y) ≫
      (reductionAugmentation l E.carrier T n).V.map
        ((reductionCochainModel l E.carrier T n).T.map q) ≫
      (reductionAugmentation l E.carrier T n).V.map σ ≫
      (reductionAugmentation l E.carrier T n).restriction_factor.hom.app N ≫ t =
    (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
        ((pbcDerivedExtend.{u}
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T)).map q) ≫
      (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
        ((reductionCochainModelIso l E.carrier T n ≪≫
          (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.app Y') ≫
      (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map σ ≫
      (scalarReductionRestriction.{u, u} l E.carrier T n).mapDerivedCategoryFactors.hom.app N ≫
        t := by
  have n₁ := (reductionCochainModelIso l E.carrier T n ≪≫
    (PurCompactSupport.finiteReductionIso l E.carrier T n).symm).inv.naturality q
  have n₂ := (reductionAugmentationRestrictionIso l E.carrier T n).inv.naturality
    ((reductionCochainModel l E.carrier T n).T.map q)
  have n₃ := (reductionAugmentationRestrictionIso l E.carrier T n).inv.naturality σ
  erw [← reassoc_of% n₂, ← Functor.map_comp_assoc, ← n₁, Functor.map_comp_assoc,
    ← reassoc_of% n₃, reassoc_of% reductionAugmentationRestrictionIso_inv_app_Q_comp]
  rfl

/-- Transport of a formula for the boundary of the augmentation to `regularQuotientBoundary`. -/
private theorem regularQuotientBoundary_app_eq_of_boundary_app_eq
    {Y Y' : DerivedCategory (scalarReductionSource.{u, u} l E.carrier T)} (q : Y ⟶ Y')
    {N : CochainComplex (scalarReductionTarget.{u, u} l E.carrier T n) ℤ}
    (g : Y' ⟶ DerivedCategory.Q.obj
      (((scalarReductionRestriction.{u, u} l E.carrier T n).mapHomologicalComplex (.up ℤ)).obj N))
    (t : DerivedCategory.Q.obj
      (((scalarReductionRestriction.{u, u} l E.carrier T n).mapHomologicalComplex (.up ℤ)).obj N) ⟶
        Y⟦(1 : ℤ)⟧)
    (h : (reductionAugmentation l E.carrier T n).boundary.app Y =
      -((reductionAugmentation l E.carrier T n).V.map
          ((reductionCochainModel l E.carrier T n).T.map q) ≫
        (reductionAugmentation l E.carrier T n).V.map
          (((reductionAugmentation l E.carrier T n).adjunction.homEquiv _ _).symm
            (g ≫ (reductionAugmentation l E.carrier T n).restriction_factor.inv.app N)) ≫
        (reductionAugmentation l E.carrier T n).restriction_factor.hom.app N ≫ t)) :
    (regularQuotientBoundary l E n T).app Y =
      -((scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
          ((pbcDerivedExtend.{u}
            ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T)).map q) ≫
        (scalarReductionDerivedRestriction.{u, u} l E.carrier T n).map
          (((pbcDerivedScalarAdjunction
            ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map T)).homEquiv
              _ _).symm
            (g ≫
              (scalarReductionRestriction.{u, u} l E.carrier T n).mapDerivedCategoryFactors.inv.app
                N)) ≫
        (scalarReductionRestriction.{u, u} l E.carrier T n).mapDerivedCategoryFactors.hom.app N ≫
          t) := by
  erw [← reductionCochainModelIso_inv_app_comp_homEquiv_symm]
  simp only [regularQuotientBoundary, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  erw [h]
  simp only [Preadditive.comp_neg, Category.assoc,
    Functor.map_comp (scalarReductionDerivedRestriction.{u, u} l E.carrier T n)]
  congr 1
  exact reductionAugmentationRestrictionIso_inv_naturality_comp l E n T _ _ _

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
  exact regularQuotientBoundary_app_eq_of_boundary_app_eq l E n T _ _ _
    ((reductionAugmentation l E.carrier T n).boundary_app_Q_of_shortExact
      (reductionScalar_zero l E.carrier T n) ε hε hS e)

end WeilConjectures.ExceptionalIntegralScalar
