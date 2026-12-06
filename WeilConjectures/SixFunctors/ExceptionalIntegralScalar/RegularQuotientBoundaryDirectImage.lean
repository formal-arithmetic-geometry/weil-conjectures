/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.SixFunctors.ExceptionalIntegralScalar.RegularQuotientReverseCounit
public import WeilConjectures.SmoothPurity.PurCompactSupport.FiniteProperComparisonIso
import WeilConjectures.SixFunctors.Regular.RegularQuotientDirectImageScalar
import WeilConjectures.SixFunctors.Regular.RegularQuotientInjectiveKernel
import WeilConjectures.SixFunctors.Regular.RegularQuotientDirectImageShortExact
import WeilConjectures.AlgebraicGeometry.ProEtale.Ring.ProEtaleRingDirectImageDerivedUnit
import WeilConjectures.CategoryTheory.Adjunction.MateSymmCounit

/-! # Derived direct image preserves the regular-quotient Koszul boundary

For a morphism `g : U ⟶ V`, derived direct image `Rg_*` carries the Koszul boundary
`Res (Ext K) ⟶ K[1]` of the regular quotient `A → A/π^(n+1)` at `K` to the Koszul boundary at
`Rg_* K`, through the proper coefficient comparison `Rg_* ⋙ Ext ⟶ Ext ⋙ Rg_*`, the
restriction/direct image isomorphism and the shift isomorphism of `Rg_*`
(`regularQuotientBoundary_directImage`).

## Implementation details

Both sides are natural in `K`, so it suffices to compare them on `K = Z[-1]` for a K-injective
complex `Z` with injective terms. There the boundary is computed by the short exact sequence
`0 ⟶ Coind Z[-1] ⟶ Z[-1] ⟶ Z[-1] ⟶ 0` of multiplication by `π^(n+1)`
(`Augmentation.boundary_app_Q_of_shortExact`), and `g_*` carries this sequence to the
corresponding sequence for `g_* Z`: `g_*` preserves injectives, commutes with multiplication by
`π^(n+1)` (`complexScalar_directImage`) and with restriction of scalars, and computes `Rg_*` on
K-injective complexes.

## References

* [Stacks, Tag 0A70], [Stacks, Tag 0A71], [Stacks, Tag 07A6]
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

variable (l : ℕ) [Fact l.Prime] (E : FieldStage.{u} l) (n : ℕ) {U V : Scheme.{u}} (g : U ⟶ V)

private theorem descShortComplex_congr {C : Type*} [Category* C] [Abelian C]
    {A X : CochainComplex C ℤ} (f : A ⟶ X) {g₁ g₂ : X ⟶ X} (h : g₁ = g₂) (h₁ : f ≫ g₁ = 0)
    (h₂ : f ≫ g₂ = 0) :
    CochainComplex.mappingCone.descShortComplex (ShortComplex.mk f g₁ h₁) =
      CochainComplex.mappingCone.descShortComplex (ShortComplex.mk f g₂ h₂) := by
  subst h
  rfl

/-- Every object of the derived category is `Q (Z[-1])` for a K-injective complex `Z` with
injective terms. -/
private theorem exists_iso_Q_shift
    (N : DerivedCategory (scalarReductionSource.{u, u} l E.carrier U)) :
    ∃ Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ, Z.IsKInjective ∧
      (∀ i, Injective (Z.X i)) ∧ Nonempty (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧) ≅ N) := by
  obtain ⟨_, _, Rf, η, hRf⟩ :=
    SheafOfModules.grothendieckAbelian_and_functorial_kInjective_resolutionsOfUniverses.{
      u + 1, u, u + 1} (Scheme.ProEt.topology U)
      (completedIntegralCommRingSheafUnrestricted l E.carrier U)
  let K := DerivedCategory.Q.objPreimage (N⟦(1 : ℤ)⟧)
  obtain ⟨hq, hK, hinj⟩ := hRf K
  refine ⟨Rf.obj K, hK, hinj, ⟨?_⟩⟩
  have : IsIso (DerivedCategory.Q.map (η.app K)) := by
    have : QuasiIso (η.app K) := hq
    infer_instance
  exact (DerivedCategory.Q.commShiftIso (-1 : ℤ)).app _ ≪≫
    (shiftFunctor _ (-1 : ℤ)).mapIso ((asIso (DerivedCategory.Q.map (η.app K))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso (N⟦(1 : ℤ)⟧)) ≪≫
    (shiftFunctorCompIsoId _ (1 : ℤ) (-1) (by omega)).app N

set_option maxHeartbeats 20000000 in
-- The defeq checks between the presentations of the module categories are expensive.
/-- The compatibility of the Koszul boundary with `Rg_*` on `Q (Z[-1])` for a K-injective complex
`Z` with injective terms. -/
private theorem regularQuotientBoundary_directImage_Q
    (Z : CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ) [Z.IsKInjective]
    (hZ : ∀ i, Injective (Z.X i)) :
    (regularQuotientBoundary l E n V).app
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).obj
            (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧))) =
      (scalarReductionDerivedRestriction.{u, u} l E.carrier V n).map
          ((PurCompactSupport.properComparison
            (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g).app
              (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧))) ≫
        (proEtaleRingRestrictionDerivedDirectImage g
          ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring U)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map U)
          ((PurCompactSupport.completed l E.carrier).pull g)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).pull g)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).square g)).hom.app
          _ ≫
        (proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).map
            ((regularQuotientBoundary l E n U).app (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧))) ≫
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).commShiftIso (1 : ℤ)).hom.app
            (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧)) := by
  let R := PurCompactSupport.completed l E.carrier
  let S := PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)
  let a := PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)
  let G := proEtaleRingModuleDirectImage g (R.ring V) (R.ring U) (R.pull g)
  let GS := proEtaleRingModuleDirectImage g (S.ring V) (S.ring U) (S.pull g)
  let Gc := G.mapHomologicalComplex (.up ℤ)
  let GSc := GS.mapHomologicalComplex (.up ℤ)
  let adjm := scalarReductionCoinductionAdjunction.{u} l E.carrier U n
  let VcU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
  let VcV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapHomologicalComplex (.up ℤ)
  let Cc := (scalarReductionCoinduction.{u} l E.carrier U n).mapHomologicalComplex (.up ℤ)
  let εZ : VcU.obj (Cc.obj Z) ⟶ Z := (adjm.mapHomologicalComplex (.up ℤ)).counit.app Z
  let tU := SheafOfModules.RegularQuotientCone.complexScalar
    (completedIntegralCommRingSheafUnrestricted l E.carrier U)
    (reductionScalarSection l E.carrier U n)
  let tV := SheafOfModules.RegularQuotientCone.complexScalar
    (completedIntegralCommRingSheafUnrestricted l E.carrier V)
    (reductionScalarSection l E.carrier V n)
  have hε : εZ⟦(-1 : ℤ)⟧' ≫ tU.app (Z⟦(-1 : ℤ)⟧) = 0 := by
    ext i : 1
    exact SheafOfModules.RegularQuotientCone.counit_scalar_zero _ _
      (reductionScalar_zero l E.carrier U n) adjm (Z.X (i + -1))
  have hS : (ShortComplex.mk (εZ⟦(-1 : ℤ)⟧') (tU.app (Z⟦(-1 : ℤ)⟧)) hε).ShortExact := by
    apply HomologicalComplex.shortExact_of_degreewise_shortExact
    intro i
    exact scalarReductionCoinduction_counit_shortExact l E.carrier U n (Z.X (i + -1))
  let e := (shiftFunctorCompIsoId (CochainComplex (scalarReductionSource.{u, u} l E.carrier U) ℤ)
    (-1 : ℤ) 1 (by omega)).app (VcU.obj (Cc.obj Z))
  have TFU := regularQuotientBoundary_app_Q_of_shortExact l E n U _ hε hS e
  let resDI := proEtaleRingRestrictionDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
    (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
  let ρc := (NatIso.mapHomologicalComplex resDI (.up ℤ)).app (Cc.obj Z)
  let e' : (Gc.obj ((VcU.obj (Cc.obj Z))⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧ ≅ VcV.obj (GSc.obj (Cc.obj Z)) :=
    ((Gc.commShiftIso (1 : ℤ)).app _).symm ≪≫ Gc.mapIso e ≪≫ ρc.symm
  have hε' : Gc.map (εZ⟦(-1 : ℤ)⟧') ≫ tV.app (Gc.obj (Z⟦(-1 : ℤ)⟧)) = 0 :=
    directImage_map_comp_scalar_eq_zero l E.carrier g n _ hε
  have hS' : (ShortComplex.mk (Gc.map (εZ⟦(-1 : ℤ)⟧')) (tV.app (Gc.obj (Z⟦(-1 : ℤ)⟧)))
      hε').ShortExact :=
    shortExact_directImage_scalar l E.carrier g n _ hε hS (fun i ↦ hZ (i + -1))
  have TFV := regularQuotientBoundary_app_Q_of_shortExact l E n V _ hε' hS' e'
  let du := proEtaleRingDirectImageDerivedUnit g (R.ring V) (R.ring U) (R.pull g)
  have : IsIso (du (Z⟦(-1 : ℤ)⟧)) := isIso_proEtaleRingDirectImageDerivedUnit _ _ _ _ _
  rw [← cancel_epi ((scalarReductionDerivedRestriction.{u, u} l E.carrier V n).map
    ((pbcDerivedExtend.{u} (a.map V)).map (du (Z⟦(-1 : ℤ)⟧))))]
  have hL := (regularQuotientBoundary l E n V).naturality (du (Z⟦(-1 : ℤ)⟧))
  dsimp only [Functor.comp_map] at hL
  erw [hL, TFV, TFU]
  simp only [Functor.map_neg, Preadditive.neg_comp, Preadditive.comp_neg, neg_inj,
    Functor.map_comp, Category.assoc]
  let Rg := proEtaleRingDerivedDirectImage g (R.ring V) (R.ring U) (R.pull g)
  let RgS := proEtaleRingDerivedDirectImage g (S.ring V) (S.ring U) (S.pull g)
  let ResU := scalarReductionDerivedRestriction.{u, u} l E.carrier U n
  let ResV := scalarReductionDerivedRestriction.{u, u} l E.carrier V n
  let ExtU := pbcDerivedExtend.{u} (a.map U)
  let ExtV := pbcDerivedExtend.{u} (a.map V)
  let ρ := proEtaleRingRestrictionDerivedDirectImage g (R.ring V) (S.ring V) (R.ring U) (S.ring U)
    (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g)
  let rfU := (scalarReductionRestriction.{u, u} l E.carrier U n).mapDerivedCategoryFactors
  let rfV := (scalarReductionRestriction.{u, u} l E.carrier V n).mapDerivedCategoryFactors
  let ε := εZ⟦(-1 : ℤ)⟧'
  let ε' := Gc.map ε
  let p := CochainComplex.mappingCone.descShortComplex (ShortComplex.mk ε (tU.app (Z⟦(-1 : ℤ)⟧)) hε)
  let p' := CochainComplex.mappingCone.descShortComplex
    (ShortComplex.mk ε' (tV.app (Gc.obj (Z⟦(-1 : ℤ)⟧))) hε')
  have : QuasiIso p := CochainComplex.mappingCone.quasiIso_descShortComplex hS
  have : QuasiIso p' := CochainComplex.mappingCone.quasiIso_descShortComplex hS'
  let σU := ((pbcDerivedScalarAdjunction (a.map U)).homEquiv _ _).symm
    (DerivedCategory.Q.map (CochainComplex.mappingCone.triangle ε).mor₃ ≫
      DerivedCategory.Q.map e.hom ≫ rfU.inv.app (Cc.obj Z))
  let σV := ((pbcDerivedScalarAdjunction (a.map V)).homEquiv _ _).symm
    (DerivedCategory.Q.map (CochainComplex.mappingCone.triangle ε').mor₃ ≫
      DerivedCategory.Q.map e'.hom ≫ rfV.inv.app (GSc.obj (Cc.obj Z)))
  let duS := proEtaleRingDirectImageDerivedUnit g (S.ring V) (S.ring U) (S.pull g) (Cc.obj Z)
  have step₁ := ρ.hom.naturality (ExtU.map (inv (DerivedCategory.Q.map p)))
  have step₂ := ρ.hom.naturality σU
  have step₃ : ResV.map (ExtV.map (du (Z⟦(-1 : ℤ)⟧))) ≫
      ResV.map ((PurCompactSupport.properComparison a g).app
        (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧))) ≫
      ResV.map (RgS.map (ExtU.map (inv (DerivedCategory.Q.map p)))) ≫ ResV.map (RgS.map σU) =
      ResV.map (ExtV.map (inv (DerivedCategory.Q.map p'))) ≫ ResV.map σV ≫ ResV.map duS := by
    let econe := CochainComplex.mappingCone.mapHomologicalComplexIso ε G
    have L1 : econe.inv ≫ Gc.map p = p' := by
      have hp' : p' = CochainComplex.mappingCone.descShortComplex
          ((ShortComplex.mk ε (tU.app (Z⟦(-1 : ℤ)⟧)) hε).map Gc) :=
        descShortComplex_congr ε' (complexScalar_directImage l E.carrier g n (Z⟦(-1 : ℤ)⟧)) _ _
      have h₀ := CochainComplex.mappingCone.mapHomologicalComplexIso_hom_descShortComplex G
        (ShortComplex.mk ε (tU.app (Z⟦(-1 : ℤ)⟧)) hε)
      rw [hp']
      exact (Iso.inv_comp_eq _).2 h₀.symm
    have L2 := CochainComplex.mappingCone.map_δ ε G
    have F1 : du (Z⟦(-1 : ℤ)⟧) ≫ Rg.map (inv (DerivedCategory.Q.map p)) =
        inv (DerivedCategory.Q.map p') ≫ DerivedCategory.Q.map econe.inv ≫
          du (CochainComplex.mappingCone ε) := by
      have hnat : DerivedCategory.Q.map (Gc.map p) ≫ du (Z⟦(-1 : ℤ)⟧) =
          du (CochainComplex.mappingCone ε) ≫ Rg.map (DerivedCategory.Q.map p) :=
        proEtaleRingDirectImageDerivedUnit_naturality g (R.ring V) (R.ring U) (R.pull g) p
      have hp' : DerivedCategory.Q.map p' = DerivedCategory.Q.map econe.inv ≫
          DerivedCategory.Q.map (Gc.map p) := by
        exact (congrArg DerivedCategory.Q.map L1).symm.trans (Functor.map_comp _ _ _)
      have key : DerivedCategory.Q.map p' ≫ du (Z⟦(-1 : ℤ)⟧) = DerivedCategory.Q.map econe.inv ≫
          du (CochainComplex.mappingCone ε) ≫ Rg.map (DerivedCategory.Q.map p) := by
        exact (congrArg (· ≫ du (Z⟦(-1 : ℤ)⟧)) hp').trans ((Category.assoc _ _ _).trans
          (congrArg (DerivedCategory.Q.map econe.inv ≫ ·) hnat))
      rw [IsIso.eq_inv_comp, reassoc_of% key, ← Functor.map_comp, IsIso.hom_inv_id,
        CategoryTheory.Functor.map_id, Category.comp_id]
    have KE : ExtV.map (DerivedCategory.Q.map econe.inv ≫ du (CochainComplex.mappingCone ε)) ≫
        (PurCompactSupport.properComparison a g).app
          (DerivedCategory.Q.obj (CochainComplex.mappingCone ε)) ≫ RgS.map σU = σV ≫ duS := by
      have hnat₂ : DerivedCategory.Q.map
          (Gc.map ((CochainComplex.mappingCone.triangle ε).mor₃ ≫ e.hom)) ≫
          du (VcU.obj (Cc.obj Z)) = du (CochainComplex.mappingCone ε) ≫
            Rg.map (DerivedCategory.Q.map ((CochainComplex.mappingCone.triangle ε).mor₃ ≫ e.hom)) :=
        proEtaleRingDirectImageDerivedUnit_naturality g (R.ring V) (R.ring U) (R.pull g) _
      have step₄' : du (VcU.obj (Cc.obj Z)) ≫ Rg.map (rfU.inv.app (Cc.obj Z)) ≫ ρ.inv.app _ =
          DerivedCategory.Q.map ρc.inv ≫ rfV.inv.app (GSc.obj (Cc.obj Z)) ≫ ResV.map duS := by
        have h₄ : ResV.map duS ≫ ρ.hom.app _ ≫ Rg.map (rfU.hom.app (Cc.obj Z)) =
            rfV.hom.app (GSc.obj (Cc.obj Z)) ≫ DerivedCategory.Q.map ρc.hom ≫
              du (VcU.obj (Cc.obj Z)) :=
          proEtaleRingRestrictionDerivedDirectImage_hom_app_Q g (R.ring V) (S.ring V) (R.ring U)
            (S.ring U) (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g) (Cc.obj Z)
        rw [← cancel_epi (rfV.hom.app (GSc.obj (Cc.obj Z)) ≫ DerivedCategory.Q.map ρc.hom)]
        simp only [Category.assoc]
        rw [← reassoc_of% h₄]
        simp only [← Functor.map_comp_assoc, Iso.hom_inv_id_app]
        erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app, Category.comp_id,
          Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
      have L2' : DerivedCategory.Q.map (CochainComplex.mappingCone.triangle ε').mor₃ ≫
          DerivedCategory.Q.map e'.hom = DerivedCategory.Q.map econe.inv ≫
            DerivedCategory.Q.map (Gc.map ((CochainComplex.mappingCone.triangle ε).mor₃ ≫ e.hom)) ≫
              DerivedCategory.Q.map ρc.inv := by
        have h₃ : (CochainComplex.mappingCone.triangle ε').mor₃ = econe.inv ≫
            Gc.map (CochainComplex.mappingCone.triangle ε).mor₃ ≫
              (Gc.commShiftIso (1 : ℤ)).hom.app _ :=
          (Iso.eq_inv_comp econe).2 L2.symm
        simp only [← Functor.map_comp]
        congr 1
        rw [h₃]
        simp only [e', Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Iso.app_inv, Category.assoc,
          Functor.map_comp]
        erw [Iso.hom_inv_id_app_assoc]
      apply ((pbcDerivedScalarAdjunction (a.map V)).homEquiv _ _).injective
      have hm := homEquiv_mateEquiv_symm_app_comp (pbcDerivedScalarAdjunction (a.map U))
        (pbcDerivedScalarAdjunction (a.map V)) (TwoSquare.mk _ _ _ _ ρ.inv) σU
      rw [Adjunction.homEquiv_naturality_left]
      erw [hm]
      rw [Adjunction.homEquiv_naturality_right]
      erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simp only [Functor.map_comp, Category.assoc]
      erw [reassoc_of% L2', ← step₄', reassoc_of% hnat₂]
      simp only [Functor.map_comp, Category.assoc]
      rfl
    have hP : ExtV.map (Rg.map (inv (DerivedCategory.Q.map p))) ≫
        (PurCompactSupport.properComparison a g).app
          (DerivedCategory.Q.obj (CochainComplex.mappingCone ε)) =
        (PurCompactSupport.properComparison a g).app (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧)) ≫
          RgS.map (ExtU.map (inv (DerivedCategory.Q.map p))) :=
      (PurCompactSupport.properComparison a g).naturality (inv (DerivedCategory.Q.map p))
    have h₁ : ExtV.map (du (Z⟦(-1 : ℤ)⟧)) ≫
        (PurCompactSupport.properComparison a g).app (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧)) ≫
        RgS.map (ExtU.map (inv (DerivedCategory.Q.map p))) ≫ RgS.map σU =
        ExtV.map (inv (DerivedCategory.Q.map p')) ≫ σV ≫ duS := by
      have F1' := congrArg ExtV.map F1
      simp only [Functor.map_comp] at F1'
      rw [← reassoc_of% hP]
      simp only [reassoc_of% F1']
      have KE' := KE
      simp only [Functor.map_comp, Category.assoc] at KE'
      simp only [KE']
    have h₂ := congrArg ResV.map h₁
    simpa only [Functor.map_comp] using h₂
  have step₄ : ResV.map duS ≫ ρ.hom.app _ ≫ Rg.map (rfU.hom.app (Cc.obj Z)) =
      rfV.hom.app _ ≫ DerivedCategory.Q.map ρc.hom ≫
        du (VcU.obj (Cc.obj Z)) :=
    proEtaleRingRestrictionDerivedDirectImage_hom_app_Q g (R.ring V) (S.ring V) (R.ring U)
      (S.ring U)
      (a.map V) (a.map U) (R.pull g) (S.pull g) (a.square g) (Cc.obj Z)
  have step₅ : du (VcU.obj (Cc.obj Z)) ≫ Rg.map (DerivedCategory.Q.map e.inv) ≫
      Rg.map (DerivedCategory.Q.map (ε⟦(1 : ℤ)⟧')) =
      DerivedCategory.Q.map (Gc.map e.inv) ≫ DerivedCategory.Q.map (Gc.map (ε⟦(1 : ℤ)⟧')) ≫
        du ((Z⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) := by
    have h := proEtaleRingDirectImageDerivedUnit_naturality g (R.ring V) (R.ring U) (R.pull g)
      (e.inv ≫ ε⟦(1 : ℤ)⟧')
    simp only [Functor.map_comp, Category.assoc] at h
    exact h.symm
  have step₆ := proEtaleRingDirectImageDerivedUnit_commShift g (R.ring V) (R.ring U) (R.pull g)
    (Z⟦(-1 : ℤ)⟧) 1
  have step₇ : DerivedCategory.Q.map ρc.hom ≫ DerivedCategory.Q.map (Gc.map e.inv) ≫
      DerivedCategory.Q.map (Gc.map (ε⟦(1 : ℤ)⟧')) ≫
      DerivedCategory.Q.map ((Gc.commShiftIso (1 : ℤ)).hom.app (Z⟦(-1 : ℤ)⟧)) =
      DerivedCategory.Q.map e'.inv ≫ DerivedCategory.Q.map (ε'⟦(1 : ℤ)⟧') := by
    simp only [← Functor.map_comp]
    congr 1
  dsimp only [Functor.comp_map] at step₁ step₂
  erw [← reassoc_of% step₁, ← reassoc_of% step₂, reassoc_of% step₃, reassoc_of% step₄,
    reassoc_of% step₅]
  have step₆' : du ((Z⟦(-1 : ℤ)⟧)⟦(1 : ℤ)⟧) ≫
      Rg.map ((DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app
        ((shiftFunctor (HomologicalComplex (scalarReductionSource.{u, u} l E.carrier U)
          (ComplexShape.up ℤ)) (-1 : ℤ)).obj Z)) ≫
      (Rg.commShiftIso (1 : ℤ)).hom.app (DerivedCategory.Q.obj (Z⟦(-1 : ℤ)⟧)) =
      DerivedCategory.Q.map ((Gc.commShiftIso (1 : ℤ)).hom.app (Z⟦(-1 : ℤ)⟧)) ≫
        (DerivedCategory.Q.commShiftIso (1 : ℤ)).hom.app (Gc.obj (Z⟦(-1 : ℤ)⟧)) ≫
        (du (Z⟦(-1 : ℤ)⟧))⟦(1 : ℤ)⟧' := step₆
  rw [step₆', reassoc_of% step₇]
  rfl

/-- Derived direct image carries the regular-quotient Koszul boundary at `K` to the Koszul
boundary at `Rg_* K`. -/
theorem regularQuotientBoundary_directImage
    (N : DerivedCategory (scalarReductionSource.{u, u} l E.carrier U)) :
    (regularQuotientBoundary l E n V).app
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).obj N) =
      (scalarReductionDerivedRestriction.{u, u} l E.carrier V n).map
          ((PurCompactSupport.properComparison
            (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g).app N) ≫
        (proEtaleRingRestrictionDerivedDirectImage g
          ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring U)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map U)
          ((PurCompactSupport.completed l E.carrier).pull g)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).pull g)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).square g)).hom.app
          _ ≫
        (proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).map
            ((regularQuotientBoundary l E n U).app N) ≫
        ((proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.completed l E.carrier).pull g)).commShiftIso (1 : ℤ)).hom.app N := by
  let Rg := proEtaleRingDerivedDirectImage g ((PurCompactSupport.completed l E.carrier).ring V)
    ((PurCompactSupport.completed l E.carrier).ring U)
    ((PurCompactSupport.completed l E.carrier).pull g)
  let F₂ : Rg ⋙ (pbcDerivedExtend.{u}
      ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V) ⋙
        scalarReductionDerivedRestriction.{u, u} l E.carrier V n) ⟶
      Rg ⋙ shiftFunctor _ (1 : ℤ) :=
    (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (PurCompactSupport.properComparison
        (PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)) g)
        (scalarReductionDerivedRestriction.{u, u} l E.carrier V n) ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft _ (proEtaleRingRestrictionDerivedDirectImage g
          ((PurCompactSupport.completed l E.carrier).ring V)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring V)
          ((PurCompactSupport.completed l E.carrier).ring U)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).ring U)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map U)
          ((PurCompactSupport.completed l E.carrier).pull g)
          ((PurCompactSupport.finite l E.carrier (n + 1) (Nat.succ_pos n)).pull g)
          ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).square g)).hom ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (regularQuotientBoundary l E n U) Rg ≫ (Rg.commShiftIso (1 : ℤ)).hom
  have key : Functor.whiskerLeft Rg (regularQuotientBoundary l E n V) = F₂ := by
    ext M
    obtain ⟨Z, hZ, hinj, ⟨e⟩⟩ := exists_iso_Q_shift l E M
    rw [← cancel_epi ((Rg ⋙ (pbcDerivedExtend.{u}
      ((PurCompactSupport.reduction l E.carrier (n + 1) (Nat.succ_pos n)).map V) ⋙
        scalarReductionDerivedRestriction.{u, u} l E.carrier V n)).map e.hom),
      NatTrans.naturality, NatTrans.naturality]
    congr 1
    simp only [F₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp]
    exact regularQuotientBoundary_directImage_Q l E n g Z hinj
  have h := congr_app key N
  simp only [F₂, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.associator_hom_app, Category.id_comp] at h
  exact h

end WeilConjectures.ExceptionalIntegralScalar
