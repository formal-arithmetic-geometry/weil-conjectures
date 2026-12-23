/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistNormalized
public import WeilConjectures.Tactic.TransportExact

/-!
# The twist compatibility of the pro-étale realization: the left-hand side

Let `F` be the realization of pro-étale sheaves of `A`-modules, `X` a flat sheaf, `j : F X ≅ M`
and `Ψ` the twist-shift constraint of K-flat models `TB` for `- ⊗ M`. For a K-flat complex `P` whose
realization is K-flat, the left-hand side of `AlgebraicGeometry.ProEtale.RealizationTwistCompatible`
at `Q P`, precomposed with the commutation of `Q` with the shift, is
`CategoryTheory.Functor.mapDerivedCategorySingleShiftTensor` followed by the localization of
`WeilConjectures.mapHomologicalComplexShiftChainIso` and the K-flat tensor comparison of `TB`
(`AlgebraicGeometry.ProEtale.realizationTwist_lhs_Q`).

## Main statements

* `AlgebraicGeometry.ProEtale.mapDerivedCategoryShiftIsoTensor_siteSheafTensorRight_hom_app_Q`: the
  twist-shift constraint on `Q K` for a K-flat complex `K`.
* `AlgebraicGeometry.ProEtale.realizationTwist_lhs_Q`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

attribute [-instance] ConstantScalarRestriction.fixedAbelian
  ConstantScalarRestriction.fixedPreadditive ConstantScalarRestriction.fixedZeroMorphisms
  ConstantScalarRestriction.fixedMonoidal ConstantScalarRestriction.fixedSymmetric
  ConstantScalarRestriction.fixedClosed ConstantScalarRestriction.fixedTensorAdditive
  ConstantScalarRestriction.fixedGrothendieck ConstantScalarRestriction.fixedSmallColimits
  ConstantScalarRestriction.fixedFlatResolutions

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

attribute [local instance] DerivedCategory.braidedCategory'

set_option hygiene false in
local notation "𝐌" => ModuleCat.{u + 1} (ULift.{u + 1, u} A)

set_option hygiene false in
local notation "𝐅" => (sfIntrinsicModuleEquivalence T A).functor

set_option hygiene false in
local notation "𝐒" => (HomologicalComplex.single (Sheaf (ProEt.topology T) 𝐌) (.up ℤ) 0)

set_option hygiene false in
local notation "𝐒𝐌" =>
  ((HomologicalComplex.single (proEtaleRingModules T (proEtaleConstantRing T A))
    (.up ℤ) 0).obj M)⟦(2 : ℤ)⟧

set_option hygiene false in
/-- The total tensor product of complexes of module sheaves. -/
local notation "𝐓𝐨𝐭" => WeilConjectures.coefficientTotalTensor.{u + 1, u + 1, u} (ProEt.topology T)
  (proEtaleConstantRing T A)

set_option hygiene false in
/-- The realization of `P` is K-flat. -/
local notation "𝐊𝐅(" P ")" => CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
  (J := ProEt.topology T) (R := proEtaleConstantRing T A)
  (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)

set_option hygiene false in
/-- The realization of `P` has flat terms. -/
local notation "𝐅𝐓(" P ")" => WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1}
  (ProEt.topology T) (proEtaleConstantRing T A)
  (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)

omit [Finite A] in
/-- The twist-shift constraint of the models `TB` for `- ⊗ M` on `Q K`, for a K-flat complex `K`:
the localization of `mapHomologicalComplexShiftChainIso` read through the K-flat tensor
comparison of `TB`. -/
theorem mapDerivedCategoryShiftIsoTensor_siteSheafTensorRight_hom_app_Q
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    (K : CochainComplex (proEtaleRingModules T (proEtaleConstantRing T A)) ℤ)
    (hK : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) K)
    (hL : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) 𝐒𝐌) :
    (TB.mapDerivedCategoryShiftIsoTensor _ _ M
        (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
        (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app (DerivedCategory.Q.obj K) =
      ((SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A)
        M).mapDerivedCategoryFactors.hom.app K)⟦(2 : ℤ)⟧' ≫
      (DerivedCategory.Q.commShiftIso (2 : ℤ)).inv.app _ ≫
      DerivedCategory.Q.map
        (letI := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
          (ProEt.topology T)
        letI := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1}
          (ProEt.topology T)
        (WeilConjectures.mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u} (ProEt.topology T)
          (proEtaleConstantRing T A) M
          (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
            (A := proEtaleConstantRing T A) M)
          (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app K) ≫
      TB.comparison.hom.app (⟨𝐒𝐌, hL⟩, ⟨K, hK⟩) ≫
      CS.tensor.map (Prod.mkHom ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom (𝟙 _)) := by
  let := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (ProEt.topology T)
  let := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1} (ProEt.topology T)
  let := WeilConjectures.SemilinearSections.hasDerived.{u + 1, u, u + 1} _
    (proEtaleConstantRing T A)
  have hΨQ := WeilConjectures.CoefficientTensorModels.mapDerivedCategoryShiftIsoTensor_hom_app_Q.{
    u + 1, u + 1, u, u + 2} (ProEt.topology T) (proEtaleConstantRing T A) TB M
    (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
    (SheafOfModules.siteSheafTensorRightIso _ M) 2 K hK hL
  rw [hΨQ]
  simp only [WeilConjectures.mapDerivedCategoryShiftFactors, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app, Iso.symm_hom,
    Category.id_comp, Category.assoc]
  rfl

/-- **The left-hand side of the twist compatibility on `Q P`.** -/
theorem realizationTwist_lhs_Q
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (X : Sheaf (ProEt.topology T) 𝐌) (hX : ObjectProperty.flat X)
    [PreservesFiniteLimits (tensorRight X)] [PreservesFiniteColimits (tensorRight X)]
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    (j : 𝐅.obj X ≅ M) (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ)
    (hP₀ : (HomologicalComplex.quasiIso _ (.up ℤ)).kFlat P)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A)
      ((𝐅.mapHomologicalComplex (.up ℤ)).obj P))
    (hL : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) 𝐒𝐌) :
    𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftWhiskerRight X P 2) ≫
      𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftTensorIso X hX
        (DerivedCategory.Q.obj P) 2).hom ≫
      (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
      ((Functor.mapDerivedCategorySquareIso (realizationTensorRightIso T A X M j)).hom.app
        (DerivedCategory.Q.obj P))⟦(2 : ℤ)⟧' ≫
      (TB.mapDerivedCategoryShiftIsoTensor _ _ M
        (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
        (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app
          (𝐅.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) ≫
      CS.tensor.map (Prod.mkHom (𝟙 _) (𝐅.mapDerivedCategoryFactors.hom.app P)) =
    𝐅.mapDerivedCategorySingleShiftTensor
      (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M) X
      (realizationTensorRightIso T A X M j) P 2 ≫
      DerivedCategory.Q.map
        (letI := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
          (ProEt.topology T)
        letI := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1}
          (ProEt.topology T)
        (WeilConjectures.mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u} (ProEt.topology T)
          (proEtaleConstantRing T A) M
          (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
            (A := proEtaleConstantRing T A) M)
          (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app
            ((𝐅.mapHomologicalComplex (.up ℤ)).obj P)) ≫
      TB.comparison.hom.app (⟨𝐒𝐌, hL⟩, ⟨_, hP⟩) ≫
      CS.tensor.map (Prod.mkHom ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom (𝟙 _)) := by
  have hΨn := (TB.mapDerivedCategoryShiftIsoTensor _ _ M
    (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
    (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.naturality
    (𝐅.mapDerivedCategoryFactors.hom.app P)
  dsimp only [Functor.comp_map, Functor.comp_obj, Functor.curry_obj_obj_map] at hΨn
  have hB := mapDerivedCategoryShiftIsoTensor_siteSheafTensorRight_hom_app_Q T A CS TB M _ hP hL
  have hG := Functor.mapDerivedCategory_map_singleShiftWhiskerRight_singleShiftTensorIso 𝐅
    (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M) X hX
    (realizationTensorRightIso T A X M j) P hP₀ 2
  erw [← hΨn, hB]
  have key := hG =≫ (DerivedCategory.Q.map
        (letI := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1}
          (ProEt.topology T)
        letI := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1}
          (ProEt.topology T)
        (WeilConjectures.mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u} (ProEt.topology T)
          (proEtaleConstantRing T A) M
          (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
            (A := proEtaleConstantRing T A) M)
          (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app
            ((𝐅.mapHomologicalComplex (.up ℤ)).obj P)) ≫
      TB.comparison.hom.app (⟨𝐒𝐌, hL⟩, ⟨_, hP⟩) ≫
      CS.tensor.map (Prod.mkHom ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom (𝟙 _)))
  simp only [Category.assoc] at key
  transport_exact key

end AlgebraicGeometry.ProEtale
