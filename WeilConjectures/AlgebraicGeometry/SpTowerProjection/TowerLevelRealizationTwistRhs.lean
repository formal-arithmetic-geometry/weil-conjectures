/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistLhs

/-!
# The twist compatibility of the pro-étale realization: the right-hand side

Let `F` be the realization of pro-étale sheaves of `A`-modules, `j : F X ≅ M` and `a` an
identification of the realized derived tensor product with a closed tensor structure `CS`. The
right-hand side of `AlgebraicGeometry.ProEtale.RealizationTwistCompatible` at `Q P` (the
identification `a` followed by `σ : D(F)(X[0]⟦2⟧) ≅ M[0]⟦2⟧`), precomposed with the commutation of
`Q` with the shift, is `a` at `(Q(X[0]⟦2⟧), Q P)` followed by the localization of the chain map
`realizationShiftSingleChainHom : F(X[0]⟦2⟧) ⟶ M[0]⟦2⟧`
(`AlgebraicGeometry.ProEtale.realizationTwist_rhs_Q_aux`).

## Main definitions

* `AlgebraicGeometry.ProEtale.realizationShiftSingleChainHom`

## Main statements

* `AlgebraicGeometry.ProEtale.realizationShiftSingle_factors`
* `AlgebraicGeometry.ProEtale.realizationTwist_rhs_Q_aux`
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

/-- The chain isomorphism `F(X[0]⟦2⟧) ≅ M[0]⟦2⟧` given by `j : F X ≅ M`. -/
def realizationShiftSingleChainHom (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A)) (j : 𝐅.obj X ≅ M) :
    (𝐅.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.singleShift X 2) ⟶ 𝐒𝐌 :=
  𝐅.singleShiftChainHom X 2 ≫ ((HomologicalComplex.single _ (.up ℤ) 0).map j.hom)⟦(2 : ℤ)⟧'

set_option hygiene false in
/-- The identification `σ : D(F)(X[0]⟦2⟧) ≅ M[0]⟦2⟧` of the twist compatibility. -/
local notation "𝛔" => (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
  ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
    (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧'

set_option hygiene false in
/-- The identification `Q(M[0]⟦2⟧) ≅ M[0]⟦2⟧`. -/
local notation "𝛊" => ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
  (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom

/-- The commutation of `D(F)` with the shift and with `single`, on `X[0]⟦2⟧` and followed by `j`,
is the localization of `realizationShiftSingleChainHom`. -/
theorem realizationShiftSingle_factors (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A)) (j : 𝐅.obj X ≅ M) :
    𝐅.mapDerivedCategoryFactors.inv.app (CochainComplex.singleShift X 2) ≫
      𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftQHom X 2) ≫ 𝛔 =
    DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j) ≫ 𝛊 := by
  have h := 𝐅.mapDerivedCategoryFactors_inv_app_singleShift X 2
  have hn := (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.naturality
    ((HomologicalComplex.single _ (.up ℤ) 0).map j.hom)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  have hi : ((DerivedCategory.singleFunctorIsoCompQ
      (proEtaleRingModules T (proEtaleConstantRing T A))
      0).app M).inv = 𝟙 _ := rfl
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom, hi, Functor.map_comp]
  rw [reassoc_of% h]
  simp only [realizationShiftSingleChainHom, Functor.map_comp, Category.assoc]
  congr 1
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  transport_exact hn.symm

/-- The first half of the right-hand side of the twist compatibility on `Q P`: moving the
commutation of `Q` with the shift through `a`, and the identification `σ` as a localization. -/
theorem realizationTwist_rhs_Q_aux
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (a : Functor.uncurry.obj (ProEtale.derivedTensor 𝐌 T) ⋙ 𝐅.mapDerivedCategory ≅
      (𝐅.mapDerivedCategory.prod 𝐅.mapDerivedCategory) ⋙ CS.tensor)
    (X : Sheaf (ProEt.topology T) 𝐌) (M : proEtaleRingModules T (proEtaleConstantRing T A))
    (j : 𝐅.obj X ≅ M) (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ) :
    𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftWhiskerRight X P 2) ≫
      a.hom.app (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧, DerivedCategory.Q.obj P) ≫
      CS.tensor.map (Prod.mkHom 𝛔 (𝐅.mapDerivedCategoryFactors.hom.app P)) =
    a.hom.app (DerivedCategory.Q.obj (CochainComplex.singleShift X 2), DerivedCategory.Q.obj P) ≫
      CS.tensor.map (Prod.mkHom
        (𝐅.mapDerivedCategoryFactors.hom.app (CochainComplex.singleShift X 2))
        (𝐅.mapDerivedCategoryFactors.hom.app P)) ≫
      CS.tensor.map (Prod.mkHom (DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j) ≫
        𝛊) (𝟙 _)) := by
  have h1 := a.hom.naturality
    (X := (DerivedCategory.Q.obj (CochainComplex.singleShift X 2), DerivedCategory.Q.obj P))
    (Y := (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧, DerivedCategory.Q.obj P))
    (Prod.mkHom (DerivedCategory.singleShiftQHom X 2) (𝟙 _))
  have h3 := realizationShiftSingle_factors T A X M j
  dsimp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map] at h1
  simp only [ProEtale.derivedTensor, curriedTensor_map_app, curriedTensor_obj_map,
    MonoidalCategory.whiskerLeft_id] at h1
  erw [Category.comp_id] at h1
  rw [DerivedCategory.singleShiftWhiskerRight, reassoc_of% h1]
  have hsplit : CS.tensor.map (Prod.mkHom (𝐅.mapDerivedCategory.map
        (DerivedCategory.singleShiftQHom X 2))
        (𝐅.mapDerivedCategory.map (𝟙 (DerivedCategory.Q.obj P)))) ≫
      CS.tensor.map (Prod.mkHom 𝛔 (𝐅.mapDerivedCategoryFactors.hom.app P)) =
      CS.tensor.map (Prod.mkHom (𝐅.mapDerivedCategoryFactors.hom.app
        (CochainComplex.singleShift X 2)) (𝐅.mapDerivedCategoryFactors.hom.app P)) ≫
      CS.tensor.map (Prod.mkHom (𝐅.mapDerivedCategoryFactors.inv.app
        (CochainComplex.singleShift X 2) ≫
        𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftQHom X 2) ≫ 𝛔) (𝟙 _)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext
    · simp
    · simp
  erw [hsplit, h3]

end AlgebraicGeometry.ProEtale
