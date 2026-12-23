/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTwistComparison
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationUnitor
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTensorBraiding
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTotalTensor
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityTowerTwistShiftLevels
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleShiftTensorQ


/-!
# Pieces of the twist compatibility of the pro-étale realization

Let `F` be the realization of pro-étale sheaves of `A`-modules as modules over the constant ring
sheaf, `X` a flat sheaf, `j : F X ≅ M` and `a` a normalized identification of the realized derived
tensor product with a closed tensor structure `CS` with K-flat models `TB`. For a realization
representative `P`, both sides of `AlgebraicGeometry.ProEtale.RealizationTwistCompatible` at
`Q P` are, after precomposition with the commutation of `Q` with the shift, localizations of chain
maps `F(X[0]⟦2⟧ ⊗ P) ⟶ Tot(M[0]⟦2⟧, F P)` read through the models `TB`. This file computes the
right-hand side (`AlgebraicGeometry.ProEtale.realizationTwist_rhs_Q`) and defines the chain map of
the left-hand side (`AlgebraicGeometry.ProEtale.realizationTwistChainHom`).

## Main definitions

* `AlgebraicGeometry.ProEtale.realizationShiftSingleChainHom`: `F(X[0]⟦2⟧) ⟶ M[0]⟦2⟧`.
* `AlgebraicGeometry.ProEtale.realizationTwistChainHom`

## Main statements

* `AlgebraicGeometry.ProEtale.RealizationTensorNormalized.app_comp_map_factors`: a normalized
  identification on realization representatives, solved for `a`.
* `AlgebraicGeometry.ProEtale.realizationTwist_rhs_Q`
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

set_option hygiene false in
local notation "𝐌" => ModuleCat.{u + 1} (ULift.{u + 1, u} A)

set_option hygiene false in
local notation "𝐅" => (sfIntrinsicModuleEquivalence T A).functor

attribute [local instance] DerivedCategory.braidedCategory'

set_option hygiene false in
local notation "𝐒" => (HomologicalComplex.single (Sheaf (ProEt.topology T) 𝐌) (.up ℤ) 0)

/-- The chain isomorphism `F(X[0]⟦2⟧) ≅ M[0]⟦2⟧` given by `j : F X ≅ M`. -/
def realizationShiftSingleChainHom (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A)) (j : 𝐅.obj X ≅ M) :
    (𝐅.mapHomologicalComplex (.up ℤ)).obj ((𝐒.obj X)⟦(2 : ℤ)⟧) ⟶
      ((HomologicalComplex.single _ (.up ℤ) 0).obj M)⟦(2 : ℤ)⟧ :=
  ((𝐅.mapHomologicalComplex (.up ℤ)).commShiftIso (2 : ℤ)).hom.app (𝐒.obj X) ≫
    ((HomologicalComplex.singleMapHomologicalComplex 𝐅 (.up ℤ) 0).hom.app X ≫
      (HomologicalComplex.single _ (.up ℤ) 0).map j.hom)⟦(2 : ℤ)⟧'

/-- The commutation of `D(F)` with the shift and with `single`, on `X[0]⟦2⟧` and followed by `j`,
is the localization of `realizationShiftSingleChainHom`. -/
theorem realizationShiftSingle_factors (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A)) (j : 𝐅.obj X ≅ M) :
    𝐅.mapDerivedCategoryFactors.inv.app ((𝐒.obj X)⟦(2 : ℤ)⟧) ≫
      𝐅.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (𝐒.obj X)) ≫
      (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
      ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
        (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧' =
    DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j) ≫
      ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom := by
  have h := NatTrans.shift_app_comm 𝐅.mapDerivedCategoryFactors.hom (2 : ℤ) (𝐒.obj X)
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  rw [← cancel_epi (𝐅.mapDerivedCategoryFactors.hom.app ((𝐒.obj X)⟦(2 : ℤ)⟧)),
    Iso.hom_inv_id_app_assoc]
  have hs : (𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
      (DerivedCategory.singleFunctor _ 0).map j.hom =
      𝐅.mapDerivedCategoryFactors.hom.app (𝐒.obj X) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex 𝐅 (.up ℤ) 0).hom.app X ≫
          (HomologicalComplex.single _ (.up ℤ) 0).map j.hom) := by
    simp only [Functor.comp_obj, Functor.mapDerivedCategorySingleFunctor,
      DerivedCategory.singleFunctorIsoCompQ, Functor.isoWhiskerRight_refl,
      Functor.isoWhiskerLeft_refl, Iso.refl_symm, Iso.refl_trans, Iso.trans_hom,
      Functor.isoWhiskerLeft_hom, Iso.symm_hom, Functor.isoWhiskerRight_hom, Iso.refl_hom,
      NatTrans.comp_app, Functor.associator_hom_app, Functor.whiskerLeft_app,
      Functor.associator_inv_app, DerivedCategory.Q_obj_single_obj, Functor.whiskerRight_app,
      NatTrans.id_app, Category.comp_id, Category.id_comp, Category.assoc, Functor.map_comp,
      DerivedCategory.Q_map_single_map]
    erw [Category.id_comp]
  rw [hs, Functor.map_comp]
  erw [reassoc_of% h]
  rw [cancel_epi]
  have hn := (DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.naturality
    ((HomologicalComplex.singleMapHomologicalComplex 𝐅 (.up ℤ) 0).hom.app X ≫
      (HomologicalComplex.single _ (.up ℤ) 0).map j.hom)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  erw [← hn]
  simp only [realizationShiftSingleChainHom, Functor.map_comp, Category.assoc, Iso.trans_hom,
    Iso.app_hom, Functor.mapIso_hom, Iso.symm_hom]
  have hi : ((DerivedCategory.singleFunctorIsoCompQ
      (proEtaleRingModules T (proEtaleConstantRing T A))
      0).app M).inv = 𝟙 _ := rfl
  rw [hi]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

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

/-- The inverse of `realizationRepresentativesTensorIso` is the comparison `μ` of `Q`. -/
theorem realizationRepresentativesTensorIso_inv_app
    (X Y : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ) (hX : realizationRepresentatives T A X)
    (hY : realizationRepresentatives T A Y) :
    (realizationRepresentativesTensorIso T A).inv.app (⟨X, hX⟩, ⟨Y, hY⟩) =
      Functor.LaxMonoidal.μ DerivedCategory.Q X Y := by
  simp only [realizationRepresentativesTensorIso, Iso.symm_inv, asIso_hom]

/-- A normalized identification `a` on a pair of realization representatives, solved for `a`. -/
theorem RealizationTensorNormalized.app_comp_map_factors
    {CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A)}
    {TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS}
    {a : Functor.uncurry.obj (ProEtale.derivedTensor 𝐌 T) ⋙ 𝐅.mapDerivedCategory ≅
      (𝐅.mapDerivedCategory.prod 𝐅.mapDerivedCategory) ⋙ CS.tensor}
    (ha : RealizationTensorNormalized T A CS TB a)
    (X Y : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ) (hX : 𝐊𝐅(X)) (hX' : 𝐅𝐓(X))
    (hY : 𝐊𝐅(Y)) (hY' : 𝐅𝐓(Y)) :
    a.hom.app (DerivedCategory.Q.obj X, DerivedCategory.Q.obj Y) ≫
      CS.tensor.map (Prod.mkHom (𝐅.mapDerivedCategoryFactors.hom.app X)
        (𝐅.mapDerivedCategoryFactors.hom.app Y)) =
    𝐅.mapDerivedCategory.map (Functor.LaxMonoidal.μ DerivedCategory.Q X Y) ≫
      𝐅.mapDerivedCategoryFactors.hom.app ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
        (Sheaf (ProEt.topology T) 𝐌)).map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ))).obj (X, Y)) ≫
      DerivedCategory.Q.map ((realizationTotalTensorIso T A).inv.app (X, Y)) ≫
      TB.comparison.hom.app (⟨_, hX⟩, ⟨_, hY⟩) := by
  have h := ha X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
  rw [← realizationRepresentativesTensorIso_inv_app T A X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩]
  rw [← cancel_epi (𝐅.mapDerivedCategory.map
    ((realizationRepresentativesTensorIso T A).hom.app (⟨X, ⟨hX, hX'⟩⟩, ⟨Y, ⟨hY, hY'⟩⟩))),
    ← Functor.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id, Category.id_comp,
    ← reassoc_of% h]
  erw [← DerivedCategory.Q.map_comp_assoc, Iso.hom_inv_id_app, CategoryTheory.Functor.map_id,
    Category.id_comp, Iso.inv_hom_id_app, Category.comp_id]

omit [Finite A] in
/-- Naturality of the K-flat total tensor comparison in the first variable. -/
theorem comparison_hom_app_comp_tensor_map
    {CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A)}
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    {K K' Y : CochainComplex (proEtaleRingModules T (proEtaleConstantRing T A)) ℤ}
    (hK : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) K)
    (hK' : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) K')
    (hY : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) Y) (f : K ⟶ K') :
    TB.comparison.hom.app (⟨K, hK⟩, ⟨Y, hY⟩) ≫
      CS.tensor.map (Prod.mkHom (DerivedCategory.Q.map f) (𝟙 _)) =
    DerivedCategory.Q.map ((𝐓𝐨𝐭).map (Prod.mkHom f (𝟙 Y))) ≫
      TB.comparison.hom.app (⟨K', hK'⟩, ⟨Y, hY⟩) := by
  have h := TB.comparison.hom.naturality (X := (⟨K, hK⟩, ⟨Y, hY⟩)) (Y := (⟨K', hK'⟩, ⟨Y, hY⟩))
    (Prod.mkHom (ObjectProperty.homMk f) (𝟙 _))
  simp only [Functor.comp_map, Functor.prod_map, WeilConjectures.coefficientKFlatInclusion,
    ObjectProperty.ι_map, ObjectProperty.homMk_hom, ObjectProperty.FullSubcategory.id_hom] at h
  refine Eq.trans ?_ h.symm
  erw [CategoryTheory.Functor.map_id]
  rfl

/-- **The right-hand side of the twist compatibility on `Q P`.** For realization representatives
`P` and `X[0]⟦2⟧`, the identification `a` at `(X[0]⟦2⟧, Q P)` followed by the identification of
`D(F)(X[0]⟦2⟧)` with `M[0]⟦2⟧` is the localization of the total tensor comparison of the
realization followed by `realizationShiftSingleChainHom`, read through the models `TB`. -/
theorem realizationTwist_rhs_Q
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (a : Functor.uncurry.obj (ProEtale.derivedTensor 𝐌 T) ⋙ 𝐅.mapDerivedCategory ≅
      (𝐅.mapDerivedCategory.prod 𝐅.mapDerivedCategory) ⋙ CS.tensor)
    (ha : RealizationTensorNormalized T A CS TB a)
    (X : Sheaf (ProEt.topology T) 𝐌) (M : proEtaleRingModules T (proEtaleConstantRing T A))
    (j : 𝐅.obj X ≅ M)
    (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ) (hP : 𝐊𝐅(P)) (hP' : 𝐅𝐓(P))
    (hS : 𝐊𝐅(((𝐒.obj X)⟦(2 : ℤ)⟧))) (hS' : 𝐅𝐓(((𝐒.obj X)⟦(2 : ℤ)⟧)))
    (hL : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) 𝐒𝐌) :
    𝐅.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (𝐒.obj X) ▷
        DerivedCategory.Q.obj P) ≫
      a.hom.app (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧, DerivedCategory.Q.obj P) ≫
      CS.tensor.map (Prod.mkHom
        ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
          ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
            (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧')
        (𝐅.mapDerivedCategoryFactors.hom.app P)) =
    𝐅.mapDerivedCategory.map (Functor.LaxMonoidal.μ DerivedCategory.Q ((𝐒.obj X)⟦(2 : ℤ)⟧) P) ≫
      𝐅.mapDerivedCategoryFactors.hom.app ((𝐒.obj X)⟦(2 : ℤ)⟧ ⊗ P) ≫
      DerivedCategory.Q.map ((realizationTotalTensorIso T A).inv.app ((𝐒.obj X)⟦(2 : ℤ)⟧, P) ≫
        (𝐓𝐨𝐭).map
          (Prod.mkHom (realizationShiftSingleChainHom T A X M j) (𝟙 _))) ≫
      TB.comparison.hom.app (⟨𝐒𝐌, hL⟩, ⟨_, hP⟩) ≫
      CS.tensor.map (Prod.mkHom ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom (𝟙 _)) := by
  have h1 := a.hom.naturality (X := (DerivedCategory.Q.obj ((𝐒.obj X)⟦(2 : ℤ)⟧),
    DerivedCategory.Q.obj P)) (Y := (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧,
    DerivedCategory.Q.obj P))
    (Prod.mkHom ((DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (𝐒.obj X)) (𝟙 _))
  have h3 := realizationShiftSingle_factors T A X M j
  have h4 := TB.comparison.hom.naturality (X := (⟨_, hS⟩, ⟨_, hP⟩))
    (Y := (⟨𝐒𝐌, hL⟩, ⟨_, hP⟩))
    (Prod.mkHom (ObjectProperty.homMk (realizationShiftSingleChainHom T A X M j)) (𝟙 _))
  dsimp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map] at h1
  simp only [ProEtale.derivedTensor, curriedTensor_map_app, curriedTensor_obj_map,
    MonoidalCategory.whiskerLeft_id] at h1
  erw [Category.comp_id] at h1
  have h2' := RealizationTensorNormalized.app_comp_map_factors T A ha _ _ hS hS' hP hP'
  rw [reassoc_of% h1]
  have hsplit : CS.tensor.map (Prod.mkHom (𝐅.mapDerivedCategory.map
        ((DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (𝐒.obj X)))
        (𝐅.mapDerivedCategory.map (𝟙 (DerivedCategory.Q.obj P)))) ≫
      CS.tensor.map (Prod.mkHom
        ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
          ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
            (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧')
        (𝐅.mapDerivedCategoryFactors.hom.app P)) =
      CS.tensor.map (Prod.mkHom (𝐅.mapDerivedCategoryFactors.hom.app ((𝐒.obj X)⟦(2 : ℤ)⟧))
        (𝐅.mapDerivedCategoryFactors.hom.app P)) ≫
      CS.tensor.map (Prod.mkHom (𝐅.mapDerivedCategoryFactors.inv.app ((𝐒.obj X)⟦(2 : ℤ)⟧) ≫
        𝐅.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso (2 : ℤ)).hom.app (𝐒.obj X)) ≫
        (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧') (𝟙 _)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext
    · simp
    · simp
  erw [hsplit]
  erw [reassoc_of% h2', h3]
  dsimp only [Functor.comp_map, Functor.prod_map, Functor.comp_obj, Functor.prod_obj] at h4
  have h4' : TB.comparison.hom.app (⟨_, hS⟩, ⟨_, hP⟩) ≫ CS.tensor.map (Prod.mkHom
      (DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j)) (𝟙 _)) =
      DerivedCategory.Q.map ((𝐓𝐨𝐭).map (Prod.mkHom (realizationShiftSingleChainHom T A X M j)
          (𝟙 _))) ≫ TB.comparison.hom.app (⟨𝐒𝐌, hL⟩, ⟨_, hP⟩) := by
    exact comparison_hom_app_comp_tensor_map T A TB _ _ _ _
  have hsplit2 : CS.tensor.map (Prod.mkHom
      (DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j) ≫
        ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫ (shiftFunctor _ (2 : ℤ)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom) (𝟙 _)) =
      CS.tensor.map (Prod.mkHom (DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j))
        (𝟙 (DerivedCategory.Q.obj ((𝐅.mapHomologicalComplex (.up ℤ)).obj P)))) ≫
      CS.tensor.map (Prod.mkHom ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
        (shiftFunctor _ (2 : ℤ)).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom (𝟙 _)) := by
    rw [← Functor.map_comp]
    congr 1
    ext
    · simp
    · simp
  erw [hsplit2, reassoc_of% h4']
  simp only [Functor.map_comp, Category.assoc]
  rfl

/-- The chain map `F(X[0]⟦2⟧ ⊗ P) ⟶ Tot(M[0]⟦2⟧, F P)` computing the twist comparison of the
realization on `Q P`: the braiding, the shift in the second variable, `P ⊗ X[0] ≅ P ⊗ X`, the
commutation of `F` with the shift, `realizationTensorRightIso` and
`mapHomologicalComplexShiftChainIso`. -/
def realizationTwistChainHom (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    (j : 𝐅.obj X ≅ M) (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ) :
    (𝐅.mapHomologicalComplex (.up ℤ)).obj ((𝐒.obj X)⟦(2 : ℤ)⟧ ⊗ P) ⟶
      (𝐓𝐨𝐭).obj (𝐒𝐌, (𝐅.mapHomologicalComplex (.up ℤ)).obj P) :=
  letI := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (ProEt.topology T)
  letI := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1} (ProEt.topology T)
  (𝐅.mapHomologicalComplex (.up ℤ)).map ((β_ ((𝐒.obj X)⟦(2 : ℤ)⟧) P).hom ≫
      (CochainComplex.mapBifunctorShift₂Iso P (𝐒.obj X) (curriedTensor _) 2).hom ≫
      ((CochainComplex.map₂HomologicalComplexFlipObjSingleIso (curriedTensor _) X).hom.app
        P)⟦(2 : ℤ)⟧') ≫
    ((𝐅.mapHomologicalComplex (.up ℤ)).commShiftIso (2 : ℤ)).hom.app
      (((tensorRight X).mapHomologicalComplex (.up ℤ)).obj P) ≫
    ((NatTrans.mapHomologicalComplex (realizationTensorRightIso T A X M j).hom (.up ℤ)).app
      P)⟦(2 : ℤ)⟧' ≫
    (WeilConjectures.mapHomologicalComplexShiftChainIso.{u + 1, u + 1, u} (ProEt.topology T)
      (proEtaleConstantRing T A) M
      (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
        (A := proEtaleConstantRing T A) M)
      (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app
        ((𝐅.mapHomologicalComplex (.up ℤ)).obj P)

end AlgebraicGeometry.ProEtale
