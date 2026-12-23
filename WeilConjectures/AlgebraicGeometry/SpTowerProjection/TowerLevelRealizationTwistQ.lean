/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistBridgeModels
public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistRhsModels
public import WeilConjectures.Algebra.Category.ModuleCat.Sheaf.FlatOnSiteFiniteFree

/-!
# The twist compatibility of the pro-étale realization on `Q P`

For a flat sheaf `X` with `j : F X ≅ M` and `- ⊗ M` exact, `X[0]⟦2⟧` is a realization
representative.
For a normalized identification `a` and a realization representative `P`, the two sides of
`AlgebraicGeometry.ProEtale.RealizationTwistCompatible` agree on `Q P`
(`AlgebraicGeometry.ProEtale.realizationTwist_Q`):
`realizationTwist_lhs_Q`, `realizationTwist_bridge_aux`, `realizationTwist_bridge`,
`realizationTwist_rhs_Q_aux'` and `realizationTwist_rhs_Q_aux` compute both through the same chain
map.

## Main definitions

* `AlgebraicGeometry.ProEtale.realizationSingleShiftIso`: `F(X[0]⟦2⟧) ≅ M[0]⟦2⟧`.

## Main statements

* `AlgebraicGeometry.ProEtale.realizationRepresentatives_singleShift`
* `AlgebraicGeometry.ProEtale.realizationTwist_Q`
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

/-- The realization of `X[0]⟦2⟧` is `M[0]⟦2⟧`, for `j : F X ≅ M`. -/
def realizationSingleShiftIso (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A)) (j : 𝐅.obj X ≅ M) :
    ((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj
        (CochainComplex.singleShift X 2) ≅ 𝐒𝐌 :=
  ((𝐅.mapHomologicalComplex (.up ℤ)).commShiftIso (2 : ℤ)).app
      ((HomologicalComplex.single _ (.up ℤ) 0).obj X) ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso
      ((HomologicalComplex.singleMapHomologicalComplex 𝐅 (.up ℤ) 0).app X ≪≫
        (HomologicalComplex.single _ (.up ℤ) 0).mapIso j)

omit [Finite A] in
/-- `M[0]⟦2⟧` is K-flat if `- ⊗ M` is exact. -/
theorem isKFlat_singleShift (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)] :
    CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) 𝐒𝐌 := by
  let := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (ProEt.topology T)
  let := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1} (ProEt.topology T)
  let := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing T A)
  let := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  have : PreservesFiniteLimits (tensorRight M) :=
    preservesFiniteLimits_of_natIso (SheafOfModules.siteSheafTensorRightIso _ M)
  have : PreservesFiniteColimits (tensorRight M) :=
    preservesFiniteColimits_of_natIso (SheafOfModules.siteSheafTensorRightIso _ M)
  exact WeilConjectures.isKFlatIndependentCoefficients_shift_single.{u + 1, u + 1, u}
    (ProEt.topology T) (proEtaleConstantRing T A) M 2

omit [Finite A] in
/-- The terms of `M[0]⟦2⟧` are flat if `- ⊗ M` is exact. -/
theorem flatTerms_singleShift (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)] :
    WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) 𝐒𝐌 := by
  intro p
  let := WeilConjectures.SemilinearSections.abelianSheafify.{u + 1, u, u + 1} (ProEt.topology T)
  let := WeilConjectures.SemilinearSections.locallyBijective.{u + 1, u, u + 1} (ProEt.topology T)
  by_cases hp : p + 2 = 0
  · let := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing T A)
    let := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    have e : (𝐒𝐌).X p ≅ M := HomologicalComplex.singleObjXIsoOfEq (.up ℤ) 0 M (p + 2) hp
    have hM : SheafOfModules.IsFlatOnSite (J := ProEt.topology T)
        (R := proEtaleConstantRing T A) M :=
      (exactFunctor_iff _).2 ⟨inferInstance, inferInstance⟩
    let t : tensorRight M ≅ tensorRight ((𝐒𝐌).X p) := (curriedTensor _).flip.mapIso e.symm
    exact (exactFunctor _ _).prop_of_iso
      (SheafOfModules.siteSheafTensorRightIso (proEtaleConstantRing T A) ((𝐒𝐌).X p)).symm
      ((exactFunctor _ _).prop_of_iso t ((exactFunctor _ _).prop_of_iso
        (SheafOfModules.siteSheafTensorRightIso (proEtaleConstantRing T A) M) hM))
  · exact SheafOfModules.isFlatOnSite_of_isZero _
      (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 M (p + 2) hp)

/-- `X[0]⟦2⟧` is a realization representative for `j : F X ≅ M` with `- ⊗ M` exact. -/
theorem realizationRepresentatives_singleShift (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)] (j : 𝐅.obj X ≅ M) :
    realizationRepresentatives T A (CochainComplex.singleShift X 2) :=
  ⟨isKFlatIndependentCoefficients_of_iso (realizationSingleShiftIso T A X M j).symm
      (isKFlat_singleShift T A M),
    flatTerms_of_iso (realizationSingleShiftIso T A X M j).symm (flatTerms_singleShift T A M)⟩

set_option hygiene false in
/-- The identification `σ : D(F)(X[0]⟦2⟧) ≅ M[0]⟦2⟧` of the twist compatibility. -/
local notation "𝛔" => (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
  ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
    (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧'

/-- **The twist compatibility on `Q P`.** For a realization representative `P`, the two sides of
`RealizationTwistCompatible` at `Q P` agree after precomposition with the commutation of `Q` with
the shift and postcomposition with the factorization of `D(F)`. -/
theorem realizationTwist_Q
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS) {a : _}
    (ha : RealizationTensorNormalized T A CS TB a)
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
    (hP : realizationRepresentatives T A P) :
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
    𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftWhiskerRight X P 2) ≫
      a.hom.app (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧, DerivedCategory.Q.obj P) ≫
      CS.tensor.map (Prod.mkHom 𝛔 (𝐅.mapDerivedCategoryFactors.hom.app P)) := by
  have hS := realizationRepresentatives_singleShift T A X M j
  have hL := isKFlat_singleShift T A M
  have hP₀ := realizationRepresentatives_kFlat T A P hP
  have h1 := realizationTwist_lhs_Q T A CS TB X hX M j P hP₀ hP.1 hL
  have h2 := realizationTwist_bridge_aux T A X M j P
  have h3 := realizationTwist_bridge T A X M j P hP.1 hP.2 hS.1 hS.2
  have h4 := realizationTwist_rhs_Q_aux' T A CS TB ha X M j P hP.1 hP.2 hS.1 hS.2 hL
  have h5 := realizationTwist_rhs_Q_aux T A CS a X M j P
  exact h1.trans (((reassoc_of% h2) _).trans (((reassoc_of% h3) _).trans
    (h4.symm.trans h5.symm)))

end AlgebraicGeometry.ProEtale
