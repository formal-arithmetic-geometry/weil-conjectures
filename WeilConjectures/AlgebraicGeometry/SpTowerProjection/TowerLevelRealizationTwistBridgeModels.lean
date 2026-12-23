/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistBridge

/-!
# The twist compatibility of the pro-étale realization: the bridge, second half

The comparison `μ` of the localization and the total tensor comparison of the realization, in the
form of the left-hand side, are replaced by `realizationRepresentativesTensorIso` and
`realizationTotalTensorIso`, in the form of the right-hand side
(`AlgebraicGeometry.ProEtale.realizationTwist_bridge`).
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
/-- The chain description of the left-hand side of the twist compatibility, with
`realizationRepresentativesTensorIso` and `realizationTotalTensorIso`. -/
theorem realizationTwist_bridge (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    (j : 𝐅.obj X ≅ M) (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ)
    (hP : 𝐊𝐅(P)) (hP' : 𝐅𝐓(P))
    (hS : 𝐊𝐅(CochainComplex.singleShift X 2)) (hS' : 𝐅𝐓(CochainComplex.singleShift X 2)) :
    𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftμ X P 2) ≫
      𝐅.mapDerivedCategoryFactors.hom.app (CochainComplex.singleShift X 2 ⊗ P) ≫
      DerivedCategory.Q.map
        ((realizationTotalTensorIso' T A (CochainComplex.singleShift X 2) P).inv ≫
          (𝐓𝐨𝐭).map (Prod.mkHom (realizationShiftSingleChainHom T A X M j) (𝟙 _))) =
    𝐅.mapDerivedCategory.map ((realizationRepresentativesTensorIso T A).inv.app
        (⟨CochainComplex.singleShift X 2, ⟨hS, hS'⟩⟩, ⟨P, ⟨hP, hP'⟩⟩)) ≫
      𝐅.mapDerivedCategoryFactors.hom.app ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
        (Sheaf (ProEt.topology T) 𝐌)).map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ))).obj
          (CochainComplex.singleShift X 2, P)) ≫
      DerivedCategory.Q.map
        ((realizationTotalTensorIso T A).inv.app (CochainComplex.singleShift X 2, P) ≫
          (𝐓𝐨𝐭).map (Prod.mkHom (realizationShiftSingleChainHom T A X M j) (𝟙 _))) :=
  congrArg (fun x ↦ 𝐅.mapDerivedCategory.map x ≫
    𝐅.mapDerivedCategoryFactors.hom.app (CochainComplex.singleShift X 2 ⊗ P) ≫
      DerivedCategory.Q.map
        ((realizationTotalTensorIso' T A (CochainComplex.singleShift X 2) P).inv ≫
        (𝐓𝐨𝐭).map (Prod.mkHom (realizationShiftSingleChainHom T A X M j) (𝟙 _))))
      (singleShiftμ_eq_realizationRepresentativesTensorIso_inv_app T A X P ⟨hS, hS'⟩ ⟨hP, hP'⟩)

end AlgebraicGeometry.ProEtale
