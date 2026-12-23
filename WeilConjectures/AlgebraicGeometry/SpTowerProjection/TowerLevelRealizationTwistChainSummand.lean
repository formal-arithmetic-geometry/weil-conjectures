/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistRhsModels
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleShiftTensorChain
/-!
# The chain identity of the twist compatibility: the summands

The total tensor comparison of the realization, written with the realization equivalence and the
tensor product of complexes (`AlgebraicGeometry.ProEtale.realizationTotalTensorIso'`), on
summands; and the left-hand side of the chain identity `realizationTwistChain_eq` on the summand
of degree `(-2, k + 2)` (`AlgebraicGeometry.ProEtale.realizationTwistChain_summand_left`).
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
/-- The total tensor comparison of the realization, `Tot(F K, F L) ≅ F(K ⊗ L)`. -/
def realizationTotalTensorIso' (K L : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ) :
    (𝐓𝐨𝐭).obj ((𝐅.mapHomologicalComplex (.up ℤ)).obj K, (𝐅.mapHomologicalComplex (.up ℤ)).obj L) ≅
      (𝐅.mapHomologicalComplex (.up ℤ)).obj (K ⊗ L) :=
  (realizationTotalTensorIso T A).app (K, L)

/-- `realizationTotalTensorIso'` on a summand `K^p ⊗ L^q`. -/
theorem ι_realizationTotalTensorIso'_hom_f (K L : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ)
    (p q k : ℤ) (h : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (p, q) = k) :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    HomologicalComplex.ιMapBifunctor ((𝐅.mapHomologicalComplex (.up ℤ)).obj K)
        ((𝐅.mapHomologicalComplex (.up ℤ)).obj L) (curriedTensor _) (.up ℤ) p q k h ≫
      (realizationTotalTensorIso' T A K L).hom.f k =
    (realizationTensorIso T A).inv.app (K.X p, L.X q) ≫
      𝐅.map (HomologicalComplex.ιMapBifunctor K L (curriedTensor _) (.up ℤ) p q k h) :=
  ι_realizationTotalTensorIso_hom_app_f T A K L p q k h

omit [Finite A] in
/-- The total tensor product of a morphism in the first variable, on a summand. -/
theorem ι_coefficientTotalTensor_map_f
    {K K' L : CochainComplex (WeilConjectures.SemilinearSections.Mod.{u + 1, u, u + 1}
      (ProEt.topology T) (proEtaleConstantRing T A)) ℤ} (f : K ⟶ K')
    (p q k : ℤ) (h : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (p, q) = k) :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    HomologicalComplex.ιMapBifunctor K L (curriedTensor _) (.up ℤ) p q k h ≫
      ((𝐓𝐨𝐭).map (Prod.mkHom f (𝟙 L))).f k =
    (f.f p ▷ L.X q) ≫ HomologicalComplex.ιMapBifunctor K' L (curriedTensor _) (.up ℤ) p q k h := by
  let := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  simp [WeilConjectures.coefficientTotalTensor, HomologicalComplex.ι_mapBifunctorMap]

/-- The left-hand side of `realizationTwistChain_eq` on the summand of degree `(-2, k + 2)`. -/
theorem realizationTwistChain_summand_left (X : Sheaf (ProEt.topology T) 𝐌)
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    (j : 𝐅.obj X ≅ M) (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ) (k : ℤ)
    (hpq : (ComplexShape.up ℤ).π (.up ℤ) (.up ℤ) (-2, k + 2) = k) :
    letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
    HomologicalComplex.ιMapBifunctor
        ((𝐅.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.singleShift X 2))
        ((𝐅.mapHomologicalComplex (.up ℤ)).obj P) (curriedTensor _) (.up ℤ) (-2) (k + 2) k hpq ≫
      ((realizationTotalTensorIso' T A (CochainComplex.singleShift X 2) P).hom ≫
        𝐅.singleShiftTensorChainHom
          (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M) X
          (realizationTensorRightIso T A X M j) P 2).f k =
      (realizationTensorIso T A).inv.app ((CochainComplex.singleShift X 2).X (-2), P.X (k + 2)) ≫
        𝐅.map ((CochainComplex.singleShiftXIso X 2).hom ▷ P.X (k + 2) ≫ (β_ X (P.X (k + 2))).hom) ≫
        (realizationTensorRightIso T A X M j).hom.app (P.X (k + 2)) := by
  rw [HomologicalComplex.comp_f, reassoc_of% (ι_realizationTotalTensorIso'_hom_f T A
    (CochainComplex.singleShift X 2) P (-2) (k + 2) k hpq)]
  exact congrArg _ (Functor.ι_singleShiftTensorChainHom_f 𝐅 _ X
    (realizationTensorRightIso T A X M j) P 2 k)

end AlgebraicGeometry.ProEtale
