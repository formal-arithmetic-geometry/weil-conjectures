/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistRhs

/-!
# The twist compatibility of the pro-étale realization: the right-hand side through the models

For a normalized identification `a` (`AlgebraicGeometry.ProEtale.RealizationTensorNormalized`) and
realization representatives `X[0]⟦2⟧` and `P`, the identification `a` at `(Q(X[0]⟦2⟧), Q P)`
followed by the localization of `realizationShiftSingleChainHom` is the localization of the total
tensor comparison of the realization followed by `realizationShiftSingleChainHom`, read through the
K-flat tensor comparison of the models `TB`
(`AlgebraicGeometry.ProEtale.realizationTwist_rhs_Q_aux'`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (T : Scheme.{u}) (A : Type u) [CommRing A] [Finite A]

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

set_option hygiene false in
/-- The identification `Q(M[0]⟦2⟧) ≅ M[0]⟦2⟧`. -/
local notation "𝛊" => ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
  (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom

/-- The second half of the right-hand side of the twist compatibility on `Q P`: the normalization
of `a` and the naturality of the K-flat tensor comparison. -/
theorem realizationTwist_rhs_Q_aux'
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS) {a : _}
    (ha : RealizationTensorNormalized T A CS TB a)
    (X : Sheaf (ProEt.topology T) 𝐌) (M : proEtaleRingModules T (proEtaleConstantRing T A))
    (j : 𝐅.obj X ≅ M) (P : CochainComplex (Sheaf (ProEt.topology T) 𝐌) ℤ)
    (hP : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A)
      ((𝐅.mapHomologicalComplex (.up ℤ)).obj P)) (hP' : 𝐅𝐓(P))
    (hS : 𝐊𝐅(CochainComplex.singleShift X 2)) (hS' : 𝐅𝐓(CochainComplex.singleShift X 2))
    (hL : CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
      (J := ProEt.topology T) (R := proEtaleConstantRing T A) 𝐒𝐌) :
    a.hom.app (DerivedCategory.Q.obj (CochainComplex.singleShift X 2), DerivedCategory.Q.obj P) ≫
      CS.tensor.map (Prod.mkHom
        (𝐅.mapDerivedCategoryFactors.hom.app (CochainComplex.singleShift X 2))
        (𝐅.mapDerivedCategoryFactors.hom.app P)) ≫
      CS.tensor.map (Prod.mkHom (DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j) ≫
        𝛊) (𝟙 _)) =
    𝐅.mapDerivedCategory.map ((realizationRepresentativesTensorIso T A).inv.app
        (⟨CochainComplex.singleShift X 2, ⟨hS, hS'⟩⟩, ⟨P, ⟨hP, hP'⟩⟩)) ≫
      𝐅.mapDerivedCategoryFactors.hom.app ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
        (Sheaf (ProEt.topology T) 𝐌)).map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ))).obj
          (CochainComplex.singleShift X 2, P)) ≫
      DerivedCategory.Q.map
        ((realizationTotalTensorIso T A).inv.app (CochainComplex.singleShift X 2, P) ≫
        (𝐓𝐨𝐭).map (Prod.mkHom (realizationShiftSingleChainHom T A X M j) (𝟙 _))) ≫
      TB.comparison.hom.app (⟨𝐒𝐌, hL⟩, ⟨_, hP⟩) ≫ CS.tensor.map (Prod.mkHom 𝛊 (𝟙 _)) := by
  have h2' := RealizationTensorNormalized.app_comp_map_factors T A ha _ _ hS hS' hP hP'
  have h4' : TB.comparison.hom.app (⟨_, hS⟩, ⟨_, hP⟩) ≫ CS.tensor.map (Prod.mkHom
      (DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j)) (𝟙 _)) =
      DerivedCategory.Q.map ((𝐓𝐨𝐭).map (Prod.mkHom (realizationShiftSingleChainHom T A X M j)
          (𝟙 _))) ≫ TB.comparison.hom.app (⟨𝐒𝐌, hL⟩, ⟨_, hP⟩) :=
    comparison_hom_app_comp_tensor_map T A TB _ _ _ _
  have hsplit2 : CS.tensor.map (Prod.mkHom
      (DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j) ≫ 𝛊) (𝟙 _)) =
      CS.tensor.map (Prod.mkHom (DerivedCategory.Q.map (realizationShiftSingleChainHom T A X M j))
        (𝟙 (DerivedCategory.Q.obj ((𝐅.mapHomologicalComplex (.up ℤ)).obj P)))) ≫
      CS.tensor.map (Prod.mkHom 𝛊 (𝟙 _)) := by
    rw [← Functor.map_comp]
    congr 1
    ext
    · simp
    · simp
  erw [reassoc_of% h2', hsplit2, reassoc_of% h4']
  simp only [Functor.map_comp, Category.assoc]
  rfl

end AlgebraicGeometry.ProEtale
