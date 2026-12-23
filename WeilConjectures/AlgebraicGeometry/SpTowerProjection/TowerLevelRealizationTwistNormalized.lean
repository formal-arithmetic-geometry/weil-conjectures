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
# The twist compatibility of the pro-étale realization: normalized identifications

Let `F` be the realization of pro-étale sheaves of `A`-modules as modules over the constant ring
sheaf, `j : F X ≅ M` and `a` a normalized identification of the realized derived tensor product
with a closed tensor structure `CS` with K-flat models `TB`. These are the inputs for the
right-hand side of `AlgebraicGeometry.ProEtale.RealizationTwistCompatible` on `Q P`: `a` on a pair
of realization representatives, solved for `a`, and the naturality of the K-flat tensor
comparison of `TB`.

## Main statements

* `AlgebraicGeometry.ProEtale.RealizationTensorNormalized.app_comp_map_factors`
* `AlgebraicGeometry.ProEtale.comparison_hom_app_comp_tensor_map`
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
    𝐅.mapDerivedCategory.map ((realizationRepresentativesTensorIso T A).inv.app
        (⟨X, ⟨hX, hX'⟩⟩, ⟨Y, ⟨hY, hY'⟩⟩)) ≫
      𝐅.mapDerivedCategoryFactors.hom.app ((Functor.uncurry.obj ((MonoidalCategory.curriedTensor
        (Sheaf (ProEt.topology T) 𝐌)).map₂HomologicalComplex (.up ℤ) (.up ℤ) (.up ℤ))).obj (X, Y)) ≫
      DerivedCategory.Q.map ((realizationTotalTensorIso T A).inv.app (X, Y)) ≫
      TB.comparison.hom.app (⟨_, hX⟩, ⟨_, hY⟩) := by
  have h := ha X Y ⟨hX, hX'⟩ ⟨hY, hY'⟩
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

end AlgebraicGeometry.ProEtale
