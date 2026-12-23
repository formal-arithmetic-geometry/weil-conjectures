/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Shift.Basic

/-!
# Notation for the twist compatibility of the realization

Scoped notation, in `AlgebraicGeometry.ProEtale.RealizationTwist`, shared by the files
`TowerLevelRealizationTwist*` proving the twist compatibility of the pro-étale realization. The
notation is not hygienic: it refers to the variables `T`, `A`, `M`, `X`, `j` and the universe `u`
of the file where it is used.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.ProEtale.RealizationTwist

set_option hygiene false in
/-- The coefficient category of finite `A`-modules. -/
scoped notation "𝐌" => ModuleCat.{u + 1} (ULift.{u + 1, u} A)

set_option hygiene false in
/-- The realization of `𝐌`-sheaves as module sheaves. -/
scoped notation "𝐅" => (sfIntrinsicModuleEquivalence T A).functor

set_option hygiene false in
/-- The complex concentrated in degree `0`. -/
scoped notation "𝐒" => (HomologicalComplex.single (Sheaf (ProEt.topology T) 𝐌) (.up ℤ) 0)

set_option hygiene false in
/-- The complex `M[0]⟦2⟧` of module sheaves. -/
scoped notation "𝐒𝐌" =>
  ((HomologicalComplex.single (proEtaleRingModules T (proEtaleConstantRing T A))
    (.up ℤ) 0).obj M)⟦(2 : ℤ)⟧

set_option hygiene false in
/-- The total tensor product of complexes of module sheaves. -/
scoped notation "𝐓𝐨𝐭" => WeilConjectures.coefficientTotalTensor.{u + 1, u + 1, u}
  (ProEt.topology T) (proEtaleConstantRing T A)

set_option hygiene false in
/-- The realization of `P` is K-flat. -/
scoped notation "𝐊𝐅(" P ")" => CochainComplex.IsKFlatIndependentCoefficients.{u + 1, u, u + 1}
  (J := ProEt.topology T) (R := proEtaleConstantRing T A)
  (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)

set_option hygiene false in
/-- The realization of `P` has flat terms. -/
scoped notation "𝐅𝐓(" P ")" => WeilConjectures.SemilinearSections.flatTerms.{u + 1, u, u + 1}
  (ProEt.topology T) (proEtaleConstantRing T A)
  (((finiteCoefficientIntrinsicRealization T A).mapHomologicalComplex (.up ℤ)).obj P)

set_option hygiene false in
/-- The identification `Q(M[0]⟦2⟧) ≅ M[0]⟦2⟧`. -/
scoped notation "𝛊" => ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
  (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom

set_option hygiene false in
/-- The identification `σ : D(F)(X[0]⟦2⟧) ≅ M[0]⟦2⟧` of the twist compatibility. -/
scoped notation "𝛔" => ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
  ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
    (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧')

end AlgebraicGeometry.ProEtale.RealizationTwist
