/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTwistComparisonCurried
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTwistShiftHom

/-!
# The twist comparison of the comparison functor through `comparisonTwistShiftHom`

Let `C` be the comparison from étale complexes with finite coefficients `A` on `T` to complexes of
modules over the pro-étale constant ring. This file restates
`AlgebraicGeometry.ProEtale.comparison_tensorTwist_eq_curriedTensorIso_of_realization` in terms of
the two named sides `AlgebraicGeometry.ProEtale.comparisonTwistShiftHom` and
`AlgebraicGeometry.ProEtale.comparisonTensorShiftHom`
(`AlgebraicGeometry.ProEtale.comparisonTwistShiftHom_eq_comparisonTensorShiftHom`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

attribute [local instance] _root_.DerivedCategory.braidedCategory'

attribute [-instance] CategoryTheory.GrothendieckTopology.hasSheafify_of_essentiallySmall

-- The comparison functor and the étale derived tensor products use the generic abelian and
-- monoidal structures of sheaves of modules, not the transported ones.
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

set_option hygiene false in
local notation "𝐂" => finiteCoefficientIntrinsicDerivedComparison T A

set_option hygiene false in
local notation "𝛎" => comparisonUpperStar 𝐌 T

/-- `comparison_tensorTwist_eq_curriedTensorIso_of_realization`, in terms of
`comparisonTwistShiftHom` and `comparisonTensorShiftHom`. -/
theorem comparisonTwistShiftHom_eq_comparisonTensorShiftHom
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (a : Functor.uncurry.obj (ProEtale.derivedTensor 𝐌 T) ⋙ 𝐅.mapDerivedCategory ≅
      (𝐅.mapDerivedCategory.prod 𝐅.mapDerivedCategory) ⋙ CS.tensor)
    (L : Sheaf T.smallEtaleTopology 𝐌) (hL : ObjectProperty.flat L)
    [PreservesFiniteLimits (tensorRight L)] [PreservesFiniteColimits (tensorRight L)]
    [PreservesFiniteLimits (tensorRight (𝛎.obj L))]
    [PreservesFiniteColimits (tensorRight (𝛎.obj L))]
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    (j : (finiteCoefficientIntrinsicComparison T A).obj L ≅ M)
    (hR : RealizationTwistCompatible T A CS TB a (𝛎.obj L)
      (ProEtale.flat_comparisonUpperStar_obj hL) M j)
    (K : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌))
    (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj L)⟦(2 : ℤ)⟧)
    (N : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌)) :
    comparisonTwistShiftHom T A CS TB L hL M j K eK N =
      comparisonTensorShiftHom T A CS a L M j K eK N := by
  unfold comparisonTwistShiftHom comparisonTwistShiftHom₁ comparisonTwistShiftHom₂
    comparisonTensorShiftHom comparisonTwistTensorHom comparisonTwistBraidingHom
    comparisonTwistShiftRightHom comparisonCommShiftHom comparisonSingleShiftHom
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc]
  simp only [Category.assoc]
  exact comparison_tensorTwist_eq_curriedTensorIso_of_realization T A CS TB a L hL M j hR K eK N

end AlgebraicGeometry.ProEtale
