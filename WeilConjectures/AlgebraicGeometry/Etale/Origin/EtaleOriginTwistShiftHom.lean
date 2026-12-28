/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTensorRightCanonical
public import WeilConjectures.Algebra.Homology.Ringed.CoefficientTensorModelsSingle
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginProjectionComparison
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackComparison

/-!
# The two sides of the twist comparison of the comparison functor

Let `C` be the comparison from étale complexes with finite coefficients `A` on `T` to complexes of
modules over the pro-étale constant ring. This file names the morphisms making up the two sides of
the twist comparison of `C` with `K ≅ L[0]⟦2⟧`:

* `AlgebraicGeometry.ProEtale.comparisonTwistShiftHom`: `C` applied to
  `K ⊗ᴸ N ≅ L[0]⟦2⟧ ⊗ᴸ N ≅ N ⊗ᴸ L[0]⟦2⟧ ≅ (N ⊗ᴸ L[0])⟦2⟧`, the commutation of `C` with the shift,
  the shifted termwise descent of the canonical comparison of `j : Φ L ≅ M` and the twist-shift
  constraint of the models `TB`;
* `AlgebraicGeometry.ProEtale.comparisonTensorShiftHom`: the tensor isomorphism of `C` followed by
  `C K ≅ C(L[0]⟦2⟧) ≅ M[0]⟦2⟧`.

They are identified in
`AlgebraicGeometry.ProEtale.comparisonTwistShiftHom_eq_comparisonTensorShiftHom`.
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

section Sides

variable (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (a : Functor.uncurry.obj (ProEtale.derivedTensor 𝐌 T) ⋙ 𝐅.mapDerivedCategory ≅
      (𝐅.mapDerivedCategory.prod 𝐅.mapDerivedCategory) ⋙ CS.tensor)
    (L : Sheaf T.smallEtaleTopology 𝐌) (hL : ObjectProperty.flat L)
    [PreservesFiniteLimits (tensorRight L)] [PreservesFiniteColimits (tensorRight L)]
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    (j : (finiteCoefficientIntrinsicComparison T A).obj L ≅ M)
    (K : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌))
    (eK : K ≅ ((DerivedCategory.singleFunctor _ 0).obj L)⟦(2 : ℤ)⟧)
    (N : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌))

/-- `C` applied to `eK ⊗ N : K ⊗ᴸ N ⟶ L[0]⟦2⟧ ⊗ᴸ N`. -/
def comparisonTwistTensorHom := 𝐂.map (((Etale.derivedTensor 𝐌 T).map eK.hom).app N)

/-- `C` applied to the braiding `L[0]⟦2⟧ ⊗ᴸ N ≅ N ⊗ᴸ L[0]⟦2⟧`. -/
def comparisonTwistBraidingHom :=
  𝐂.map (((Etale.derivedTensorBraiding 𝐌 T).app N).app
    (((DerivedCategory.singleFunctor _ 0).obj L)⟦(2 : ℤ)⟧)).inv

/-- `C` applied to `N ⊗ᴸ L[0]⟦2⟧ ≅ (N ⊗ᴸ L[0])⟦2⟧`. -/
def comparisonTwistShiftRightHom :=
  𝐂.map ((Etale.derivedTensorRightShiftIso 𝐌 ((DerivedCategory.singleFunctor _ 0).obj L)
    2).hom.app N)

/-- The commutation of `C` with the shift by two at `Z`. -/
def comparisonCommShiftHom (Z : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌)) :=
  ((finiteCoefficientIntrinsicComparison T A).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app Z

/-- `C(L[0])⟦2⟧ ≅ (Φ L)[0]⟦2⟧ ≅ M[0]⟦2⟧`. -/
def comparisonSingleShiftHom :=
  (((finiteCoefficientIntrinsicComparison T A).mapDerivedCategorySingleFunctor 0).hom.app L ≫
    (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧'

/-- The étale part of `comparisonTwistShiftHom`: the comparison `C` applied to
`K ⊗ᴸ N ≅ (N ⊗ᴸ L[0])⟦2⟧`, followed by the commutation of `C` with the shift. -/
def comparisonTwistShiftHom₁ :=
  comparisonTwistTensorHom T A L K eK N ≫ comparisonTwistBraidingHom T A L N ≫
    comparisonTwistShiftRightHom T A L N ≫
    comparisonCommShiftHom T A ((Etale.derivedTensorRight 𝐌 T
      ((DerivedCategory.singleFunctor _ 0).obj L)).obj N)

/-- The pro-étale part of `comparisonTwistShiftHom`: the shifted termwise descent of the canonical
comparison of `j`, followed by the twist-shift constraint of the models `TB`. -/
def comparisonTwistShiftHom₂ :=
  ((finiteCoefficientIntrinsicDerivedComparisonTensorIsoOfIso T A L hL M
      (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T A L M j)).hom.app
        N)⟦(2 : ℤ)⟧' ≫
    (TB.mapDerivedCategoryShiftIsoTensor _ _ M
        (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
        (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app (𝐂.obj N)

/-- The twist comparison of the comparison `C` with `K ≅ L[0]⟦2⟧`, followed by the twist-shift
constraint of the models `TB`: the left-hand side of
`comparison_tensorTwist_eq_curriedTensorIso_of_realization`. -/
def comparisonTwistShiftHom :=
  comparisonTwistShiftHom₁ T A L K eK N ≫ comparisonTwistShiftHom₂ T A CS TB L hL M j N

/-- The tensor isomorphism of the comparison `C` at `(K, N)` followed by
`C K ≅ C(L[0]⟦2⟧) ≅ M[0]⟦2⟧`: the right-hand side of
`comparison_tensorTwist_eq_curriedTensorIso_of_realization`. -/
def comparisonTensorShiftHom :=
  ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A T
      (curriedIsoOfUncurried a)).hom.app K).app N ≫
    CS.tensor.map (Prod.mkHom (𝐂.map eK.hom ≫
      comparisonCommShiftHom T A ((DerivedCategory.singleFunctor _ 0).obj L) ≫
      comparisonSingleShiftHom T A L M j) (𝟙 _))

end Sides

end AlgebraicGeometry.ProEtale
