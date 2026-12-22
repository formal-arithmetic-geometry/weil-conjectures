/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTwistComparison
public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginProjectionComparison
public import WeilConjectures.AlgebraicGeometry.Smooth.SmoothPurityProjectiveLineTwistPullbackComparison
public import WeilConjectures.CategoryTheory.Adjunction.TensorIsoOfIsoComp
public import WeilConjectures.CategoryTheory.Functor.TwistComparisonAssembly

/-!
# The twist comparison of the comparison through its tensor isomorphism

Let `C` be the comparison from étale complexes with finite coefficients `A` on `T` to complexes of
modules over the pro-étale constant ring. In the form used by
`AlgebraicGeometry.ProEtale.SpTowerCalculus.levelTensorTwistComparison`, the twist comparison of
`C` with `K ≅ L[0]⟦2⟧` (braiding, shift, the termwise descent of the canonical comparison of
`j : Φ L ≅ M` and the twist-shift constraint of the models `TB`) is the tensor isomorphism of `C`
(`finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso`) followed by
`C K ≅ C(L[0]⟦2⟧) ≅ M[0]⟦2⟧`, provided the corresponding statement
`RealizationTwistCompatible` holds for the realization
(`AlgebraicGeometry.ProEtale.comparison_tensorTwist_eq_curriedTensorIso_of_realization`).

## Main statements

* `AlgebraicGeometry.ProEtale.curriedTensorIso_hom_app_app_eq`: the tensor isomorphism of `C`
  through the tensor comparison of `D(ν^*)`.
* `AlgebraicGeometry.ProEtale.finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso_eq_paste`
* `AlgebraicGeometry.ProEtale.comparison_tensorTwist_eq_curriedTensorIso_of_realization`

## Implementation notes

The statements are elaborated in the instance context of the tower files (the local attributes
below), and the comparison functor is unfolded by the `rfl` lemmas of the section `Unfold` before
the final transport: comparing the two spellings of the comparison inside the kernel is much more
expensive than comparing their small differing leaves.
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
local notation "𝛎" => comparisonUpperStar 𝐌 T

set_option hygiene false in
local notation "𝛋" => Functor.mapDerivedCategoryCompIso 𝛎 𝐅

set_option hygiene false in
local notation "𝐂" => finiteCoefficientIntrinsicDerivedComparison T A

/-- The tensor isomorphism of the comparison, through `C ≅ D(ν^*) ⋙ D(F)`: the tensor comparison of
`D(ν^*)` followed by `a`. -/
theorem curriedTensorIso_hom_app_app_eq
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (a : Functor.uncurry.obj (ProEtale.derivedTensor 𝐌 T) ⋙ 𝐅.mapDerivedCategory ≅
      (𝐅.mapDerivedCategory.prod 𝐅.mapDerivedCategory) ⋙ CS.tensor)
    (K N : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌)) :
    ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A T
        (curriedIsoOfUncurried a)).hom.app K).app N =
      𝛋.inv.app (K ⊗ N) ≫
        𝐅.mapDerivedCategory.map ((𝛎.mapDerivedCategoryTensorComparison.app K).app N) ≫
        a.hom.app (𝛎.mapDerivedCategory.obj K, 𝛎.mapDerivedCategory.obj N) ≫
        CS.tensor.map (Prod.mkHom (𝛋.hom.app K) (𝛋.hom.app N)) := by
  have h := Adjunction.tensorIsoOfIso_tensorCompIso_hom_app_app
    (asIso 𝛎.leftDerivedTensorComparison) 𝛎.mapDerivedCategoryTensorComparison
    (curriedIsoOfUncurried a) 𝛎.leftDerivedFunctorIsoMapDerivedCategory 𝛋 (fun K N ↦ by
      rw [Functor.mapDerivedCategoryTensorComparison_app_app, MonoidalCategory.tensorHom_def]
      rfl) K N
  simp only [curriedIsoOfUncurried_hom_app_app, Functor.curry_obj_map_app,
    Functor.curry_obj_obj_map, ← Functor.map_comp, prod_comp, Category.comp_id,
    Category.id_comp] at h
  transport_exact h


/-- The canonical comparison `(- ⊗ L) ⋙ Φ ≅ Φ ⋙ (- ⊗ M)` is the pasting of the monoidal structure
of `ν^*` and of `realizationTensorRightIso`. -/
theorem finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso_eq_paste
    (L : Sheaf T.smallEtaleTopology 𝐌) (M : proEtaleRingModules T (proEtaleConstantRing T A))
    (j : (finiteCoefficientIntrinsicComparison T A).obj L ≅ M) :
    finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T A L M j =
      (Functor.associator (tensorRight L) 𝛎 𝐅).symm ≪≫
        Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight 𝛎 L).symm 𝐅 ≪≫
        Functor.associator 𝛎 (tensorRight (𝛎.obj L)) 𝐅 ≪≫
        Functor.isoWhiskerLeft 𝛎 (realizationTensorRightIso T A (𝛎.obj L) M j) ≪≫
        (Functor.associator 𝛎 𝐅 (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
          (A := proEtaleConstantRing T A) M)).symm := by
  refine Iso.ext (NatTrans.ext (funext fun N ↦ ?_))
  simp only [finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso, realizationTensorRightIso,
    Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id]
  rfl



section Unfold

variable {T A}

theorem comparison_map_eq {X Y : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌)} (f : X ⟶ Y) :
    𝐂.map f = (𝛎 ⋙ 𝐅).mapDerivedCategory.map f := rfl

theorem comparison_commShiftIso_hom_app_eq (X : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌)) :
    ((finiteCoefficientIntrinsicComparison T A).mapDerivedCategory.commShiftIso
      (2 : ℤ)).hom.app X = ((𝛎 ⋙ 𝐅).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app X := rfl

theorem comparison_singleFunctor_hom_app_eq (L : Sheaf T.smallEtaleTopology 𝐌) :
    ((finiteCoefficientIntrinsicComparison T A).mapDerivedCategorySingleFunctor 0).hom.app L =
      ((𝛎 ⋙ 𝐅).mapDerivedCategorySingleFunctor 0).hom.app L := rfl

omit [Finite A] in
theorem derivedTensorBraiding_app_app_inv_eq
    (N X : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌)) :
    (((Etale.derivedTensorBraiding 𝐌 T).app N).app X).inv = (β_ N X).inv := rfl

omit [Finite A] in
theorem derivedTensorRightShiftIso_hom_app_eq
    (N X : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌)) :
    (Etale.derivedTensorRightShiftIso 𝐌 X 2).hom.app N =
      (((curriedTensor _).obj N).commShiftIso (2 : ℤ)).hom.app X := rfl

theorem tensorIsoOfIso_hom_app_eq (L : Sheaf T.smallEtaleTopology 𝐌) (hL : ObjectProperty.flat L)
    [PreservesFiniteLimits (tensorRight L)] [PreservesFiniteColimits (tensorRight L)]
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    (i : tensorRight L ⋙ finiteCoefficientIntrinsicComparison T A ≅
      finiteCoefficientIntrinsicComparison T A ⋙
        SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
          (A := proEtaleConstantRing T A) M)
    (N : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌)) :
    (finiteCoefficientIntrinsicDerivedComparisonTensorIsoOfIso T A L hL M i).hom.app N =
      𝐂.map ((DerivedCategory.tensorRightSingleFunctorIso L hL).hom.app N) ≫
        (Functor.mapDerivedCategorySquareIso i).hom.app N := rfl

end Unfold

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

/-- **The twist comparison of the comparison through its tensor isomorphism.** In the form of
`SpTowerCalculus.levelTensorTwistComparison`: the comparison `C` applied to
`K ⊗ᴸ N ≅ L[0]⟦2⟧ ⊗ᴸ N ≅ N ⊗ᴸ L[0]⟦2⟧ ≅ (N ⊗ᴸ L[0])⟦2⟧`, its commutation with the shift, the
termwise descent of the canonical comparison of `j` and `Ψ` is the tensor isomorphism of `C`
followed by `C K ≅ C(L[0]⟦2⟧) ≅ M[0]⟦2⟧`, provided the same holds for the realization (`hR`). -/
theorem comparison_tensorTwist_eq_curriedTensorIso_of_realization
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
    𝐂.map (((Etale.derivedTensor 𝐌 T).map eK.hom).app N ≫
        (((Etale.derivedTensorBraiding 𝐌 T).app N).app
          (((DerivedCategory.singleFunctor _ 0).obj L)⟦(2 : ℤ)⟧)).inv ≫
        (Etale.derivedTensorRightShiftIso 𝐌 ((DerivedCategory.singleFunctor _ 0).obj L) 2).hom.app
          N) ≫
      ((finiteCoefficientIntrinsicComparison T A).mapDerivedCategory.commShiftIso
        (2 : ℤ)).hom.app _ ≫
      ((finiteCoefficientIntrinsicDerivedComparisonTensorIsoOfIso T A L hL M
        (finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso T A L M j)).hom.app
          N)⟦(2 : ℤ)⟧' ≫
      (TB.mapDerivedCategoryShiftIsoTensor _ _ M
          (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
          (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app (𝐂.obj N) =
    ((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A T
        (curriedIsoOfUncurried a)).hom.app K).app N ≫
      CS.tensor.map (Prod.mkHom (𝐂.map eK.hom ≫
        ((finiteCoefficientIntrinsicComparison T A).mapDerivedCategory.commShiftIso
          (2 : ℤ)).hom.app _ ≫
        (((finiteCoefficientIntrinsicComparison T A).mapDerivedCategorySingleFunctor 0).hom.app L ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧') (𝟙 _)) := by
  have hF (X Y : Sheaf T.smallEtaleTopology 𝐌) :
      (comparisonUpperStar 𝐌 T).map (β_ X Y).hom ≫
          Functor.OplaxMonoidal.δ (comparisonUpperStar 𝐌 T) Y X =
        Functor.OplaxMonoidal.δ (comparisonUpperStar 𝐌 T) X Y ≫
          (β_ ((comparisonUpperStar 𝐌 T).obj X) ((comparisonUpperStar 𝐌 T).obj Y)).hom := by
    let : (comparisonLowerStar 𝐌 T).LaxBraided := by
      unfold comparisonLowerStar
      infer_instance
    exact ((comparisonAdjunction 𝐌 T).leftAdjointOplaxMonoidal_δ_braiding X Y).symm
  have hV := Functor.mapDerivedCategory_map_braiding_shift_tensorRightSingleFunctorIso
    (comparisonUpperStar 𝐌 T) hF L hL (ProEtale.flat_comparisonUpperStar_obj hL) N 2
  have hδ := congr_app ((comparisonUpperStar 𝐌 T).mapDerivedCategoryTensorComparison.naturality
    eK.hom) N
  have hR' := hR ((comparisonUpperStar 𝐌 T).mapDerivedCategory.obj N)
  have hκc := NatTrans.shift_app_comm 𝛋.hom (2 : ℤ) ((tensorRight L).mapDerivedCategory.obj N)
  rw [Functor.commShiftIso_comp_hom_app, Category.assoc] at hκc
  have hκc' : ((𝛎 ⋙ 𝐅).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
        ((tensorRight L).mapDerivedCategory.obj N) =
      𝛋.inv.app (((tensorRight L).mapDerivedCategory.obj N)⟦(2 : ℤ)⟧) ≫
        𝐅.mapDerivedCategory.map ((𝛎.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
          ((tensorRight L).mapDerivedCategory.obj N)) ≫
        (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app
          (𝛎.mapDerivedCategory.obj ((tensorRight L).mapDerivedCategory.obj N)) ≫
        (𝛋.hom.app ((tensorRight L).mapDerivedCategory.obj N))⟦(2 : ℤ)⟧' := by
    rw [← cancel_epi (𝛋.hom.app (((tensorRight L).mapDerivedCategory.obj N)⟦(2 : ℤ)⟧)),
      Iso.hom_inv_id_app_assoc, ← hκc]
  have hsq := Functor.mapDerivedCategorySquareIso_paste_hom_app
    (Functor.Monoidal.commTensorRight 𝛎 L).symm (realizationTensorRightIso T A (𝛎.obj L) M j) N
  have hK : 𝛋.hom.app K ≫ ((𝛎 ⋙ 𝐅).mapDerivedCategory.map eK.hom ≫
        ((𝛎 ⋙ 𝐅).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        (((𝛎 ⋙ 𝐅).mapDerivedCategorySingleFunctor 0).hom.app L ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧') =
      𝐅.mapDerivedCategory.map (𝛎.mapDerivedCategory.map eK.hom ≫
          (𝛎.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
          ((𝛎.mapDerivedCategorySingleFunctor 0).hom.app L)⟦(2 : ℤ)⟧') ≫
        (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app (𝛎.obj L) ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧' := by
    have hs :=
      Functor.mapDerivedCategoryCompIso_hom_app_comp_mapDerivedCategorySingleFunctor_hom_app
      𝛎 𝐅 L 0
    have hc := (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.naturality
      ((𝛎.mapDerivedCategorySingleFunctor 0).hom.app L)
    have hn := 𝛋.hom.naturality eK.hom
    have hk := NatTrans.shift_app_comm 𝛋.hom (2 : ℤ) ((DerivedCategory.singleFunctor _ 0).obj L)
    rw [Functor.commShiftIso_comp_hom_app, Category.assoc] at hk
    dsimp only [Functor.comp_map] at hn hc
    rw [reassoc_of% hn.symm, reassoc_of% hk.symm, ← Functor.map_comp_assoc,
      ← (shiftFunctor _ (2 : ℤ)).map_comp, reassoc_of% hs, (shiftFunctor _ (2 : ℤ)).map_comp,
      ← reassoc_of% hc]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  have hx := (DerivedCategory.singleShiftTensorIso_hom_eq L hL N 2).symm
  have hm := curriedTensorIso_hom_app_app_eq T A CS a K N
  rw [tensorIsoOfIso_hom_app_eq,
    finiteCoefficientIntrinsicComparisonTensorRightCanonicalIso_eq_paste,
    derivedTensorBraiding_app_app_inv_eq, derivedTensorRightShiftIso_hom_app_eq,
    comparison_commShiftIso_hom_app_eq, comparison_commShiftIso_hom_app_eq,
    comparison_singleFunctor_hom_app_eq]
  simp only [comparison_map_eq]
  transport_exact CategoryTheory.twistComparison_assembly' 𝛋
    (𝛎.mapDerivedCategory.commShiftIso (2 : ℤ)) (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ))
    ((𝛎 ⋙ 𝐅).mapDerivedCategory.commShiftIso (2 : ℤ))
    (Functor.mapDerivedCategorySquareIso (Functor.Monoidal.commTensorRight 𝛎 L).symm)
    (Functor.mapDerivedCategorySquareIso (realizationTensorRightIso T A (𝛎.obj L) M j))
    (Functor.mapDerivedCategorySquareIso (F₁ := tensorRight L) (F₂ := 𝛎 ⋙ 𝐅) (G₁ := 𝛎 ⋙ 𝐅)
        (G₂ := SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight 𝛎 L).symm 𝐅 ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft 𝛎 (realizationTensorRightIso T A (𝛎.obj L) M j) ≪≫
          (Functor.associator _ _ _).symm))
    (ProEtale.derivedTensor 𝐌 T) CS.tensor a
    (TB.mapDerivedCategoryShiftIsoTensor _ _ M
      (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
      (SheafOfModules.siteSheafTensorRightIso _ M) 2)
    (((curriedTensor _).map eK.hom).app N) (DerivedCategory.singleShiftTensorIso L hL N 2).hom
    (β_ N (((DerivedCategory.singleFunctor _ 0).obj L)⟦(2 : ℤ)⟧)).inv
    ((((curriedTensor _).obj N).commShiftIso (2 : ℤ)).hom.app
      ((DerivedCategory.singleFunctor _ 0).obj L))
    ((DerivedCategory.tensorRightSingleFunctorIso L hL).hom.app N)
    ((𝛎.mapDerivedCategoryTensorComparison.app K).app N)
    ((𝛎.mapDerivedCategoryTensorComparison.app
      (((DerivedCategory.singleFunctor _ 0).obj L)⟦(2 : ℤ)⟧)).app N)
    eK.hom
    ((𝛎.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
      ((𝛎.mapDerivedCategorySingleFunctor 0).hom.app L)⟦(2 : ℤ)⟧')
    ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
      ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app (𝛎.obj L) ≫
        (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧')
    (DerivedCategory.singleShiftTensorIso (𝛎.obj L) (ProEtale.flat_comparisonUpperStar_obj hL)
      (𝛎.mapDerivedCategory.obj N) 2).hom
    ((𝛎 ⋙ 𝐅).mapDerivedCategory.map eK.hom ≫
        ((𝛎 ⋙ 𝐅).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        (((𝛎 ⋙ 𝐅).mapDerivedCategorySingleFunctor 0).hom.app L ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧')
    (((finiteCoefficientIntrinsicDerivedComparisonCurriedTensorIso A T
        (curriedIsoOfUncurried a)).hom.app K).app N)
    (by transport_exact hκc') (by transport_exact hsq) (by transport_exact hV)
    (by transport_exact hR') (by transport_exact hδ) hK (by transport_exact hx)
    (by transport_exact hm)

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
