/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Etale.Origin.EtaleOriginTensorRightCanonical
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryTensorBraiding
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquarePaste
public import WeilConjectures.CategoryTheory.Functor.TwistComparisonAssembly
public import WeilConjectures.Algebra.Homology.Ringed.CoefficientTensorModelsSingle
public import WeilConjectures.Tactic.TransportExact

/-!
# The twist comparison of the étale to pro-étale comparison, from the realization

Let `C = D(ν^* ⋙ F)` be the comparison from étale complexes with finite coefficients `A` on a
scheme `T` to complexes of modules over the pro-étale constant ring, through the comparison
pullback `ν^*` and the realization `F`. Let `L` be a flat étale sheaf, `M` a module sheaf with
`j : F (ν^* L) ≅ M`, `Ψ : D(- ⊗ M)⟦2⟧ ≅ M[0]⟦2⟧ ⊗ -` the twist-shift constraint of K-flat models
`TB` of a closed tensor structure `CS`, and `a` an identification of the realized pro-étale
derived tensor product with `CS`.

The twist comparison of `C` with `L[0]⟦2⟧` (`DerivedCategory.singleShiftTensorIso`, the
commutation of `C` with the shift, the derived square of `(- ⊗ L) ⋙ ν^* ⋙ F ≅ ν^* ⋙ F ⋙ (- ⊗ M)`
and `Ψ`) is the tensor isomorphism of `C` (the tensor comparison of `D(ν^*)` followed by `a`)
followed by the identification of `C(L[0]⟦2⟧)` with `M[0]⟦2⟧`, provided the same holds for the
realization `D(F)` and `ν^* L`
(`AlgebraicGeometry.ProEtale.comparison_twist_eq_of_realization`). The `ν^*` part is
`Functor.mapDerivedCategory_map_braiding_shift_tensorRightSingleFunctorIso`.

## Main definitions

* `AlgebraicGeometry.ProEtale.realizationTensorRightIso`: `(- ⊗ X) ⋙ F ≅ F ⋙ (- ⊗ M)`.
* `AlgebraicGeometry.ProEtale.RealizationTwistCompatible`: the twist comparison of the realization
  `D(F)` with a flat sheaf is its tensor isomorphism.

## Main statements

* `AlgebraicGeometry.ProEtale.comparison_twist_eq_of_realization`
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

-- The instance context of the tower files (as in
-- `SmoothPurityProjectiveLineTwistPullbackComparison`), so that the statements below agree with
-- the ones they are specialized to.
attribute [local instance high] SymmetricCategory.toBraidedCategory

attribute [local instance 20000] AlgebraicGeometry.Etale.sheafBraidedCategory

attribute [-instance] CategoryTheory.sheafToPresheaf_isRightAdjoint ModuleCat.hasColimitsOfShape
  ModuleCat.hasColimitsOfSize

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

/-- The comparison `(- ⊗ X) ⋙ F ≅ F ⋙ (- ⊗ M)` of the realization `F` with the tensor products,
given `j : F X ≅ M`. -/
def realizationTensorRightIso
    (X : Sheaf (ProEt.topology T) 𝐌) (M : proEtaleRingModules T (proEtaleConstantRing T A))
    (j : 𝐅.obj X ≅ M) :
    tensorRight X ⋙ 𝐅 ≅ 𝐅 ⋙ SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M :=
  letI := SheafOfModules.isMonoidal_W_independentCoefficients (proEtaleConstantRing T A)
  letI := SheafOfModules.monoidalCategory (proEtaleConstantRing T A)
  finiteCoefficientIntrinsicRealizationTensorRightIso T A X ≪≫
    Functor.isoWhiskerLeft _ ((curriedTensor _).flip.mapIso j ≪≫
      (SheafOfModules.siteSheafTensorRightIso _ M).symm)



attribute [local instance] DerivedCategory.braidedCategory' in
/-- The twist comparison of the realization `D(F)` with a flat sheaf `X` is its tensor isomorphism:
for every `Y`, `D(F)` applied to `X[0]⟦2⟧ ⊗ᴸ Y ≅ (Y ⊗ X)⟦2⟧`
(`DerivedCategory.singleShiftTensorIso`),
followed by the commutation of `D(F)` with the shift, the derived square of
`realizationTensorRightIso` and the twist-shift constraint `Ψ` of the models `TB`, is
`a : D(F)(X[0]⟦2⟧ ⊗ᴸ Y) ≅ D(F)(X[0]⟦2⟧) ⊗ D(F) Y` followed by `D(F)(X[0]⟦2⟧) ≅ M[0]⟦2⟧`. -/
def RealizationTwistCompatible
    (CS : WeilConjectures.SemilinearSections.Closed.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A))
    (TB : WeilConjectures.SemilinearSections.Models.{u + 1, u, u + 1} (ProEt.topology T)
      (proEtaleConstantRing T A) CS)
    (a : Functor.uncurry.obj (ProEtale.derivedTensor 𝐌 T) ⋙ 𝐅.mapDerivedCategory ≅
      (𝐅.mapDerivedCategory.prod 𝐅.mapDerivedCategory) ⋙ CS.tensor)
    (X : Sheaf (ProEt.topology T) 𝐌) (hX : ObjectProperty.flat X)
    [PreservesFiniteLimits (tensorRight X)] [PreservesFiniteColimits (tensorRight X)]
    (M : proEtaleRingModules T (proEtaleConstantRing T A))
    [(SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M).Additive]
    [PreservesFiniteLimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    [PreservesFiniteColimits (SheafOfModules.siteSheafTensorRight.{u, u + 1, u + 1, u + 1}
      (A := proEtaleConstantRing T A) M)]
    (j : 𝐅.obj X ≅ M) : Prop :=
  ∀ Y : DerivedCategory (Sheaf (ProEt.topology T) 𝐌),
    𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftTensorIso X hX Y 2).hom ≫
      (𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
      ((Functor.mapDerivedCategorySquareIso (realizationTensorRightIso T A X M j)).hom.app
        Y)⟦(2 : ℤ)⟧' ≫
      (TB.mapDerivedCategoryShiftIsoTensor _ _ M
        (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
        (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app (𝐅.mapDerivedCategory.obj Y) =
    a.hom.app (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧, Y) ≫
      CS.tensor.map (Prod.mkHom
        ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
          ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
            (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧') (𝟙 _))

set_option hygiene false in
local notation "𝛎" => comparisonUpperStar 𝐌 T

set_option hygiene false in
local notation "𝛋" => Functor.mapDerivedCategoryCompIso 𝛎 𝐅

attribute [local instance] DerivedCategory.braidedCategory'

/-- The twist comparison of the comparison `C ≅ D(ν) ⋙ D(F)` through its tensor isomorphism,
given the corresponding statement for the realization `D(F)` (hypothesis `hR`). -/
theorem comparison_twist_eq_of_realization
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
    (j : 𝐅.obj (𝛎.obj L) ≅ M)
    (hR : RealizationTwistCompatible T A CS TB a (𝛎.obj L)
      (ProEtale.flat_comparisonUpperStar_obj hL) M j)
    (K : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌))
    (eK : K ⟶ ((DerivedCategory.singleFunctor _ 0).obj L)⟦(2 : ℤ)⟧)
    (N : DerivedCategory (Sheaf T.smallEtaleTopology 𝐌)) :
    (𝛎 ⋙ 𝐅).mapDerivedCategory.map (((curriedTensor _).map eK).app N) ≫
      (𝛎 ⋙ 𝐅).mapDerivedCategory.map (DerivedCategory.singleShiftTensorIso L hL N 2).hom ≫
      ((𝛎 ⋙ 𝐅).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
      ((Functor.mapDerivedCategorySquareIso (F₁ := tensorRight L) (F₂ := 𝛎 ⋙ 𝐅) (G₁ := 𝛎 ⋙ 𝐅)
        (G₂ := SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
        ((Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Functor.Monoidal.commTensorRight 𝛎 L).symm 𝐅 ≪≫
          Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft 𝛎 (realizationTensorRightIso T A (𝛎.obj L) M j) ≪≫
          (Functor.associator _ _ _).symm)).hom.app N)⟦(2 : ℤ)⟧' ≫
      (TB.mapDerivedCategoryShiftIsoTensor _ _ M
          (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
          (SheafOfModules.siteSheafTensorRightIso _ M) 2).hom.app
        ((𝛎 ⋙ 𝐅).mapDerivedCategory.obj N) =
    𝛋.inv.app (K ⊗ N) ≫
      𝐅.mapDerivedCategory.map ((𝛎.mapDerivedCategoryTensorComparison.app K).app N) ≫
      a.hom.app (𝛎.mapDerivedCategory.obj K, 𝛎.mapDerivedCategory.obj N) ≫
      CS.tensor.map (Prod.mkHom (𝛋.hom.app K ≫ (𝛎 ⋙ 𝐅).mapDerivedCategory.map eK ≫
        ((𝛎 ⋙ 𝐅).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        (((𝛎 ⋙ 𝐅).mapDerivedCategorySingleFunctor 0).hom.app L ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧') (𝛋.hom.app N)) := by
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
    eK) N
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
  have hK : 𝛋.hom.app K ≫ ((𝛎 ⋙ 𝐅).mapDerivedCategory.map eK ≫
        ((𝛎 ⋙ 𝐅).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        (((𝛎 ⋙ 𝐅).mapDerivedCategorySingleFunctor 0).hom.app L ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧') =
      𝐅.mapDerivedCategory.map (𝛎.mapDerivedCategory.map eK ≫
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
    have hn := 𝛋.hom.naturality eK
    have hk := NatTrans.shift_app_comm 𝛋.hom (2 : ℤ) ((DerivedCategory.singleFunctor _ 0).obj L)
    rw [Functor.commShiftIso_comp_hom_app, Category.assoc] at hk
    dsimp only [Functor.comp_map] at hn hc
    rw [reassoc_of% hn.symm, reassoc_of% hk.symm, ← Functor.map_comp_assoc,
      ← (shiftFunctor _ (2 : ℤ)).map_comp, reassoc_of% hs, (shiftFunctor _ (2 : ℤ)).map_comp,
      ← reassoc_of% hc]
    simp only [Functor.map_comp, Category.assoc]
    rfl
  have key := CategoryTheory.twistComparison_assembly 𝛋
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
    (((curriedTensor _).map eK).app N) (DerivedCategory.singleShiftTensorIso L hL N 2).hom
    ((𝛎.mapDerivedCategoryTensorComparison.app K).app N)
    ((𝛎.mapDerivedCategoryTensorComparison.app
      (((DerivedCategory.singleFunctor _ 0).obj L)⟦(2 : ℤ)⟧)).app N)
    eK
    ((𝛎.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
      ((𝛎.mapDerivedCategorySingleFunctor 0).hom.app L)⟦(2 : ℤ)⟧')
    ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
      ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app (𝛎.obj L) ≫
        (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧')
    (DerivedCategory.singleShiftTensorIso (𝛎.obj L) (ProEtale.flat_comparisonUpperStar_obj hL)
      (𝛎.mapDerivedCategory.obj N) 2).hom
    ((𝛎 ⋙ 𝐅).mapDerivedCategory.map eK ≫
        ((𝛎 ⋙ 𝐅).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        (((𝛎 ⋙ 𝐅).mapDerivedCategorySingleFunctor 0).hom.app L ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧')
    (by transport_exact hκc') (by transport_exact hsq) (by transport_exact hV)
    (by transport_exact hR') (by transport_exact hδ) hK
  transport_exact key

end AlgebraicGeometry.ProEtale
