/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.SpTowerProjection.TowerLevelRealizationTwistQ

/-!
# The twist compatibility of the pro-étale realization

A normalized identification `a` of the realized pro-étale derived tensor product with a closed
tensor structure (`AlgebraicGeometry.ProEtale.RealizationTensorNormalized`) is compatible with the
twist by a flat sheaf `X` with `j : F X ≅ M` and `- ⊗ M` exact
(`AlgebraicGeometry.ProEtale.realizationTwistCompatible`). Both sides are natural, so it suffices
to compare them on `Q P` for a realization representative `P`, where they agree by
`AlgebraicGeometry.ProEtale.realizationTwist_Q`.

## Main statements

* `AlgebraicGeometry.ProEtale.realizationTwistCompatible`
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

set_option hygiene false in
/-- The identification `Q(M[0]⟦2⟧) ≅ M[0]⟦2⟧`. -/
local notation "𝛊" => ((DerivedCategory.Q.commShiftIso (2 : ℤ)).app _ ≪≫
  (shiftFunctor _ (2 : ℤ)).mapIso ((DerivedCategory.singleFunctorIsoCompQ _ 0).app M).symm).hom

/-- **The twist compatibility of the realization.** A normalized identification `a` of the
realized pro-étale derived tensor product with a closed tensor structure (in the sense of
`RealizationTensorNormalized`) satisfies `RealizationTwistCompatible` for every flat sheaf `X`
and `j : F X ≅ M` with `- ⊗ M` exact. -/
theorem realizationTwistCompatible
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
    (j : 𝐅.obj X ≅ M) : RealizationTwistCompatible T A CS TB a X hX M j := by
  intro Y
  obtain ⟨G, ⟨eG⟩⟩ : ∃ G, Nonempty (DerivedCategory.Q.obj G ≅ Y) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso Y⟩⟩
  obtain ⟨P, s, hs, hP⟩ := exists_realizationRepresentative_quasiIso T A G
  have hQ := realizationTwist_Q T A CS TB ha X hX M j P hP
  have : IsIso (DerivedCategory.Q.map s) := (DerivedCategory.isIso_Q_map_iff_quasiIso (φ := s)).2 hs
  let e : DerivedCategory.Q.obj P ≅ Y := asIso (DerivedCategory.Q.map s) ≪≫ eG
  have hLn := Functor.mapDerivedCategory_singleShiftTensorIso_naturality 𝐅
    (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M) X hX
    (realizationTensorRightIso T A X M j) 2
    (TB.mapDerivedCategoryShiftIsoTensor _ _ M
      (SheafOfModules.siteSheafTensorRight (A := proEtaleConstantRing T A) M)
      (SheafOfModules.siteSheafTensorRightIso _ M) 2) e.hom
  have hRn := a.hom.naturality (X := (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧,
    DerivedCategory.Q.obj P)) (Y := (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧, Y))
    (Prod.mkHom (𝟙 _) e.hom)
  rw [← cancel_epi (𝐅.mapDerivedCategory.map
    (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧ ◁ e.hom))]
  erw [hLn]
  dsimp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map, Prod.mkHom] at hRn
  simp only [ProEtale.derivedTensor,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, curriedTensor_obj_map] at hRn
  have hc : CS.tensor.map (𝟙 (𝐅.mapDerivedCategory.obj
        (((DerivedCategory.singleFunctor _ 0).obj X)⟦(2 : ℤ)⟧)),
        𝐅.mapDerivedCategory.map e.hom) ≫
      CS.tensor.map (Prod.mkHom ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧') (𝟙 _)) =
      CS.tensor.map (Prod.mkHom ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧') (𝟙 _)) ≫
      CS.tensor.map (Prod.mkHom (𝟙 _) (𝐅.mapDerivedCategory.map e.hom)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    ext
    · simp
    · simp
  erw [reassoc_of% hRn, hc]
  have hiso : IsIso (CS.tensor.map (Prod.mkHom (𝟙 ((DerivedCategory.singleFunctor
      (proEtaleRingModules T (proEtaleConstantRing T A)) 0).obj M⟦(2 : ℤ)⟧))
      (𝐅.mapDerivedCategory.map e.hom))) :=
    (CS.tensor.mapIso (Iso.prod (Iso.refl _) (𝐅.mapDerivedCategory.mapIso e))).isIso_hom
  simp only [Functor.curry_obj_obj_map]
  conv_rhs => rw [← Category.assoc]
  erw [cancel_mono]
  have hw : IsIso (𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftWhiskerRight X P 2)) := by
    unfold DerivedCategory.singleShiftWhiskerRight DerivedCategory.singleShiftQHom
    infer_instance
  have hf : IsIso (CS.tensor.map (Prod.mkHom (𝟙 ((DerivedCategory.singleFunctor
      (proEtaleRingModules T (proEtaleConstantRing T A)) 0).obj M⟦(2 : ℤ)⟧))
      (𝐅.mapDerivedCategoryFactors.hom.app P))) :=
    (CS.tensor.mapIso (Iso.prod (Iso.refl _) (𝐅.mapDerivedCategoryFactors.app P))).isIso_hom
  have hcomb : CS.tensor.map (Prod.mkHom ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧')
        (𝟙 (𝐅.mapDerivedCategory.obj (DerivedCategory.Q.obj P)))) ≫
      CS.tensor.map (Prod.mkHom (𝟙 _) (𝐅.mapDerivedCategoryFactors.hom.app P)) =
      CS.tensor.map (Prod.mkHom ((𝐅.mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        ((𝐅.mapDerivedCategorySingleFunctor 0).hom.app X ≫
          (DerivedCategory.singleFunctor _ 0).map j.hom)⟦(2 : ℤ)⟧')
        (𝐅.mapDerivedCategoryFactors.hom.app P)) := by
    rw [← Functor.map_comp]
    congr 1
    ext
    · simp
    · simp
  rw [← cancel_epi (𝐅.mapDerivedCategory.map (DerivedCategory.singleShiftWhiskerRight X P 2)),
    ← cancel_mono (CS.tensor.map (Prod.mkHom (𝟙 ((DerivedCategory.singleFunctor
      (proEtaleRingModules T (proEtaleConstantRing T A)) 0).obj M⟦(2 : ℤ)⟧))
      (𝐅.mapDerivedCategoryFactors.hom.app P)))]
  simp only [Category.assoc]
  erw [hcomb]
  exact hQ

end AlgebraicGeometry.ProEtale
