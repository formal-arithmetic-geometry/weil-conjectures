/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryMonoidal
public import WeilConjectures.SixFunctors.Etale.Derived.TensorSheaf
public import WeilConjectures.SixFunctors.ProEtale.Comparison.Monoidal
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.Comparison
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.TensorSheaf

/-!
# The derived tensor product with a sheaf and the comparison pullback

Let `c_X` be an étale sheaf and `c'_X` a pro-étale sheaf on a scheme `X`, and let
`κ : ν^* c_X ⟶ c'_X` be a morphism. The comparison
`ν^*(P ⊗ c_X) ⟶ ν^* P ⊗ ν^* c_X ⟶ ν^* P ⊗ c'_X` induces a natural transformation
`ν^* (K ⊗ᴸ c_X) ⟶ ν^* K ⊗ᴸ c'_X` of left derived functors, where `- ⊗ᴸ c` is the left derived
functor of `- ⊗ c` and `ν^*` is the (exact) comparison pullback. Through `L(- ⊗ c) ≅ - ⊗ᴸ c`,
it is the tensor comparison `ν^* (K ⊗ᴸ c_X) ⟶ ν^* K ⊗ᴸ ν^* c_X` of `ν^*`
(`CategoryTheory.Functor.mapDerivedCategoryTensorComparison`) followed by `ν^* c_X ⟶ c'_X`.

This is the counterpart for the comparison pullback of the pullback statements of
`WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.TensorSheaf`. As there, the
constructions are made for a general coefficient category `A`.

## Main definitions and results

- `AlgebraicGeometry.ProEtale.leftDerivedTensorRightComparisonUpperStarMap`: the comparison
  `ν^* (K ⊗ᴸ c_X) ⟶ ν^* K ⊗ᴸ c'_X` induced by `κ`.
- `AlgebraicGeometry.ProEtale.leftDerivedTensorRightComparisonUpperStarMap_app_comp`: its
  identification with the tensor comparison of `ν^*`.
-/

@[expose] public section

universe u' u

open CategoryTheory Limits MonoidalCategory HomologicalComplex Functor.OplaxMonoidal

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable {A : Type u'} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

variable {X : Scheme.{u}} {c_X : Sheaf X.smallEtaleTopology A}
  {c'_X : Sheaf (ProEt.topology X) A} (κ : (ν^*(X)[A]).obj c_X ⟶ c'_X)

/-- The comparison `ν^*(P ⊗ c_X) ⟶ ν^* P ⊗ c'_X` from étale to pro-étale sheaves: the
comonoidal structure of the comparison pullback followed by `κ : ν^* c_X ⟶ c'_X`. -/
noncomputable def tensorRightComparisonUpperStarMap :
    tensorRight c_X ⋙ ν^*(X)[A] ⟶ ν^*(X)[A] ⋙ tensorRight c'_X where
  app P := δ ν^*(X)[A] P c_X ≫ (_ ◁ κ)
  naturality P Q f := by
    dsimp
    rw [← δ_natural_left_assoc, Category.assoc, whisker_exchange]

variable (c_X) in
/-- The counit of `L(- ⊗ c_X) ⋙ ν^*`: the counit of `L(- ⊗ c_X)` followed by the identification
of `D(ν^*)` with `ν^*` applied levelwise. -/
noncomputable def leftDerivedTensorRightComparisonCounit :
    DerivedCategory.Qh ⋙ L(tensorRight c_X) ⋙ D(ν^*(X)[A]) ⟶
      (tensorRight c_X).mapHomotopyCategory (.up ℤ) ⋙ (ν^*(X)[A]).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh :=
  Functor.whiskerRight (tensorRight c_X).leftDerivedFunctorCounit D(ν^*(X)[A]) ≫
    Functor.whiskerLeft ((tensorRight c_X).mapHomotopyCategory (.up ℤ))
      (ν^*(X)[A]).mapDerivedCategoryFactorsh.hom

variable (c'_X) in
/-- The counit of `ν^* ⋙ L(- ⊗ c'_X)`: the identification of `D(ν^*)` with `ν^*` applied
levelwise followed by the counit of `L(- ⊗ c'_X)`. -/
noncomputable def comparisonLeftDerivedTensorRightCounit :
    DerivedCategory.Qh ⋙ D(ν^*(X)[A]) ⋙ L(tensorRight c'_X) ⟶
      (ν^*(X)[A]).mapHomotopyCategory (.up ℤ) ⋙ (tensorRight c'_X).mapHomotopyCategory (.up ℤ) ⋙
        DerivedCategory.Qh :=
  Functor.whiskerRight (ν^*(X)[A]).mapDerivedCategoryFactorsh.hom L(tensorRight c'_X) ≫
    Functor.whiskerLeft ((ν^*(X)[A]).mapHomotopyCategory (.up ℤ))
      (tensorRight c'_X).leftDerivedFunctorCounit

variable [(ν^*(X)[A]).PreservesFlat]

variable (c'_X) in
instance isLeftDerivedFunctor_comparisonLeftDerivedTensorRight :
    (D(ν^*(X)[A]) ⋙ L(tensorRight c'_X)).IsLeftDerivedFunctor
      (comparisonLeftDerivedTensorRightCounit c'_X) (HomotopyCategory.quasiIso _ (.up ℤ)) := by
  refine LocalizerMorphism.isLeftDerivedFunctor_of_isLeftDerivabilityStructure
    (HomotopyCategory.quasiIsoLocalizerMorphism (ν^*(X)[A]).kFlatMap) _ (fun K ↦ ?_)
  have hk (K : HomotopyCategory (Sheaf (ProEt.topology X) A) (.up ℤ))
      (hK : (HomotopyCategory.quasiIso _ (.up ℤ)).kFlat K) :
      IsIso ((tensorRight c'_X).leftDerivedFunctorCounit.app K) := by
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    exact (tensorRight c'_X).isIso_leftDerivedFunctorCounit_app_of_kFlat K
      ((HomotopyCategory.kFlat_quotient_obj_iff K).1 hK)
  have : IsIso ((tensorRight c'_X).leftDerivedFunctorCounit.app
      (((ν^*(X)[A]).mapHomotopyCategory (.up ℤ)).obj
        ((HomotopyCategory.quasiIsoLocalizerMorphism (ν^*(X)[A]).kFlatMap).functor.obj K))) :=
    hk _ K.property
  simp only [comparisonLeftDerivedTensorRightCounit, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  infer_instance

/-- The comparison `ν^*(P ⊗ c_X) ⟶ ν^* P ⊗ c'_X` on homotopy categories. -/
noncomputable def mapHomotopyCategoryTensorRightComparisonUpperStarMap :
    (tensorRight c_X).mapHomotopyCategory (.up ℤ) ⋙ (ν^*(X)[A]).mapHomotopyCategory (.up ℤ) ⟶
      (ν^*(X)[A]).mapHomotopyCategory (.up ℤ) ⋙ (tensorRight c'_X).mapHomotopyCategory (.up ℤ) :=
  (Functor.mapHomotopyCategoryCompIso (Iso.refl _) _).hom ≫
    NatTrans.mapHomotopyCategory (tensorRightComparisonUpperStarMap κ) (.up ℤ) ≫
    (Functor.mapHomotopyCategoryCompIso (Iso.refl _) _).inv

/-- The comparison `ν^* (K ⊗ᴸ c_X) ⟶ ν^* K ⊗ᴸ c'_X` induced by the comparison
`ν^*(P ⊗ c_X) ⟶ ν^* P ⊗ c'_X` of sheaves, where `- ⊗ᴸ c` is the left derived functor of
`- ⊗ c`. -/
noncomputable def leftDerivedTensorRightComparisonUpperStarMap :
    L(tensorRight c_X) ⋙ D(ν^*(X)[A]) ⟶ D(ν^*(X)[A]) ⋙ L(tensorRight c'_X) :=
  Functor.leftDerivedNatTrans _ _ (leftDerivedTensorRightComparisonCounit c_X)
    (comparisonLeftDerivedTensorRightCounit c'_X) (HomotopyCategory.quasiIso _ (.up ℤ))
    (Functor.whiskerRight (mapHomotopyCategoryTensorRightComparisonUpperStarMap κ)
      DerivedCategory.Qh)

/-- The defining property of
`AlgebraicGeometry.ProEtale.leftDerivedTensorRightComparisonUpperStarMap`. -/
@[reassoc]
lemma leftDerivedTensorRightComparisonUpperStarMap_app_comp_counit
    (K : HomotopyCategory (Sheaf X.smallEtaleTopology A) (.up ℤ)) :
    (leftDerivedTensorRightComparisonUpperStarMap κ).app (DerivedCategory.Qh.obj K) ≫
        (comparisonLeftDerivedTensorRightCounit c'_X).app K =
      (leftDerivedTensorRightComparisonCounit c_X).app K ≫
        DerivedCategory.Qh.map ((mapHomotopyCategoryTensorRightComparisonUpperStarMap κ).app K) :=
  Functor.leftDerivedNatTrans_app _ _ _ _ _ _ K

/-- The morphism `ν^* c_X ⟶ c'_X` in the derived category induced by `κ`: the identification of
`D(ν^*)` with `ν^*` applied levelwise at `c_X`, followed by `κ`. -/
noncomputable def comparisonUpperStarDerivedSingleMap :
    D(ν^*(X)[A]).obj (Etale.derivedSingle c_X) ⟶ derivedSingle c'_X :=
  (ν^*(X)[A]).mapDerivedCategoryFactorsh.hom.app _ ≫
    DerivedCategory.Qh.map ((HomotopyCategory.quotient _ _).map
      ((singleMapHomologicalComplex ν^*(X)[A] (.up ℤ) 0).hom.app c_X ≫
        (single _ (.up ℤ) 0).map κ))

instance isIso_comparisonUpperStarDerivedSingleMap [IsIso κ] :
    IsIso (comparisonUpperStarDerivedSingleMap κ) := by
  have : IsIso ((singleMapHomologicalComplex ν^*(X)[A] (.up ℤ) 0).hom.app c_X ≫
      (single _ (.up ℤ) 0).map κ) := IsIso.comp_isIso
  dsimp only [comparisonUpperStarDerivedSingleMap]
  infer_instance

omit [Abelian.HasFunctorialFlatResolution A] [(ν^*(X)[A]).PreservesFlat] in
/-- The comparison `ν^*(K ⊗ c_X) ⟶ ν^* K ⊗ c'_X` of complexes, computed through the
identifications `K ⊗ c[0] ≅ K ⊗ c` (`CochainComplex.mapBifunctorSingle₂Iso`). -/
lemma mapHomologicalComplex_map_mapBifunctorSingle₂Iso_hom_comp_comparison
    (K : CochainComplex (Sheaf X.smallEtaleTopology A) ℤ) :
    ((ν^*(X)[A]).mapHomologicalComplex (.up ℤ)).map
        (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _) c_X K).hom ≫
      (NatTrans.mapHomologicalComplex (tensorRightComparisonUpperStarMap κ) (.up ℤ)).app K =
    mapBifunctorComparison (δNatTrans ν^*(X)[A]) (.up ℤ) K ((single _ (.up ℤ) 0).obj c_X) ≫
      (((ν^*(X)[A]).mapHomologicalComplex (.up ℤ)).obj K ◁
        ((singleMapHomologicalComplex ν^*(X)[A] (.up ℤ) 0).hom.app c_X ≫
          (single _ (.up ℤ) 0).map κ)) ≫
      (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _) c'_X
        (((ν^*(X)[A]).mapHomologicalComplex _).obj K)).hom := by
  have h₁ : ((ν^*(X)[A]).mapHomologicalComplex _).map
        (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _) c_X K).inv ≫
      mapBifunctorComparison (δNatTrans ν^*(X)[A]) (.up ℤ) K ((single _ (.up ℤ) 0).obj c_X) ≫
      (((ν^*(X)[A]).mapHomologicalComplex (.up ℤ)).obj K ◁
        (singleMapHomologicalComplex ν^*(X)[A] (.up ℤ) 0).hom.app c_X) ≫
      (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _) ((ν^*(X)[A]).obj c_X)
        (((ν^*(X)[A]).mapHomologicalComplex _).obj K)).hom =
      (NatTrans.mapHomologicalComplex (δRightNatTrans ν^*(X)[A] c_X) (.up ℤ)).app K :=
    CochainComplex.mapBifunctorComparison_δNatTrans_single₂ ν^*(X)[A] K c_X
  have h₂ : (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map κ) (.up ℤ)).app
        (((ν^*(X)[A]).mapHomologicalComplex _).obj K) ≫
      (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _) c'_X
        (((ν^*(X)[A]).mapHomologicalComplex _).obj K)).inv =
      (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _) ((ν^*(X)[A]).obj c_X)
        (((ν^*(X)[A]).mapHomologicalComplex _).obj K)).inv ≫
      (((ν^*(X)[A]).mapHomologicalComplex (.up ℤ)).obj K ◁ (single _ (.up ℤ) 0).map κ) :=
    CochainComplex.mapBifunctorSingle₂Iso_inv_naturality₂ (curriedTensor _) κ _
  have h₂' : (((ν^*(X)[A]).mapHomologicalComplex (.up ℤ)).obj K ◁ (single _ (.up ℤ) 0).map κ) ≫
      (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _) c'_X
        (((ν^*(X)[A]).mapHomologicalComplex _).obj K)).hom =
      (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _) ((ν^*(X)[A]).obj c_X)
        (((ν^*(X)[A]).mapHomologicalComplex _).obj K)).hom ≫
      (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map κ) (.up ℤ)).app
        (((ν^*(X)[A]).mapHomologicalComplex _).obj K) := by
    rw [← cancel_epi (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _)
        ((ν^*(X)[A]).obj c_X) (((ν^*(X)[A]).mapHomologicalComplex _).obj K)).inv,
      ← reassoc_of% h₂, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
  have h₃ : (NatTrans.mapHomologicalComplex (tensorRightComparisonUpperStarMap κ) (.up ℤ)).app K =
      (NatTrans.mapHomologicalComplex (δRightNatTrans ν^*(X)[A] c_X) (.up ℤ)).app K ≫
        (NatTrans.mapHomologicalComplex ((curriedTensor _).flip.map κ) (.up ℤ)).app
          (((ν^*(X)[A]).mapHomologicalComplex _).obj K) := by
    rfl
  refine (cancel_epi (((ν^*(X)[A]).mapHomologicalComplex (.up ℤ)).map
    (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor _) c_X K).inv)).1 ?_
  erw [Iso.inv_hom_id_map_assoc]
  rw [h₃, MonoidalCategory.whiskerLeft_comp, Category.assoc, h₂']
  erw [reassoc_of% h₁]

omit [Abelian.HasFunctorialFlatResolution A] [(ν^*(X)[A]).PreservesFlat] in
/-- The comparison `ν^*(P ⊗ c_X) ⟶ ν^* P ⊗ c'_X` on homotopy categories, computed through
`AlgebraicGeometry.Etale.tensorSingleIso` and `AlgebraicGeometry.ProEtale.tensorSingleIso`. -/
lemma mapHomotopyCategory_map_tensorSingleIso_hom_app_comp_comparison
    (P : HomotopyCategory (Sheaf X.smallEtaleTopology A) (.up ℤ)) :
    ((ν^*(X)[A]).mapHomotopyCategory (.up ℤ)).map ((Etale.tensorSingleIso c_X).hom.app P) ≫
        (mapHomotopyCategoryTensorRightComparisonUpperStarMap κ).app P =
      ((mapHomotopyCategoryδNatTrans (.up ℤ) ν^*(X)[A]).app P).app
          ((HomotopyCategory.quotient _ _).obj ((single _ (.up ℤ) 0).obj c_X)) ≫
        (((ν^*(X)[A]).mapHomotopyCategory (.up ℤ)).obj P ◁
          (HomotopyCategory.quotient _ _).map
            ((singleMapHomologicalComplex ν^*(X)[A] (.up ℤ) 0).hom.app c_X ≫
              (single _ (.up ℤ) 0).map κ)) ≫
        (tensorSingleIso c'_X).hom.app (((ν^*(X)[A]).mapHomotopyCategory (.up ℤ)).obj P) := by
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective P
  have hinv (K' : HomotopyCategory (Sheaf X.smallEtaleTopology A) (.up ℤ)) :
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (ν^*(X)[A] ⋙ tensorRight c'_X))
      (.up ℤ)).inv.app K' = 𝟙 _ := by
    refine (cancel_epi ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K')).1 ?_
    erw [Iso.hom_inv_id_app]
  have hw : ((ν^*(X)[A]).mapHomotopyCategory (.up ℤ)).obj
      ((HomotopyCategory.quotient _ _).obj K) ◁
      (HomotopyCategory.quotient _ _).map
        ((singleMapHomologicalComplex ν^*(X)[A] (.up ℤ) 0).hom.app c_X ≫
          (single _ (.up ℤ) 0).map κ) =
      (HomotopyCategory.quotient _ _).map (((ν^*(X)[A]).mapHomologicalComplex (.up ℤ)).obj K ◁
        ((singleMapHomologicalComplex ν^*(X)[A] (.up ℤ) 0).hom.app c_X ≫
          (single _ (.up ℤ) 0).map κ)) := rfl
  have hZ : (tensorSingleIso c'_X).hom.app
      (((ν^*(X)[A]).mapHomotopyCategory (.up ℤ)).obj ((HomotopyCategory.quotient _ _).obj K)) =
      (HomotopyCategory.quotient _ _).map (CochainComplex.mapBifunctorSingle₂Iso
        (curriedTensor _) c'_X (((ν^*(X)[A]).mapHomologicalComplex _).obj K)).hom :=
    tensorSingleIso_hom_app_quotient_obj c'_X _
  rw [Etale.tensorSingleIso_hom_app_quotient_obj,
    mapHomotopyCategoryTensorRightComparisonUpperStarMap, NatTrans.comp_app, NatTrans.comp_app,
    Functor.mapHomotopyCategoryCompIso_refl_hom_app, hinv]
  erw [Category.id_comp, Category.comp_id]
  erw [hw]
  rw [mapHomotopyCategoryδNatTrans_app_app, hZ, NatTrans.mapHomotopyCategory_app]
  have h := congrArg (HomotopyCategory.quotient (Sheaf (ProEt.topology X) A) (.up ℤ)).map
    (mapHomologicalComplex_map_mapBifunctorSingle₂Iso_hom_comp_comparison κ K)
  refine Eq.trans ?_ (h.trans ((Functor.map_comp _ _ _).trans ?_))
  · exact ((HomotopyCategory.quotient (Sheaf (ProEt.topology X) A) (.up ℤ)).map_comp _ _).symm
  · exact congrArg (_ ≫ ·) (Functor.map_comp _ _ _)

/-- **The comparison `ν^* (K ⊗ᴸ c_X) ⟶ ν^* K ⊗ᴸ c'_X` is induced by the tensor comparison of
`ν^*`**: through `L(- ⊗ c) ≅ - ⊗ᴸ c`, the comparison
`AlgebraicGeometry.ProEtale.leftDerivedTensorRightComparisonUpperStarMap` is
`ν^* (K ⊗ᴸ c_X) ⟶ ν^* K ⊗ᴸ ν^* c_X ⟶ ν^* K ⊗ᴸ c'_X`. -/
lemma leftDerivedTensorRightComparisonUpperStarMap_app_comp
    (K : DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    (leftDerivedTensorRightComparisonUpperStarMap κ).app K ≫
        (leftDerivedTensorRightIso c'_X).hom.app (D(ν^*(X)[A]).obj K) =
      D(ν^*(X)[A]).map ((Etale.leftDerivedTensorRightIso c_X).hom.app K) ≫
        (((ν^*(X)[A]).mapDerivedCategoryTensorComparison).app K).app (Etale.derivedSingle c_X) ≫
        ((derivedTensor A X).obj (D(ν^*(X)[A]).obj K)).map
          (comparisonUpperStarDerivedSingleMap κ) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := (ν^*(X)[A]).exists_kFlatMap_iso K
  have key {F G : DerivedCategory (Sheaf X.smallEtaleTopology A) ⥤
      DerivedCategory (Sheaf (ProEt.topology X) A)} (τ₁ τ₂ : F ⟶ G)
      (h : τ₁.app (DerivedCategory.Qh.obj P) = τ₂.app (DerivedCategory.Qh.obj P)) :
      τ₁.app K = τ₂.app K := by
    rw [← cancel_epi (F.map e.hom), τ₁.naturality, τ₂.naturality, h]
  refine key (leftDerivedTensorRightComparisonUpperStarMap κ ≫
    Functor.whiskerLeft D(ν^*(X)[A]) (leftDerivedTensorRightIso c'_X).hom)
    (Functor.whiskerRight (Etale.leftDerivedTensorRightIso c_X).hom D(ν^*(X)[A]) ≫
      ((ν^*(X)[A]).mapDerivedCategoryTensorComparison).flipApp (Etale.derivedSingle c_X) ≫
      Functor.whiskerLeft D(ν^*(X)[A])
        ((derivedTensor A X).flip.map (comparisonUpperStarDerivedSingleMap κ))) ?_
  dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    NatTrans.flipApp, flipFunctor_map_app_app, Functor.flip_map_app]
  have := isIso_derivedTensorSingleCounit_app c'_X hP
  let fac := (ν^*(X)[A]).mapDerivedCategoryFactorsh
  have hL : (leftDerivedTensorRightComparisonUpperStarMap κ).app (DerivedCategory.Qh.obj P) ≫
      (leftDerivedTensorRightIso c'_X).hom.app (D(ν^*(X)[A]).obj (DerivedCategory.Qh.obj P)) ≫
      ((derivedTensor A X).flip.obj (derivedSingle c'_X)).map (fac.hom.app P) ≫
      (derivedTensorSingleCounit c'_X).app (((ν^*(X)[A]).mapHomotopyCategory (.up ℤ)).obj P) =
      D(ν^*(X)[A]).map ((tensorRight c_X).leftDerivedFunctorCounit.app P) ≫
        fac.hom.app (((tensorRight c_X).mapHomotopyCategory (.up ℤ)).obj P) ≫
        DerivedCategory.Qh.map
          ((mapHomotopyCategoryTensorRightComparisonUpperStarMap κ).app P) := by
    have h := leftDerivedTensorRightComparisonUpperStarMap_app_comp_counit κ P
    rw [comparisonLeftDerivedTensorRightCounit, leftDerivedTensorRightComparisonCounit,
      NatTrans.comp_app, NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.assoc] at h
    rw [← (leftDerivedTensorRightIso c'_X).hom.naturality_assoc]
    dsimp only [Functor.comp_obj]
    rw [leftDerivedTensorRightIso_hom_app_comp]
    exact h
  rw [← cancel_mono (((derivedTensor A X).flip.obj (derivedSingle c'_X)).map (fac.hom.app P) ≫
        (derivedTensorSingleCounit c'_X).app (((ν^*(X)[A]).mapHomotopyCategory (.up ℤ)).obj P)),
    Category.assoc, hL, ← Etale.leftDerivedTensorRightIso_hom_app_comp, Functor.map_comp,
    Category.assoc, Category.assoc, cancel_epi]
  have hfac := fac.hom.naturality ((Etale.tensorSingleIso c_X).hom.app P)
  simp only [Functor.comp_map] at hfac
  rw [Etale.derivedTensorSingleCounit_app, derivedTensorSingleCounit_app, Functor.map_comp,
    Category.assoc, reassoc_of% hfac, ← Functor.map_comp]
  erw [mapHomotopyCategory_map_tensorSingleIso_hom_app_comp_comparison]
  dsimp only [Functor.flip_obj_obj, curriedTensor_obj_obj]
  rw [Functor.map_comp, Functor.map_comp, ← Functor.mapHomotopyCategory_δ,
    ← (ν^*(X)[A]).mapDerivedCategoryTensorComparison_app_app_comp_assoc]
  simp only [Category.assoc, comparisonUpperStarDerivedSingleMap, derivedTensor,
    curriedTensor_obj_map, Functor.flip_obj_map, curriedTensor_map_app]
  congr 1
  rw [whisker_exchange_assoc, MonoidalCategory.whiskerLeft_comp_assoc, tensorHom_def_assoc]
  dsimp only [Functor.comp_obj]
  rw [Functor.LaxMonoidal.μ_natural_right_assoc]

end AlgebraicGeometry.ProEtale
