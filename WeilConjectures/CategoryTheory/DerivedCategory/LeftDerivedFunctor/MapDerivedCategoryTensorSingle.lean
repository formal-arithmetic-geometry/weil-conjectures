/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryMonoidal
public import WeilConjectures.CategoryTheory.DerivedCategory.HomologyTensorColimit
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
public import WeilConjectures.AlgebraicGeometry.Tensor.TensorSingleCounit
import all WeilConjectures.AlgebraicGeometry.Upper.UpperStarTensorCochainRepresentative
import all Mathlib.Algebra.Homology.Localization

/-!
# The tensor comparison of an exact monoidal functor with an object in degree `0`

Let `F : C ⥤ D` be an exact monoidal functor between abelian monoidal categories with functorial
flat resolutions, and `c` a flat object of `C` with `F c` flat. Tensoring with `c[0]` is induced by
the exact functor `- ⊗ c` (`DerivedCategory.tensorRightSingleFunctorIso`). We show that the tensor
comparison `D(F)(K ⊗ᴸ c[0]) ⟶ D(F) K ⊗ᴸ (F c)[0]` of `D(F)`
(`CategoryTheory.Functor.mapDerivedCategoryTensorComparison`) is, through these identifications,
the derived square of the monoidal structure `(- ⊗ c) ⋙ F ≅ F ⋙ (- ⊗ F c)` of `F`
(`CategoryTheory.Functor.mapDerivedCategoryTensorComparison_app_app_singleFunctor`).

## Main statements

* `CategoryTheory.Functor.mapDerivedCategoryTensorComparison_app_app_singleFunctor`
-/

@[expose] public section

universe u u₁ u₂

open CategoryTheory Abelian Limits MonoidalCategory

namespace DerivedCategory

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]

/-- On the localization `Q P` of a complex, `tensorRightSingleFunctorIso` followed by the
factorization of `D(- ⊗ c)` is the comparison `Q P ⊗ᴸ Q(c[0]) ⟶ Q(P ⊗ c[0])` followed by
`P ⊗ c[0] ≅ P ⊗ c` (`AlgebraicGeometry.Etale.tensorSingleRepresentative`). -/
theorem tensorRightSingleFunctorIso_hom_app_Q_obj_comp
    (c : C) (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    (P : CochainComplex C ℤ) :
    (DerivedCategory.tensorRightSingleFunctorIso c hc).hom.app (DerivedCategory.Q.obj P) ≫
      (tensorRight c).mapDerivedCategoryFactors.hom.app P =
    AlgebraicGeometry.Etale.tensorSingleRepresentative c P := by
  have h₁ : (DerivedCategory.tensorRightSingleFunctorIso c hc).hom.app
      (DerivedCategory.Q.obj P) =
      (DerivedCategory.qCompTensorRightSingleFunctorIso c hc).hom.app P ≫
        ((curriedTensor _).flip.obj c).mapDerivedCategoryFactors.inv.app P := by
    simp [DerivedCategory.tensorRightSingleFunctorIso, Localization.liftNatIso,
      Localization.liftNatTrans_app]
  rw [h₁, Category.assoc]
  erw [Iso.inv_hom_id_app, Category.comp_id]
  simp only [DerivedCategory.qCompTensorRightSingleFunctorIso, NatIso.ofComponents_hom_app,
    Iso.trans_hom, whiskerLeftIso_hom, Functor.mapIso_hom,
    DerivedCategory.QObjTensorQObjIsoOfKFlatRight, tensorIso_hom, Iso.app_hom, Iso.symm_hom,
    asIso_hom, AlgebraicGeometry.Etale.tensorSingleRepresentative]
  have hs : (DerivedCategory.singleFunctorIsoCompQ C 0).hom.app c = 𝟙 _ := rfl
  rw [hs, MonoidalCategory.whiskerLeft_id]
  erw [Category.id_comp]
  congr 1
  change _ = ((DerivedCategory.quotientCompQhIso C).inv.app P ⊗ₘ
    (DerivedCategory.quotientCompQhIso C).inv.app _) ≫
    (Functor.LaxMonoidal.μ DerivedCategory.Qh ((HomotopyCategory.quotient C (.up ℤ)).obj P)
      ((HomotopyCategory.quotient C (.up ℤ)).obj _) ≫
      DerivedCategory.Qh.map (Functor.LaxMonoidal.μ (HomotopyCategory.quotient C (.up ℤ)) P _)) ≫
    (DerivedCategory.quotientCompQhIso C).hom.app _
  simp only [Category.assoc, Functor.Monoidal.μIso_hom]
  rfl

end DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [HasFunctorialFlatResolution D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [F.PreservesFlat] [F.IsLeftAdjoint] [F.Monoidal]

/-- The tensor comparison of `D(F)` is induced by the comonoidal structure of `F` on complexes,
through the factorizations `F.mapDerivedCategoryFactors`. -/
theorem mapDerivedCategoryTensorComparison_laxSquareHδ :
    AlgebraicGeometry.Etale.LaxSquareHδ (Q₁ := DerivedCategory.Q) (Q₂ := DerivedCategory.Q)
      (F := F.mapHomologicalComplex (.up ℤ)) F.mapDerivedCategoryTensorComparison
      (fun P ↦ F.mapDerivedCategoryFactors.hom.app P) :=
  AlgebraicGeometry.Etale.cochain_tensor_counit_core F F.mapDerivedCategory
    F.mapDerivedCategoryTensorComparison F.mapDerivedCategoryFactorsh.hom _
    (fun P ↦ (eq_of_heq (F.mapDerivedCategoryFactorsh_hom_app_quotient_obj P)).symm)
    (fun a b ↦ F.mapDerivedCategoryTensorComparison_app_app_comp a b)

omit [MonoidalClosed C] [BraidedCategory C] [HasFunctorialFlatResolution C] [MonoidalClosed D]
  [BraidedCategory D] [HasFunctorialFlatResolution D] [F.PreservesFlat] [F.IsLeftAdjoint] in
/-- On `Q P`, the square `mapDerivedCategorySquareIso` of `(commTensorRight F c).symm` is the
image of the termwise comonoidal structure of `F`. -/
theorem mapDerivedCategorySquareIso_commTensorRight_hom_app_Q (c : C)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    [PreservesFiniteLimits (tensorRight (F.obj c))]
    [PreservesFiniteColimits (tensorRight (F.obj c))] (P : CochainComplex C ℤ) :
    F.mapDerivedCategory.map ((tensorRight c).mapDerivedCategoryFactors.inv.app P) ≫
      (mapDerivedCategorySquareIso (Monoidal.commTensorRight F c).symm).hom.app
        (DerivedCategory.Q.obj P) ≫
      (tensorRight (F.obj c)).mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P) ≫
      (tensorRight (F.obj c)).mapDerivedCategoryFactors.hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj P) =
    F.mapDerivedCategoryFactors.hom.app (((tensorRight c).mapHomologicalComplex (.up ℤ)).obj P) ≫
      DerivedCategory.Q.map
        ((Functor.mapHomologicalComplexCompIso (Monoidal.commTensorRight F c).symm (.up ℤ) ≪≫
          (Functor.mapHomologicalComplexCompIso (Iso.refl (F ⋙ tensorRight (F.obj c)))
            (.up ℤ)).symm).hom.app P) := by
  have h₁ := mapDerivedCategoryCompIso_fac (tensorRight c) F P
  have h₂ := mapDerivedCategoryCompIso_fac F (tensorRight (F.obj c)) P
  have h₃ := mapDerivedCategoryNatIso_fac (Monoidal.commTensorRight F c).symm P
  have h₁' : F.mapDerivedCategory.map ((tensorRight c).mapDerivedCategoryFactors.inv.app P) ≫
      (mapDerivedCategoryCompIso (tensorRight c) F).hom.app (DerivedCategory.Q.obj P) =
      F.mapDerivedCategoryFactors.hom.app (((tensorRight c).mapHomologicalComplex (.up ℤ)).obj P) ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (tensorRight c ⋙ F)) (.up ℤ)).hom.app P) ≫
        (tensorRight c ⋙ F).mapDerivedCategoryFactors.inv.app P := by
    rw [← cancel_mono ((tensorRight c ⋙ F).mapDerivedCategoryFactors.hom.app P), Category.assoc,
      Category.assoc, Category.assoc, Iso.inv_hom_id_app]
    erw [Category.comp_id]
    rw [← h₁,
      Iso.hom_inv_id_app_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
      CategoryTheory.Functor.map_id, Category.id_comp]
  have h₂' : (mapDerivedCategoryCompIso F (tensorRight (F.obj c))).inv.app
      (DerivedCategory.Q.obj P) ≫
      (tensorRight (F.obj c)).mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P) ≫
      (tensorRight (F.obj c)).mapDerivedCategoryFactors.hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj P) =
      (F ⋙ tensorRight (F.obj c)).mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((Functor.mapHomologicalComplexCompIso
          (Iso.refl (F ⋙ tensorRight (F.obj c))) (.up ℤ)).inv.app P) := by
    rw [← h₂, Category.assoc, Category.assoc, Category.assoc, ← DerivedCategory.Q.map_comp,
      Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% h₁', h₂', reassoc_of% h₃]
  simp only [← DerivedCategory.Q.map_comp]
  congr 1
  rw [Iso.inv_hom_id_app_assoc, ← DerivedCategory.Q.map_comp]
  refine congrArg (fun f ↦ DerivedCategory.Q.map f) ?_
  ext n
  simp [Functor.mapHomologicalComplexCompIso]

/-- **The tensor comparison of `D(F)` with a flat object in degree `0`.** For an exact monoidal
functor `F` and a flat object `c` with `F c` flat, the tensor comparison
`D(F)(K ⊗ᴸ c[0]) ⟶ D(F) K ⊗ᴸ D(F)(c[0]) ≅ D(F) K ⊗ᴸ (F c)[0]` is, through the identifications of
`- ⊗ᴸ c[0]` and `- ⊗ᴸ (F c)[0]` with the functors induced by `- ⊗ c` and `- ⊗ F c`, the derived
square of the monoidal structure `(- ⊗ c) ⋙ F ≅ F ⋙ (- ⊗ F c)` of `F`. -/
theorem mapDerivedCategoryTensorComparison_app_app_singleFunctor (c : C)
    (hc : ObjectProperty.flat c) (hc' : ObjectProperty.flat (F.obj c))
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    [PreservesFiniteLimits (tensorRight (F.obj c))]
    [PreservesFiniteColimits (tensorRight (F.obj c))] (K : DerivedCategory C) :
    (F.mapDerivedCategoryTensorComparison.app K).app ((DerivedCategory.singleFunctor C 0).obj c) ≫
      (F.mapDerivedCategory.obj K ◁ (F.mapDerivedCategorySingleFunctor 0).hom.app c) ≫
      (DerivedCategory.tensorRightSingleFunctorIso (F.obj c) hc').hom.app
        (F.mapDerivedCategory.obj K) =
    F.mapDerivedCategory.map ((DerivedCategory.tensorRightSingleFunctorIso c hc).hom.app K) ≫
      (mapDerivedCategorySquareIso (Monoidal.commTensorRight F c).symm).hom.app K := by
  have hs : ((F.mapDerivedCategorySingleFunctor 0).app c).hom =
      F.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single C (.up ℤ) 0).obj c) ≫
        DerivedCategory.Q.map
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app c ≫
            (HomologicalComplex.single D (.up ℤ) 0).map (Iso.refl (F.obj c)).hom) := by
    rw [Iso.app_hom, ← cancel_epi (F.mapDerivedCategoryFactors.inv.app _),
      mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app,
      Iso.inv_hom_id_app_assoc]
    simp [Functor.mapCochainComplexSingleFunctor]
  have ht : Functor.OplaxMonoidal.δRightNatTrans F c ≫
      Functor.whiskerLeft F ((curriedTensor D).flip.map (Iso.refl (F.obj c)).hom) =
        (Monoidal.commTensorRight F c).symm.hom := by
    ext X
    simp
  have hQ (P : CochainComplex C ℤ) :
      (F.mapDerivedCategoryTensorComparison.app (DerivedCategory.Q.obj P)).app
          ((DerivedCategory.singleFunctor C 0).obj c) ≫
        (F.mapDerivedCategory.obj (DerivedCategory.Q.obj P) ◁
          (F.mapDerivedCategorySingleFunctor 0).hom.app c) ≫
        (DerivedCategory.tensorRightSingleFunctorIso (F.obj c) hc').hom.app
          (F.mapDerivedCategory.obj (DerivedCategory.Q.obj P)) =
      F.mapDerivedCategory.map ((DerivedCategory.tensorRightSingleFunctorIso c hc).hom.app
          (DerivedCategory.Q.obj P)) ≫
        (mapDerivedCategorySquareIso (Monoidal.commTensorRight F c).symm).hom.app
          (DerivedCategory.Q.obj P) := by
    have hsq := AlgebraicGeometry.Etale.tensor_single_cochain_counit F F.mapDerivedCategory
      F.mapDerivedCategoryTensorComparison (fun P ↦ F.mapDerivedCategoryFactors.hom.app P)
      (Iso.refl (F.obj c)) ((F.mapDerivedCategorySingleFunctor 0).app c)
      (Monoidal.commTensorRight F c).symm hs ht (F.mapDerivedCategoryTensorComparison_laxSquareHδ)
      (fun a ↦ F.mapDerivedCategoryFactors.hom.naturality a) P
    unfold AlgebraicGeometry.Etale.TensorSingleCounitSquare at hsq
    rw [← cancel_mono ((tensorRight (F.obj c)).mapDerivedCategory.map
        (F.mapDerivedCategoryFactors.hom.app P) ≫
      (tensorRight (F.obj c)).mapDerivedCategoryFactors.hom.app
        ((F.mapHomologicalComplex (.up ℤ)).obj P))]
    simp only [Category.assoc]
    erw [← (DerivedCategory.tensorRightSingleFunctorIso (F.obj c) hc').hom.naturality_assoc,
      DerivedCategory.tensorRightSingleFunctorIso_hom_app_Q_obj_comp]
    have hτ : (DerivedCategory.tensorRightSingleFunctorIso c hc).hom.app
        (DerivedCategory.Q.obj P) = AlgebraicGeometry.Etale.tensorSingleRepresentative c P ≫
          (tensorRight c).mapDerivedCategoryFactors.inv.app P := by
      rw [← DerivedCategory.tensorRightSingleFunctorIso_hom_app_Q_obj_comp c hc P]
      erw [Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
    erw [hsq]
    rw [hτ]
    have hsq2 := mapDerivedCategorySquareIso_commTensorRight_hom_app_Q F c P
    rw [← hsq2]
    exact (F.mapDerivedCategory.map_comp_assoc _ _ _).symm
  obtain ⟨P, ⟨e⟩⟩ : ∃ P, Nonempty (DerivedCategory.Q.obj P ≅ K) :=
    ⟨_, ⟨DerivedCategory.Q.objObjPreimageIso K⟩⟩
  have n₁ := congr_app (F.mapDerivedCategoryTensorComparison.naturality e.hom)
    ((DerivedCategory.singleFunctor C 0).obj c)
  have n₂ := (DerivedCategory.tensorRightSingleFunctorIso (F.obj c) hc').hom.naturality
    (F.mapDerivedCategory.map e.hom)
  have n₃ := (DerivedCategory.tensorRightSingleFunctorIso c hc).hom.naturality e.hom
  have n₄ := (mapDerivedCategorySquareIso (Monoidal.commTensorRight F c).symm).hom.naturality e.hom
  dsimp at n₁ n₂ n₃ n₄
  rw [← cancel_epi (F.mapDerivedCategory.map (e.hom ▷ (DerivedCategory.singleFunctor C 0).obj c))]
  rw [reassoc_of% n₁, ← whisker_exchange_assoc]
  erw [n₂]
  rw [← Functor.map_comp_assoc]
  erw [n₃]
  rw [Functor.map_comp_assoc, reassoc_of% (hQ P)]
  congr 1
  exact n₄.symm

end CategoryTheory.Functor
