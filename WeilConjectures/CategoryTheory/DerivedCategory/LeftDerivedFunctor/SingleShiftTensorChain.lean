/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleShiftTensorQ
public import WeilConjectures.Mathlib.Algebra.Homology.Monoidal
/-!
# The chain map of the twist comparison through an exact functor, on summands

For an object `c`, the complex `c[0]⟦n⟧` has `c` in degree `-n`
(`CochainComplex.singleShiftXIso`). On the summand `c ⊗ P^{k+n}` of `c[0]⟦n⟧ ⊗ P` in degree `k`,
the chain map `CategoryTheory.Functor.singleShiftTensorChainHom` is the braiding followed by
`σ : (- ⊗ c) ⋙ F ≅ F ⋙ G`: the Koszul signs of the braiding and of the shift cancel
(`CategoryTheory.Functor.ι_singleShiftTensorChainHom_f`). In degree `-n`, the chain map
`F(c[0]⟦n⟧) ⟶ (F c)[0]⟦n⟧` is the identity of `F c`
(`CategoryTheory.Functor.singleShiftChainHom_f_singleShiftXIso`).

## Main definitions

* `CochainComplex.singleShiftXIso`

## Main statements

* `CochainComplex.ιMapBifunctor_mapBifunctorSingle₁Iso_hom_f`,
  `CochainComplex.ιMapBifunctor_mapBifunctorSingle₂Iso_hom_f`
* `CategoryTheory.Functor.ι_singleShiftTensorChainHom_f`
* `CategoryTheory.Functor.singleShiftChainHom_f_singleShiftXIso`
-/


@[expose] public section

universe u u₁ u₂

open CategoryTheory Abelian Limits MonoidalCategory

namespace CochainComplex

variable {C : Type*} [Category C] [Abelian C]

/-- The term of degree `-n` of `c[0]⟦n⟧` is `c`. -/
noncomputable def singleShiftXIso (c : C) (n : ℤ) : (singleShift c n).X (-n) ≅ c :=
  shiftFunctorObjXIso _ n (-n) 0 (neg_add_cancel n).symm ≪≫
    HomologicalComplex.singleObjXSelf (.up ℤ) 0 c

end CochainComplex

namespace CochainComplex

variable {C₁ C₂ D : Type*} [Category C₁] [Category C₂] [Category D] [Preadditive C₁]
  [HasZeroObject C₁] [Preadditive C₂] [Preadditive D] [HasZeroObject D]
  (F : C₁ ⥤ C₂ ⥤ D) [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]

/-- On the summand of degree `(0, m)`, the identification `mapBifunctorSingle₁Iso` is `F` applied
to the identification of the degree zero term of `c[0]` with `c`. -/
@[reassoc]
theorem ιMapBifunctor_mapBifunctorSingle₁Iso_hom_f (c : C₁) (P : CochainComplex C₂ ℤ) (m : ℤ)
    [HomologicalComplex.HasMapBifunctor ((HomologicalComplex.single C₁ (.up ℤ) 0).obj c) P F
      (.up ℤ)] :
    HomologicalComplex.ιMapBifunctor ((HomologicalComplex.single C₁ (.up ℤ) 0).obj c) P F
        (.up ℤ) 0 m m (zero_add m) ≫ (mapBifunctorSingle₁Iso F c P).hom.f m =
    (F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 c).hom).app (P.X m) := by
  rw [← cancel_epi ((F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 c).inv).app (P.X m)),
    ← NatTrans.comp_app, ← F.map_comp, Iso.inv_hom_id, F.map_id, NatTrans.id_app]
  refine Eq.trans ?_ (congrArg (fun φ ↦ φ.f m) (mapBifunctorSingle₁Iso F c P).inv_hom_id)
  rw [HomologicalComplex.comp_f, mapBifunctorSingle₁Iso_inv_f, Category.assoc]


/-- On the summand of degree `(m, 0)`, the identification `mapBifunctorSingle₂Iso` is `F` applied
to the identification of the degree zero term of `c[0]` with `c`. -/
@[reassoc]
theorem ιMapBifunctor_mapBifunctorSingle₂Iso_hom_f (F : C₂ ⥤ C₁ ⥤ D)
    [F.PreservesZeroMorphisms] [∀ X₁, (F.obj X₁).PreservesZeroMorphisms]
    [F.flip.PreservesZeroMorphisms] [∀ X₁, (F.flip.obj X₁).PreservesZeroMorphisms]
    (c : C₁) (P : CochainComplex C₂ ℤ) (m : ℤ)
    [HomologicalComplex.HasMapBifunctor P ((HomologicalComplex.single C₁ (.up ℤ) 0).obj c) F
      (.up ℤ)]
    [HomologicalComplex.HasMapBifunctor ((HomologicalComplex.single C₁ (.up ℤ) 0).obj c) P F.flip
      (.up ℤ)] :
    HomologicalComplex.ιMapBifunctor P ((HomologicalComplex.single C₁ (.up ℤ) 0).obj c) F
        (.up ℤ) m 0 m (add_zero m) ≫ (mapBifunctorSingle₂Iso F c P).hom.f m =
    (F.obj (P.X m)).map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 c).hom := by
  rw [mapBifunctorSingle₂Iso_hom, HomologicalComplex.comp_f,
    HomologicalComplex.ι_mapBifunctorFlipIso_inv_assoc]
  have hσ : (ComplexShape.up ℤ).σ (ComplexShape.up ℤ) (ComplexShape.up ℤ) m 0 = 1 := by
    simp [ComplexShape.σ]
  rw [hσ, one_smul, ιMapBifunctor_mapBifunctorSingle₁Iso_hom_f]
  rfl
end CochainComplex

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ D) [G.Additive]

omit [HasFunctorialFlatResolution C] [HasDerivedCategory D] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
/-- On the summand of degree `(-n, k + n)`, `singleShiftTensorChainHom` is `F` applied to the
identification of the degree `-n` term of `c[0]⟦n⟧` with `c` and the braiding, followed by `σ`
(the Koszul signs of the braiding and of the shift cancel). -/
theorem ι_singleShiftTensorChainHom_f (c : C) (σ : tensorRight c ⋙ F ≅ F ⋙ G)
    (P : CochainComplex C ℤ) (n k : ℤ) :
    F.map (HomologicalComplex.ιMapBifunctor (CochainComplex.singleShift c n) P (curriedTensor C)
        (.up ℤ) (-n) (k + n) k (by simp)) ≫
      (F.singleShiftTensorChainHom G c σ P n).f k =
    F.map ((CochainComplex.singleShiftXIso c n).hom ▷ P.X (k + n) ≫ (β_ c (P.X (k + n))).hom) ≫
      σ.hom.app (P.X (k + n)) := by
  simp only [singleShiftTensorChainHom, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_map_f, Functor.mapHomologicalComplex_commShiftIso_hom_app_f,
    CochainComplex.shiftFunctor_map_f', NatTrans.mapHomologicalComplex_app_f]
  erw [Category.id_comp]
  rw [← F.map_comp_assoc]
  congr 2
  have h1 := CochainComplex.Monoidal.ι_braiding_hom (K := CochainComplex.singleShift c n) (L := P)
    (-n) (k + n) k (by simp)
  have h2 := CochainComplex.ι_mapBifunctorShift₂Iso_hom_f P
    ((HomologicalComplex.single C (.up ℤ) 0).obj c) (curriedTensor C) n (k + n) (-n) k (by omega)
    0 (k + n) (by omega) rfl
  have h3 := CochainComplex.ιMapBifunctor_mapBifunctorSingle₂Iso_hom_f (curriedTensor C) c P (k + n)
  erw [reassoc_of% h1]
  rw [Preadditive.zsmul_comp, Category.assoc]
  erw [reassoc_of% h2]
  simp only [Units.smul_def, Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.assoc,
    CochainComplex.shiftFunctorObjXIso, HomologicalComplex.XIsoOfEq_rfl, Iso.refl_inv,
    Category.id_comp, CochainComplex.map₂HomologicalComplexFlipObjSingleIso_hom_app, smul_smul]
  have hs : ((-n * (k + n)).negOnePow : ℤ) * ((k + n) * n).negOnePow = 1 := by
    rw [← Units.val_mul, ← Int.negOnePow_add]
    have : -n * (k + n) + (k + n) * n = 0 := by ring
    rw [this, Int.negOnePow_zero]
    rfl
  rw [hs, one_smul]
  erw [h3]
  simp only [curriedTensor_obj_map, CochainComplex.singleShiftXIso, Iso.trans_hom,
    comp_whiskerRight, Category.assoc, BraidedCategory.braiding_naturality_left,
    BraidedCategory.braiding_naturality_left_assoc]
  rfl

end CategoryTheory.Functor

section SingleShiftX

variable {C D : Type*} [Category C] [Abelian C] [Category D] [Abelian D] (F : C ⥤ D) [F.Additive]
  [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

omit [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
/-- In degree `-n`, `singleShiftChainHom` followed by `f : F c ⟶ M` is `F` applied to the
identification of the degree `-n` term of `c[0]⟦n⟧` with `c`, followed by `f`. -/
theorem CategoryTheory.Functor.singleShiftChainHom_f_singleShiftXIso (c : C) (n : ℤ) {M : D}
    (f : F.obj c ⟶ M) :
    (F.singleShiftChainHom c n).f (-n) ≫
        (((HomologicalComplex.single D (.up ℤ) 0).map f)⟦n⟧').f (-n) ≫
        (CochainComplex.singleShiftXIso M n).hom =
      F.map (CochainComplex.singleShiftXIso c n).hom ≫ f := by
  simp only [Functor.singleShiftChainHom, CochainComplex.singleShiftXIso, HomologicalComplex.comp_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, CochainComplex.shiftFunctor_map_f',
    Iso.trans_hom, CochainComplex.shiftFunctorObjXIso, Functor.map_comp,
    Category.assoc]
  have key : ∀ (i : ℤ) (h : i = 0),
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app c).f i ≫
        ((HomologicalComplex.single D (.up ℤ) 0).map f).f i ≫
        (((HomologicalComplex.single D (.up ℤ) 0).obj M).XIsoOfEq h).hom ≫
        (HomologicalComplex.singleObjXSelf (.up ℤ) 0 M).hom =
      F.map (((HomologicalComplex.single C (.up ℤ) 0).obj c).XIsoOfEq h).hom ≫
        F.map (HomologicalComplex.singleObjXSelf (.up ℤ) 0 c).hom ≫ f := by
    rintro i rfl
    simp [HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self]
  erw [Category.id_comp]
  exact key _ _

end SingleShiftX
