/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryTensorBraiding
public import WeilConjectures.Algebra.Homology.HomotopyCategory.BraidingShift
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.ShiftComparison
public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategorySquareIsoFactors

/-!
# The twist comparison `singleShiftTensorIso` on localizations of complexes

Let `C` be a braided abelian monoidal category with functorial flat resolutions. For a K-flat
complex `P`, the comparison `μ : Q P ⊗ᴸ Q K ⟶ Q (P ⊗ K)` of the localization functor commutes
with the shifts in `K` (`DerivedCategory.whiskerLeft_commShiftIso_hom_app_comp_μ_Q`), and it is
compatible with the braidings (`DerivedCategory.braiding_hom_μ_Q`). Hence the twist comparison
`c[0]⟦n⟧ ⊗ᴸ Q P ≅ (Q P ⊗ c)⟦n⟧` (`DerivedCategory.singleShiftTensorIso`) is, on `Q P`, the
localization of the chain map `c[n] ⊗ P ⟶ P ⊗ c[n] ⟶ (P ⊗ c[0])⟦n⟧ ⟶ (P ⊗ c)⟦n⟧`
(`DerivedCategory.singleShiftTensorIso_hom_app_Q`), and similarly after an exact functor
(`CategoryTheory.Functor.mapDerivedCategory_map_singleShiftTensorIso_hom_app_Q`).
-/

@[expose] public section

universe u u₁

open CategoryTheory Abelian Limits MonoidalCategory Functor.LaxMonoidal

section SingleShift

variable {C : Type*} [Category C] [Abelian C]

/-- The complex `c[0]⟦n⟧`, the object `c` placed in degree `-n`. -/
noncomputable def CochainComplex.singleShift (c : C) (n : ℤ) : CochainComplex C ℤ :=
  ((HomologicalComplex.single C (.up ℤ) 0).obj c)⟦n⟧

variable [HasDerivedCategory C]

/-- The commutation of `Q` with the shift on `c[0]`: `Q(c[0]⟦n⟧) ⟶ c[0]⟦n⟧`. -/
noncomputable def DerivedCategory.singleShiftQHom (c : C) (n : ℤ) :
    DerivedCategory.Q.obj (CochainComplex.singleShift c n) ⟶
      ((DerivedCategory.singleFunctor C 0).obj c)⟦n⟧ :=
  (DerivedCategory.Q.commShiftIso n).hom.app ((HomologicalComplex.single C (.up ℤ) 0).obj c)

variable {D : Type*} [Category D] [Abelian D] [HasDerivedCategory D] (F : C ⥤ D) [F.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The chain map `F(c[0]⟦n⟧) ⟶ (F c)[0]⟦n⟧`: the commutation of `F` with the shift and with
`single`. -/
noncomputable def CategoryTheory.Functor.singleShiftChainHom (c : C) (n : ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.singleShift c n) ⟶
      CochainComplex.singleShift (F.obj c) n :=
  ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app
      ((HomologicalComplex.single C (.up ℤ) 0).obj c) ≫
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app c)⟦n⟧'

/-- The commutation of `D(F)` with the shift and with `single`, on `c[0]⟦n⟧`, is the localization
of `singleShiftChainHom`. -/
theorem CategoryTheory.Functor.mapDerivedCategoryFactors_inv_app_singleShift (c : C) (n : ℤ) :
    F.mapDerivedCategoryFactors.inv.app (CochainComplex.singleShift c n) ≫
      F.mapDerivedCategory.map (DerivedCategory.singleShiftQHom c n) ≫
      (F.mapDerivedCategory.commShiftIso n).hom.app _ ≫
      ((F.mapDerivedCategorySingleFunctor 0).hom.app c)⟦n⟧' =
    DerivedCategory.Q.map (F.singleShiftChainHom c n) ≫
      DerivedCategory.singleShiftQHom (F.obj c) n := by
  have h := NatTrans.shift_app_comm F.mapDerivedCategoryFactors.hom n
    ((HomologicalComplex.single C (.up ℤ) 0).obj c)
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  have hs : (F.mapDerivedCategorySingleFunctor 0).hom.app c =
      F.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single C (.up ℤ) 0).obj c) ≫
        DerivedCategory.Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app
          c) := by
    simp only [Functor.mapDerivedCategorySingleFunctor, DerivedCategory.singleFunctorIsoCompQ,
      Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom,
      Iso.symm_hom, Functor.whiskerRight_app, Functor.whiskerLeft_app,
      Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
      Iso.refl_hom, NatTrans.id_app, Functor.isoWhiskerRight_refl,
      Functor.isoWhiskerLeft_refl, Iso.refl_symm, Iso.refl_trans, Functor.comp_obj]
    erw [Category.id_comp, Category.comp_id]
  rw [← cancel_epi (F.mapDerivedCategoryFactors.hom.app (CochainComplex.singleShift c n)),
    Iso.hom_inv_id_app_assoc, hs, Functor.map_comp]
  erw [reassoc_of% h]
  have hn := (DerivedCategory.Q.commShiftIso n).hom.naturality
    ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app c)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [Functor.singleShiftChainHom, Functor.map_comp, Category.assoc]
  erw [hn]
  rfl

end SingleShift

namespace DerivedCategory

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
/-- The comparison `μ` of the localization functor `Q` is that of `Qh`, through
`quotientCompQhIso`. -/
lemma μ_Q_eq (K M : CochainComplex C ℤ) :
    μ Q K M = ((quotientCompQhIso C).inv.app K ⊗ₘ (quotientCompQhIso C).inv.app M) ≫
      μ Qh ((HomotopyCategory.quotient C _).obj K) ((HomotopyCategory.quotient C _).obj M) ≫
      (quotientCompQhIso C).hom.app (K ⊗ M) := by
  have h : μ Q K M = ((quotientCompQhIso C).inv.app K ⊗ₘ (quotientCompQhIso C).inv.app M) ≫
      (μ Qh ((HomotopyCategory.quotient C _).obj K) ((HomotopyCategory.quotient C _).obj M) ≫
      Qh.map (μ (HomotopyCategory.quotient C _) K M)) ≫ (quotientCompQhIso C).hom.app (K ⊗ M) :=
    rfl
  rw [h]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]

/-- For a K-flat object `P` of the homotopy category, the comparison `μ : Qh P ⊗ᴸ Qh Z ⟶ Qh (P ⊗ Z)`
commutes with the shifts in `Z`. -/
lemma whiskerLeft_commShiftIso_hom_app_comp_μ_Qh (P : HomotopyCategory C (.up ℤ))
    (hP : (HomotopyCategory.quasiIso C (.up ℤ)).kFlat P) (Z : HomotopyCategory C (.up ℤ)) (n : ℤ) :
    Qh.obj P ◁ (Qh.commShiftIso n).hom.app Z ≫
      (((curriedTensor _).obj (Qh.obj P)).commShiftIso n).hom.app (Qh.obj Z) ≫
      (μ Qh P Z)⟦n⟧' =
    μ Qh P (Z⟦n⟧) ≫ Qh.map ((((curriedTensor _).obj P).commShiftIso n).hom.app Z) ≫
      (Qh.commShiftIso n).hom.app (P ⊗ Z) := by
  have := commShift_tensorLeftCounit P hP
  have h := NatTrans.shift_app_comm (tensorLeftCounit P) n Z
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h
  exact h



/-- For a K-flat complex `P`, the comparison `μ : Q P ⊗ᴸ Q K ⟶ Q (P ⊗ K)` commutes with the shifts
in `K`, the shift of `P ⊗ K` in the second variable being `CochainComplex.mapBifunctorShift₂Iso`. -/
lemma whiskerLeft_commShiftIso_hom_app_comp_μ_Q (P : CochainComplex C ℤ)
    (hP : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P) (K : CochainComplex C ℤ) (n : ℤ) :
    Q.obj P ◁ (Q.commShiftIso n).hom.app K ≫
      (((curriedTensor _).obj (Q.obj P)).commShiftIso n).hom.app (Q.obj K) ≫
      (μ Q P K)⟦n⟧' =
    μ Q P (K⟦n⟧) ≫ Q.map (CochainComplex.mapBifunctorShift₂Iso P K (curriedTensor C) n).hom ≫
      (Q.commShiftIso n).hom.app (P ⊗ K) := by
  have hP' := (HomotopyCategory.kFlat_quotient_obj_iff _).2 hP
  have h₁ := whiskerLeft_commShiftIso_hom_app_comp_μ_Qh _ hP'
    ((HomotopyCategory.quotient C _).obj K) n
  rw [HomotopyCategory.tensorLeft_commShiftIso_hom_app_quotient] at h₁
  have h₂ := NatTrans.shift_app_comm ((curriedTensor (DerivedCategory C)).map
    ((quotientCompQhIso C).inv.app P)) n (Q.obj K)
  have h₃ (K : CochainComplex C ℤ) := NatTrans.shift_app_comm (quotientCompQhIso C).hom n K
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at h₃
  have h₃' : (Q.commShiftIso n).hom.app K ≫ ((quotientCompQhIso C).inv.app K)⟦n⟧' =
      (quotientCompQhIso C).inv.app (K⟦n⟧) ≫
        Qh.map (((HomotopyCategory.quotient C (.up ℤ)).commShiftIso n).hom.app K) ≫
        (Qh.commShiftIso n).hom.app _ := by
    rw [← cancel_epi ((quotientCompQhIso C).hom.app (K⟦n⟧)), Iso.hom_inv_id_app_assoc,
      ← reassoc_of% (h₃ K)]
    simp [← Functor.map_comp]
  rw [μ_Q_eq, μ_Q_eq]
  rw [MonoidalCategory.tensorHom_def, MonoidalCategory.tensorHom_def]
  simp only [Functor.map_comp, Category.assoc]
  dsimp at h₂
  rw [reassoc_of% h₂]
  erw [whisker_exchange_assoc]
  dsimp only [Functor.comp_obj]
  rw [cancel_epi]
  have hn := (((curriedTensor (DerivedCategory C)).obj
    (Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj P))).commShiftIso n).hom.naturality
    ((quotientCompQhIso C).inv.app K)
  dsimp only [Functor.comp_obj, Functor.comp_map, curriedTensor_obj_map] at hn
  erw [← reassoc_of% hn]
  erw [← MonoidalCategory.whiskerLeft_comp_assoc, h₃']
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  erw [cancel_epi]
  erw [reassoc_of% h₁]
  erw [μ_natural_right_assoc]
  erw [← Functor.map_comp_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.hom_inv_id_app,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]
  have key : Qh.map ((HomotopyCategory.quotient C _).map
        (CochainComplex.mapBifunctorShift₂Iso P K (curriedTensor C) n).hom ≫
        ((HomotopyCategory.quotient C (.up ℤ)).commShiftIso n).hom.app (P ⊗ K)) ≫
      (Qh.commShiftIso n).hom.app ((HomotopyCategory.quotient C _).obj (P ⊗ K)) ≫
      ((quotientCompQhIso C).hom.app (P ⊗ K))⟦n⟧' =
      (quotientCompQhIso C).hom.app (P ⊗ K⟦n⟧) ≫
        Q.map (CochainComplex.mapBifunctorShift₂Iso P K (curriedTensor C) n).hom ≫
        (Q.commShiftIso n).hom.app (P ⊗ K) := by
    rw [Functor.map_comp, Category.assoc, h₃]
    erw [quotientCompQhIso_hom_naturality_assoc]
    rfl
  exact congrArg (fun f ↦ μ Qh _ _ ≫ f) key

attribute [local instance] DerivedCategory.braidedCategory'

/-- The comparison `μ : Q K ⊗ᴸ Q M ⟶ Q (K ⊗ M)` is compatible with the derived braiding and the
Koszul braiding of complexes. -/
lemma braiding_hom_μ_Q (K M : CochainComplex C ℤ) :
    (β_ (Q.obj K) (Q.obj M)).hom ≫ μ Q M K = μ Q K M ≫ Q.map (β_ K M).hom := by
  rw [μ_Q_eq, μ_Q_eq]
  rw [← BraidedCategory.braiding_naturality_assoc]
  have h := DerivedCategory.braidedCategory'_braiding_hom_μ_Qh
    ((HomotopyCategory.quotient C _).obj K) ((HomotopyCategory.quotient C _).obj M)
  erw [reassoc_of% h]
  have key : Qh.map (β_ ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K)
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj M)).hom ≫
        (quotientCompQhIso C).hom.app (M ⊗ K) =
      (quotientCompQhIso C).hom.app (K ⊗ M) ≫ Q.map (β_ K M).hom :=
    quotientCompQhIso_hom_naturality (β_ K M).hom
  exact (congrArg (fun f ↦ _ ≫ μ Qh _ _ ≫ f) key).trans
    ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm)

/-- **The twist comparison on localizations of complexes.** For a flat object `c` and a K-flat
complex `P`, `singleShiftTensorIso c` at `Q P` is the localization of the braiding
`c[0]⟦n⟧ ⊗ P ≅ P ⊗ c[0]⟦n⟧`, the shift `P ⊗ c[0]⟦n⟧ ≅ (P ⊗ c[0])⟦n⟧` and
`P ⊗ c[0] ≅ P ⊗ c`, through `μ` and the commutations of `Q` with the shift. -/
lemma singleShiftTensorIso_hom_app_Q (c : C) (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    (P : CochainComplex C ℤ) (hP : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P) (n : ℤ) :
    (Q.commShiftIso n).hom.app ((HomologicalComplex.single C (.up ℤ) 0).obj c) ▷ Q.obj P ≫
      (singleShiftTensorIso c hc (Q.obj P) n).hom ≫
      ((tensorRight c).mapDerivedCategoryFactors.hom.app P)⟦n⟧' =
    μ Q _ P ≫ Q.map ((β_ _ P).hom ≫
      (CochainComplex.mapBifunctorShift₂Iso P _ (curriedTensor C) n).hom ≫
      ((CochainComplex.map₂HomologicalComplexFlipObjSingleIso (curriedTensor _) c).hom.app P)⟦n⟧') ≫
      (Q.commShiftIso n).hom.app (((tensorRight c).mapHomologicalComplex (.up ℤ)).obj P) := by
  rw [singleShiftTensorIso_hom]
  simp only [Category.assoc]
  erw [BraidedCategory.braiding_naturality_left_assoc]
  rw [← (shiftFunctor (DerivedCategory C) n).map_comp,
    tensorRightSingleFunctorIso_hom_app_Q_obj_comp,
    AlgebraicGeometry.Etale.tensorSingleRepresentative]
  erw [(shiftFunctor (DerivedCategory C) n).map_comp]
  erw [reassoc_of% (whiskerLeft_commShiftIso_hom_app_comp_μ_Q P hP
    ((HomologicalComplex.single C (.up ℤ) 0).obj c) n)]
  erw [reassoc_of% (braiding_hom_μ_Q
    ((HomologicalComplex.single C (.up ℤ) 0).obj c⟦n⟧) P)]
  have hn := (Q.commShiftIso n).hom.naturality
    ((CochainComplex.map₂HomologicalComplexFlipObjSingleIso (curriedTensor C) c).hom.app P)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [Functor.map_comp, Category.assoc]
  erw [← hn]


/-- `singleShiftTensorIso` is natural in `N`. -/
lemma singleShiftTensorIso_hom_naturality (c : C) (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    {N N' : DerivedCategory C} (f : N ⟶ N') (n : ℤ) :
    ((singleFunctor C 0).obj c)⟦n⟧ ◁ f ≫ (singleShiftTensorIso c hc N' n).hom =
      (singleShiftTensorIso c hc N n).hom ≫
        ((((curriedTensor C).flip.obj c).mapDerivedCategory.map f))⟦n⟧' := by
  have h₁ := NatTrans.shift_app_comm ((curriedTensor (DerivedCategory C)).map f) n
    ((singleFunctor C 0).obj c)
  have h₂ := (tensorRightSingleFunctorIso c hc).hom.naturality f
  dsimp only [Functor.comp_map, curriedTensor_map_app] at h₁ h₂
  rw [singleShiftTensorIso_hom, singleShiftTensorIso_hom,
    BraidedCategory.braiding_naturality_right_assoc]
  erw [← reassoc_of% h₁]
  simp only [Category.assoc]
  rw [← (shiftFunctor _ n).map_comp, ← (shiftFunctor _ n).map_comp]
  erw [h₂]
end DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [HasFunctorialFlatResolution C]
  {D : Type u₂} [Category D] [Abelian D] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (G : D ⥤ D) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

attribute [local instance] DerivedCategory.braidedCategory'

/-- **The twist comparison through an exact functor, on localizations of complexes.** For an exact
functor `F`, an exact `G` with `σ : (- ⊗ c) ⋙ F ≅ F ⋙ G` and a K-flat complex `P`, the image of
`singleShiftTensorIso c` at `Q P` under `D(F)`, followed by the commutation of `D(F)` with the
shift and the derived square of `σ`, is the localization of the corresponding chain map. -/
theorem mapDerivedCategory_map_singleShiftTensorIso_hom_app_Q (c : C)
    (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    (σ : tensorRight c ⋙ F ≅ F ⋙ G)
    (P : CochainComplex C ℤ) (hP : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P) (n : ℤ) :
    F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).hom.app
        ((HomologicalComplex.single C (.up ℤ) 0).obj c) ▷ DerivedCategory.Q.obj P) ≫
      F.mapDerivedCategory.map (DerivedCategory.singleShiftTensorIso c hc
        (DerivedCategory.Q.obj P) n).hom ≫
      (F.mapDerivedCategory.commShiftIso n).hom.app _ ≫
      ((mapDerivedCategorySquareIso σ).hom.app (DerivedCategory.Q.obj P))⟦n⟧' ≫
      (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P))⟦n⟧' ≫
      (G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P))⟦n⟧' =
    F.mapDerivedCategory.map (Functor.LaxMonoidal.μ DerivedCategory.Q
        (((HomologicalComplex.single C (.up ℤ) 0).obj c)⟦n⟧) P) ≫
      F.mapDerivedCategoryFactors.hom.app (((HomologicalComplex.single C (.up ℤ) 0).obj c)⟦n⟧ ⊗ P) ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map ((β_ _ P).hom ≫
        (CochainComplex.mapBifunctorShift₂Iso P _ (curriedTensor C) n).hom ≫
        ((CochainComplex.map₂HomologicalComplexFlipObjSingleIso (curriedTensor _) c).hom.app
          P)⟦n⟧') ≫
        ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app
          (((tensorRight c).mapHomologicalComplex (.up ℤ)).obj P) ≫
        ((NatTrans.mapHomologicalComplex σ.hom (.up ℤ)).app P)⟦n⟧') ≫
      (DerivedCategory.Q.commShiftIso n).hom.app _ := by
  have hB := DerivedCategory.singleShiftTensorIso_hom_app_Q c hc P hP n
  have hB' : (DerivedCategory.Q.commShiftIso n).hom.app
      ((HomologicalComplex.single C (.up ℤ) 0).obj c) ▷ DerivedCategory.Q.obj P ≫
      (DerivedCategory.singleShiftTensorIso c hc (DerivedCategory.Q.obj P) n).hom =
      Functor.LaxMonoidal.μ DerivedCategory.Q (((HomologicalComplex.single C (.up ℤ) 0).obj c)⟦n⟧)
        P ≫
      DerivedCategory.Q.map ((β_ _ P).hom ≫
        (CochainComplex.mapBifunctorShift₂Iso P _ (curriedTensor _) n).hom ≫
        ((CochainComplex.map₂HomologicalComplexFlipObjSingleIso (curriedTensor _) c).hom.app
          P)⟦n⟧') ≫
      (DerivedCategory.Q.commShiftIso n).hom.app
        (((tensorRight c).mapHomologicalComplex (.up ℤ)).obj P) ≫
      ((tensorRight c).mapDerivedCategoryFactors.inv.app P)⟦n⟧' := by
    rw [← reassoc_of% hB, ← Functor.map_comp]
    simp only [Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [← Functor.map_comp_assoc, hB']
  simp only [Functor.map_comp, Category.assoc]
  have h2 := (F.mapDerivedCategory.commShiftIso n).hom.naturality
    ((tensorRight c).mapDerivedCategoryFactors.inv.app P)
  dsimp only [Functor.comp_map, Functor.comp_obj] at h2
  erw [reassoc_of% h2]
  have hsq := mapDerivedCategorySquareIso_hom_app_factors _ _ _ _ σ P
  have hsq' : F.mapDerivedCategory.map ((tensorRight c).mapDerivedCategoryFactors.inv.app P) ≫
      (mapDerivedCategorySquareIso σ).hom.app (DerivedCategory.Q.obj P) ≫
      G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P) ≫
      G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P) =
      F.mapDerivedCategoryFactors.hom.app (((tensorRight c).mapHomologicalComplex (.up ℤ)).obj P) ≫
      DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex σ.hom (.up ℤ)).app P) := by
    rw [hsq, ← Functor.map_comp_assoc, Iso.inv_hom_id_app, CategoryTheory.Functor.map_id,
      Category.id_comp]
  have hsq'' := congrArg (fun f ↦ f⟦n⟧') hsq'
  simp only [Functor.map_comp] at hsq''
  erw [hsq'']
  have hfs := NatTrans.shift_app_comm F.mapDerivedCategoryFactors.hom n
    (((tensorRight c).mapHomologicalComplex (.up ℤ)).obj P)
  simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at hfs
  erw [reassoc_of% hfs]
  have hq := (DerivedCategory.Q.commShiftIso n).hom.naturality
    ((NatTrans.mapHomologicalComplex σ.hom (.up ℤ)).app P)
  dsimp only [Functor.comp_map] at hq
  erw [← hq]
  have hn₁ := F.mapDerivedCategoryFactors.hom.naturality
    (((CochainComplex.map₂HomologicalComplexFlipObjSingleIso (curriedTensor _) c).hom.app
      P)⟦n⟧')
  have hn₂ := F.mapDerivedCategoryFactors.hom.naturality
    (CochainComplex.mapBifunctorShift₂Iso P ((HomologicalComplex.single C (.up ℤ) 0).obj c)
      (curriedTensor _) n).hom
  have hn₃ := F.mapDerivedCategoryFactors.hom.naturality
    (β_ (((HomologicalComplex.single C (.up ℤ) 0).obj c)⟦n⟧) P).hom
  dsimp only [Functor.comp_map] at hn₁ hn₂ hn₃
  erw [reassoc_of% hn₁, reassoc_of% hn₂, reassoc_of% hn₃]

/-- `mapDerivedCategory_map_singleShiftTensorIso_hom_app_Q`, followed by the inverse of the
commutation of `Q` with the shift. -/
theorem mapDerivedCategory_map_singleShiftTensorIso_hom_app_Q' (c : C)
    (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    (σ : tensorRight c ⋙ F ≅ F ⋙ G)
    (P : CochainComplex C ℤ) (hP : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P) (n : ℤ) :
    F.mapDerivedCategory.map ((DerivedCategory.Q.commShiftIso n).hom.app
        ((HomologicalComplex.single C (.up ℤ) 0).obj c) ▷ DerivedCategory.Q.obj P) ≫
      F.mapDerivedCategory.map (DerivedCategory.singleShiftTensorIso c hc
        (DerivedCategory.Q.obj P) n).hom ≫
      (F.mapDerivedCategory.commShiftIso n).hom.app _ ≫
      ((mapDerivedCategorySquareIso σ).hom.app (DerivedCategory.Q.obj P))⟦n⟧' ≫
      (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P))⟦n⟧' ≫
      (G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P))⟦n⟧' ≫
      (DerivedCategory.Q.commShiftIso n).inv.app _ =
    F.mapDerivedCategory.map (Functor.LaxMonoidal.μ DerivedCategory.Q
        (((HomologicalComplex.single C (.up ℤ) 0).obj c)⟦n⟧) P) ≫
      F.mapDerivedCategoryFactors.hom.app (((HomologicalComplex.single C (.up ℤ) 0).obj c)⟦n⟧ ⊗ P) ≫
      DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map ((β_ _ P).hom ≫
        (CochainComplex.mapBifunctorShift₂Iso P _ (curriedTensor C) n).hom ≫
        ((CochainComplex.map₂HomologicalComplexFlipObjSingleIso (curriedTensor _) c).hom.app
          P)⟦n⟧') ≫
        ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app
          (((tensorRight c).mapHomologicalComplex (.up ℤ)).obj P) ≫
        ((NatTrans.mapHomologicalComplex σ.hom (.up ℤ)).app P)⟦n⟧') := by
  rw [reassoc_of% (F.mapDerivedCategory_map_singleShiftTensorIso_hom_app_Q G c hc σ P hP n)]
  erw [Iso.hom_inv_id_app, Category.comp_id]

/-- The commutation of `Q` with the shift on `c[0]`, whiskered by `Q P`:
`Q(c[0]⟦n⟧) ⊗ᴸ Q P ⟶ c[0]⟦n⟧ ⊗ᴸ Q P`. -/
noncomputable def _root_.DerivedCategory.singleShiftWhiskerRight (c : C) (P : CochainComplex C ℤ)
    (n : ℤ) :
    DerivedCategory.Q.obj (CochainComplex.singleShift c n) ⊗
        DerivedCategory.Q.obj P ⟶
      ((DerivedCategory.singleFunctor C 0).obj c)⟦n⟧ ⊗ DerivedCategory.Q.obj P :=
  DerivedCategory.singleShiftQHom c n ▷ DerivedCategory.Q.obj P

/-- The comparison `μ : Q(c[0]⟦n⟧) ⊗ᴸ Q P ⟶ Q(c[0]⟦n⟧ ⊗ P)` of the localization functor. -/
noncomputable def _root_.DerivedCategory.singleShiftμ (c : C) (P : CochainComplex C ℤ) (n : ℤ) :
    DerivedCategory.Q.obj (CochainComplex.singleShift c n) ⊗ DerivedCategory.Q.obj P ⟶
      DerivedCategory.Q.obj (CochainComplex.singleShift c n ⊗ P) :=
  Functor.LaxMonoidal.μ DerivedCategory.Q _ P

/-- The chain map `F(c[0]⟦n⟧ ⊗ P) ⟶ G(F P)⟦n⟧` computing the twist comparison through `F` on
`Q P`: the braiding, the shift in the second variable, `P ⊗ c[0] ≅ P ⊗ c`, the commutation of `F`
with the shift and `σ : (- ⊗ c) ⋙ F ≅ F ⋙ G`. -/
noncomputable def singleShiftTensorChainHom (c : C) (σ : tensorRight c ⋙ F ≅ F ⋙ G)
    (P : CochainComplex C ℤ) (n : ℤ) :
    (F.mapHomologicalComplex (.up ℤ)).obj (CochainComplex.singleShift c n ⊗ P) ⟶
      ((G.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj P))⟦n⟧ :=
  (F.mapHomologicalComplex (.up ℤ)).map ((β_ _ P).hom ≫
      (CochainComplex.mapBifunctorShift₂Iso P _ (curriedTensor C) n).hom ≫
      ((CochainComplex.map₂HomologicalComplexFlipObjSingleIso (curriedTensor _) c).hom.app
        P)⟦n⟧') ≫
    ((F.mapHomologicalComplex (.up ℤ)).commShiftIso n).hom.app
      (((tensorRight c).mapHomologicalComplex (.up ℤ)).obj P) ≫
    ((NatTrans.mapHomologicalComplex σ.hom (.up ℤ)).app P)⟦n⟧'

/-- The twist comparison through `F` on `Q P`, as a morphism out of `D(F)(Q(c[0]⟦n⟧) ⊗ᴸ Q P)`: the
comparison `μ` of `Q`, the factorization of `D(F)` and the localization of
`singleShiftTensorChainHom`. -/
noncomputable def mapDerivedCategorySingleShiftTensor (c : C) (σ : tensorRight c ⋙ F ≅ F ⋙ G)
    (P : CochainComplex C ℤ) (n : ℤ) :
    F.mapDerivedCategory.obj (DerivedCategory.Q.obj
        (CochainComplex.singleShift c n) ⊗ DerivedCategory.Q.obj P) ⟶
      DerivedCategory.Q.obj
        (((G.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj P))⟦n⟧) :=
  F.mapDerivedCategory.map (DerivedCategory.singleShiftμ c P n) ≫
    F.mapDerivedCategoryFactors.hom.app (CochainComplex.singleShift c n ⊗ P) ≫
    DerivedCategory.Q.map (F.singleShiftTensorChainHom G c σ P n)

/-- `mapDerivedCategory_map_singleShiftTensorIso_hom_app_Q'` in terms of
`DerivedCategory.singleShiftWhiskerRight` and `mapDerivedCategorySingleShiftTensor`. -/
theorem mapDerivedCategory_map_singleShiftWhiskerRight_singleShiftTensorIso (c : C)
    (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    (σ : tensorRight c ⋙ F ≅ F ⋙ G)
    (P : CochainComplex C ℤ) (hP : (HomologicalComplex.quasiIso C (.up ℤ)).kFlat P) (n : ℤ) :
    F.mapDerivedCategory.map (DerivedCategory.singleShiftWhiskerRight c P n) ≫
      F.mapDerivedCategory.map (DerivedCategory.singleShiftTensorIso c hc
        (DerivedCategory.Q.obj P) n).hom ≫
      (F.mapDerivedCategory.commShiftIso n).hom.app _ ≫
      ((mapDerivedCategorySquareIso σ).hom.app (DerivedCategory.Q.obj P))⟦n⟧' ≫
      (G.mapDerivedCategory.map (F.mapDerivedCategoryFactors.hom.app P))⟦n⟧' ≫
      (G.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (.up ℤ)).obj P))⟦n⟧' ≫
      (DerivedCategory.Q.commShiftIso n).inv.app _ =
    F.mapDerivedCategorySingleShiftTensor G c σ P n := by
  exact F.mapDerivedCategory_map_singleShiftTensorIso_hom_app_Q' G c hc σ P hP n

omit [PreservesFiniteLimits G] [PreservesFiniteColimits G] in
/-- `mapDerivedCategorySingleShiftTensor` followed by the localization of a chain map. -/
theorem mapDerivedCategorySingleShiftTensor_comp_map (c : C) (σ : tensorRight c ⋙ F ≅ F ⋙ G)
    (P : CochainComplex C ℤ) (n : ℤ) {K : CochainComplex D ℤ}
    (g : ((G.mapHomologicalComplex (.up ℤ)).obj ((F.mapHomologicalComplex (.up ℤ)).obj P))⟦n⟧ ⟶
      K) :
    F.mapDerivedCategorySingleShiftTensor G c σ P n ≫ DerivedCategory.Q.map g =
      F.mapDerivedCategory.map (DerivedCategory.singleShiftμ c P n) ≫
        F.mapDerivedCategoryFactors.hom.app (CochainComplex.singleShift c n ⊗ P) ≫
        DerivedCategory.Q.map (F.singleShiftTensorChainHom G c σ P n ≫ g) := by
  simp only [mapDerivedCategorySingleShiftTensor, Category.assoc, Functor.map_comp]

section Naturality

attribute [local instance] DerivedCategory.braidedCategory'


/-- Naturality in `N` of the twist comparison of `D(F)` with `c[0]⟦n⟧` followed by a twist-shift
constraint `Ψ : D(G) ⋙ [n] ≅ L ⊗ -`. -/
theorem mapDerivedCategory_singleShiftTensorIso_naturality (c : C) (hc : ObjectProperty.flat c)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    (σ : tensorRight c ⋙ F ≅ F ⋙ G) (n : ℤ)
    {Φ : DerivedCategory D ⥤ DerivedCategory D} (Ψ : G.mapDerivedCategory ⋙ shiftFunctor _ n ≅ Φ)
    {N N' : DerivedCategory C} (f : N ⟶ N') :
    F.mapDerivedCategory.map (((DerivedCategory.singleFunctor C 0).obj c)⟦n⟧ ◁ f) ≫
      F.mapDerivedCategory.map (DerivedCategory.singleShiftTensorIso c hc N' n).hom ≫
      (F.mapDerivedCategory.commShiftIso n).hom.app _ ≫
      ((mapDerivedCategorySquareIso σ).hom.app N')⟦n⟧' ≫
      Ψ.hom.app (F.mapDerivedCategory.obj N') =
    (F.mapDerivedCategory.map (DerivedCategory.singleShiftTensorIso c hc N n).hom ≫
      (F.mapDerivedCategory.commShiftIso n).hom.app _ ≫
      ((mapDerivedCategorySquareIso σ).hom.app N)⟦n⟧' ≫
      Ψ.hom.app (F.mapDerivedCategory.obj N)) ≫ Φ.map (F.mapDerivedCategory.map f) := by
  have h₁ := DerivedCategory.singleShiftTensorIso_hom_naturality c hc f n
  have h₂ := (F.mapDerivedCategory.commShiftIso n).hom.naturality
    ((((curriedTensor C).flip.obj c).mapDerivedCategory.map f))
  have h₃ := (mapDerivedCategorySquareIso σ).hom.naturality f
  have h₄ := Ψ.hom.naturality (F.mapDerivedCategory.map f)
  dsimp only [Functor.comp_map] at h₂ h₃ h₄
  rw [← F.mapDerivedCategory.map_comp_assoc, h₁, F.mapDerivedCategory.map_comp_assoc]
  erw [reassoc_of% h₂]
  rw [← (shiftFunctor _ n).map_comp_assoc]
  erw [h₃]
  rw [(shiftFunctor _ n).map_comp_assoc]
  erw [h₄]
  simp only [Category.assoc]

end Naturality

end CategoryTheory.Functor
