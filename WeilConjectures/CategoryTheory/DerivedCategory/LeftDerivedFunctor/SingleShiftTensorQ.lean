/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MapDerivedCategoryTensorBraiding
public import WeilConjectures.Algebra.Homology.HomotopyCategory.BraidingShift
public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.ShiftComparison

/-!
# The twist comparison `singleShiftTensorIso` on localizations of complexes

Let `C` be a braided abelian monoidal category with functorial flat resolutions. For a K-flat
complex `P`, the comparison `μ : Q P ⊗ᴸ Q K ⟶ Q (P ⊗ K)` of the localization functor commutes
with the shifts in `K` (`DerivedCategory.whiskerLeft_commShiftIso_hom_app_comp_μ_Q`), and it is
compatible with the braidings (`DerivedCategory.braiding_hom_μ_Q`). Hence the twist comparison
`c[0]⟦n⟧ ⊗ᴸ Q P ≅ (Q P ⊗ c)⟦n⟧` (`DerivedCategory.singleShiftTensorIso`) is, on `Q P`, the
localization of the chain map `c[n] ⊗ P ⟶ P ⊗ c[n] ⟶ (P ⊗ c[0])⟦n⟧ ⟶ (P ⊗ c)⟦n⟧`
(`DerivedCategory.singleShiftTensorIso_hom_app_Q`).
-/

@[expose] public section

universe u u₁

open CategoryTheory Abelian Limits MonoidalCategory Functor.LaxMonoidal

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

end DerivedCategory
