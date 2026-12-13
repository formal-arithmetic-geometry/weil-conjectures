/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFlat
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.SingleFunctor
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.DerivedAdjunctionQh
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitComplexes
public import WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction

/-!
# The unit of a derived adjunction on a flat object placed in degree zero

For an adjunction `f ⊣ g` with `g` exact, the unit of the derived adjunction `Lf ⊣ D(g)` on a
flat object `P` placed in degree zero is the unit `P ⟶ g (f P)` placed in degree zero, through
`Lf(P[0]) ≅ (f P)[0]` (`CategoryTheory.Functor.leftDerivedFunctorSingleFunctorIsoOfFlat`) and
`D(g)(M[0]) ≅ (g M)[0]`
(`CategoryTheory.Adjunction.derivedAdjunction_ofNatIsoRight_unit_app_singleFunctor`).
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory Abelian

namespace CategoryTheory.Adjunction

variable {C D : Type*} [Category C] [Category D] [Abelian C] [Abelian D]
  [MonoidalCategory C] [MonoidalPreadditive C]
  [HasCountableCoproducts C]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [HasColimitsOfShape ℤ C] [HasExactColimitsOfShape ℤ C]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).obj X)]
  [∀ (X : C), PreservesColimitsOfShape ℤ ((curriedTensor C).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C]
  [HasDerivedCategory C] [HasDerivedCategory D] [HasKInjectiveResolutions D]
  {f : C ⥤ D} {g : D ⥤ C} [f.Additive] [g.Additive] [f.PreservesKFlatQuasiIso]
  [PreservesFiniteLimits g] [PreservesFiniteColimits g]

/-- The unit of the derived adjunction `Lf ⊣ D(g)` on a flat object `P` placed in degree zero is
the unit `P ⟶ g (f P)` placed in degree zero, through `Lf(P[0]) ≅ (f P)[0]` and
`D(g)(M[0]) ≅ (g M)[0]`. -/
lemma derivedAdjunction_ofNatIsoRight_unit_app_singleFunctor (adj : f ⊣ g) {P : C}
    (hP : ObjectProperty.flat P) :
    (adj.derivedAdjunction.ofNatIsoRight g.rightDerivedFunctorIsoMapDerivedCategory).unit.app
        ((DerivedCategory.singleFunctor C 0).obj P) ≫
      g.mapDerivedCategory.map (f.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫
      (g.mapDerivedCategorySingleFunctor 0).hom.app (f.obj P) =
    (DerivedCategory.singleFunctor C 0).map (adj.unit.app P) := by
  set K := (HomologicalComplex.single C (.up ℤ) 0).obj P
  have h₁ :=
    (adj.derivedAdjunction.ofNatIsoRight g.rightDerivedFunctorIsoMapDerivedCategory).unit.naturality
      ((DerivedCategory.quotientCompQhIso C).inv.app K)
  have h₂ := adj.derivedAdjunction_ofNatIsoRight_unit_app_Qh ((HomotopyCategory.quotient C _).obj K)
  rw [Adjunction.mapHomotopyCategory_unit_app_quotient (c := ComplexShape.up ℤ) adj K] at h₂
  have h₃ : g.mapDerivedCategoryFactorsh.inv.app
      ((HomotopyCategory.quotient D _).obj ((f.mapHomologicalComplex _).obj K)) =
      (DerivedCategory.quotientCompQhIso C).hom.app _ ≫
        g.mapDerivedCategoryFactors.inv.app ((f.mapHomologicalComplex _).obj K) ≫
        g.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso D).inv.app _) := by
    rw [← cancel_epi (g.mapDerivedCategoryFactorsh.hom.app _), Iso.hom_inv_id_app,
      g.mapDerivedCategoryFactorsh_hom_app]
    simp [Functor.mapHomotopyCategoryFactors_inv_app]
  have h₄ := g.mapDerivedCategoryFactors.inv.naturality
    ((HomologicalComplex.singleMapHomologicalComplex f (ComplexShape.up ℤ) 0).hom.app P)
  have h₅ : ((mapHomologicalComplex (ComplexShape.up ℤ) adj).unit.app K) ≫
      (g.mapHomologicalComplex _).map
        ((HomologicalComplex.singleMapHomologicalComplex f (ComplexShape.up ℤ) 0).hom.app P) ≫
      (g.mapCochainComplexSingleFunctor 0).hom.app (f.obj P) =
      (HomologicalComplex.single C (.up ℤ) 0).map (adj.unit.app P) := by
    apply HomologicalComplex.to_single_hom_ext
    simp [K, HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
      HomologicalComplex.single_map_f_self, Functor.mapCochainComplexSingleFunctor]
  simp only [Functor.comp_obj, Functor.id_obj, Functor.id_map, Functor.comp_map] at h₁ h₄
  simp only [Functor.leftDerivedFunctorSingleFunctorIsoOfFlat, Iso.trans_hom, Functor.mapIso_hom,
    Iso.app_hom, Iso.symm_hom, asIso_hom, DerivedCategory.singleFunctorIsoCompQ, Iso.refl_hom,
    Iso.refl_inv, NatTrans.id_app, Category.id_comp, Functor.map_comp, Category.assoc,
    Functor.mapHomotopyCategoryFactors_hom_app]
  have hq := (DerivedCategory.quotientCompQhIso C).inv.naturality
    ((mapHomologicalComplex (ComplexShape.up ℤ) adj).unit.app K)
  simp only [Functor.comp_map] at hq
  erw [← reassoc_of% h₁, reassoc_of% h₂]
  erw [Functor.map_id, Functor.map_id, Functor.map_id, Category.id_comp, Category.id_comp]
  rw [← reassoc_of% hq]
  erw [h₃]
  simp only [Category.assoc, Iso.inv_hom_id_app_assoc]
  erw [← Functor.map_comp_assoc g.mapDerivedCategory, Iso.inv_hom_id_app, Functor.map_id,
    Category.id_comp]
  erw [Functor.mapDerivedCategorySingleFunctor_hom_app_eq,
    Functor.mapDerivedCategoryFactors_hom_naturality_assoc, Iso.inv_hom_id_app_assoc,
    ← Functor.map_comp, ← Functor.map_comp, h₅]
  rfl

/-- The transpose under the derived adjunction `Lf ⊣ D(g)` of a morphism
`Lf(τ) ≅ Lf(P[0]) ≅ (f P)[0] ≅ G[0] ≅ τ'` induced by isomorphisms `τ ≅ P[0]` with `P` flat,
`f P ≅ G` and `τ' ≅ G[0]` is `τ ≅ P[0]` followed by the transpose `P ⟶ g (f P) ≅ g G` of
`f P ≅ G` placed in degree zero. -/
lemma derivedAdjunction_ofNatIsoRight_unit_app_comp_map_singleFunctor (adj : f ⊣ g) {P : C}
    (hP : ObjectProperty.flat P) {G : D} {τ : DerivedCategory C} {τ' : DerivedCategory D}
    (t : τ ≅ (DerivedCategory.singleFunctor C 0).obj P) (s : f.obj P ≅ G)
    (t' : τ' ≅ (DerivedCategory.singleFunctor D 0).obj G) :
    (adj.derivedAdjunction.ofNatIsoRight g.rightDerivedFunctorIsoMapDerivedCategory).unit.app τ ≫
      g.mapDerivedCategory.map (f.leftDerivedFunctor.map t.hom ≫
        (f.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫
        (DerivedCategory.singleFunctor D 0).map s.hom ≫ t'.inv) =
    t.hom ≫ (DerivedCategory.singleFunctor C 0).map (adj.unit.app P ≫ g.map s.hom) ≫
      (g.mapDerivedCategorySingleFunctor 0).inv.app G ≫ g.mapDerivedCategory.map t'.inv := by
  have hn :=
    (adj.derivedAdjunction.ofNatIsoRight g.rightDerivedFunctorIsoMapDerivedCategory).unit.naturality
      t.hom
  have hu := adj.derivedAdjunction_ofNatIsoRight_unit_app_singleFunctor hP
  have hs := (g.mapDerivedCategorySingleFunctor 0).inv.naturality s.hom
  simp only [Functor.id_obj, Functor.comp_obj, Functor.id_map, Functor.comp_map] at hn hs
  have hu' :
      (adj.derivedAdjunction.ofNatIsoRight g.rightDerivedFunctorIsoMapDerivedCategory).unit.app
        ((DerivedCategory.singleFunctor C 0).obj P) ≫
      g.mapDerivedCategory.map (f.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom =
      (DerivedCategory.singleFunctor C 0).map (adj.unit.app P) ≫
        (g.mapDerivedCategorySingleFunctor 0).inv.app (f.obj P) :=
    (Iso.eq_comp_inv ((g.mapDerivedCategorySingleFunctor 0).app _)).2 (by
      rw [Category.assoc]; exact hu)
  rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← reassoc_of% hn, reassoc_of% hu',
    Functor.map_comp, Category.assoc, reassoc_of% hs]

/-- `derivedAdjunction_ofNatIsoRight_unit_app_comp_map_singleFunctor`, conjugated by isomorphisms
`a : P ≅ Q` and `b : G ≅ G'` of the objects placed in degree zero. -/
lemma derivedAdjunction_ofNatIsoRight_unit_app_comp_map_singleFunctor_trans (adj : f ⊣ g)
    {P Q : C} (hP : ObjectProperty.flat P) {G G' : D} {τ : DerivedCategory C}
    {τ' : DerivedCategory D} (t : τ ≅ (DerivedCategory.singleFunctor C 0).obj P) (a : P ≅ Q)
    (s : f.obj P ≅ G) (t' : τ' ≅ (DerivedCategory.singleFunctor D 0).obj G) (b : G ≅ G') :
    (t ≪≫ (DerivedCategory.singleFunctor C 0).mapIso a).inv ≫
      (adj.derivedAdjunction.ofNatIsoRight g.rightDerivedFunctorIsoMapDerivedCategory).unit.app τ ≫
      g.mapDerivedCategory.map (f.leftDerivedFunctor.map t.hom ≫
        (f.leftDerivedFunctorSingleFunctorIsoOfFlat hP).hom ≫
        (DerivedCategory.singleFunctor D 0).map s.hom ≫ t'.inv) =
    (DerivedCategory.singleFunctor C 0).map (a.inv ≫ adj.unit.app P ≫ g.map (s.hom ≫ b.hom)) ≫
      (g.mapDerivedCategorySingleFunctor 0).inv.app G' ≫
      g.mapDerivedCategory.map (t' ≪≫ (DerivedCategory.singleFunctor D 0).mapIso b).inv := by
  have hs := (g.mapDerivedCategorySingleFunctor 0).inv.naturality b.inv
  simp only [Functor.comp_obj, Functor.comp_map] at hs
  have e : a.inv ≫ adj.unit.app P ≫ g.map (s.hom ≫ b.hom) ≫ g.map b.inv =
      a.inv ≫ adj.unit.app P ≫ g.map s.hom := by
    rw [← g.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [Iso.trans_inv, Category.assoc,
    adj.derivedAdjunction_ofNatIsoRight_unit_app_comp_map_singleFunctor hP t s t',
    Iso.inv_hom_id_assoc]
  symm
  rw [Iso.trans_inv, Functor.mapIso_inv, g.mapDerivedCategory.map_comp, ← reassoc_of% hs,
    ← (DerivedCategory.singleFunctor C 0).map_comp_assoc, Category.assoc, Category.assoc, e]
  simp only [Functor.map_comp, Category.assoc, Functor.mapIso_inv]

end CategoryTheory.Adjunction
