/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.CounitFac
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.CommIsoComp
public import WeilConjectures.CategoryTheory.HomotopyCategory.SingleHomComp
public import WeilConjectures.SixFunctors.ProEtale.ModuleObject.NonFlatPullMonoidalUnit

/-!
# Squares of left derived functors of exact functors and the counits

Let `G : C₁ ⥤ C₃`, `N : C₁ ⥤ C₂`, `N' : C₃ ⥤ C₄` and `P : C₂ ⥤ C₄` be exact functors with an
isomorphism `e : G ⋙ N' ≅ N ⋙ P`. The isomorphism `L(G) ⋙ D(N') ≅ D(N) ⋙ L(P)` induced by `e`,
through `L(G) ≅ D(G)` and `L(P) ≅ D(P)`, is compatible with the counits of the left derived
functors and the factorizations `D(N) ∘ Qh ≅ Qh ∘ K(N)`: it is induced by `e` on the homotopy
categories (`CategoryTheory.Functor.leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_comp`).
Hence, if `e` is compatible with morphisms `εG : G a ⟶ b`, `uX : N' b ⟶ d`, `uY : N a ⟶ c` and
`εP : P c ⟶ d`, the isomorphism is compatible with the morphisms of the derived categories they
induce (`CategoryTheory.Functor.leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_singleHom`).
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.Functor

variable {C₁ C₂ C₃ C₄ : Type*} [Category* C₁] [Category* C₂] [Category* C₃] [Category* C₄]
  [Abelian C₁] [Abelian C₂] [Abelian C₃] [Abelian C₄]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory C₃] [HasDerivedCategory C₄]
  [MonoidalCategory C₁] [MonoidalPreadditive C₁] [HasCountableCoproducts C₁]
  [HasColimitsOfShape ℤ C₁] [HasExactColimitsOfShape ℤ C₁]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C₁), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₁), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₁), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C₁), PreservesColimitsOfShape ℤ ((curriedTensor C₁).obj X)]
  [∀ (X : C₁), PreservesColimitsOfShape ℤ ((curriedTensor C₁).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C₁]
  [MonoidalCategory C₂] [MonoidalPreadditive C₂] [HasCountableCoproducts C₂]
  [HasColimitsOfShape ℤ C₂] [HasExactColimitsOfShape ℤ C₂]
  [∀ (X₁ X₂ X₃ X₄ : GradedObject ℤ C₂), GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₂), GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ (X₁ X₂ X₃ : GradedObject ℤ C₂), GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [∀ (X : C₂), PreservesColimitsOfShape ℤ ((curriedTensor C₂).obj X)]
  [∀ (X : C₂), PreservesColimitsOfShape ℤ ((curriedTensor C₂).flip.obj X)]
  [Abelian.HasFunctorialFlatResolution C₂]
  {G : C₁ ⥤ C₃} {N : C₁ ⥤ C₂} {N' : C₃ ⥤ C₄} {P : C₂ ⥤ C₄}
  [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  [N.Additive] [PreservesFiniteLimits N] [PreservesFiniteColimits N]
  [N'.Additive] [PreservesFiniteLimits N'] [PreservesFiniteColimits N']
  [P.Additive] [PreservesFiniteLimits P] [PreservesFiniteColimits P]

/-- For exact functors with `e : G ⋙ N' ≅ N ⋙ P`, the isomorphism `L(G) ⋙ D(N') ≅ D(N) ⋙ L(P)`
induced by `e` is compatible with the counits of `L(G)`, `L(P)` and the factorizations
`D(N) ∘ Qh ≅ Qh ∘ K(N)`, `D(N') ∘ Qh ≅ Qh ∘ K(N')`: it is induced by `e` on the homotopy
categories. -/
@[reassoc]
lemma leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_comp (e : G ⋙ N' ≅ N ⋙ P)
    (K : HomotopyCategory C₁ (.up ℤ)) :
    (isoWhiskerRight G.leftDerivedFunctorIsoMapDerivedCategory N'.mapDerivedCategory ≪≫
        G.mapDerivedCategoryCompIso N' ≪≫ mapDerivedCategoryNatIso e ≪≫
        (N.mapDerivedCategoryCompIso P).symm ≪≫
        isoWhiskerLeft N.mapDerivedCategory P.leftDerivedFunctorIsoMapDerivedCategory.symm).hom.app
        (DerivedCategory.Qh.obj K) ≫
      P.leftDerivedFunctor.map (N.mapDerivedCategoryFactorsh.hom.app K) ≫
      P.leftDerivedFunctorCounit.app ((N.mapHomotopyCategory (.up ℤ)).obj K) =
    N'.mapDerivedCategory.map (G.leftDerivedFunctorCounit.app K) ≫
      N'.mapDerivedCategoryFactorsh.hom.app ((G.mapHomotopyCategory (.up ℤ)).obj K) ≫
      DerivedCategory.Qh.map ((mapHomotopyCategoryCommIsoHom (.up ℤ) e).app K) := by
  rw [mapHomotopyCategoryCommIsoHom_app]
  have h₁ := P.leftDerivedFunctorIsoMapDerivedCategory.inv.naturality
    (N.mapDerivedCategoryFactorsh.hom.app K)
  have h₂ := mapDerivedCategoryCompIso_fach N P K
  simp only [Iso.trans_hom, NatTrans.comp_app, isoWhiskerLeft_hom, whiskerLeft_app,
    isoWhiskerRight_hom, whiskerRight_app, Iso.symm_hom, Category.assoc]
  dsimp only [Functor.comp_obj, Functor.comp_map] at h₁
  rw [← reassoc_of% h₁, leftDerivedFunctorIsoMapDerivedCategory_inv_app_comp_counit]
  have h₂' : (N.mapDerivedCategoryCompIso P).inv.app (DerivedCategory.Qh.obj K) ≫
      P.mapDerivedCategory.map (N.mapDerivedCategoryFactorsh.hom.app K) ≫
        P.mapDerivedCategoryFactorsh.hom.app ((N.mapHomotopyCategory (.up ℤ)).obj K) =
      (N ⋙ P).mapDerivedCategoryFactorsh.hom.app K ≫
        DerivedCategory.Qh.map ((mapHomotopyCategoryCompIso (Iso.refl (N ⋙ P)) (.up ℤ)).inv.app
          K) := by
    rw [← h₂]
    simp only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id_app]
    erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rw [h₂', mapDerivedCategoryNatIso_fach_assoc,
    mapDerivedCategoryCompIso_inv_app_Qh_comp_factorsh_assoc,
    ← Functor.map_comp_assoc, leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_factorsh]
  simp only [mapHomotopyCategoryCompIso_refl_hom_app, mapHomotopyCategoryCompIso_refl_inv_app]
  erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id]

/-- For exact functors with `e : G ⋙ N' ≅ N ⋙ P` compatible with morphisms `εG : G a ⟶ b`,
`uX : N' b ⟶ d`, `uY : N a ⟶ c` and `εP : P c ⟶ d`, the isomorphism
`L(G) ⋙ D(N') ≅ D(N) ⋙ L(P)` induced by `e` is compatible with the morphisms of the derived
categories induced by them through the counits and the factorizations `D(N) ∘ Qh ≅ Qh ∘ K(N)`. -/
theorem leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_singleHom (e : G ⋙ N' ≅ N ⋙ P)
    {a : C₁} {b : C₃} {c : C₂} {d : C₄} (εG : G.obj a ⟶ b) (uX : N'.obj b ⟶ d)
    (uY : N.obj a ⟶ c) (εP : P.obj c ⟶ d) (h : e.hom.app a ≫ P.map uY ≫ εP = N'.map εG ≫ uX) :
    (isoWhiskerRight G.leftDerivedFunctorIsoMapDerivedCategory N'.mapDerivedCategory ≪≫
        G.mapDerivedCategoryCompIso N' ≪≫ mapDerivedCategoryNatIso e ≪≫
        (N.mapDerivedCategoryCompIso P).symm ≪≫
        isoWhiskerLeft N.mapDerivedCategory P.leftDerivedFunctorIsoMapDerivedCategory.symm).hom.app
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient C₁ (.up ℤ)).obj
          ((HomologicalComplex.single C₁ (.up ℤ) 0).obj a))) ≫
      P.leftDerivedFunctor.map (N.mapDerivedCategoryFactorsh.hom.app _ ≫
        DerivedCategory.Qh.map (mapHomotopyCategorySingleHom N uY)) ≫
      P.leftDerivedFunctorCounit.app _ ≫
        DerivedCategory.Qh.map (mapHomotopyCategorySingleHom P εP) =
    N'.mapDerivedCategory.map (G.leftDerivedFunctorCounit.app _ ≫
        DerivedCategory.Qh.map (mapHomotopyCategorySingleHom G εG)) ≫
      N'.mapDerivedCategoryFactorsh.hom.app _ ≫
      DerivedCategory.Qh.map (mapHomotopyCategorySingleHom N' uX) :=
  app_unit_comp_map_comp_eq_of_counit_of_obj N.mapDerivedCategoryFactorsh.hom
    P.leftDerivedFunctorCounit G.leftDerivedFunctorCounit N'.mapDerivedCategoryFactorsh.hom
    (mapHomotopyCategorySingleHom N uY) (mapHomotopyCategorySingleHom P εP)
    (mapHomotopyCategorySingleHom G εG) (mapHomotopyCategorySingleHom N' uX) _
    (fun K ↦ (mapHomotopyCategoryCommIsoHom (.up ℤ) e).app K)
    (leftDerivedFunctorMapDerivedCategorySquareIso_hom_app_comp e)
    (mapHomotopyCategorySingleHom_square e εG uX uY εP h)

end CategoryTheory.Functor
