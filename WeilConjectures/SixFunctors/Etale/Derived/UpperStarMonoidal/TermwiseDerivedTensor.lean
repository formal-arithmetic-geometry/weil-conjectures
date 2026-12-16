/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.SixFunctors.Etale.Derived.TensorSheafUpperStar
public import WeilConjectures.SixFunctors.Etale.Derived.Shift
public import WeilConjectures.CategoryTheory.DerivedCategory.HomologyTensorColimit
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.TermwiseDerivedTensorSquare
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.CounitFac
import all Mathlib.Algebra.Homology.Localization
import all Mathlib.Algebra.Homology.DerivedCategory.Basic

/-!
# The termwise derived tensor product with a flat étale sheaf and the derived pullback

Let `g : Z ⟶ Y` and let `c` be a flat étale sheaf on `Y` with `g^* c` flat. Then `- ⊗ᴸ c[0]` is
induced by the exact functor `- ⊗ c` (`DerivedCategory.tensorRightSingleFunctorIso`), and the
monoidal structure `δ₀ : g^*(M ⊗ c) ≅ g^* M ⊗ g^* c` of the étale pullback induces, through the
derived square `Functor.mapDerivedCategorySquareIso`, a comparison
`D(g^*)(K ⊗ᴸ c[0]) ⟶ D(g^*) K ⊗ᴸ (g^* c)[0]`. Through `Lg^* ≅ D(g^*)`, it is the tensor
comparison `Lg^*(K ⊗ᴸ c[0]) ⟶ Lg^* K ⊗ᴸ Lg^*(c[0])` of the derived pullback followed by
`Lg^*(c[0]) ≅ (g^* c)[0]`
(`Etale.map_tensorRightSingleFunctorIso_hom_app_comp_mapDerivedCategorySquareIso_hom_app`).

## Implementation details

`DerivedCategory.Qh` is not exposed: the identifications of `Qh (quotient K)` with `Q K` used in
the proofs need `import all`, and the auxiliary lemmas relying on them are private.
-/

@[expose] public section

universe u' u

open CategoryTheory Limits MonoidalCategory HomologicalComplex

open scoped CategoryTheory.Functor

namespace AlgebraicGeometry.Etale

open Scheme

variable {A : Type u'} [Category.{u + 1} A] [Abelian A] [IsGrothendieckAbelian.{u + 1} A]
  [MonoidalCategory A] [MonoidalPreadditive A] [SymmetricCategory A] [MonoidalClosed A]
  [Abelian.HasFunctorialFlatResolution A]

section Generic

variable {C : Type*} [Category* C] [Abelian C] [IsGrothendieckAbelian C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C] [HasDerivedCategory C]
  [Abelian.HasFunctorialFlatResolution C]

/-- On the image of a complex `L`, `DerivedCategory.tensorRightSingleFunctorIso` is the
comparison `Qh L ⊗ᴸ Qh M ⟶ Qh (L ⊗ M)` followed by `L ⊗ M[0] ≅ L ⊗ M`, for a general
coefficient category, where the kernel does not unfold the tensor products. -/
private lemma tensorRightSingleFunctorIso_hom_app_Qh_obj_comp_factorsh (M : C)
    (hM : ObjectProperty.flat M)
    [PreservesFiniteLimits (tensorRight M)] [PreservesFiniteColimits (tensorRight M)]
    (L : CochainComplex C ℤ) :
    (_root_.DerivedCategory.tensorRightSingleFunctorIso M hM).hom.app
        (_root_.DerivedCategory.Qh.obj ((HomotopyCategory.quotient C (.up ℤ)).obj L)) ≫
      (tensorRight M).mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C (.up ℤ)).obj L) =
    Functor.LaxMonoidal.μ _root_.DerivedCategory.Qh ((HomotopyCategory.quotient C (.up ℤ)).obj L)
        ((HomotopyCategory.quotient C (.up ℤ)).obj ((single C (.up ℤ) 0).obj M)) ≫
      _root_.DerivedCategory.Qh.map ((HomotopyCategory.quotient C (.up ℤ)).map
        (CochainComplex.mapBifunctorSingle₂Iso (curriedTensor C) M L).hom) := by
  have h₁ : (_root_.DerivedCategory.tensorRightSingleFunctorIso M hM).hom.app
      (_root_.DerivedCategory.Q.obj L) =
      (_root_.DerivedCategory.qCompTensorRightSingleFunctorIso M hM).hom.app L ≫
        ((curriedTensor _).flip.obj M).mapDerivedCategoryFactors.inv.app L := by
    simp [_root_.DerivedCategory.tensorRightSingleFunctorIso, Localization.liftNatIso,
      Localization.liftNatTrans_app]
  have h₂ : (tensorRight M).mapDerivedCategoryFactorsh.hom.app
      ((HomotopyCategory.quotient _ (.up ℤ)).obj L) =
      (tensorRight M).mapDerivedCategoryFactors.hom.app L := by
    rw [Functor.mapDerivedCategoryFactorsh_hom_app]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
      CategoryTheory.Functor.map_id, Category.comp_id]
  erw [h₁, h₂]
  rw [Category.assoc]
  erw [Iso.inv_hom_id_app, Category.comp_id]
  have he (K : CochainComplex C ℤ) :
      (_root_.DerivedCategory.quotientCompQhIso _).hom.app K = 𝟙 _ := rfl
  have he' (K : CochainComplex C ℤ) :
      (_root_.DerivedCategory.quotientCompQhIso _).inv.app K = 𝟙 _ := rfl
  have hμ : Functor.LaxMonoidal.μ (HomotopyCategory.quotient C (.up ℤ))
      L ((single _ (.up ℤ) 0).obj M) = 𝟙 _ := rfl
  simp only [_root_.DerivedCategory.qCompTensorRightSingleFunctorIso,
    _root_.DerivedCategory.QObjTensorQObjIsoOfKFlatRight, NatIso.ofComponents_hom_app,
    Iso.trans_hom, whiskerLeftIso_hom, tensorIso_hom, Iso.app_hom, Iso.symm_hom, he', he,
    Functor.mapIso_hom, Functor.Monoidal.μIso_hom, hμ, asIso_hom]
  have hs : (_root_.DerivedCategory.singleFunctorIsoCompQ C 0).hom.app M = 𝟙 _ := rfl
  rw [hs, MonoidalCategory.whiskerLeft_id, id_tensorHom_id]
  erw [CategoryTheory.Functor.map_id]
  erw [Category.id_comp, Category.id_comp, Category.comp_id, Category.comp_id]
  rfl

end Generic

section Single

variable {X : Scheme.{u}} (c : Sheaf X.smallEtaleTopology A) (hc : ObjectProperty.flat c)
  [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]

/-- `L(- ⊗ c) ≅ - ⊗ᴸ c[0]` followed by `- ⊗ᴸ c[0] ≅ D(- ⊗ c)` is `L(- ⊗ c) ≅ D(- ⊗ c)`. -/
private lemma leftDerivedTensorRightIso_hom_app_comp_tensorRightSingleFunctorIso_hom_app
    (K : _root_.DerivedCategory (Sheaf X.smallEtaleTopology A)) :
    (leftDerivedTensorRightIso c).hom.app K ≫
      (_root_.DerivedCategory.tensorRightSingleFunctorIso c hc).hom.app K =
        (tensorRight c).leftDerivedFunctorIsoMapDerivedCategory.hom.app K := by
  revert K
  refine congr_app (Localization.natTrans_ext _root_.DerivedCategory.Qh
    (HomotopyCategory.quasiIso _ (.up ℤ)) (F₁ := L(tensorRight c))
    (τ := (leftDerivedTensorRightIso c).hom ≫
      (_root_.DerivedCategory.tensorRightSingleFunctorIso c hc).hom)
    (τ' := (tensorRight c).leftDerivedFunctorIsoMapDerivedCategory.hom) fun K ↦ ?_)
  obtain ⟨L, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
  rw [← cancel_mono ((tensorRight c).mapDerivedCategoryFactorsh.hom.app _), NatTrans.comp_app,
    Category.assoc, Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_factorsh,
    ← leftDerivedTensorRightIso_hom_app_comp, cancel_epi,
    derivedTensorSingleCounit_app, tensorSingleIso_hom_app_quotient_obj]
  exact tensorRightSingleFunctorIso_hom_app_Qh_obj_comp_factorsh c hc L

end Single

section Pullback

variable {Y Z : Scheme.{u}} (g : Z ⟶ Y)

/-- The factorization `Functor.mapDerivedCategoryFactorsh` on the image of a complex is the
factorization `Functor.mapDerivedCategoryFactors`. -/
private lemma mapDerivedCategoryFactorsh_hom_app_quotient_obj {C D : Type*} [Category* C]
    [Category* D] [Abelian C] [Abelian D] [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    (K : CochainComplex C ℤ) :
    F.mapDerivedCategoryFactorsh.hom.app ((HomotopyCategory.quotient C (.up ℤ)).obj K) =
      F.mapDerivedCategoryFactors.hom.app K := by
  rw [Functor.mapDerivedCategoryFactorsh_hom_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- The morphism `Lg^*(c[0]) ⟶ (g^* c)[0]` induced by the identity is
`singleFunctorCompLeftDerivedUpperStarIso`. -/
private lemma leftDerivedUpperStarDerivedSingleMap_id [(g)^*[A].PreservesFlat]
    (c : Sheaf Y.smallEtaleTopology A) :
    leftDerivedUpperStarDerivedSingleMap g (𝟙 ((g)^*[A].obj c)) =
      (singleFunctorCompLeftDerivedUpperStarIso A g).hom.app c := by
  rw [leftDerivedUpperStarDerivedSingleMap,
    ← Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_factorsh,
    mapDerivedCategoryFactorsh_hom_app_quotient_obj]
  simp only [singleFunctorCompLeftDerivedUpperStarIso,
    Functor.singleFunctorCompLeftDerivedFunctorIso,
    Iso.trans_hom, NatTrans.comp_app, Functor.isoWhiskerLeft_hom, Functor.whiskerLeft_app,
    Category.assoc]
  congr 1
  simp only [Functor.mapDerivedCategorySingleFunctor,
    _root_.DerivedCategory.singleFunctorIsoCompQ, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.refl_hom, NatTrans.id_app, Iso.symm_hom, Iso.refl_inv,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp,
    Functor.isoWhiskerLeft_inv]
  erw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The comparison `Lg^*(K ⊗ᴸ c) ⟶ Lg^* K ⊗ᴸ g^* c` induced by the comonoidal structure of `g^*`
is the derived square of `δ₀`, through the identifications `L(F) ≅ D(F)` of exact functors. -/
private lemma leftDerivedTensorRightUpperStarMap_id_app [(g)^*[A].PreservesFlat]
    (c : Sheaf Y.smallEtaleTopology A)
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    [PreservesFiniteLimits (tensorRight ((g)^*[A].obj c))]
    [PreservesFiniteColimits (tensorRight ((g)^*[A].obj c))]
    (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
    (leftDerivedTensorRightUpperStarMap g (𝟙 ((g)^*[A].obj c))).app K =
      (leftDerivedUpperStarIsoMapDerivedCategory A g).hom.app (L(tensorRight c).obj K) ≫
        D((g)^*[A]).map ((tensorRight c).leftDerivedFunctorIsoMapDerivedCategory.hom.app K) ≫
        (Functor.mapDerivedCategorySquareIso
          (Functor.Monoidal.commTensorRight (g)^*[A] c).symm).hom.app K ≫
        (tensorRight ((g)^*[A].obj c)).leftDerivedFunctorIsoMapDerivedCategory.inv.app
          (D((g)^*[A]).obj K) ≫
        L(tensorRight ((g)^*[A].obj c)).map
          ((leftDerivedUpperStarIsoMapDerivedCategory A g).inv.app K) := by
  have he : (Functor.Monoidal.commTensorRight (g)^*[A] c).symm.hom =
      tensorRightUpperStarMap g (𝟙 _) := by
    ext P
    simp [tensorRightUpperStarMap]
  have : (L((g)^*[A]) ⋙ L(tensorRight ((g)^*[A].obj c))).IsLeftDerivedFunctor
      (Functor.whiskerRight (g)^*[A].leftDerivedFunctorCounit L(tensorRight ((g)^*[A].obj c)) ≫
        Functor.whiskerLeft ((g)^*[A].mapHomotopyCategory (.up ℤ))
          (tensorRight ((g)^*[A].obj c)).leftDerivedFunctorCounit)
      (HomotopyCategory.quasiIso _ (.up ℤ)) :=
    isLeftDerivedFunctor_leftDerivedUpperStarTensorRight g _
  rw [leftDerivedTensorRightUpperStarMap, mapHomotopyCategoryTensorRightUpperStarMap, ← he]
  exact Functor.leftDerivedNatTrans_app_eq_mapDerivedCategorySquareIso _ _
    (Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_factorsh _) _ _
    (Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_factorsh _) _ _
    (Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_factorsh _) _ _
    (Functor.leftDerivedFunctorIsoMapDerivedCategory_hom_app_comp_factorsh _) _ K

/-- **The derived square of the monoidal structure of the pullback is the tensor comparison of
the derived pullback.** For a flat sheaf `c` with `g^* c` flat, the comparison
`D(g^*)(K ⊗ᴸ c[0]) ⟶ D(g^*) K ⊗ᴸ (g^* c)[0]` induced by `δ₀ : g^*(M ⊗ c) ≅ g^* M ⊗ g^* c` is,
through `Lg^* ≅ D(g^*)`, the tensor comparison of `Lg^*` followed by `Lg^*(c[0]) ≅ (g^* c)[0]`. -/
theorem map_tensorRightSingleFunctorIso_hom_app_comp_mapDerivedCategorySquareIso_hom_app
    [(g)^*[A].PreservesFlat] (c : Sheaf Y.smallEtaleTopology A) (hc : ObjectProperty.flat c)
    (hc' : ObjectProperty.flat ((g)^*[A].obj c))
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    [PreservesFiniteLimits (tensorRight ((g)^*[A].obj c))]
    [PreservesFiniteColimits (tensorRight ((g)^*[A].obj c))]
    (X : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
    D((g)^*[A]).map ((_root_.DerivedCategory.tensorRightSingleFunctorIso c hc).hom.app X) ≫
      (Functor.mapDerivedCategorySquareIso
        (Functor.Monoidal.commTensorRight (g)^*[A] c).symm).hom.app X ≫
      (_root_.DerivedCategory.tensorRightSingleFunctorIso _ hc').inv.app _ ≫
      (derivedTensorRight A Z ((_root_.DerivedCategory.singleFunctor _ 0).obj
        ((g)^*[A].obj c))).map ((leftDerivedUpperStarIsoMapDerivedCategory A g).inv.app X) =
    (leftDerivedUpperStarIsoMapDerivedCategory A g).inv.app
        ((derivedTensorRight A Y ((_root_.DerivedCategory.singleFunctor _ 0).obj c)).obj X) ≫
      ((leftDerivedUpperStarTensorComparison A g).app X).app
        ((_root_.DerivedCategory.singleFunctor _ 0).obj c) ≫
      ((-⊗ᴸ-(Z)[A]).obj (L((g)^*[A]).obj X)).map
        ((singleFunctorCompLeftDerivedUpperStarIso A g).hom.app c) := by
  have hT (K : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
      (_root_.DerivedCategory.tensorRightSingleFunctorIso c hc).hom.app K =
        (leftDerivedTensorRightIso c).inv.app K ≫
          (tensorRight c).leftDerivedFunctorIsoMapDerivedCategory.hom.app K := by
    rw [← leftDerivedTensorRightIso_hom_app_comp_tensorRightSingleFunctorIso_hom_app c hc,
      Iso.inv_hom_id_app_assoc]
  have hTW (K : _root_.DerivedCategory (Sheaf Z.smallEtaleTopology A)) :
      (_root_.DerivedCategory.tensorRightSingleFunctorIso _ hc').inv.app K =
        (tensorRight ((g)^*[A].obj c)).leftDerivedFunctorIsoMapDerivedCategory.inv.app K ≫
          (leftDerivedTensorRightIso ((g)^*[A].obj c)).hom.app K := by
    rw [← cancel_mono ((_root_.DerivedCategory.tensorRightSingleFunctorIso _ hc').hom.app K),
      Iso.inv_hom_id_app, Category.assoc,
      leftDerivedTensorRightIso_hom_app_comp_tensorRightSingleFunctorIso_hom_app _ hc',
      Iso.inv_hom_id_app]
  have hE := leftDerivedTensorRightUpperStarMap_app_comp g (𝟙 ((g)^*[A].obj c)) X
  rw [leftDerivedUpperStarDerivedSingleMap_id] at hE
  have hN := (leftDerivedTensorRightIso ((g)^*[A].obj c)).hom.naturality
    ((leftDerivedUpperStarIsoMapDerivedCategory A g).inv.app X)
  have hι := (leftDerivedUpperStarIsoMapDerivedCategory A g).inv.naturality
    ((leftDerivedTensorRightIso c).inv.app X)
  rw [hT, hTW, Functor.map_comp, Category.assoc]
  have hd := leftDerivedTensorRightUpperStarMap_id_app g c X
  rw [← cancel_epi ((leftDerivedUpperStarIsoMapDerivedCategory A g).inv.app _),
    Iso.inv_hom_id_app_assoc] at hd
  simp only [Category.assoc]
  erw [← hN]
  rw [← reassoc_of% hd, reassoc_of% hι, hE, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- `Etale.map_tensorRightSingleFunctorIso_hom_app_comp_mapDerivedCategorySquareIso_hom_app`,
shifted by `2`: the map `Lg^*((K ⊗ᴸ c[0])[2]) ⟶ (Lg^* K ⊗ᴸ (g^* c)[0])[2]` induced by the derived
square of `δ₀` is the commutation of `Lg^*` with the shift followed by the tensor comparison of
`Lg^*` and `Lg^*(c[0]) ≅ (g^* c)[0]`. -/
theorem leftDerivedUpperStarIsoMapDerivedCategory_hom_app_comp_shift_map_eq
    [(g)^*[A].PreservesFlat] (c : Sheaf Y.smallEtaleTopology A) (hc : ObjectProperty.flat c)
    (hc' : ObjectProperty.flat ((g)^*[A].obj c))
    [PreservesFiniteLimits (tensorRight c)] [PreservesFiniteColimits (tensorRight c)]
    [PreservesFiniteLimits (tensorRight ((g)^*[A].obj c))]
    [PreservesFiniteColimits (tensorRight ((g)^*[A].obj c))]
    (X : _root_.DerivedCategory (Sheaf Y.smallEtaleTopology A)) :
    (leftDerivedUpperStarIsoMapDerivedCategory A g).hom.app _ ≫
        ((g)^*[A].mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ ≫
        ((g)^*[A].mapDerivedCategory.map
            ((_root_.DerivedCategory.tensorRightSingleFunctorIso c hc).hom.app X) ≫
          (Functor.mapDerivedCategorySquareIso
            (Functor.Monoidal.commTensorRight (g)^*[A] c).symm).hom.app X ≫
          (_root_.DerivedCategory.tensorRightSingleFunctorIso _ hc').inv.app _ ≫
          (derivedTensorRight A Z ((_root_.DerivedCategory.singleFunctor _ 0).obj
            ((g)^*[A].obj c))).map
              ((leftDerivedUpperStarIsoMapDerivedCategory A g).inv.app X))⟦(2 : ℤ)⟧' =
      ((L((g)^*[A])).commShiftIso (2 : ℤ)).hom.app
          ((derivedTensorRight A Y ((_root_.DerivedCategory.singleFunctor _ 0).obj c)).obj X) ≫
        (((leftDerivedUpperStarTensorComparison A g).app X).app
            ((_root_.DerivedCategory.singleFunctor _ 0).obj c) ≫
          ((-⊗ᴸ-(Z)[A]).obj (L((g)^*[A]).obj X)).map
            ((singleFunctorCompLeftDerivedUpperStarIso A g).hom.app c))⟦(2 : ℤ)⟧' := by
  rw [Functor.CommShift.ofIso_commShiftIso_hom_app, Iso.symm_inv, Iso.symm_hom,
    Category.assoc, Category.assoc, ← Functor.map_comp,
    ← map_tensorRightSingleFunctorIso_hom_app_comp_mapDerivedCategorySquareIso_hom_app]
  rfl

end Pullback

end AlgebraicGeometry.Etale
