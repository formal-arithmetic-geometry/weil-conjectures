module

public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.ExtendScalarsQuotientComparison
public import WeilConjectures.SixFunctors.ProEtale.ScalarExtensionComparisonUpperStar
public import WeilConjectures.SixFunctors.ProEtale.FiniteCoefficient.Derived.HomComparison
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.MonoidalIso
public import WeilConjectures.CategoryTheory.DerivedCategory.LeftDerivedFunctor.UnitOfCounit

@[expose] public section

universe u u₁ u₂
open CategoryTheory MonoidalCategory Functor.OplaxMonoidal Functor.LaxMonoidal
open scoped CategoryTheory.Functor
namespace AlgebraicGeometry.ProEtale
open Scheme

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] (φ : Λ →+* Λ') (X : Scheme.{u})

lemma comparisonUpperStarCompExtendScalarsIso_inv_app_unit_comp_η :
    (comparisonUpperStarCompExtendScalarsIso φ X).inv.app (𝟙_ _) ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).map (η ν^*(X)[ModuleCat.{u + 1} Λ]) ≫
          η (Sheaf.extendScalars (ProEt.topology X) φ) =
      ν^*(X)[ModuleCat.{u + 1} Λ'].map (η (Sheaf.extendScalars X.smallEtaleTopology φ)) ≫
        η ν^*(X)[ModuleCat.{u + 1} Λ'] := by
  let := φ.toAlgebra
  have h := (isMonoidal_sheafExtendScalarsCompComparisonUpperStarIso_hom Λ Λ' X).unit
  have h' : (sheafExtendScalarsCompComparisonUpperStarIso Λ Λ' X).hom.app (𝟙_ _) ≫
      η (ν^*(X)[ModuleCat.{u + 1} Λ] ⋙ sheafExtendScalars (algebraMap Λ Λ') X) =
      η (Etale.sheafExtendScalars (algebraMap Λ Λ') X ⋙ ν^*(X)[ModuleCat.{u + 1} Λ']) := by
    rw [← cancel_epi (ε (Etale.sheafExtendScalars (algebraMap Λ Λ') X ⋙
      ν^*(X)[ModuleCat.{u + 1} Λ'])), reassoc_of% h, Functor.Monoidal.ε_η,
      Functor.Monoidal.ε_η]
  rw [Functor.OplaxMonoidal.comp_η, Functor.OplaxMonoidal.comp_η] at h'
  exact h'

end AlgebraicGeometry.ProEtale

open _root_.DerivedCategory

namespace CategoryTheory.Functor

variable {C : Type u₁} [Category.{u + 1} C] [Abelian C] [IsGrothendieckAbelian.{u + 1} C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalClosed C] [BraidedCategory C]
  [Abelian.HasFunctorialFlatResolution C]
  {D : Type u₂} [Category.{u + 1} D] [Abelian D] [IsGrothendieckAbelian.{u + 1} D]
  [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalClosed D] [BraidedCategory D]
  [Abelian.HasFunctorialFlatResolution D]
  (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
  [F.IsLeftAdjoint] [F.Monoidal]

lemma mapDerivedCategory_map_singleFunctorObjUnitIso_inv_comp :
    F.mapDerivedCategory.map (singleFunctorObjUnitIso C).inv ≫
        (F.mapDerivedCategorySingleFunctor 0).hom.app (𝟙_ C) ≫
          (singleFunctor D 0).map (η F) ≫ (singleFunctorObjUnitIso D).hom =
      F.mapDerivedCategory.map (ε Qh) ≫ F.mapDerivedCategoryFactorsh.hom.app (𝟙_ _) ≫
        Qh.map (η (F.mapHomotopyCategory (.up ℤ))) ≫ CategoryTheory.inv (ε Qh) := by
  have := DerivedCategory.isIso_ε_Qh D
  rw [← cancel_mono (ε DerivedCategory.Qh)]
  have hε : ε (HomotopyCategory.quotient C (.up ℤ)) = 𝟙 _ := rfl
  have hη : η (HomotopyCategory.quotient D (.up ℤ)) = 𝟙 _ := rfl
  have hf : (F.mapHomotopyCategoryFactors (.up ℤ)).inv.app (𝟙_ _) = 𝟙 _ := rfl
  simp only [singleFunctorObjUnitIso, comp_obj, HomotopyCategory.quotient_obj_singleFunctors_obj,
    mapIso_symm, Iso.trans_inv, Iso.symm_inv, asIso_hom, mapIso_hom, Monoidal.εIso_hom,
    Iso.app_inv, Category.assoc, map_comp, mapDerivedCategorySingleFunctor_hom_app,
    Iso.trans_hom, Iso.app_hom, Iso.symm_hom, mapIso_inv, Monoidal.εIso_inv, asIso_inv,
    NatTrans.naturality_assoc, comp_map, Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app_map_assoc,
    IsIso.inv_hom_id, Category.comp_id, mapHomotopyCategory_obj]
  erw [Functor.mapDerivedCategoryFactorsh_hom_app]
  simp only [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [hε]
  erw [CategoryTheory.Functor.map_id DerivedCategory.Qh,
    CategoryTheory.Functor.map_id F.mapDerivedCategory]
  erw [Category.id_comp]
  rw [hη]
  erw [CategoryTheory.Functor.map_id DerivedCategory.Qh]
  erw [Category.comp_id]
  rw [hf]
  erw [CategoryTheory.Functor.map_id DerivedCategory.Qh]
  erw [Category.id_comp]
  simp only [Functor.mapHomotopyCategory_η, Functor.mapCochainComplex_η,
    Functor.mapCochainComplexεIso, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv,
    Functor.Monoidal.εIso_inv, Iso.app_hom, Functor.map_comp, Category.assoc]
  rfl

section NatTransUnit

variable {F F' : C ⥤ D} [F.Additive] [F.IsLeftAdjoint] [F.Monoidal]
  [F'.Additive] [F'.IsLeftAdjoint] [F'.Monoidal]

omit [Abelian.HasFunctorialFlatResolution C] [Abelian.HasFunctorialFlatResolution D] in
lemma natTransMapHomotopyCategory_app_unit_comp_η_of_unit (τ : F ⟶ F')
    (hτ : τ.app (𝟙_ C) ≫ η F' = η F) :
    (NatTrans.mapHomotopyCategory τ (.up ℤ)).app (𝟙_ _) ≫ η (F'.mapHomotopyCategory (.up ℤ)) =
      η (F.mapHomotopyCategory (.up ℤ)) := by
  have hε : ε F ≫ τ.app (𝟙_ C) = ε F' := by
    rw [← cancel_mono (η F'), Category.assoc, hτ, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  refine (?_ : (HomotopyCategory.quotient D (.up ℤ)).map
      ((NatTrans.mapHomologicalComplex τ (.up ℤ)).app (𝟙_ _)) ≫
        (HomotopyCategory.quotient D (.up ℤ)).map F'.mapCochainComplexεIso.inv =
      (HomotopyCategory.quotient D (.up ℤ)).map F.mapCochainComplexεIso.inv)
  rw [← Functor.map_comp]
  congr 1
  rw [← cancel_epi F.mapCochainComplexεIso.hom, Iso.hom_inv_id]
  have h : F.mapCochainComplexεIso.hom ≫ (NatTrans.mapHomologicalComplex τ (.up ℤ)).app (𝟙_ _) =
      F'.mapCochainComplexεIso.hom := by
    apply HomologicalComplex.from_single_hom_ext
    simp only [HomologicalComplex.comp_f, NatTrans.mapHomologicalComplex_app_f,
      mapCochainComplexεIso_hom_f_zero, Category.assoc]
    erw [τ.naturality]
    rw [reassoc_of% hε]
  rw [reassoc_of% h, Iso.hom_inv_id]

end NatTransUnit

end CategoryTheory.Functor

namespace AlgebraicGeometry.ProEtale

open Scheme

variable (Λ : Type (u + 1)) [CommRing Λ] (X : Scheme.{u})

lemma mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq :
    (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ X).hom =
      D(ν^*(X)[ModuleCat.{u + 1} Λ]).map (ε Qh) ≫
        (ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategoryFactorsh.hom.app (𝟙_ _) ≫
          Qh.map (η ((ν^*(X)[ModuleCat.{u + 1} Λ]).mapHomotopyCategory (.up ℤ))) ≫
            CategoryTheory.inv (ε Qh) :=
  (ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategory_map_singleFunctorObjUnitIso_inv_comp

section Counit

variable {Λ Λ' : Type (u + 1)} [CommRing Λ] [CommRing Λ'] {φ : Λ →+* Λ'}
  (hφ : Function.Surjective φ) {a : Λ} (ha : RingHom.ker φ = Ideal.span {a}) (X : Scheme.{u})

lemma comparisonUpperStarDerivedExtendScalarsIso_inv_app_comp_counit
    [(Sheaf.extendScalars (ProEt.topology X) φ).PreservesKFlatQuasiIso]
    [(Sheaf.extendScalars X.smallEtaleTopology φ).PreservesKFlatQuasiIso]
    (K : HomotopyCategory (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ)) (.up ℤ)) :
    (comparisonUpperStarDerivedExtendScalarsIso hφ ha X).inv.app (Qh.obj K) ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctor.map
          ((ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategoryFactorsh.hom.app K) ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctorCounit.app
          (((ν^*(X)[ModuleCat.{u + 1} Λ]).mapHomotopyCategory (.up ℤ)).obj K) =
      D(ν^*(X)[ModuleCat.{u + 1} Λ']).map
          ((Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctorCounit.app K) ≫
        (ν^*(X)[ModuleCat.{u + 1} Λ']).mapDerivedCategoryFactorsh.hom.app
          (((Sheaf.extendScalars X.smallEtaleTopology φ).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K ≫
          (Functor.mapHomotopyCategoryCompIso (comparisonUpperStarCompExtendScalarsIso φ X)
            (.up ℤ)).inv.app K) := by
  have h := Functor.leftDerivedNatTrans_app _ _
    (derivedExtendScalarsComparisonUpperStarCounit hφ ha X)
    (comparisonUpperStarDerivedExtendScalarsCounit hφ ha X)
    (HomotopyCategory.quasiIso _ (.up ℤ)) (Iso.refl _).inv K
  have h₁ : (comparisonUpperStarDerivedExtendScalarsCounit hφ ha X).app K =
      (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctor.map
          ((ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategoryFactorsh.hom.app K) ≫
        (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctorCounit.app
          (((ν^*(X)[ModuleCat.{u + 1} Λ]).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (comparisonUpperStarCompExtendScalarsIso φ X)
            (.up ℤ)).hom.app K) := by
    simp only [comparisonUpperStarDerivedExtendScalarsCounit,
      Functor.mapDerivedCategoryCompLeftDerivedFunctorCounit, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Category.id_comp]
    exact Category.id_comp _
  have h₂ : (derivedExtendScalarsComparisonUpperStarCounit hφ ha X).app K =
      D(ν^*(X)[ModuleCat.{u + 1} Λ']).map
          ((Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctorCounit.app K) ≫
        (ν^*(X)[ModuleCat.{u + 1} Λ']).mapDerivedCategoryFactorsh.hom.app
          (((Sheaf.extendScalars X.smallEtaleTopology φ).mapHomotopyCategory (.up ℤ)).obj K) ≫
        Qh.map ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K) := by
    simp only [derivedExtendScalarsComparisonUpperStarCounit,
      Functor.leftDerivedFunctorCompMapDerivedCategoryRightCounit, NatTrans.comp_app,
      Functor.associator_inv_app, Functor.associator_hom_app, Functor.whiskerRight_app,
      Functor.whiskerLeft_app, Category.id_comp]
    exact Category.id_comp _
  rw [h₁, h₂, Iso.refl_inv, NatTrans.id_app, Category.comp_id] at h
  rw [Functor.map_comp, ← reassoc_of% h]
  simp only [← Functor.map_comp, Iso.hom_inv_id_app]
  erw [CategoryTheory.Functor.map_id, Category.comp_id]
  rfl

/-- The unit comparison of the derived extension of scalars of pro-étale sheaves,
`Ψ Λ_X ≅ Λ'_X`. -/
noncomputable def derivedExtendScalarsUnitIso :
    (derivedExtendScalars hφ ha X).obj (𝟙_ _) ≅ 𝟙_ _ :=
  haveI := preservesKFlatQuasiIso_extendScalars hφ ha X
  letI := (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).leftDerivedFunctorOplaxMonoidal
  haveI := (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).isIso_leftDerivedFunctorOplaxMonoidal_η
  asIso (η (Sheaf.extendScalars (Scheme.ProEt.topology X) φ).leftDerivedFunctor)

lemma comparisonUpperStarCompExtendScalarsIso_inv_app_mapHomotopyCategory_unit_comp_η :
    ((Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app (𝟙_ _) ≫
        (Functor.mapHomotopyCategoryCompIso (comparisonUpperStarCompExtendScalarsIso φ X)
          (.up ℤ)).inv.app (𝟙_ _)) ≫
        ((Sheaf.extendScalars (ProEt.topology X) φ).mapHomotopyCategory (.up ℤ)).map
          (η ((ν^*(X)[ModuleCat.{u + 1} Λ]).mapHomotopyCategory (.up ℤ))) ≫
        η ((Sheaf.extendScalars (ProEt.topology X) φ).mapHomotopyCategory (.up ℤ)) =
      ((ν^*(X)[ModuleCat.{u + 1} Λ']).mapHomotopyCategory (.up ℤ)).map
          (η ((Sheaf.extendScalars X.smallEtaleTopology φ).mapHomotopyCategory (.up ℤ))) ≫
        η ((ν^*(X)[ModuleCat.{u + 1} Λ']).mapHomotopyCategory (.up ℤ)) := by
  rw [Functor.mapHomotopyCategory_map_η_comp_η, Functor.mapHomotopyCategory_map_η_comp_η,
    Functor.mapHomotopyCategoryCompIso_refl_hom_app, Category.id_comp]
  refine (?_ : (NatTrans.mapHomotopyCategory (comparisonUpperStarCompExtendScalarsIso φ X).inv
    (.up ℤ)).app (𝟙_ _) ≫ _ = _)
  refine Functor.natTransMapHomotopyCategory_app_unit_comp_η_of_unit _ ?_
  exact comparisonUpperStarCompExtendScalarsIso_inv_app_unit_comp_η φ X

lemma comparisonUpperStarDerivedExtendScalarsIso_inv_app_unit_comp :
    haveI := Etale.preservesKFlatQuasiIso_extendScalars hφ ha X
    letI := (Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctorOplaxMonoidal
    (comparisonUpperStarDerivedExtendScalarsIso hφ ha X).inv.app (𝟙_ _) ≫
        (derivedExtendScalars hφ ha X).map
          (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ X).hom ≫
        (derivedExtendScalarsUnitIso hφ ha X).hom =
      D(ν^*(X)[ModuleCat.{u + 1} Λ']).map
          (η (Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctor) ≫
        (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ' X).hom := by
  have := preservesKFlatQuasiIso_extendScalars hφ ha X
  have := Etale.preservesKFlatQuasiIso_extendScalars hφ ha X
  have := DerivedCategory.isIso_ε_Qh (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ))
  have := DerivedCategory.isIso_ε_Qh (Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} Λ'))
  have := DerivedCategory.isIso_ε_Qh (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ))
  have := DerivedCategory.isIso_ε_Qh (Sheaf (ProEt.topology X) (ModuleCat.{u + 1} Λ'))
  have h := Functor.app_unit_comp_map_comp_eq_of_counit
    (ν^*(X)[ModuleCat.{u + 1} Λ]).mapDerivedCategoryFactorsh.hom
    (Sheaf.extendScalars (ProEt.topology X) φ).leftDerivedFunctorCounit
    (Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctorCounit
    (ν^*(X)[ModuleCat.{u + 1} Λ']).mapDerivedCategoryFactorsh.hom
    (asIso (ε Qh)) (asIso (ε Qh)) (asIso (ε Qh)) (asIso (ε Qh))
    (η ((ν^*(X)[ModuleCat.{u + 1} Λ]).mapHomotopyCategory (.up ℤ)))
    (η ((Sheaf.extendScalars (ProEt.topology X) φ).mapHomotopyCategory (.up ℤ)))
    (η ((Sheaf.extendScalars X.smallEtaleTopology φ).mapHomotopyCategory (.up ℤ)))
    (η ((ν^*(X)[ModuleCat.{u + 1} Λ']).mapHomotopyCategory (.up ℤ)))
    (comparisonUpperStarDerivedExtendScalarsIso hφ ha X).symm
    (fun K ↦ (Functor.mapHomotopyCategoryCompIso (Iso.refl _) (.up ℤ)).hom.app K ≫
      (Functor.mapHomotopyCategoryCompIso (comparisonUpperStarCompExtendScalarsIso φ X)
        (.up ℤ)).inv.app K)
    (comparisonUpperStarDerivedExtendScalarsIso_inv_app_comp_counit hφ ha X)
    (comparisonUpperStarCompExtendScalarsIso_inv_app_mapHomotopyCategory_unit_comp_η X)
  simp only [asIso_hom, asIso_inv, Iso.symm_hom,
    ← mapDerivedCategoryComparisonUpperStarUnitIso_hom_eq] at h
  exact h

theorem map_mapDerivedCategoryComparisonUpperStarUnitIso_inv_comp :
    haveI := Etale.preservesKFlatQuasiIso_extendScalars hφ ha X
    letI := (Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctorOplaxMonoidal
    (derivedExtendScalars hφ ha X).map
          (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ X).inv ≫
        (comparisonUpperStarDerivedExtendScalarsIso hφ ha X).hom.app (𝟙_ _) ≫
        D(ν^*(X)[ModuleCat.{u + 1} Λ']).map
          (η (Sheaf.extendScalars X.smallEtaleTopology φ).leftDerivedFunctor) ≫
        (DerivedCategory.mapDerivedCategoryComparisonUpperStarUnitIso Λ' X).hom =
      (derivedExtendScalarsUnitIso hφ ha X).hom := by
  rw [← comparisonUpperStarDerivedExtendScalarsIso_inv_app_unit_comp, Iso.hom_inv_id_app_assoc,
    ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

end Counit

end AlgebraicGeometry.ProEtale
