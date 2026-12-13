/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.DerivedAdjunctionSingleFlat
public import WeilConjectures.CategoryTheory.ModuleObjects.DerivedExtendScalarsComp

/-!
# The transition of the derived extensions of scalars on a flat module placed in degree zero

Let `φ : R ⟶ S`, `ψ : S ⟶ T` and `χ : R ⟶ T` be morphisms of commutative algebra objects with
`φ ≫ ψ = χ`, and `M` a flat `R`-module. The transition
`S ⊗ᴸ_R M ⟶ Res_ψ(T ⊗ᴸ_S (S ⊗ᴸ_R M)) ≅ Res_ψ(T ⊗ᴸ_R M)`, the unit of the derived extension of
scalars along `ψ` followed by the transitivity isomorphism (`Mod.derivedExtendScalarsCompIso`),
is, on `M` placed in degree zero, the transition of modules `S ⊗_R M ⟶ Res_ψ(T ⊗_R M)`
(`Mod.extendScalarsTransitionMap`) placed in degree zero
(`Mod.derivedExtendMapDerivedCategoryAdjunction_unit_app_comp_derivedExtendScalarsCompIso`).
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory MonObj Limits

namespace CategoryTheory.Mod

variable {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [SymmetricCategory C] [MonoidalClosed C] [IsGrothendieckAbelian.{v} C]
  [Abelian.HasFunctorialFlatResolution C]
  {R S T : C} [MonObj R] [MonObj S] [MonObj T] [IsCommMonObj R] [IsCommMonObj S]
  [IsCommMonObj T] {φ : R ⟶ S} [IsMonHom φ] {ψ : S ⟶ T} [IsMonHom ψ] {χ : R ⟶ T} [IsMonHom χ]

/-- The transition `S ⊗_R M ⟶ Res_ψ(T ⊗_R M)` of the extensions of scalars along `φ` and
`χ = φ ≫ ψ`: the transpose under `S ⊗_R - ⊣ Res_φ` of the unit `M ⟶ Res_χ(T ⊗_R M)`. -/
noncomputable def extendScalarsTransitionMap (h : φ ≫ ψ = χ) (M : Mod C R) :
    (extendScalars φ).obj M ⟶ (comap ψ).obj ((extendScalars χ).obj M) :=
  ((extendRestrictAdjunction φ).homEquiv _ _).symm
    ((extendRestrictAdjunction χ).unit.app M ≫
      ((comapCongr h.symm ≪≫ comapComp φ ψ).hom.app ((extendScalars χ).obj M)))

omit [MonoidalPreadditive C] [Abelian.HasFunctorialFlatResolution C] [IsCommMonObj S]
  [IsCommMonObj T] in
/-- The unit of `S ⊗_R - ⊣ Res_φ` followed by `Res_φ` of `extendScalarsTransitionMap` is the unit
of `T ⊗_R - ⊣ Res_χ`. -/
lemma extendRestrictAdjunction_unit_app_comp_map_extendScalarsTransitionMap (h : φ ≫ ψ = χ)
    (M : Mod C R) :
    (extendRestrictAdjunction φ).unit.app M ≫ (comap φ).map (extendScalarsTransitionMap h M) =
      (extendRestrictAdjunction χ).unit.app M ≫
        ((comapCongr h.symm ≪≫ comapComp φ ψ).hom.app ((extendScalars χ).obj M)) := by
  rw [extendScalarsTransitionMap]
  exact (Adjunction.homEquiv_unit _ _ _ _).symm.trans (Equiv.apply_symm_apply _ _)

omit [SymmetricCategory C] [Abelian.HasFunctorialFlatResolution C] [IsCommMonObj R] [IsCommMonObj S]
  [IsCommMonObj T] in
/-- The composition isomorphism `D(Res_ψ) ⋙ D(Res_φ) ≅ D(Res_χ)` of the derived restrictions of
scalars is, on an object placed in degree zero, the composition isomorphism of the restrictions
of scalars placed in degree zero. -/
lemma mapDerivedCategoryComapCompIso_hom_app_singleFunctor (h : φ ≫ ψ = χ) (N : Mod C T) :
    (comap φ).mapDerivedCategory.map (((comap ψ).mapDerivedCategorySingleFunctor 0).hom.app N) ≫
        ((comap φ).mapDerivedCategorySingleFunctor 0).hom.app ((comap ψ).obj N) ≫
        (DerivedCategory.singleFunctor _ 0).map
          ((comapCongr h.symm ≪≫ comapComp φ ψ).inv.app N) =
      (mapDerivedCategoryComapCompIso φ ψ χ h).hom.app ((DerivedCategory.singleFunctor _ 0).obj N) ≫
        ((comap χ).mapDerivedCategorySingleFunctor 0).hom.app N := by
  have h₁ := Functor.mapDerivedCategoryCompIso_hom_app_singleFunctor (comap ψ) (comap φ) N
  have h₂ := Functor.mapDerivedCategoryNatIso_hom_app_singleFunctor
    ((comapComp φ ψ).symm ≪≫ comapCongr h) N
  have he : ((comapComp φ ψ).symm ≪≫ comapCongr h).hom.app N =
      (comapCongr h.symm ≪≫ comapComp φ ψ).inv.app N := by
    ext
    rfl
  rw [mapDerivedCategoryComapCompIso, Iso.trans_hom, NatTrans.comp_app, Category.assoc, h₂, ← he,
    ← reassoc_of% h₁, Iso.hom_inv_id_app_assoc]

/-- **The transition of the derived extensions of scalars on a flat module in degree zero**: the
unit of `T ⊗ᴸ_S - ⊣ D(Res_ψ)` at `S ⊗ᴸ_R M[0]`, followed by the transitivity isomorphism
`T ⊗ᴸ_S (S ⊗ᴸ_R M[0]) ≅ T ⊗ᴸ_R M[0]` and `T ⊗ᴸ_R M[0] ≅ (T ⊗_R M)[0]`, is
`S ⊗ᴸ_R M[0] ≅ (S ⊗_R M)[0]` followed by the transition `S ⊗_R M ⟶ Res_ψ(T ⊗_R M)` placed in
degree zero. -/
lemma derivedExtendMapDerivedCategoryAdjunction_unit_app_comp_derivedExtendScalarsCompIso
    (h : φ ≫ ψ = χ) {M : Mod C R} (hM : ObjectProperty.flat M) :
    (derivedExtendMapDerivedCategoryAdjunction ψ).unit.app
        ((extendScalars φ).leftDerivedFunctor.obj ((DerivedCategory.singleFunctor _ 0).obj M)) ≫
      (comap ψ).mapDerivedCategory.map
        ((derivedExtendScalarsCompIso φ ψ χ h).inv.app ((DerivedCategory.singleFunctor _ 0).obj M) ≫
          ((extendScalars χ).leftDerivedFunctorSingleFunctorIsoOfFlat hM).hom) =
    ((extendScalars φ).leftDerivedFunctorSingleFunctorIsoOfFlat hM).hom ≫
      (DerivedCategory.singleFunctor _ 0).map (extendScalarsTransitionMap h M) ≫
      ((comap ψ).mapDerivedCategorySingleFunctor 0).inv.app ((extendScalars χ).obj M) := by
  apply ((derivedExtendMapDerivedCategoryAdjunction φ).homEquiv _ _).injective
  set A := (DerivedCategory.singleFunctor (Mod C R) 0).obj M
  have hu := unit_conjugateEquiv_symm ((derivedExtendMapDerivedCategoryAdjunction φ).comp
    (derivedExtendMapDerivedCategoryAdjunction ψ)) (derivedExtendMapDerivedCategoryAdjunction χ)
    (mapDerivedCategoryComapCompIso φ ψ χ h).hom A
  rw [← conjugateIsoEquiv_symm_apply_hom, ← derivedExtendScalarsCompIso,
    Adjunction.comp_unit_app] at hu
  have hcc := (mapDerivedCategoryComapCompIso φ ψ χ h).hom.naturality
    ((derivedExtendScalarsCompIso φ ψ χ h).inv.app A)
  have h₁ : (derivedExtendMapDerivedCategoryAdjunction φ).unit.app A ≫
      (comap φ).mapDerivedCategory.map ((derivedExtendMapDerivedCategoryAdjunction ψ).unit.app
        ((extendScalars φ).leftDerivedFunctor.obj A) ≫
      (comap ψ).mapDerivedCategory.map ((derivedExtendScalarsCompIso φ ψ χ h).inv.app A)) =
      (derivedExtendMapDerivedCategoryAdjunction χ).unit.app A ≫
        (mapDerivedCategoryComapCompIso φ ψ χ h).inv.app _ := by
    rw [← cancel_mono ((mapDerivedCategoryComapCompIso φ ψ χ h).hom.app _), Category.assoc,
      Category.assoc, Iso.inv_hom_id_app]
    refine Eq.trans ?_ (Category.comp_id _).symm
    rw [Functor.map_comp, Category.assoc]
    simp only [Functor.comp_obj, Functor.comp_map] at hcc
    rw [hcc, reassoc_of% hu, ← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
    exact Category.comp_id _
  simp only [Adjunction.homEquiv_unit]
  have hcc' := (mapDerivedCategoryComapCompIso φ ψ χ h).inv.naturality
    ((extendScalars χ).leftDerivedFunctorSingleFunctorIsoOfFlat hM).hom
  have gχ := Adjunction.derivedAdjunction_ofNatIsoRight_unit_app_singleFunctor
    (extendRestrictAdjunction χ) hM
  have gφ := Adjunction.derivedAdjunction_ofNatIsoRight_unit_app_singleFunctor
    (extendRestrictAdjunction φ) hM
  have hsφ := ((comap φ).mapDerivedCategorySingleFunctor 0).inv.naturality
    (extendScalarsTransitionMap h M)
  have hK := mapDerivedCategoryComapCompIso_hom_app_singleFunctor h ((extendScalars χ).obj M)
  have ht := extendRestrictAdjunction_unit_app_comp_map_extendScalarsTransitionMap h M
  simp only [Functor.comp_obj, Functor.comp_map] at hcc' hsφ
  have gχ' : (derivedExtendMapDerivedCategoryAdjunction χ).unit.app A ≫
      (comap χ).mapDerivedCategory.map ((extendScalars χ).leftDerivedFunctorSingleFunctorIsoOfFlat
        hM).hom =
      (DerivedCategory.singleFunctor _ 0).map ((extendRestrictAdjunction χ).unit.app M) ≫
        ((comap χ).mapDerivedCategorySingleFunctor 0).inv.app ((extendScalars χ).obj M) := by
    refine (Iso.eq_comp_inv (((comap χ).mapDerivedCategorySingleFunctor 0).app _)).2 ?_
    rw [Category.assoc]
    exact gχ
  have gφ' : (derivedExtendMapDerivedCategoryAdjunction φ).unit.app A ≫
      (comap φ).mapDerivedCategory.map ((extendScalars φ).leftDerivedFunctorSingleFunctorIsoOfFlat
        hM).hom =
      (DerivedCategory.singleFunctor _ 0).map ((extendRestrictAdjunction φ).unit.app M) ≫
        ((comap φ).mapDerivedCategorySingleFunctor 0).inv.app ((extendScalars φ).obj M) := by
    refine (Iso.eq_comp_inv (((comap φ).mapDerivedCategorySingleFunctor 0).app _)).2 ?_
    rw [Category.assoc]
    exact gφ
  have hK' : ((comap χ).mapDerivedCategorySingleFunctor 0).inv.app ((extendScalars χ).obj M) ≫
      (mapDerivedCategoryComapCompIso φ ψ χ h).inv.app
        ((DerivedCategory.singleFunctor (Mod C T) 0).obj ((extendScalars χ).obj M)) =
      (DerivedCategory.singleFunctor _ 0).map
        ((comapCongr h.symm ≪≫ comapComp φ ψ).hom.app ((extendScalars χ).obj M)) ≫
      ((comap φ).mapDerivedCategorySingleFunctor 0).inv.app
        ((comap ψ).obj ((extendScalars χ).obj M)) ≫
      (comap φ).mapDerivedCategory.map
        (((comap ψ).mapDerivedCategorySingleFunctor 0).inv.app ((extendScalars χ).obj M)) := by
    have hiso : (comap φ).mapDerivedCategory.mapIso
        (((comap ψ).mapDerivedCategorySingleFunctor 0).app ((extendScalars χ).obj M)) ≪≫
        ((comap φ).mapDerivedCategorySingleFunctor 0).app
          ((comap ψ).obj ((extendScalars χ).obj M)) ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso
          ((comapCongr h.symm ≪≫ comapComp φ ψ).app ((extendScalars χ).obj M)).symm =
        (mapDerivedCategoryComapCompIso φ ψ χ h).app _ ≪≫
          ((comap χ).mapDerivedCategorySingleFunctor 0).app ((extendScalars χ).obj M) :=
      Iso.ext hK
    have := congrArg Iso.inv hiso
    simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Iso.app_inv, Category.assoc] at this
    exact this.symm
  rw [Functor.map_comp (comap ψ).mapDerivedCategory, ← Category.assoc
    ((derivedExtendMapDerivedCategoryAdjunction ψ).unit.app _), Functor.map_comp,
    ← Category.assoc, h₁, Category.assoc, ← hcc', reassoc_of% gχ', hK', Functor.map_comp,
    Functor.map_comp, reassoc_of% gφ', ← reassoc_of% hsφ, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, ht]

end CategoryTheory.Mod
