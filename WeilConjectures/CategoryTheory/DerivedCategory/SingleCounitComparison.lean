/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.HomotopyCategory.Adjunction
public import WeilConjectures.Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseLeftDerived

/-!
# The counit of a left derived functor on single complexes

Let `F : C ⥤ D` be an additive functor between abelian categories and let
`T : D(C) ⥤ D(D)` come with a natural transformation `ε : Q ⋙ T ⟶ F ⋙ Q` on cochain complexes,
for instance the counit of a left derived functor. On a single complex `X[0]` it gives a map
`T (X[0]) ⟶ (F X)[0]`, natural in `X`. If `T` is left adjoint to the termwise localization of a
right adjoint `G` of `F`, compatibly with `ε` and with the adjunction `F ⊣ G` on complexes, then
the adjunct of this map followed by `(F X)[0] ⟶ Y[0]` is the image of the ordinary adjunct.

## Main definitions

* `DerivedCategory.singleCounit`: the map `T (X[0]) ⟶ (F X)[0]` induced by `ε`.

## Main statements

* `DerivedCategory.singleCounit_naturality`: its naturality in `X`.
* `DerivedCategory.homEquiv_singleCounit_comp`: its adjunct.
* `CategoryTheory.Adjunction.mapHomologicalComplex_homEquiv_single`: the adjunction on complexes
  on single complexes is the ordinary adjunction.
-/

@[expose] public noncomputable section

universe v₁ v₂ u₁ u₂ w₁ w₂

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  {F : C ⥤ D} {G : D ⥤ C} [F.Additive] [G.Additive]

/-- The adjunction on cochain complexes, evaluated on single complexes, is the ordinary
adjunction. -/
theorem mapHomologicalComplex_homEquiv_single (adj : F ⊣ G) {X : C} {Y : D}
    (f : F.obj X ⟶ Y) :
    ((adj.mapHomologicalComplex (.up ℤ)).homEquiv
      ((HomologicalComplex.single C (.up ℤ) 0).obj X)
      ((HomologicalComplex.single D (.up ℤ) 0).obj Y))
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X ≫
          (HomologicalComplex.single D (.up ℤ) 0).map f) ≫
        (HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).hom.app Y =
      (HomologicalComplex.single C (.up ℤ) 0).map ((adj.homEquiv X Y) f) := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [Adjunction.homEquiv_unit, HomologicalComplex.comp_f,
    Adjunction.mapHomologicalComplex_unit_app_f, Functor.mapHomologicalComplex_map_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self,
    HomologicalComplex.single_map_f_self, Functor.map_comp, Category.assoc]
  simp only [← G.map_comp_assoc, Iso.inv_hom_id_assoc]
  rw [G.map_comp]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [← adj.unit.naturality_assoc]
  rfl

end CategoryTheory.Adjunction

namespace DerivedCategory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]
  {F : C ⥤ D} [F.Additive] {T : DerivedCategory C ⥤ DerivedCategory D}

/-- The map `T (X[0]) ⟶ (F X)[0]` induced by a natural transformation
`ε : Q ⋙ T ⟶ F ⋙ Q` on cochain complexes. -/
def singleCounit (ε : Q ⋙ T ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q) (X : C) :
    T.obj ((singleFunctor C 0).obj X) ⟶ (singleFunctor D 0).obj (F.obj X) :=
  T.map ((singleFunctorIsoCompQ C 0).hom.app X) ≫
    ε.app ((HomologicalComplex.single C (.up ℤ) 0).obj X) ≫
    Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X) ≫
    (singleFunctorIsoCompQ D 0).inv.app (F.obj X)

variable (ε : Q ⋙ T ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q)

/-- The map `T (X[0]) ⟶ (F X)[0]` is the component of `ε` at `X[0]` followed by the image under `Q`
of the comparison of `F` applied to `X[0]` with `(F X)[0]`. -/
theorem singleCounit_eq (X : C) :
    singleCounit ε X = ε.app ((HomologicalComplex.single C (.up ℤ) 0).obj X) ≫
      Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X) := by
  simp only [singleCounit, singleFunctorIsoCompQ, Iso.refl_hom, Iso.refl_inv, NatTrans.id_app]
  erw [T.map_id, Category.id_comp, Category.comp_id]

/-- The map `T (X[0]) ⟶ (F X)[0]` is natural in `X`. -/
theorem singleCounit_naturality {X Y : C} (f : X ⟶ Y) :
    T.map ((singleFunctor C 0).map f) ≫ singleCounit ε Y =
      singleCounit ε X ≫ (singleFunctor D 0).map (F.map f) := by
  rw [singleCounit_eq, singleCounit_eq]
  have h₁ := ε.naturality ((HomologicalComplex.single C (.up ℤ) 0).map f)
  have h₂ := (HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.naturality f
  dsimp only [Functor.comp_map, Functor.comp_obj] at h₁ h₂
  change T.map (Q.map ((HomologicalComplex.single C (.up ℤ) 0).map f)) ≫ _ = _
  rw [reassoc_of% h₁, ← Q.map_comp, h₂, Q.map_comp, Category.assoc]
  rfl

/-- The map `T (X[0]) ⟶ (F X)[0]` is invertible when `ε` is invertible at `X[0]`. -/
theorem isIso_singleCounit (X : C)
    [IsIso (ε.app ((HomologicalComplex.single C (.up ℤ) 0).obj X))] :
    IsIso (singleCounit ε X) := by
  rw [singleCounit_eq]
  infer_instance

/-- If `T` is left adjoint to the termwise localization of a right adjoint `G` of `F`,
compatibly with `ε` and with the adjunction on complexes, then the adjunct of
`T (X[0]) ⟶ (F X)[0] ⟶ Y[0]` is the image of the ordinary adjunct of `F X ⟶ Y`. -/
theorem homEquiv_singleCounit_comp {G : D ⥤ C} [G.Additive] [PreservesFiniteLimits G]
    [PreservesFiniteColimits G] (adj : F ⊣ G) (dadj : T ⊣ G.mapDerivedCategory) {X : C} {Y : D}
    (f : F.obj X ⟶ Y)
    (htr : (dadj.homEquiv _ _)
        (ε.app ((HomologicalComplex.single C (.up ℤ) 0).obj X) ≫
          Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X ≫
            (HomologicalComplex.single D (.up ℤ) 0).map f)) ≫
        G.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single D (.up ℤ) 0).obj Y) =
      Q.map (((adj.mapHomologicalComplex (.up ℤ)).homEquiv _ _)
        ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X ≫
          (HomologicalComplex.single D (.up ℤ) 0).map f))) :
    (dadj.homEquiv _ _) (singleCounit ε X ≫ (singleFunctor D 0).map f) ≫
        (G.mapDerivedCategorySingleFunctor 0).hom.app Y =
      (singleFunctor C 0).map ((adj.homEquiv X Y) f) := by
  have hg : (G.mapDerivedCategorySingleFunctor 0).hom.app Y =
      G.mapDerivedCategoryFactors.hom.app ((HomologicalComplex.single D (.up ℤ) 0).obj Y) ≫
        Q.map ((HomologicalComplex.singleMapHomologicalComplex G (.up ℤ) 0).hom.app Y) := by
    erw [← G.mapDerivedCategoryFactors_inv_app_mapDerivedCategorySingleFunctor_hom_app]
    erw [Iso.hom_inv_id_app_assoc]
  have he : singleCounit ε X ≫ (singleFunctor D 0).map f =
      ε.app ((HomologicalComplex.single C (.up ℤ) 0).obj X) ≫
        Q.map ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).hom.app X ≫
          (HomologicalComplex.single D (.up ℤ) 0).map f) := by
    rw [singleCounit_eq, Category.assoc, Q.map_comp]
    rfl
  rw [he, hg, ← Category.assoc]
  erw [htr]
  rw [← Q.map_comp,
    Adjunction.mapHomologicalComplex_homEquiv_single]
  rfl

end DerivedCategory

namespace DerivedCategory

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {D : Type u₂} [Category.{v₂} D] [Abelian D]
  [HasDerivedCategory.{w₁} C] [HasDerivedCategory.{w₂} D]

/-- The counit of a left derived functor of an exact functor is invertible. -/
theorem isIso_counit_of_exact {F : C ⥤ D} [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {T : DerivedCategory C ⥤ DerivedCategory D}
    (ε : Q ⋙ T ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ Q)
    [T.IsLeftDerivedFunctor ε (HomologicalComplex.quasiIso C (.up ℤ))] : IsIso ε := by
  have : F.mapDerivedCategory.IsLeftDerivedFunctor F.mapDerivedCategoryFactors.hom
      (HomologicalComplex.quasiIso C (.up ℤ)) :=
    Functor.isLeftDerivedFunctor_of_inverts _ _ F.mapDerivedCategoryFactors
  let τ := Functor.leftDerivedNatIso F.mapDerivedCategory T F.mapDerivedCategoryFactors.hom ε
    (HomologicalComplex.quasiIso C (.up ℤ)) (Iso.refl _)
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  have h := Functor.leftDerivedNatTrans_app F.mapDerivedCategory T F.mapDerivedCategoryFactors.hom
    ε (HomologicalComplex.quasiIso C (.up ℤ)) (𝟙 _) X
  have : IsIso (τ.hom.app (Q.obj X)) := inferInstance
  have hε : ε.app X = inv (τ.hom.app (Q.obj X)) ≫ F.mapDerivedCategoryFactors.hom.app X := by
    rw [IsIso.eq_inv_comp]
    refine h.trans ?_
    simp
  rw [hε]
  infer_instance

end DerivedCategory
