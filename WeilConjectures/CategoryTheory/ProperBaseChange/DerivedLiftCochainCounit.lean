/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.Exact.ExactEquivalenceDerivedSquares
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Lifts into a left derived functor on localized complexes

For an additive functor `F` with a left derived functor `LF` and a natural transformation
`ν : G ⟶ F` from an exact functor `G`, the induced natural transformation
`G.mapDerivedCategory ⟶ LF` is computed on localized complexes by `ν`.

## Main statements

- `CategoryTheory.leftDerivedLift_app_Q_comp_derivedCochainCounit`
-/

@[expose] public section
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- The lift of the localized transformation `ν : G ⟶ F` into the left derived functor of
`F`, followed by the cochain counit, is the localized transformation. -/
theorem leftDerivedLift_app_Q_comp_derivedCochainCounit (F : A ⥤ B) [F.Additive]
    (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (ν : G ⟶ F) (LF : DerivedCategory A ⥤ DerivedCategory B)
    (ε : DerivedCategory.Qh ⋙ LF ⟶ F.mapHomotopyCategory (.up ℤ) ⋙ DerivedCategory.Qh)
    [LF.IsLeftDerivedFunctor ε (HomotopyCategory.quasiIso A (.up ℤ))]
    (P : CochainComplex A ℤ) :
    (LF.leftDerivedLift ε (HomotopyCategory.quasiIso A (.up ℤ)) G.mapDerivedCategory
        (G.mapDerivedCategoryFactorsh.hom ≫ Functor.whiskerRight
          (NatTrans.mapHomotopyCategory ν (.up ℤ)) DerivedCategory.Qh)).app
          (DerivedCategory.Q.obj P) ≫
        (derivedCochainCounit F LF ε).app P =
      G.mapDerivedCategoryFactors.hom.app P ≫
        DerivedCategory.Q.map ((NatTrans.mapHomologicalComplex ν (.up ℤ)).app P) := by
  have hκ := Functor.leftDerived_fac_app LF ε (HomotopyCategory.quasiIso A (.up ℤ))
    G.mapDerivedCategory (G.mapDerivedCategoryFactorsh.hom ≫ Functor.whiskerRight
      (NatTrans.mapHomotopyCategory ν (.up ℤ)) DerivedCategory.Qh)
    ((HomotopyCategory.quotient _ _).obj P)
  simp only [derivedCochainCounit, derivedCochainComparisonFactors, NatTrans.comp_app,
    Iso.trans_inv, Iso.symm_inv, Functor.isoWhiskerRight_inv, Functor.isoWhiskerLeft_inv,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.assoc]
  rw [← NatTrans.naturality_assoc]
  simp only [Functor.comp_obj]
  rw [reassoc_of% hκ]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Category.assoc,
    Functor.mapDerivedCategoryFactorsh_hom_app, ← Functor.map_comp_assoc, Iso.inv_hom_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]
  congr 1
  have hmid : (G.mapHomotopyCategoryFactors (.up ℤ)).inv.app P ≫
      (NatTrans.mapHomotopyCategory ν (.up ℤ)).app ((HomotopyCategory.quotient _ _).obj P) ≫
      (F.mapHomotopyCategoryFactors (.up ℤ)).hom.app P =
      (HomotopyCategory.quotient _ _).map ((NatTrans.mapHomologicalComplex ν (.up ℤ)).app P) := by
    simp only [Functor.mapHomotopyCategoryFactors, Quotient.lift.isLift_inv,
      Quotient.lift.isLift_hom, NatTrans.mapHomotopyCategory_app, Category.id_comp]
    exact Category.comp_id _
  rw [hmid, DerivedCategory.quotientCompQhIso_hom_naturality, Iso.inv_hom_id_app_assoc]

end CategoryTheory
