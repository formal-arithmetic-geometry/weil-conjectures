/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.Triangulated
public import WeilConjectures.CategoryTheory.DerivedCategory.RightDerivedFunctor.UnitShift

/-!
# The right-derived unit on cochain complexes

For an additive functor `F` between abelian categories, `Functor.rightDerivedFunctorUnitComplexes`
is the right-derived unit `F.mapHomologicalComplex ⋙ Q ⟶ Q ⋙ F.rightDerivedFunctor` on cochain
complexes, obtained from `F.rightDerivedFunctorUnit` and the quotient identifications. It commutes
with the shifts (`Functor.commShift_rightDerivedFunctorUnitComplexes`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

/-- The inverse of `F.mapHomotopyCategoryFactors` has identity components. -/
lemma mapHomotopyCategoryFactors_inv_app {V W : Type*} [Category V] [Category W]
    [Preadditive V] [Preadditive W] (F : V ⥤ W) [F.Additive] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex V c) :
    (F.mapHomotopyCategoryFactors c).inv.app K = 𝟙 _ := rfl

variable {A B : Type*} [Category A] [Category B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B] [Abelian.HasKInjectiveResolutions A]
  (F : A ⥤ B) [F.Additive]

/-- The right-derived unit of an additive functor on cochain complexes, obtained from
`F.rightDerivedFunctorUnit` and the canonical quotient identifications. -/
noncomputable def rightDerivedFunctorUnitComplexes :
    F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q ⟶
      DerivedCategory.Q ⋙ F.rightDerivedFunctor :=
  whiskerLeft _ (DerivedCategory.quotientCompQhIso B).inv ≫
    (associator (F.mapHomologicalComplex (.up ℤ)) (HomotopyCategory.quotient B (.up ℤ))
      DerivedCategory.Qh).inv ≫
    whiskerRight (F.mapHomotopyCategoryFactors (.up ℤ)).inv DerivedCategory.Qh ≫
    (associator (HomotopyCategory.quotient A (.up ℤ)) (F.mapHomotopyCategory (.up ℤ))
      DerivedCategory.Qh).hom ≫
    whiskerLeft (HomotopyCategory.quotient A (.up ℤ)) F.rightDerivedFunctorUnit ≫
    (associator (HomotopyCategory.quotient A (.up ℤ)) DerivedCategory.Qh
      F.rightDerivedFunctor).inv ≫
    whiskerRight (DerivedCategory.quotientCompQhIso A).hom F.rightDerivedFunctor

/-- The components of `rightDerivedFunctorUnitComplexes`. -/
lemma rightDerivedFunctorUnitComplexes_app (K : CochainComplex A ℤ) :
    F.rightDerivedFunctorUnitComplexes.app K =
      (DerivedCategory.quotientCompQhIso B).inv.app _ ≫
        F.rightDerivedFunctorUnit.app ((HomotopyCategory.quotient _ _).obj K) ≫
        F.rightDerivedFunctor.map ((DerivedCategory.quotientCompQhIso A).hom.app K) := by
  simp only [rightDerivedFunctorUnitComplexes, NatTrans.comp_app, whiskerLeft_app,
    whiskerRight_app, associator_hom_app, associator_inv_app, mapHomotopyCategoryFactors_inv_app,
    Category.id_comp]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rfl

/-- The right-derived unit on cochain complexes commutes with the shifts. -/
instance commShift_rightDerivedFunctorUnitComplexes :
    NatTrans.CommShift F.rightDerivedFunctorUnitComplexes ℤ := by
  dsimp only [rightDerivedFunctorUnitComplexes]
  infer_instance

end CategoryTheory.Functor
