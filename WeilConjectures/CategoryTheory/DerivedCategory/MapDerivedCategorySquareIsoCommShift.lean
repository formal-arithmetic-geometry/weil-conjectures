/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate
public import WeilConjectures.CategoryTheory.DerivedCategory.Shift.ExactFunctor

/-!
# Shifts and squares of derived functors of exact functors

The isomorphism `Functor.mapDerivedCategorySquareIso s` of derived functors induced by an
isomorphism `s : U ⋙ P ≅ H ⋙ V` of composites of exact functors commutes with the shifts
(`CategoryTheory.Functor.commShift_mapDerivedCategorySquareIso_hom`).
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

/-- The localization of an isomorphism of composites of exact functors commutes with the
shifts. -/
theorem commShift_mapDerivedCategorySquareIso_hom
    {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
    [Abelian A] [Abelian B] [Abelian C] [Abelian D]
    [HasDerivedCategory A] [HasDerivedCategory B]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (U : A ⥤ B) (P : B ⥤ D) (H : A ⥤ C) (V : C ⥤ D)
    [U.Additive] [P.Additive] [H.Additive] [V.Additive]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits P] [PreservesFiniteColimits P]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    (s : U ⋙ P ≅ H ⋙ V) :
    NatTrans.CommShift (Functor.mapDerivedCategorySquareIso s).hom ℤ := by
  dsimp only [Functor.mapDerivedCategorySquareIso, Iso.trans_hom, Iso.symm_hom]
  infer_instance

end CategoryTheory.Functor
