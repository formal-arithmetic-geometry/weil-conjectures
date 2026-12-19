/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.MapDerivedCategoryMate

/-!
# Naturality of the composition isomorphism of derived functors

The identification `D(F) ⋙ D(G) ≅ D(F ⋙ G)` of derived functors of exact functors is natural in
`G` (`CategoryTheory.Functor.mapDerivedCategoryCompIso_hom_comp_mapDerivedCategoryNatIso`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Functor

/-- The identification `D(F) ⋙ D(G) ≅ D(F ⋙ G)` is natural in `G`, in the form of a commutative
square with the isomorphism `D(F ⋙ G) ≅ D(F ⋙ G')` induced by `e : G ≅ G'`. -/
@[reassoc]
lemma mapDerivedCategoryCompIso_hom_comp_mapDerivedCategoryNatIso
    {C D E : Type*} [Category C] [Category D] [Category E] [Abelian C] [Abelian D] [Abelian E]
    [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E] (F : C ⥤ D)
    [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {G G' : D ⥤ E} [G.Additive] [G'.Additive] [Limits.PreservesFiniteLimits G]
    [Limits.PreservesFiniteColimits G] [Limits.PreservesFiniteLimits G']
    [Limits.PreservesFiniteColimits G'] (e : G ≅ G') :
    (Functor.mapDerivedCategoryCompIso F G).hom ≫
        (Functor.mapDerivedCategoryNatIso (Functor.isoWhiskerLeft F e)).hom =
      Functor.whiskerLeft F.mapDerivedCategory (Functor.mapDerivedCategoryNatIso e).hom ≫
        (Functor.mapDerivedCategoryCompIso F G').hom := by
  have h := Functor.mapDerivedCategoryNatIso_isoWhiskerLeft F e
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp] at h
  exact h

end CategoryTheory.Functor
