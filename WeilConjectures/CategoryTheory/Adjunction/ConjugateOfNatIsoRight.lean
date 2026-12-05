/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Conjugates along a transported adjunction

The identity of a left adjoint `L` is conjugate, along `adj : L ⊣ R` and the transported
adjunction `adj.ofNatIsoRight e : L ⊣ R'`, to the isomorphism `e : R ≅ R'`
(`CategoryTheory.conjugateEquiv_ofNatIsoRight_id`).
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory

/-- The identity of a left adjoint is conjugate to the isomorphism `e` along which the right
adjoint is transported in `Adjunction.ofNatIsoRight`. -/
lemma conjugateEquiv_ofNatIsoRight_id {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R R' : D ⥤ C} (adj : L ⊣ R) (e : R ≅ R') :
    conjugateEquiv adj (adj.ofNatIsoRight e) (𝟙 L) = e.hom := by
  ext X
  simp only [Adjunction.ofNatIsoRight, conjugateEquiv_apply_app, NatTrans.comp_app,
    Functor.id_obj, Functor.comp_obj, Functor.whiskerLeft_app, NatTrans.id_app,
    CategoryTheory.Functor.map_id, Category.id_comp, Category.assoc]
  rw [← e.hom.naturality, Adjunction.right_triangle_components_assoc]

end CategoryTheory
