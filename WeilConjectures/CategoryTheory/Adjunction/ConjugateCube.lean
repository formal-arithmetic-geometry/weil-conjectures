/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Cubes of conjugates

Consider a cube of categories whose twelve edges are left adjoints, six of whose faces are filled
by natural transformations `F₁ ⋙ F₂ ⟶ G₁ ⋙ G₂`. Each face has a conjugate, a natural
transformation between the composites of the right adjoints. If the cube of the conjugates
commutes, then so does the cube of the left adjoints
(`CategoryTheory.conjugateEquiv_cube`): the two composites of the faces are natural
transformations between composites of three left adjoints, and their conjugates are the two
composites of the conjugates.

This is used when all the conjugates are identities, for instance for the commutations of the
pullbacks, the restrictions of scalars and the comparison `ν^*` of étale and pro-étale sheaves,
whose right adjoints commute strictly.
-/

@[expose] public section

namespace CategoryTheory

open CategoryTheory.Functor

section Associator

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  {L₀₁ : A ⥤ B} {R₁₀ : B ⥤ A} {L₁₂ : B ⥤ C} {R₂₁ : C ⥤ B} {L₂₃ : C ⥤ D} {R₃₂ : D ⥤ C}

/-- The conjugate of the inverse associator of three left adjoints is the inverse associator of
the right adjoints. -/
lemma conjugateEquiv_associator_inv (adj₀₁ : L₀₁ ⊣ R₁₀) (adj₁₂ : L₁₂ ⊣ R₂₁)
    (adj₂₃ : L₂₃ ⊣ R₃₂) :
    conjugateEquiv ((adj₀₁.comp adj₁₂).comp adj₂₃) (adj₀₁.comp (adj₁₂.comp adj₂₃))
      (associator _ _ _).inv = (associator _ _ _).inv := by
  ext X
  simp only [comp_obj, conjugateEquiv_apply_app, Adjunction.comp_unit_app,
    Functor.comp_map, Category.assoc, ← Functor.map_comp, associator_inv_app, Functor.map_id,
    Adjunction.comp_counit_app, Category.id_comp]
  simp

end Associator

variable {A B C D A' B' C' D' : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Category* A'] [Category* B'] [Category* C'] [Category* D']
  {rA : A ⥤ B} {rC : C ⥤ D} {rA' : A' ⥤ B'} {rC' : C' ⥤ D'}
  {nA : A ⥤ C} {nB : B ⥤ D} {nA' : A' ⥤ C'} {nB' : B' ⥤ D'}
  {gA : A ⥤ A'} {gB : B ⥤ B'} {gC : C ⥤ C'} {gD : D ⥤ D'}
  {RrA : B ⥤ A} {RrC : D ⥤ C} {RrA' : B' ⥤ A'} {RrC' : D' ⥤ C'}
  {RnA : C ⥤ A} {RnB : D ⥤ B} {RnA' : C' ⥤ A'} {RnB' : D' ⥤ B'}
  {RgA : A' ⥤ A} {RgB : B' ⥤ B} {RgC : C' ⥤ C} {RgD : D' ⥤ D}
  (arA : rA ⊣ RrA) (arC : rC ⊣ RrC) (arA' : rA' ⊣ RrA') (arC' : rC' ⊣ RrC')
  (anA : nA ⊣ RnA) (anB : nB ⊣ RnB) (anA' : nA' ⊣ RnA') (anB' : nB' ⊣ RnB')
  (agA : gA ⊣ RgA) (agB : gB ⊣ RgB) (agC : gC ⊣ RgC) (agD : gD ⊣ RgD)

/-- **Cubes of conjugates.** Given six natural transformations filling the faces of a cube of
left adjoints, if the cube of their conjugates (`hτ`) commutes, then the two composites
`nB' (gB (rA X)) ⟶ rC' (gC (nA X))` of the natural transformations agree. -/
theorem conjugateEquiv_cube (cB : gB ⋙ nB' ⟶ nB ⋙ gD) (cA : gA ⋙ nA' ⟶ nA ⋙ gC)
    (eY : rA ⋙ nB ⟶ nA ⋙ rC) (eZ : rA' ⋙ nB' ⟶ nA' ⋙ rC') (uB : rA ⋙ gB ⟶ gA ⋙ rA')
    (uD : rC ⋙ gD ⟶ gC ⋙ rC')
    (hτ : ∀ Y : D', RnA.map ((conjugateEquiv (agC.comp arC') (arC.comp agD) uD).app Y) ≫
        (conjugateEquiv (anA.comp arC) (arA.comp anB) eY).app (RgD.obj Y) ≫
        RrA.map ((conjugateEquiv (anB.comp agD) (agB.comp anB') cB).app Y) =
      (conjugateEquiv (anA.comp agC) (agA.comp anA') cA).app (RrC'.obj Y) ≫
        RgA.map ((conjugateEquiv (anA'.comp arC') (arA'.comp anB') eZ).app Y) ≫
        (conjugateEquiv (agA.comp arA') (arA.comp agB) uB).app (RnB'.obj Y))
    (X : A) :
    cB.app (rA.obj X) ≫ gD.map (eY.app X) ≫ uD.app (nA.obj X) =
      nB'.map (uB.app X) ≫ eZ.app (gA.obj X) ≫ rC'.map (cA.app X) := by
  have key : Functor.whiskerLeft rA cB ≫ (Functor.associator rA nB gD).inv ≫
      Functor.whiskerRight eY gD ≫ (Functor.associator nA rC gD).hom ≫
      Functor.whiskerLeft nA uD =
      (Functor.associator rA gB nB').inv ≫ Functor.whiskerRight uB nB' ≫
        (Functor.associator gA rA' nB').hom ≫ Functor.whiskerLeft gA eZ ≫
        (Functor.associator gA nA' rC').inv ≫ Functor.whiskerRight cA rC' ≫
        (Functor.associator nA gC rC').hom := by
    apply (conjugateEquiv (anA.comp (agC.comp arC')) (arA.comp (agB.comp anB'))).injective
    rw [← conjugateEquiv_comp _ (arA.comp (anB.comp agD)),
      ← conjugateEquiv_comp _ ((arA.comp anB).comp agD),
      ← conjugateEquiv_comp _ ((anA.comp arC).comp agD),
      ← conjugateEquiv_comp _ (anA.comp (arC.comp agD)),
      ← conjugateEquiv_comp _ ((arA.comp agB).comp anB'),
      ← conjugateEquiv_comp _ ((agA.comp arA').comp anB'),
      ← conjugateEquiv_comp _ (agA.comp (arA'.comp anB')),
      ← conjugateEquiv_comp _ (agA.comp (anA'.comp arC')),
      ← conjugateEquiv_comp _ ((agA.comp anA').comp arC'),
      ← conjugateEquiv_comp _ ((anA.comp agC).comp arC'),
      conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerLeft, conjugateEquiv_whiskerLeft,
      conjugateEquiv_whiskerRight, conjugateEquiv_whiskerRight, conjugateEquiv_whiskerRight,
      conjugateEquiv_associator_hom, conjugateEquiv_associator_hom, conjugateEquiv_associator_hom,
      conjugateEquiv_associator_inv, conjugateEquiv_associator_inv,
      conjugateEquiv_associator_inv]
    ext Y
    simpa using hτ Y
  simpa using NatTrans.congr_app key X

end CategoryTheory
