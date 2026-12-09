/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ComparisonMateTransportIsIso

/-!
# Mates of invertible squares with identity-like horizontal functors

Let `l ⊣ r` and `l' ⊣ r'` be adjunctions between the same categories, and let
`e : l ⋙ h ≅ g ⋙ l'` be an isomorphism whose horizontal functors `g` and `h` are isomorphic to
the identity functors. Then the mate `r ⋙ g ⟶ h ⋙ r'` of `e.inv` is an isomorphism
(`CategoryTheory.isIso_mateEquiv_of_iso_id`): up to the isomorphisms `g ≅ 𝟭` and `h ≅ 𝟭` it is
the conjugate of an isomorphism of left adjoints.
-/

@[expose] public section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] {l l' : C ⥤ D} {r r' : D ⥤ C}

/-- The mate of an invertible square with identity horizontal functors is the conjugate of the
corresponding isomorphism of left adjoints. -/
lemma mateEquiv_app_eq_conjugateEquiv_app (adj : l ⊣ r) (adj' : l' ⊣ r')
    (β : TwoSquare (𝟭 C) l l' (𝟭 D)) (K : D) :
    (mateEquiv adj adj' β).app K =
      (conjugateEquiv adj adj' (l'.leftUnitor.inv ≫ β ≫ l.rightUnitor.hom)).app K := by
  simp [conjugateEquiv]

/-- The mate of the inverse of an isomorphism `l ⋙ h ≅ g ⋙ l'` of left adjoints is an
isomorphism when `g` and `h` are isomorphic to the identity functors. -/
theorem isIso_mateEquiv_of_iso_id (adj : l ⊣ r) (adj' : l' ⊣ r') {g : C ⥤ C} {h : D ⥤ D}
    (eg : g ≅ 𝟭 C) (eh : h ≅ 𝟭 D) (e : l ⋙ h ≅ g ⋙ l') :
    IsIso (mateEquiv adj adj' e.inv) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  rw [← isIso_mateEquiv_app_iff_of_iso adj adj' adj adj' (Iso.refl l) (Iso.refl l') eg.symm eh
    e.inv K, mateEquiv_app_eq_conjugateEquiv_app]
  have : IsIso (l'.leftUnitor.inv ≫
      ((((TwoSquare.whiskerTop e.inv eg.symm.hom).whiskerBottom eh.hom).whiskerRight
        (Iso.refl l').inv).whiskerLeft (Iso.refl l).hom : 𝟭 C ⋙ l' ⟶ l ⋙ 𝟭 D) ≫
        l.rightUnitor.hom) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro M
    simp only [Iso.symm_hom, Iso.refl_inv, Iso.refl_hom, NatTrans.comp_app, Functor.comp_obj,
      Functor.id_obj, Functor.leftUnitor_inv_app, TwoSquare.whiskerLeft_app,
      TwoSquare.whiskerRight_app, NatTrans.id_app, TwoSquare.whiskerBottom_app,
      TwoSquare.whiskerTop_app, Category.assoc, Category.id_comp, Functor.id_map, Category.comp_id,
      Functor.rightUnitor_hom_app, isIso_comp_left_iff]
    infer_instance
  infer_instance

end CategoryTheory
