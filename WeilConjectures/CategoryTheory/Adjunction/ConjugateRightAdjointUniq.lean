/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionTensorMap

/-!
# Conjugates of composition isomorphisms of left adjoints

Let `Lf ⊣ Rf`, `Lg ⊣ Rg` and `Lh ⊣ Rh` be adjunctions and `e : Lh ≅ Lf ⋙ Lg`. The isomorphism of
right adjoints `Rg ⋙ Rf ≅ Rh` conjugate to `e` (`CategoryTheory.conjugateIsoEquiv`) is the inverse
of the isomorphism `Rh ≅ Rg ⋙ Rf` given by the uniqueness of right adjoints
(`CategoryTheory.Adjunction.rightAdjointUniq`).

## Main statements

- `CategoryTheory.Adjunction.conjugateIsoEquiv_comp_hom_eq_rightAdjointUniq_inv`
-/

@[expose] public section

namespace CategoryTheory.Adjunction

/-- The isomorphism `Rg ⋙ Rf ≅ Rh` of right adjoints conjugate to `e : Lh ≅ Lf ⋙ Lg` is the
inverse of the isomorphism `Rh ≅ Rg ⋙ Rf` induced by `e`. -/
lemma conjugateIsoEquiv_comp_hom_eq_rightAdjointUniq_inv {C D E : Type*} [Category* C]
    [Category* D] [Category* E] {Lf : C ⥤ D} {Rf : D ⥤ C} (adjf : Lf ⊣ Rf) {Lg : D ⥤ E}
    {Rg : E ⥤ D} (adjg : Lg ⊣ Rg) {Lh : C ⥤ E} {Rh : E ⥤ C} (adjh : Lh ⊣ Rh)
    (e : Lh ≅ Lf ⋙ Lg) :
    (conjugateIsoEquiv (adjf.comp adjg) adjh e).hom =
      (rightAdjointUniq (adjh.ofNatIsoLeft e) (adjf.comp adjg)).inv := by
  ext K
  apply ext_of_comp_counit (adj := adjh)
  have h := rightAdjointUniq_ofNatIsoLeft_comp_counit adjf adjg adjh e K
  rw [conjugateIsoEquiv_apply_hom, conjugateEquiv_counit, Adjunction.comp_counit_app]
  rw [← cancel_epi (Lh.map ((rightAdjointUniq (adjh.ofNatIsoLeft e) (adjf.comp adjg)).hom.app K)),
    ← Lh.map_comp_assoc, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app, Lh.map_id,
    Category.id_comp]
  rw [← cancel_epi (e.inv.app _), ← h]
  erw [e.hom.naturality_assoc]
  simp

end CategoryTheory.Adjunction
