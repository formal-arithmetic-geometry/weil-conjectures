/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Equivalence

/-!
# Conjugates of left adjoints through equivalences, in restriction form

Let `Lc ⊣ Rc` and `Ψ ⊣ Res` be adjunctions, `Φ : A ≌ C` and `Φ' : B ≌ D` equivalences, and
`i : Rc ⋙ Φ.functor ≅ Φ'.functor ⋙ Res` an isomorphism of right adjoints. The conjugate
isomorphism of left adjoints `Φ.functor ⋙ Ψ ≅ Lc ⋙ Φ'.functor` has a simple transpose under
`Ψ ⊣ Res`: it is `Φ` of the unit of `Lc ⊣ Rc` followed by `i`
(`CategoryTheory.Adjunction.unit_app_comp_map_conjugateIsoEquiv_symm_isoCompInverse_hom_app`).
-/

@[expose] public section

namespace CategoryTheory.Adjunction

variable {A B C D : Type*} [Category A] [Category B] [Category C] [Category D]
  {Lc : A ⥤ B} {Rc : B ⥤ A} (adjc : Lc ⊣ Rc) (Φ : A ≌ C) (Φ' : B ≌ D)
  {Ψ : C ⥤ D} {Res : D ⥤ C} (adj : Ψ ⊣ Res) (i : Rc ⋙ Φ.functor ≅ Φ'.functor ⋙ Res)

/-- **The transpose of the conjugate of an isomorphism of right adjoints through equivalences**:
for `i : Rc ⋙ Φ.functor ≅ Φ'.functor ⋙ Res`, the transpose under `Ψ ⊣ Res` of the conjugate
isomorphism `Φ.functor ⋙ Ψ ≅ Lc ⋙ Φ'.functor` is `Φ` of the unit of `Lc ⊣ Rc` followed by `i`. -/
lemma unit_app_comp_map_conjugateIsoEquiv_symm_isoCompInverse_hom_app (N : A) :
    adj.unit.app (Φ.functor.obj N) ≫
      Res.map (((conjugateIsoEquiv (adjc.comp Φ'.toAdjunction) (Φ.toAdjunction.comp adj)).symm
        (Iso.isoCompInverse (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ'.inverse i ≪≫
          (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight Φ'.counitIso _ ≪≫
          Functor.leftUnitor _))).hom.app N) =
    Φ.functor.map (adjc.unit.app N) ≫ i.hom.app (Lc.obj N) := by
  have h := unit_conjugateEquiv_symm (adjc.comp Φ'.toAdjunction) (Φ.toAdjunction.comp adj)
    (Iso.isoCompInverse (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft Φ'.inverse i ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight Φ'.counitIso _ ≪≫
      Functor.leftUnitor _)).hom N
  apply (Φ.toAdjunction.homEquiv _ _).injective
  simp only [Adjunction.homEquiv_unit, Equivalence.toAdjunction_unit]
  simp only [Adjunction.comp_unit_app, Equivalence.toAdjunction_unit, Functor.comp_map,
    Category.assoc] at h
  rw [Functor.map_comp]
  erw [← h]
  have n1 := Φ.unitIso.hom.naturality (adjc.unit.app N ≫ Rc.map (Φ'.unitIso.hom.app (Lc.obj N)))
  have n2 := i.hom.naturality (Φ'.unitIso.hom.app (Lc.obj N))
  have t := Φ'.functor_unit_comp (Lc.obj N)
  simp only [Functor.comp_map, Functor.id_map, Functor.comp_obj, Functor.id_obj] at n1 n2
  simp only [Iso.isoCompInverse_hom_app, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.isoWhiskerLeft_hom,
    Functor.whiskerLeft_app, Functor.isoWhiskerRight_hom, Functor.whiskerRight_app,
    Functor.leftUnitor_hom_app, Iso.symm_hom, Category.id_comp,
    Functor.map_comp, Equivalence.unit]
  rw [← Category.assoc, ← Category.assoc]
  erw [n1]
  rw [Category.assoc]
  congr 1
  simp only [← Functor.map_comp]
  congr 1
  simp only [Functor.map_comp, Category.assoc] at n2 ⊢
  erw [reassoc_of% n2]
  erw [← Res.map_comp_assoc, t, Res.map_id, Category.id_comp, Category.comp_id]

end CategoryTheory.Adjunction
