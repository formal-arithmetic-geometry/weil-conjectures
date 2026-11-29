/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.DerivedCategory.Monoidal.AssociatorShift

/-!
# Pulling a factor out of shifted tensor products

Let `D` be a monoidal category with a shift by `ℤ` such that the tensor product commutes with the
shifts in both variables and the associator commutes with the shifts in the second and third
variables. For `W, A ∈ D` and `a : ℤ` there is a reassociation
`(W ⊗ A)⟦a⟧ ≅ W ⊗ (𝟙 ⊗ A)⟦a⟧` (`CategoryTheory.MonoidalCategory.tensorShiftLeftUnitorIso`), and
for `e : A ⊗ B ≅ C` and `a + b = c` an additivity isomorphism
`((W ⊗ A)⟦a⟧ ⊗ B)⟦b⟧ ≅ (W ⊗ C)⟦c⟧` (`CategoryTheory.MonoidalCategory.tensorShiftTensorShiftIso`).
They are compatible: pulling `W` out of `((W ⊗ A)⟦a⟧ ⊗ B)⟦b⟧` one shift at a time is the same as
using the additivity and then pulling `W` out once.

## Main statements

- `CategoryTheory.MonoidalCategory.tensorShiftTensorShiftIso_hom_comp_tensorShiftLeftUnitorIso_hom`
-/

@[expose] public section

open CategoryTheory Category Limits MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {D : Type*} [Category D] [MonoidalCategory D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [(curriedTensor D).CommShift₂Int]

/-- The associator commutes with the shift in the third variable, in the form
`(W ⊗ V) ⊗ B⟦b⟧ ≅ ((W ⊗ V) ⊗ B)⟦b⟧ ≅ (W ⊗ (V ⊗ B))⟦b⟧ ≅ W ⊗ (V ⊗ B)⟦b⟧ ≅ W ⊗ (V ⊗ B⟦b⟧)`. -/
lemma commShiftIso_inv_app_comp_associator_hom (W V B : D) (b : ℤ)
    [NatTrans.CommShift (associatorNatTrans₃ D W V) ℤ] :
    (((curriedTensor D).obj (W ⊗ V)).commShiftIso b).inv.app B ≫ (α_ W V (B⟦b⟧)).hom =
      (α_ W V B).hom⟦b⟧' ≫ (((curriedTensor D).obj W).commShiftIso b).inv.app (V ⊗ B) ≫
        W ◁ (((curriedTensor D).obj V).commShiftIso b).inv.app B := by
  have h := NatTrans.shift_app_comm (associatorNatTrans₃ D W V) b B
  simp only [Functor.commShiftIso_comp_hom_app, associatorNatTrans₃_app, Functor.comp_obj,
    curriedTensor_obj_obj, curriedTensor_obj_map] at h
  rw [← cancel_epi ((((curriedTensor D).obj (W ⊗ V)).commShiftIso b).hom.app B),
    Iso.hom_inv_id_app_assoc, reassoc_of% h]
  simp

/-- Moving the shift `a` out of `(W ⊗ A)⟦a⟧ ⊗ B` and then applying the associator agrees with
moving it out of `W ⊗ A⟦a⟧` first, through the commutation of the associator with the shift in
the second variable, the shifts `a` and `b` being then combined into `c = a + b`. -/
lemma commShiftIso_flip_hom_app_shift_comp_associator_hom (W A B : D) {a b c : ℤ}
    (h : a + b = c) [NatTrans.CommShift (associatorNatTrans₂ D W B) ℤ] :
    ((((curriedTensor D).flip.obj B).commShiftIso a).hom.app (W ⊗ A))⟦b⟧' ≫
        (shiftFunctorAdd' D a b c h).inv.app ((W ⊗ A) ⊗ B) ≫ (α_ W A B).hom⟦c⟧' =
      ((((curriedTensor D).obj W).commShiftIso a).inv.app A ▷ B)⟦b⟧' ≫
        (α_ W (A⟦a⟧) B).hom⟦b⟧' ≫
        (((curriedTensor D).obj W).commShiftIso b).inv.app (A⟦a⟧ ⊗ B) ≫
        W ◁ ((((curriedTensor D).flip.obj B).commShiftIso a).hom.app A)⟦b⟧' ≫
        W ◁ (shiftFunctorAdd' D a b c h).inv.app (A ⊗ B) ≫
        (((curriedTensor D).obj W).commShiftIso c).hom.app (A ⊗ B) := by
  have h₂ := NatTrans.shift_app_comm (associatorNatTrans₂ D W B) a A
  simp only [Functor.commShiftIso_comp_hom_app, associatorNatTrans₂_app, Functor.comp_obj,
    curriedTensor_obj_obj, curriedTensor_obj_map, Functor.flip_obj_obj, Functor.flip_obj_map,
    curriedTensor_map_app] at h₂
  rw [Functor.commShiftIso_add' ((curriedTensor D).obj W) h]
  simp only [Functor.CommShift.isoAdd'_hom_app, curriedTensor_obj_obj, curriedTensor_obj_map]
  have hn := Functor.commShiftIso_hom_naturality ((curriedTensor D).obj W)
    ((((curriedTensor D).flip.obj B).commShiftIso a).hom.app A) b
  simp only [curriedTensor_obj_map, Functor.comp_obj, Functor.flip_obj_obj,
    curriedTensor_obj_obj] at hn
  have h₂' : (α_ W (A⟦a⟧) B).hom ≫
      W ◁ (((curriedTensor D).flip.obj B).commShiftIso a).hom.app A ≫
      (((curriedTensor D).obj W).commShiftIso a).hom.app (A ⊗ B) =
      (((curriedTensor D).obj W).commShiftIso a).hom.app A ▷ B ≫
        (((curriedTensor D).flip.obj B).commShiftIso a).hom.app (W ⊗ A) ≫
        (α_ W A B).hom⟦a⟧' := by
    rw [← h₂, assoc]
  rw [← whiskerLeft_comp_assoc W ((shiftFunctorAdd' D a b c h).inv.app (A ⊗ B)),
    Iso.inv_hom_id_app, whiskerLeft_id, id_comp, reassoc_of% hn,
    Iso.inv_hom_id_app_assoc, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    ← Functor.map_comp_assoc, assoc, assoc, h₂', ← comp_whiskerRight_assoc, Iso.inv_hom_id_app,
    id_whiskerRight, id_comp, Functor.map_comp_assoc, cancel_epi]
  exact ((shiftFunctorAdd' D a b c h).inv.naturality (α_ W A B).hom).symm

/-- The abstract twist reassociation `(W ⊗ A)⟦a⟧ ≅ W ⊗ A⟦a⟧ ≅ W ⊗ (𝟙 ⊗ A)⟦a⟧`. -/
noncomputable def tensorShiftLeftUnitorIso (W A : D) (a : ℤ) :
    (W ⊗ A)⟦a⟧ ≅ W ⊗ (𝟙_ D ⊗ A)⟦a⟧ :=
  ((((curriedTensor D).obj W).commShiftIso a).app A).symm ≪≫
    ((curriedTensor D).obj W).mapIso ((shiftFunctor D a).mapIso (λ_ A)).symm

/-- The abstract additivity of twist-and-shifts, for `e : A ⊗ B ≅ C` and `a + b = c`:
`((W ⊗ A)⟦a⟧ ⊗ B)⟦b⟧ ≅ ((W ⊗ A) ⊗ B)⟦a + b⟧ ≅ (W ⊗ (A ⊗ B))⟦c⟧ ≅ (W ⊗ C)⟦c⟧`. -/
noncomputable def tensorShiftTensorShiftIso (W : D) {A B C : D} (e : A ⊗ B ≅ C) {a b c : ℤ}
    (h : a + b = c) : ((W ⊗ A)⟦a⟧ ⊗ B)⟦b⟧ ≅ (W ⊗ C)⟦c⟧ :=
  (shiftFunctor D b).mapIso ((((curriedTensor D).flip.obj B).commShiftIso a).app (W ⊗ A)) ≪≫
    ((shiftFunctorAdd' D a b c h).app _).symm ≪≫
    (shiftFunctor D c).mapIso (α_ W A B ≪≫ ((curriedTensor D).obj W).mapIso e)

/-- `tensorShiftLeftUnitorIso` is compatible with the associator. -/
lemma tensorShiftLeftUnitorIso_hom_comp_associator_hom (W V B : D) (b : ℤ)
    [NatTrans.CommShift (associatorNatTrans₃ D W V) ℤ] :
    (tensorShiftLeftUnitorIso (W ⊗ V) B b).hom ≫ (α_ W V ((𝟙_ D ⊗ B)⟦b⟧)).hom =
      (α_ W V B).hom⟦b⟧' ≫ (((curriedTensor D).obj W).commShiftIso b).inv.app (V ⊗ B) ≫
        W ◁ (tensorShiftLeftUnitorIso V B b).hom := by
  simp only [tensorShiftLeftUnitorIso, Iso.trans_hom, Iso.symm_hom, Iso.app_inv,
    Functor.mapIso_hom, Functor.mapIso_inv, Iso.symm_hom, curriedTensor_obj_map, assoc,
    associator_naturality_right, reassoc_of% commShiftIso_inv_app_comp_associator_hom,
    whiskerLeft_comp]

/-- `tensorShiftTensorShiftIso` on the unit, followed by the left unitor. -/
lemma tensorShiftTensorShiftIso_unit_hom_comp (A B : D) {C : D} (e : A ⊗ B ≅ C) {a b c : ℤ}
    (h : a + b = c) :
    (tensorShiftTensorShiftIso (𝟙_ D) e h).hom ≫ (λ_ C).hom⟦c⟧' =
      ((λ_ A).hom⟦a⟧' ▷ B)⟦b⟧' ≫
        ((((curriedTensor D).flip.obj B).commShiftIso a).hom.app A)⟦b⟧' ≫
        (shiftFunctorAdd' D a b c h).inv.app (A ⊗ B) ≫ e.hom⟦c⟧' := by
  have hn := Functor.commShiftIso_hom_naturality ((curriedTensor D).flip.obj B) (λ_ A).hom a
  simp only [Functor.flip_obj_map, curriedTensor_map_app] at hn
  simp only [tensorShiftTensorShiftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.app_inv, Iso.symm_hom, curriedTensor_obj_map, assoc, ← Functor.map_comp,
    leftUnitor_naturality]
  rw [leftUnitor_tensor_hom, assoc, Iso.hom_inv_id_assoc, Functor.map_comp,
    ← NatTrans.naturality_assoc, Functor.comp_map, ← Functor.map_comp_assoc, ← hn,
    Functor.map_comp_assoc]

/-- **Pulling a factor out of iterated shifted tensor products.** The
isomorphism `((W ⊗ A)⟦a⟧ ⊗ B)⟦b⟧ ≅ W ⊗ (𝟙 ⊗ C)⟦c⟧` obtained from `tensorShiftTensorShiftIso`
is the one obtained by pulling `W` out one shift at a time, followed on the second factor by
`(𝟙 ⊗ A)⟦a⟧ ⊗ (𝟙 ⊗ B)⟦b⟧ ≅ ((𝟙 ⊗ A)⟦a⟧ ⊗ B)⟦b⟧ ≅ (𝟙 ⊗ C)⟦c⟧`. -/
theorem tensorShiftTensorShiftIso_hom_comp_tensorShiftLeftUnitorIso_hom (W A B C : D)
    (e : A ⊗ B ≅ C) {a b c : ℤ} (h : a + b = c)
    [NatTrans.CommShift (associatorNatTrans₂ D W B) ℤ]
    [NatTrans.CommShift (associatorNatTrans₃ D W ((𝟙_ D ⊗ A)⟦a⟧)) ℤ] :
    (tensorShiftTensorShiftIso W e h).hom ≫ (tensorShiftLeftUnitorIso W C c).hom =
      ((tensorShiftLeftUnitorIso W A a).hom ▷ B)⟦b⟧' ≫
        (tensorShiftLeftUnitorIso (W ⊗ (𝟙_ D ⊗ A)⟦a⟧) B b).hom ≫
        (α_ W ((𝟙_ D ⊗ A)⟦a⟧) ((𝟙_ D ⊗ B)⟦b⟧)).hom ≫
        W ◁ ((tensorShiftLeftUnitorIso ((𝟙_ D ⊗ A)⟦a⟧) B b).inv ≫
          (tensorShiftTensorShiftIso (𝟙_ D) e h).hom) := by
  rw [← cancel_mono (tensorShiftLeftUnitorIso W C c).inv, assoc, Iso.hom_inv_id, comp_id]
  simp only [assoc]
  rw [reassoc_of% tensorShiftLeftUnitorIso_hom_comp_associator_hom, ← whiskerLeft_comp_assoc,
    Iso.hom_inv_id_assoc]
  have hc := Functor.commShiftIso_hom_naturality ((curriedTensor D).obj W) e.hom c
  have hb := Functor.commShiftIso_inv_naturality ((curriedTensor D).obj W)
    ((λ_ A).hom⟦a⟧' ▷ B) b
  simp only [curriedTensor_obj_map, curriedTensor_obj_obj] at hc hb
  simp only [tensorShiftLeftUnitorIso, Iso.trans_inv, Iso.trans_hom, Iso.symm_inv, Iso.symm_hom,
    Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_hom, Iso.app_inv, curriedTensor_obj_map]
  rw [← whiskerLeft_comp_assoc W (tensorShiftTensorShiftIso (𝟙_ D) e h).hom,
    tensorShiftTensorShiftIso_unit_hom_comp]
  simp only [whiskerLeft_comp, assoc]
  rw [hc, ← reassoc_of% hb, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, assoc,
    ← associator_naturality_middle, ← comp_whiskerRight_assoc, assoc, ← whiskerLeft_comp,
    ← Functor.map_comp, Iso.inv_hom_id, Functor.map_id, whiskerLeft_id]
  simp only [tensorShiftTensorShiftIso, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
    Iso.app_inv, Iso.symm_hom, Functor.map_comp, curriedTensor_obj_map, assoc]
  erw [comp_id, reassoc_of% commShiftIso_flip_hom_app_shift_comp_associator_hom]

end CategoryTheory.MonoidalCategory
