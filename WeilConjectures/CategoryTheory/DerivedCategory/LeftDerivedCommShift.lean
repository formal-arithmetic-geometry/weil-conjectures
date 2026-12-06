/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
public import Mathlib.CategoryTheory.Shift.Localization

/-!
# The left derived functor commutes with the shift

Let `L : C ⥤ H` be a localization functor with respect to `W : MorphismProperty C`.
Let `F : C ⥤ D`, `LF : H ⥤ D` and `α : L ⋙ LF ⟶ F` be a natural transformation
which makes `LF` the left derived functor of `F`. We assume that `C`, `D` and `H`
are equipped with shifts by an additive group `A`, that `L` and `F` commute with these shifts,
and that `W` is compatible with the shift. Under these assumptions, we show that
`LF` commutes with shifts, and that for this structure, the natural
transformation `α` is compatible with the shifts. Natural transformations induced on left
derived functors by natural transformations compatible with shifts are compatible with shifts.

This is the dual of `Mathlib.CategoryTheory.Functor.Derived.RightDerivedCommShift`.
-/

@[expose] public section

namespace CategoryTheory

namespace Functor

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  (LF : H ⥤ D) {F : C ⥤ D} {L : C ⥤ H}
  (α : L ⋙ LF ⟶ F) (W : MorphismProperty C) [L.IsLocalization W]
  [LF.IsLeftDerivedFunctor α W]
  (A : Type*) [AddGroup A] [HasShift C A] [HasShift D A] [HasShift H A]
  [W.IsCompatibleWithShift A] [F.CommShift A] [L.CommShift A]

namespace IsLeftDerivedFunctor

variable {A} (a : A)

/-- The natural transformation `L ⋙ shiftFunctor H a ⋙ LF ⟶ shiftFunctor C a ⋙ F`
deduced from `α : L ⋙ LF ⟶ F` when `L` commutes with the shift. -/
@[simps!]
def precomposeShiftNatTrans :
    L ⋙ shiftFunctor H a ⋙ LF ⟶ shiftFunctor C a ⋙ F :=
  (associator _ _ _).inv ≫ whiskerRight (L.commShiftIso a).inv _ ≫
    (associator _ _ _).hom ≫ whiskerLeft (shiftFunctor C a) α

/-- The natural transformation `L ⋙ LF ⋙ shiftFunctor D a ⟶ F ⋙ shiftFunctor D a`
deduced from `α : L ⋙ LF ⟶ F`. -/
@[simps!]
def postcomposeShiftNatTrans :
    L ⋙ LF ⋙ shiftFunctor D a ⟶ F ⋙ shiftFunctor D a :=
  (associator _ _ _).inv ≫ whiskerRight α (shiftFunctor D a)

instance :
    (shiftFunctor H a ⋙ LF).IsLeftDerivedFunctor (precomposeShiftNatTrans LF α a) W :=
  ((W.shiftLocalizerMorphism a).isLeftDerivedFunctor_iff_precomp
    L L _ (L.commShiftIso a) (precomposeShiftNatTrans LF α a) α (Iso.refl _)
      (Iso.refl _)).1 inferInstance

instance :
    (LF ⋙ shiftFunctor D a).IsLeftDerivedFunctor (postcomposeShiftNatTrans LF α a) W := by
  dsimp only [postcomposeShiftNatTrans]
  infer_instance

variable (A)

set_option backward.defeqAttrib.useBackward true in
/-- The left derived functor commutes with the shift. -/
@[implicit_reducible]
noncomputable def commShift : LF.CommShift A where
  commShiftIso a := leftDerivedNatIso _ _ (precomposeShiftNatTrans LF α a)
    (postcomposeShiftNatTrans LF α a) W (F.commShiftIso a)
  commShiftIso_zero := by
    ext : 1
    apply leftDerived_ext _ (postcomposeShiftNatTrans LF α 0) W
    ext X
    simp only [NatTrans.comp_app, whiskerLeft_app, leftDerivedNatIso_hom,
      leftDerivedNatTrans_app]
    have h₁ := α.naturality ((shiftFunctorZero C A).inv.app X)
    have h₂ := (shiftFunctorZero D A).inv.naturality (α.app X)
    dsimp at h₁ h₂
    simp only [commShiftIso_zero, CommShift.isoZero_hom_app, precomposeShiftNatTrans_app,
      postcomposeShiftNatTrans_app, L.commShiftIso_zero A, CommShift.isoZero_inv_app]
    simp only [comp_obj, Category.assoc, map_comp]
    rw [← h₂, reassoc_of% h₁, ← F.map_comp_assoc]
    simp
  commShiftIso_add a b := by
    ext : 1
    apply leftDerived_ext _ (postcomposeShiftNatTrans LF α (a + b)) W
    ext X
    simp only [NatTrans.comp_app, whiskerLeft_app, leftDerivedNatIso_hom,
      leftDerivedNatTrans_app]
    simp only [commShiftIso_add, CommShift.isoAdd_hom_app, precomposeShiftNatTrans_app,
      postcomposeShiftNatTrans_app, L.commShiftIso_add a b, CommShift.isoAdd_inv_app]
    simp only [comp_obj, Category.assoc, map_comp]
    have hθ (c : A) (Z : C) := leftDerivedNatTrans_app (shiftFunctor H c ⋙ LF)
      (LF ⋙ shiftFunctor D c) (precomposeShiftNatTrans LF α c)
      (postcomposeShiftNatTrans LF α c) W (F.commShiftIso c).hom Z
    simp only [comp_obj, precomposeShiftNatTrans_app, postcomposeShiftNatTrans_app] at hθ
    have e₁ := (shiftFunctorAdd D a b).inv.naturality (α.app X)
    have nθ := (leftDerivedNatTrans (shiftFunctor H b ⋙ LF) (LF ⋙ shiftFunctor D b)
      (precomposeShiftNatTrans LF α b) (postcomposeShiftNatTrans LF α b) W
      (F.commShiftIso b).hom).naturality ((L.commShiftIso a).inv.app X)
    have nα := α.naturality ((shiftFunctorAdd C a b).inv.app X)
    dsimp at e₁ nθ nα
    simp only [leftDerivedNatIso_hom]
    rw [← e₁, ← Functor.map_comp_assoc (shiftFunctor D b), hθ a X, Functor.map_comp,
      Functor.map_comp]
    simp only [Category.assoc]
    rw [← reassoc_of% nθ, reassoc_of% (hθ b ((shiftFunctor C a).obj X)),
      reassoc_of% nα, ← F.map_comp_assoc]
    simp

set_option backward.defeqAttrib.useBackward true in
@[reassoc]
lemma commShiftIso_hom_app_comp_map (a : A) (X : C) :
    letI := commShift LF α W A
    dsimp% (LF.commShiftIso a).hom.app (L.obj X) ≫ (α.app X)⟦a⟧' =
      LF.map ((L.commShiftIso a).inv.app X) ≫ α.app (X⟦a⟧) ≫
        (F.commShiftIso a).hom.app X := by
  simpa using! (leftDerivedNatTrans_app _ _ (precomposeShiftNatTrans LF α a)
      (postcomposeShiftNatTrans LF α _) W (F.commShiftIso _).hom X)

set_option backward.defeqAttrib.useBackward true in
instance natTrans_commShift :
    letI := commShift LF α W A
    NatTrans.CommShift α A :=
  letI := commShift LF α W A
  ⟨fun a ↦ by
    ext X
    simp [commShiftIso_comp_hom_app, commShiftIso_hom_app_comp_map,
      ← LF.map_comp_assoc]⟩

end IsLeftDerivedFunctor

end Functor

namespace NatTrans

variable {C D H : Type*} [Category* C] [Category* D] [Category* H]
  {LF₁ LF₂ : H ⥤ D} {F₁ F₂ : C ⥤ D} {L : C ⥤ H}
  (α₁ : L ⋙ LF₁ ⟶ F₁) (α₂ : L ⋙ LF₂ ⟶ F₂)
  (τ : F₁ ⟶ F₂)
  (W : MorphismProperty C) [L.IsLocalization W]
  [LF₂.IsLeftDerivedFunctor α₂ W]
  {A : Type*} [AddGroup A] [HasShift C A] [HasShift D A] [HasShift H A]
  [L.CommShift A] [F₁.CommShift A] [F₂.CommShift A]
  [LF₁.CommShift A] [LF₂.CommShift A]
  [NatTrans.CommShift α₁ A] [NatTrans.CommShift α₂ A]

include W in
open Functor.IsLeftDerivedFunctor in
/-- A natural transformation to a left derived functor which is compatible with
natural transformations compatible with shifts is itself compatible with shifts. -/
lemma CommShift.of_isLeftDerivedFunctor [τ.CommShift A] {τ' : LF₁ ⟶ LF₂}
    (h : Functor.whiskerLeft L τ' ≫ α₂ = α₁ ≫ τ := by cat_disch) :
    τ'.CommShift A where
  shift_comm a :=
    Functor.leftDerived_ext _ (postcomposeShiftNatTrans LF₂ α₂ a) W _ _ _ (by
      ext X
      have h₁ := NatTrans.congr_app h X
      have h₂ := NatTrans.congr_app h (X⟦a⟧)
      have n := τ'.naturality ((L.commShiftIso a).inv.app X)
      have s₁ := NatTrans.shift_app_comm α₁ a X
      have s₂ := NatTrans.shift_app_comm α₂ a X
      have sτ := NatTrans.shift_app_comm τ a X
      dsimp at h₁ h₂ n s₁ s₂ sτ ⊢
      simp only [Functor.commShiftIso_comp_hom_app, Category.assoc] at s₁ s₂
      have k₁ : (LF₁.commShiftIso a).hom.app (L.obj X) ≫ (α₁.app X)⟦a⟧' =
          LF₁.map ((L.commShiftIso a).inv.app X) ≫ α₁.app (X⟦a⟧) ≫
            (F₁.commShiftIso a).hom.app X := by
        rw [← s₁, ← LF₁.map_comp_assoc, Iso.inv_hom_id_app, LF₁.map_id, Category.id_comp]
      have k₂ : (LF₂.commShiftIso a).hom.app (L.obj X) ≫ (α₂.app X)⟦a⟧' =
          LF₂.map ((L.commShiftIso a).inv.app X) ≫ α₂.app (X⟦a⟧) ≫
            (F₂.commShiftIso a).hom.app X := by
        rw [← s₂, ← LF₂.map_comp_assoc, Iso.inv_hom_id_app, LF₂.map_id, Category.id_comp]
      simp only [postcomposeShiftNatTrans_app,
        Category.assoc]
      rw [k₂, ← Functor.map_comp, h₁, Functor.map_comp, reassoc_of% k₁, sτ,
        ← reassoc_of% h₂, reassoc_of% n])

instance CommShift.leftDerivedNatTrans [τ.CommShift A] :
    (Functor.leftDerivedNatTrans LF₁ LF₂ α₁ α₂ W τ).CommShift A :=
  CommShift.of_isLeftDerivedFunctor α₁ α₂ τ W (by simp)

/-- The lift to a left derived functor of a natural transformation compatible with shifts
is compatible with shifts. -/
lemma CommShift.leftDerivedLift {G : H ⥤ D} [G.CommShift A] (β : L ⋙ G ⟶ F₂)
    [β.CommShift A] : (LF₂.leftDerivedLift α₂ W G β).CommShift A :=
  CommShift.of_isLeftDerivedFunctor β α₂ (𝟙 F₂) W (by simp)

end NatTrans

end CategoryTheory
