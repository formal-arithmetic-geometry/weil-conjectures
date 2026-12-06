/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import Mathlib.CategoryTheory.Abelian.FunctorCategory

/-! # Levelwise reading of a natural tower class

Let `F : A ⥤ B` be an exact functor and let `c : Ext S H 2`, `c' : Ext S' H' 2` be classes
between towers in `A` and `B`. An equation in the derived category of towers saying that `c`
and `c'` are related by termwise maps `σ : F ∘ S ⟶ S'` and `ρ : F ∘ H ⟶ H'` gives on every
level `n` the equation `F(c(n)) ∘ ρ(n) = σ(n) ∘ c'(n)` of `Ext` classes
(`Ext.mapExactFunctor_evaluation_comp_mk₀_of_tower`).

If moreover the levels of `c`, `c'` are identified with classes `κ`, `κ'` which are natural
under `F` (for an invertible source comparison `e` and a target comparison `λ`), if `σ(n)` is
`e` in these identifications, and if postcomposition with `κ'` detects endomorphisms of its
target, then `ρ(n)` is `λ` in these identifications (`Ext.eq_of_comp_mk₀_of_natural`).
-/

@[expose] public section

universe w w' v v' u u'

open CategoryTheory Limits Opposite

namespace CategoryTheory.Abelian.Ext

variable {A : Type u} [Category.{v} A] [Abelian A] {B : Type u'} [Category.{v'} B] [Abelian B]

section Tower

variable [extA : HasExt.{w} (ℕᵒᵖ ⥤ A)] [extB : HasExt.{w'} (ℕᵒᵖ ⥤ B)] [HasExt.{w} A] [HasExt.{w'} B]
  [HasDerivedCategory.{w} (ℕᵒᵖ ⥤ A)] [HasDerivedCategory.{w'} (ℕᵒᵖ ⥤ B)]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  [PreservesFiniteLimits ((Functor.whiskeringRight ℕᵒᵖ A B).obj F)]
  [PreservesFiniteColimits ((Functor.whiskeringRight ℕᵒᵖ A B).obj F)]

omit [HasExt.{w} A] [HasExt.{w'} B] [PreservesFiniteLimits F] [PreservesFiniteColimits F] in
/-- A derived equation between degree-two classes of towers, related by termwise maps after the
termwise functor `F`, is an equation of `Ext` classes of towers. -/
lemma mapExactFunctor_comp_mk₀_of_tower {S H : ℕᵒᵖ ⥤ A} {S' H' : ℕᵒᵖ ⥤ B}
    (c : Ext S H 2) (c' : Ext S' H' 2)
    (σ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj S ⟶ S')
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj H ⟶ H')
    (h : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.map c.hom ≫
        (((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.commShiftIso
          (2 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj H) ≫
        ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor
          0).hom.app H ≫ (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧' =
      ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor 0).hom.app S ≫
        (DerivedCategory.singleFunctor _ 0).map σ) ≫ c'.hom) :
    (c.mapExactFunctor ((Functor.whiskeringRight ℕᵒᵖ A B).obj F)).comp (mk₀ ρ) (add_zero 2) =
      (mk₀ σ).comp c' (zero_add 2) := by
  ext
  rw [comp_hom, comp_hom, mk₀_hom, mk₀_hom, ShiftedHom.comp_mk₀, ShiftedHom.mk₀_comp,
    mapExactFunctor_hom, ← cancel_epi ((((Functor.whiskeringRight ℕᵒᵖ A B).obj
      F).mapDerivedCategorySingleFunctor 0).hom.app S), ← Category.assoc _ _ c'.hom, ← h]
  simp [ShiftedHom.map, Functor.map_comp]

/-- A derived equation between degree-two classes of towers, related by termwise maps after the
termwise functor `F`, gives on every level `n` the equation `F(c(n)) ∘ ρ(n) = σ(n) ∘ c'(n)`. -/
lemma mapExactFunctor_evaluation_comp_mk₀_of_tower {S H : ℕᵒᵖ ⥤ A} {S' H' : ℕᵒᵖ ⥤ B}
    (c : Ext S H 2) (c' : Ext S' H' 2)
    (σ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj S ⟶ S')
    (ρ : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).obj H ⟶ H')
    (h : ((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.map c.hom ≫
        (((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategory.commShiftIso
          (2 : ℤ)).hom.app ((DerivedCategory.singleFunctor _ 0).obj H) ≫
        ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor
          0).hom.app H ≫ (DerivedCategory.singleFunctor _ 0).map ρ)⟦(2 : ℤ)⟧' =
      ((((Functor.whiskeringRight ℕᵒᵖ A B).obj F).mapDerivedCategorySingleFunctor 0).hom.app S ≫
        (DerivedCategory.singleFunctor _ 0).map σ) ≫ c'.hom) (n : ℕ) :
    ((c.mapExactFunctor ((evaluation ℕᵒᵖ A).obj (op n))).mapExactFunctor F).comp
        (mk₀ (ρ.app (op n))) (add_zero 2) =
      (mk₀ (σ.app (op n))).comp (c'.mapExactFunctor ((evaluation ℕᵒᵖ B).obj (op n)))
        (zero_add 2) := by
  have h₁ := congrArg (mapExactFunctor ((evaluation ℕᵒᵖ B).obj (op n)))
    (mapExactFunctor_comp_mk₀_of_tower F c c' σ ρ h)
  rw [mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀,
    mapExactFunctor_mk₀, ← comp_mapExactFunctor] at h₁
  have h₂ := mapExactFunctor_comp_mk₀_natTransApp c
    (F := (Functor.whiskeringRight ℕᵒᵖ A B).obj F ⋙ (evaluation ℕᵒᵖ B).obj (op n))
    (G := (evaluation ℕᵒᵖ A).obj (op n) ⋙ F) (𝟙 _)
  rw [NatTrans.id_app, NatTrans.id_app, comp_mk₀_id, mk₀_id_comp,
    comp_mapExactFunctor c ((evaluation ℕᵒᵖ A).obj (op n)) F] at h₂
  rw [h₂] at h₁
  exact h₁

end Tower

section Level

variable [HasExt.{w} A] [HasExt.{w'} B]
  (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- Let `c`, `c'` be identified with classes `κ`, `κ'` through `s, t` and `s', t'`, and let
`F(c) ∘ ρ = σ ∘ c'`. If `κ` is natural under `F` for an invertible source comparison `e` and a
target comparison `μ`, if `σ` is `e` in the identifications, and if postcomposition with `κ'`
detects endomorphisms, then `ρ` is `μ` in the identifications. -/
lemma eq_of_comp_mk₀_of_natural {E H P Q : A} {E' H' P' Q' : B}
    (c : Ext E H 2) (c' : Ext E' H' 2) (κ : Ext P Q 2) (κ' : Ext P' Q' 2)
    (s : E ≅ P) (t : H ≅ Q) (s' : E' ≅ P') (t' : H' ≅ Q')
    (hc : (mk₀ s.inv).comp (c.comp (mk₀ t.hom) (add_zero 2)) (zero_add 2) = κ)
    (hc' : (mk₀ s'.inv).comp (c'.comp (mk₀ t'.hom) (add_zero 2)) (zero_add 2) = κ')
    (σ : F.obj E ⟶ E') (ρ : F.obj H ⟶ H')
    (h : (c.mapExactFunctor F).comp (mk₀ ρ) (add_zero 2) = (mk₀ σ).comp c' (zero_add 2))
    (e : F.obj P ⟶ P') [IsIso e] (μ : F.obj Q ≅ Q')
    (hσ : F.map s.inv ≫ σ ≫ s'.hom = e)
    (hκ : (mk₀ e).comp κ' (zero_add 2) = (κ.mapExactFunctor F).comp (mk₀ μ.hom) (add_zero 2))
    (hdet : Function.Injective (fun f : Q' ⟶ Q' ↦ κ'.comp (mk₀ f) (add_zero 2))) :
    ρ = F.map t.hom ≫ μ.hom ≫ t'.inv := by
  have hc₀' : c'.comp (mk₀ t'.hom) (add_zero 2) = (mk₀ s'.hom).comp κ' (zero_add 2) := by
    rw [← hc', mk₀_comp_mk₀_assoc, Iso.hom_inv_id, mk₀_id_comp]
  have key : (κ.mapExactFunctor F).comp (mk₀ (F.map t.inv ≫ ρ ≫ t'.hom)) (add_zero 2) =
      (mk₀ e).comp κ' (zero_add 2) := by
    rw [← hc, ← hσ, mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀,
      mapExactFunctor_mk₀, comp_assoc_of_third_deg_zero, comp_assoc_of_third_deg_zero,
      mk₀_comp_mk₀, ← F.map_comp_assoc, Iso.hom_inv_id, F.map_id, Category.id_comp,
      ← mk₀_comp_mk₀ ρ t'.hom, ← comp_assoc_of_third_deg_zero (c.mapExactFunctor F), h,
      comp_assoc_of_third_deg_zero, hc₀',
      mk₀_comp_mk₀_assoc, mk₀_comp_mk₀_assoc, Category.assoc]
  have hid : μ.inv ≫ F.map t.inv ≫ ρ ≫ t'.hom = 𝟙 _ := by
    apply hdet
    have h₁ := congrArg (fun z ↦ (mk₀ (inv e)).comp z (zero_add 2))
      (congrArg (fun z ↦ z.comp (mk₀ (μ.inv ≫ F.map t.inv ≫ ρ ≫ t'.hom)) (add_zero 2)) hκ)
    rw [comp_assoc_of_third_deg_zero, mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, mk₀_id_comp,
      comp_assoc_of_third_deg_zero, mk₀_comp_mk₀, Iso.hom_inv_id_assoc, key,
      mk₀_comp_mk₀_assoc, IsIso.inv_hom_id, mk₀_id_comp] at h₁
    exact h₁.trans (comp_mk₀_id κ').symm
  rw [Iso.inv_comp_eq, Category.comp_id] at hid
  rw [← Category.assoc, Iso.eq_comp_inv, ← hid, ← Category.assoc (F.map t.hom), ← F.map_comp,
    Iso.hom_inv_id, F.map_id, Category.id_comp]

/-- Let `c`, `c'` be identified with classes `κ`, `κ'` in some normalized identifications, and
let `F(c) ∘ ρ = σ ∘ c'`. If `κ` is natural under `F` for an invertible source comparison `e` and
a target comparison `μ`, if `σ` is `e` in all normalized identifications, and if postcomposition
with `κ'` detects endomorphisms, then `ρ` satisfies every predicate `R` satisfied by the
conjugates of `μ` by normalized identifications of the targets. -/
lemma of_comp_mk₀_of_natural {E H P Q : A} {E' H' P' Q' : B}
    (c : Ext E H 2) (c' : Ext E' H' 2) (κ : Ext P Q 2) (κ' : Ext P' Q' 2)
    (sourceNorm : (E ≅ P) → Prop) (targetNorm : (H ≅ Q) → Prop)
    (sourceNorm' : (E' ≅ P') → Prop) (targetNorm' : (H' ≅ Q') → Prop)
    (hc : ∃ (s : E ≅ P) (t : H ≅ Q), sourceNorm s ∧ targetNorm t ∧
      (mk₀ s.inv).comp (c.comp (mk₀ t.hom) (add_zero 2)) (zero_add 2) = κ)
    (hc' : ∃ (s' : E' ≅ P') (t' : H' ≅ Q'), sourceNorm' s' ∧ targetNorm' t' ∧
      (mk₀ s'.inv).comp (c'.comp (mk₀ t'.hom) (add_zero 2)) (zero_add 2) = κ')
    (σ : F.obj E ⟶ E') (ρ : F.obj H ⟶ H')
    (h : (c.mapExactFunctor F).comp (mk₀ ρ) (add_zero 2) = (mk₀ σ).comp c' (zero_add 2))
    (e : F.obj P ⟶ P') [he : IsIso e] (μ : F.obj Q ≅ Q')
    (hσ : ∀ (s : E ≅ P) (s' : E' ≅ P'), sourceNorm s → sourceNorm' s' →
      F.map s.inv ≫ σ ≫ s'.hom = e)
    (hκ : (mk₀ e).comp κ' (zero_add 2) = (κ.mapExactFunctor F).comp (mk₀ μ.hom) (add_zero 2))
    (hdet : Function.Injective (fun f : Q' ⟶ Q' ↦ κ'.comp (mk₀ f) (add_zero 2)))
    (R : (F.obj H ⟶ H') → Prop)
    (hR : ∀ (t : H ≅ Q) (t' : H' ≅ Q'), targetNorm t → targetNorm' t' →
      R (F.map t.hom ≫ μ.hom ≫ t'.inv)) :
    R ρ := by
  obtain ⟨s, t, hs, ht, hct⟩ := hc
  obtain ⟨s', t', hs', ht', hct'⟩ := hc'
  rw [eq_of_comp_mk₀_of_natural F c c' κ κ' s t s' t' hct hct' σ ρ h e μ (hσ s s' hs hs') hκ
    hdet]
  exact hR t t' ht ht'

end Level

section Square

variable {C D E : Type*} [Category C] [Abelian C] [Category D] [Abelian D]
  [Category E] [Abelian E] [HasExt.{w} A] [HasExt.{w} B] [HasExt.{w} C] [HasExt.{w} D]

/-- Let `s : V ⋙ U ≅ H ⋙ W` be an isomorphism of composites of exact functors. If a degree-two
class `κ'` is the image `H(κ)` of a class `κ` through comparisons `e` and `t`, then `W(κ')` is
`U(V(κ))` through the comparisons `s ≫ W(e)` and `s ≫ W(t)`. -/
lemma mk₀_comp_mapExactFunctor_of_iso (V : A ⥤ C) (U : C ⥤ D) (H : A ⥤ B) (W : B ⥤ D)
    [V.Additive] [U.Additive] [H.Additive] [W.Additive]
    [PreservesFiniteLimits V] [PreservesFiniteColimits V]
    [PreservesFiniteLimits U] [PreservesFiniteColimits U]
    [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    [PreservesFiniteLimits W] [PreservesFiniteColimits W]
    (s : V ⋙ U ≅ H ⋙ W) {X Y : A} {X' Y' : B} (e : H.obj X ⟶ X') (t : H.obj Y ⟶ Y')
    (κ : Ext X Y 2) (κ' : Ext X' Y' 2)
    (hκ : (mk₀ e).comp κ' (zero_add 2) = (κ.mapExactFunctor H).comp (mk₀ t) (add_zero 2)) :
    (mk₀ (s.hom.app X ≫ W.map e)).comp (κ'.mapExactFunctor W) (zero_add 2) =
      ((κ.mapExactFunctor V).mapExactFunctor U).comp (mk₀ (s.hom.app Y ≫ W.map t))
        (add_zero 2) := by
  have h₁ := congrArg (mapExactFunctor W) hκ
  rw [mapExactFunctor_comp, mapExactFunctor_comp, mapExactFunctor_mk₀,
    mapExactFunctor_mk₀] at h₁
  have h₂ := mapExactFunctor_comp_mk₀_natTransApp κ s.hom
  rw [comp_mapExactFunctor, comp_mapExactFunctor] at h₂
  rw [← mk₀_comp_mk₀_assoc, h₁, ← mk₀_comp_mk₀, ← comp_assoc_of_third_deg_zero, ← h₂,
    comp_assoc_of_third_deg_zero]

end Square

end CategoryTheory.Abelian.Ext
