/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Triangulated.Yoneda

/-!
# Representing pairs and distinguished triangles

For a functor `F : C ⥤ D`, an object `H : C` and a morphism `ε : F.obj H ⟶ K`, consider the
maps `β ↦ F.map β ≫ ε` from `X ⟶ H` to `F.obj X ⟶ K`. We show that the objects `X` on which
they are bijective are closed under isomorphisms, under binary biproducts when `F` is additive,
and, when `F` is triangulated, under the third vertex of a distinguished triangle whose first two
vertices and their shifts have this property (a five lemma).

## Main statements

* `CategoryTheory.Functor.bijective_map_comp_of_distTriang`: the five lemma for these maps.
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits Pretriangulated

/-- If `β ↦ F(β) ≫ ε` is bijective on morphisms from `X'` to `H`, then it is bijective on
morphisms from any object isomorphic to `X'`. -/
theorem bijective_map_comp_of_iso {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {H : C} {K : D} (ε : F.obj H ⟶ K) {X X' : C} (e : X ≅ X')
    (h : Function.Bijective fun β : X' ⟶ H ↦ F.map β ≫ ε) :
    Function.Bijective fun β : X ⟶ H ↦ F.map β ≫ ε := by
  refine ⟨fun β₁ β₂ hβ ↦ ?_, fun φ ↦ ?_⟩
  · replace hβ : F.map β₁ ≫ ε = F.map β₂ ≫ ε := hβ
    have : e.inv ≫ β₁ = e.inv ≫ β₂ := h.1 (by
      change F.map (e.inv ≫ β₁) ≫ ε = F.map (e.inv ≫ β₂) ≫ ε
      rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hβ])
    simpa using this
  · obtain ⟨β, hβ⟩ := h.2 (F.map e.inv ≫ φ)
    replace hβ : F.map β ≫ ε = F.map e.inv ≫ φ := hβ
    refine ⟨e.hom ≫ β, ?_⟩
    change F.map (e.hom ≫ β) ≫ ε = φ
    rw [F.map_comp, Category.assoc, hβ, ← Category.assoc, ← F.map_comp, e.hom_inv_id,
      F.map_id, Category.id_comp]

/-- If `β ↦ F(β) ≫ ε` is bijective on morphisms from `X` and from `Y` to `H`, then it is
bijective on morphisms from `X ⊞ Y` to `H`. -/
theorem bijective_map_comp_biprod {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] (F : C ⥤ D) [F.Additive] {H : C} {K : D} (ε : F.obj H ⟶ K) {X Y : C}
    [HasBinaryBiproduct X Y]
    (hX : Function.Bijective fun β : X ⟶ H ↦ F.map β ≫ ε)
    (hY : Function.Bijective fun β : Y ⟶ H ↦ F.map β ≫ ε) :
    Function.Bijective fun β : X ⊞ Y ⟶ H ↦ F.map β ≫ ε := by
  have htotal : F.map (biprod.fst : X ⊞ Y ⟶ X) ≫ F.map biprod.inl +
      F.map (biprod.snd : X ⊞ Y ⟶ Y) ≫ F.map biprod.inr = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]
  refine ⟨fun β₁ β₂ hβ ↦ ?_, fun φ ↦ ?_⟩
  · replace hβ : F.map β₁ ≫ ε = F.map β₂ ≫ ε := hβ
    apply biprod.hom_ext'
    · refine hX.1 ?_
      change F.map (biprod.inl ≫ β₁) ≫ ε = F.map (biprod.inl ≫ β₂) ≫ ε
      rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hβ]
    · refine hY.1 ?_
      change F.map (biprod.inr ≫ β₁) ≫ ε = F.map (biprod.inr ≫ β₂) ≫ ε
      rw [F.map_comp, F.map_comp, Category.assoc, Category.assoc, hβ]
  · obtain ⟨a, ha⟩ := hX.2 (F.map biprod.inl ≫ φ)
    obtain ⟨c, hc⟩ := hY.2 (F.map biprod.inr ≫ φ)
    replace ha : F.map a ≫ ε = F.map biprod.inl ≫ φ := ha
    replace hc : F.map c ≫ ε = F.map biprod.inr ≫ φ := hc
    refine ⟨biprod.desc a c, ?_⟩
    change F.map (biprod.desc a c) ≫ ε = φ
    conv_rhs => rw [← Category.id_comp φ, ← htotal]
    conv_lhs => rw [← Category.id_comp (F.map (biprod.desc a c) ≫ ε), ← htotal]
    simp only [Preadditive.add_comp, Category.assoc, ← F.map_comp_assoc, biprod.inl_desc,
      biprod.inr_desc, ha, hc]

variable {C D : Type*} [Category* C] [Category* D] [HasZeroObject C] [HasZeroObject D]
  [Preadditive C] [Preadditive D] [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **Five lemma for representing pairs.** Let `F` be a triangulated functor, `ε : F H ⟶ K` and
`T` a distinguished triangle. If `β ↦ F(β) ≫ ε` is bijective on morphisms from `T.obj₁`,
`T.obj₂`, `T.obj₁⟦1⟧` and `T.obj₂⟦1⟧` to `H`, then it is bijective on morphisms from
`T.obj₃` to `H`. -/
theorem bijective_map_comp_of_distTriang (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {H : C} {K : D} (ε : F.obj H ⟶ K) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : Function.Bijective fun β : T.obj₁ ⟶ H ↦ F.map β ≫ ε)
    (h₂ : Function.Bijective fun β : T.obj₂ ⟶ H ↦ F.map β ≫ ε)
    (h₁' : Function.Bijective fun β : T.obj₁⟦(1 : ℤ)⟧ ⟶ H ↦ F.map β ≫ ε)
    (h₂' : Function.Bijective fun β : T.obj₂⟦(1 : ℤ)⟧ ⟶ H ↦ F.map β ≫ ε) :
    Function.Bijective fun β : T.obj₃ ⟶ H ↦ F.map β ≫ ε := by
  have hT' : Triangle.mk (F.map T.mor₂) (F.map T.mor₃)
      (F.map (-T.mor₁⟦(1 : ℤ)⟧') ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₂) ∈ distTriang D :=
    F.map_distinguished _ (rot_of_distTriang _ hT)
  refine ⟨fun β₁ β₂ hβ ↦ ?_, fun φ ↦ ?_⟩
  · replace hβ : F.map β₁ ≫ ε = F.map β₂ ≫ ε := hβ
    rw [← sub_eq_zero]
    have hβ0 : F.map (β₁ - β₂) ≫ ε = 0 := by
      rw [F.map_sub, Preadditive.sub_comp, hβ, sub_self]
    have h20 : F.map (T.mor₂ ≫ (β₁ - β₂)) ≫ ε = F.map 0 ≫ ε := by
      rw [F.map_comp, Category.assoc, hβ0, F.map_zero, Limits.zero_comp, Limits.comp_zero]
    obtain ⟨a, ha⟩ := Triangle.yoneda_exact₃ T hT (β₁ - β₂) (h₂.1 h20)
    obtain ⟨γ, hγ⟩ := Triangle.yoneda_exact₃ _ hT' (F.map a ≫ ε) (by
      change F.map T.mor₃ ≫ F.map a ≫ ε = 0
      rw [← Category.assoc, ← F.map_comp, ← ha, hβ0])
    replace hγ : F.map a ≫ ε =
        (F.map (-T.mor₁⟦(1 : ℤ)⟧') ≫ (F.commShiftIso (1 : ℤ)).hom.app T.obj₂) ≫ γ := hγ
    obtain ⟨b, hb⟩ := h₂'.2 ((F.commShiftIso (1 : ℤ)).hom.app T.obj₂ ≫ γ)
    replace hb : F.map b ≫ ε = (F.commShiftIso (1 : ℤ)).hom.app T.obj₂ ≫ γ := hb
    have hab : a = (-T.mor₁⟦(1 : ℤ)⟧') ≫ b := h₁'.1 (by
      change F.map a ≫ ε = F.map ((-T.mor₁⟦(1 : ℤ)⟧') ≫ b) ≫ ε
      rw [hγ, F.map_comp, Category.assoc, Category.assoc, hb])
    rw [ha, hab, Preadditive.neg_comp, Preadditive.comp_neg, ← Category.assoc,
      comp_distTriang_mor_zero₃₁ _ hT, Limits.zero_comp, neg_zero]
  · obtain ⟨c, hc⟩ := h₂.2 (F.map T.mor₂ ≫ φ)
    replace hc : F.map c ≫ ε = F.map T.mor₂ ≫ φ := hc
    have hc0 : T.mor₁ ≫ c = 0 := h₁.1 (by
      change F.map (T.mor₁ ≫ c) ≫ ε = F.map 0 ≫ ε
      rw [F.map_comp, Category.assoc, hc, ← Category.assoc, ← F.map_comp,
        comp_distTriang_mor_zero₁₂ _ hT, F.map_zero, Limits.zero_comp, F.map_zero,
        Limits.zero_comp])
    obtain ⟨b', hb'⟩ := Triangle.yoneda_exact₂ T hT c hc0
    obtain ⟨ψ, hψ⟩ := Triangle.yoneda_exact₂ _ hT' (φ - F.map b' ≫ ε) (by
      change F.map T.mor₂ ≫ (φ - F.map b' ≫ ε) = 0
      rw [Preadditive.comp_sub, ← hc, hb', F.map_comp, Category.assoc, sub_self])
    replace hψ : φ - F.map b' ≫ ε = F.map T.mor₃ ≫ ψ := hψ
    obtain ⟨a, ha⟩ := h₁'.2 ψ
    replace ha : F.map a ≫ ε = ψ := ha
    refine ⟨b' + T.mor₃ ≫ a, ?_⟩
    change F.map (b' + T.mor₃ ≫ a) ≫ ε = φ
    rw [F.map_add, Preadditive.add_comp, F.map_comp, Category.assoc, ha, ← hψ]
    abel

end CategoryTheory.Functor
