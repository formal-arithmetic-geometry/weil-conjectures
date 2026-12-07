/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Left adjoints between sheaf categories and constant sheaves

Let `F ⊣ G` be an adjunction between categories of sheaves on two sites with terminal objects
`T` and `T'`, such that `G` preserves global sections: `Γ(T, G -) ≅ Γ(T', -)`. Then `F` sends
constant sheaves to constant sheaves (`CategoryTheory.Adjunction.constantSheafCompIso`), and
under this identification `F` acts on morphisms out of a constant sheaf by pulling back the
corresponding global sections along the unit of `F ⊣ G`
(`CategoryTheory.Adjunction.homEquiv_constantSheafCompIso_inv_app_comp`).

This covers the pullback of sheaves along a continuous functor of sites which preserves a
terminal object, and the pullback of étale sheaves along a morphism of schemes.
-/

@[expose] public section

open CategoryTheory Limits Opposite

namespace CategoryTheory

variable {C : Type*} [Category* C] {D : Type*} [Category* D] {J : GrothendieckTopology C}
  {K : GrothendieckTopology D} {A : Type*} [Category* A] [HasWeakSheafify J A]
  [HasWeakSheafify K A] {F : Sheaf J A ⥤ Sheaf K A} {G : Sheaf K A ⥤ Sheaf J A}

namespace Adjunction

variable (adj : F ⊣ G) {T : C} (hT : IsTerminal T) {T' : D} (hT' : IsTerminal T')
  (e : G ⋙ (sheafSections J A).obj (Opposite.op T) ≅ (sheafSections K A).obj (Opposite.op T'))

/-- A left adjoint `F` between sheaf categories whose right adjoint preserves global sections
sends constant sheaves to constant sheaves: `F (a̲) ≅ a̲`. -/
noncomputable def constantSheafCompIso : constantSheaf J A ⋙ F ≅ constantSheaf K A :=
  (((constantSheafAdj J A hT).comp adj).ofNatIsoRight e).leftAdjointUniq
    (constantSheafAdj K A hT')

/-- Under the identification `F (a̲) ≅ a̲`, the image under `F` of the morphism `a̲ ⟶ X` attached
to `s : a ⟶ X(T)` is the morphism attached to the pullback of `s` along the unit of `F ⊣ G`. -/
lemma homEquiv_constantSheafCompIso_inv_app_comp (a : A) (X : Sheaf J A)
    (f : (constantSheaf J A).obj a ⟶ X) :
    (constantSheafAdj K A hT').homEquiv _ _
        ((adj.constantSheafCompIso hT hT' e).inv.app a ≫ F.map f) =
      (constantSheafAdj J A hT).homEquiv _ _ f ≫ (adj.unit.app X).hom.app (Opposite.op T) ≫
        e.hom.app (F.obj X) := by
  let c := ((constantSheafAdj J A hT).comp adj).ofNatIsoRight e
  have hc : (constantSheafAdj K A hT').homEquiv _ _
      ((adj.constantSheafCompIso hT hT' e).inv.app a ≫ F.map f) = c.homEquiv _ _ (F.map f) := by
    rw [constantSheafCompIso, Adjunction.leftAdjointUniq_inv_app,
      Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      Adjunction.homEquiv_unit]
  rw [hc, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  erw [Equiv.trans_apply, Adjunction.homEquiv_unit adj, adj.unit_naturality f,
    Adjunction.homEquiv_naturality_right, Category.assoc]
  rfl

/-- Under the identification `F (a̲) ≅ a̲`, a morphism `h : F (a̲) ⟶ B` corresponds to the
section of `B` obtained from the transpose of `h` under `F ⊣ G`. -/
lemma homEquiv_constantSheafCompIso_inv_app_comp' (a : A) (B : Sheaf K A)
    (h : F.obj ((constantSheaf J A).obj a) ⟶ B) :
    (constantSheafAdj K A hT').homEquiv _ _
        ((adj.constantSheafCompIso hT hT' e).inv.app a ≫ h) =
      (constantSheafAdj J A hT).homEquiv _ _ (adj.homEquiv _ _ h) ≫ e.hom.app B := by
  let c := ((constantSheafAdj J A hT).comp adj).ofNatIsoRight e
  have hc : (constantSheafAdj K A hT').homEquiv _ _
      ((adj.constantSheafCompIso hT hT' e).inv.app a ≫ h) = c.homEquiv _ _ h := by
    rw [constantSheafCompIso, Adjunction.leftAdjointUniq_inv_app,
      Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
      Adjunction.homEquiv_unit]
  rw [hc, Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
  erw [Equiv.trans_apply]

end Adjunction

end CategoryTheory

namespace CategoryTheory

variable {C : Type*} [Category* C] (J : GrothendieckTopology C) (A : Type*) [Category* A]
  [HasWeakSheafify J A]

/-- The canonical sections of a constant sheaf over two terminal objects correspond under
restriction. -/
lemma constantSheafAdj_unit_app_comp_map {T₁ T₂ : C} (hT₁ : IsTerminal T₁)
    (hT₂ : IsTerminal T₂) (a : A) (φ : T₂ ⟶ T₁) :
    (constantSheafAdj J A hT₁).unit.app a ≫ ((constantSheaf J A).obj a).obj.map φ.op =
      (constantSheafAdj J A hT₂).unit.app a := by
  simp only [constantSheafAdj, Adjunction.comp_unit_app, constantPresheafAdj_unit_app]
  have h := ((sheafificationAdjunction J A).unit.app ((Functor.const Cᵒᵖ).obj a)).naturality φ.op
  rw [Category.id_comp, Category.id_comp]
  exact h.symm.trans (Category.id_comp _)

/-- The morphism of sections attached to a morphism out of a constant sheaf at two terminal
objects correspond under restriction. -/
lemma constantSheafAdj_homEquiv_of_isTerminal {T₁ T₂ : C} (hT₁ : IsTerminal T₁)
    (hT₂ : IsTerminal T₂) (a : A) (H : Sheaf J A) (g : (constantSheaf J A).obj a ⟶ H)
    (φ : T₂ ⟶ T₁) :
    (constantSheafAdj J A hT₂).homEquiv _ _ g =
      (constantSheafAdj J A hT₁).homEquiv _ _ g ≫ H.obj.map φ.op := by
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Category.assoc,
    ← constantSheafAdj_unit_app_comp_map J A hT₁ hT₂ a φ, Category.assoc]
  exact congrArg (_ ≫ ·) (g.hom.naturality φ.op)

end CategoryTheory
