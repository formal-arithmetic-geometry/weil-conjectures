/-
Copyright (c) 2026 Bin Wu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bin Wu
-/
module

public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.Grp.Basic

/-!
# Morphisms out of the constant sheaf `ℤ` and global sections

On a site with a terminal object `T`, a morphism `m : ℤ ⟶ F` of abelian sheaves out of the
constant sheaf `ℤ` is determined by the global section `m(1) ∈ F(T)`
(`CategoryTheory.Sheaf.constantSection`, `CategoryTheory.Sheaf.constantSection_injective`).

The comparisons `F(ℤ) ≅ ℤ` of constant sheaves along a left adjoint `F ⊣ G` commuting with
global sections are obtained by uniqueness of left adjoints; we compute the global section of the
composite `ℤ ⟶ F(ℤ) ⟶ F(X)` in terms of the unit of the adjunction
(`CategoryTheory.Sheaf.constantSection_leftAdjointUniq_inv_app_comp`).
-/

@[expose] public section

universe w

open CategoryTheory Limits Opposite

namespace CategoryTheory.Sheaf

section

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  [HasWeakSheafify J AddCommGrpCat.{w}] {T : C} (hT : IsTerminal T)

/-- The global section `m(1)` over the terminal object `T` defined by a morphism `m : ℤ ⟶ F` out of
the constant sheaf `ℤ`. -/
noncomputable def constantSection {F : Sheaf J AddCommGrpCat.{w}}
    (m : (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F) :
    F.obj.obj (op T) :=
  ((constantSheafAdj J AddCommGrpCat.{w} hT).homEquiv _ _ m) (ULift.up 1)

/-- The unit of the constant sheaf adjunction is the sheafification map of the constant presheaf. -/
lemma _root_.CategoryTheory.constantSheafAdj_unit_app_eq (a : AddCommGrpCat.{w}) :
    (constantSheafAdj J AddCommGrpCat.{w} hT).unit.app a =
      (toSheafify J ((Functor.const Cᵒᵖ).obj a)).app (op T) := by
  simp [constantSheafAdj, Adjunction.comp_unit_app]

lemma constantSection_eq {F : Sheaf J AddCommGrpCat.{w}}
    (m : (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F) :
    constantSection hT m = m.hom.app (op T)
      ((constantSheafAdj J AddCommGrpCat.{w} hT).unit.app _ (ULift.up 1)) := by
  rw [constantSection, Adjunction.homEquiv_unit]
  rfl

/-- The global section defined by a composite `ℤ ⟶ F ⟶ G`. -/
lemma constantSection_comp {F G : Sheaf J AddCommGrpCat.{w}}
    (m : (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F)
    (f : F ⟶ G) :
    constantSection hT (m ≫ f) = f.hom.app (op T) (constantSection hT m) := by
  rw [constantSection_eq, constantSection_eq]
  rfl

/-- Two additive maps out of `ULift ℤ` agreeing on `1` are equal. -/
lemma _root_.AddCommGrpCat.hom_ext_uliftInt {G : AddCommGrpCat.{w}}
    {f g : AddCommGrpCat.of (ULift.{w} ℤ) ⟶ G} (h : f (ULift.up 1) = g (ULift.up 1)) : f = g := by
  have h' : f.hom.comp AddEquiv.ulift.symm.toAddMonoidHom =
      g.hom.comp AddEquiv.ulift.symm.toAddMonoidHom := AddMonoidHom.ext_int h
  ext x
  exact DFunLike.congr_fun h' x.down

/-- **A morphism out of the constant sheaf `ℤ` is determined by its global section.** -/
lemma constantSection_injective (F : Sheaf J AddCommGrpCat.{w}) :
    Function.Injective (constantSection hT (F := F)) := by
  intro m m' h
  exact ((constantSheafAdj J AddCommGrpCat.{w} hT).homEquiv _ _).injective
    (AddCommGrpCat.hom_ext_uliftInt h)

/-- The global sections defined by a morphism out of `ℤ` over two terminal objects correspond
under restriction. -/
lemma constantSection_of_isTerminal {T' : C} (hT' : IsTerminal T') {F : Sheaf J AddCommGrpCat.{w}}
    (m : (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ F) :
    constantSection hT' m = F.obj.map (hT.from T').op (constantSection hT m) := by
  rw [constantSection_eq, constantSection_eq, ← NatTrans.naturality_apply]
  congr 1
  rw [constantSheafAdj_unit_app_eq, constantSheafAdj_unit_app_eq]
  erw [NatTrans.naturality_apply]
  rfl

end

section Adjunction

variable {C : Type*} [Category* C] {J : GrothendieckTopology C}
  {D : Type*} [Category* D] {K : GrothendieckTopology D}
  [HasWeakSheafify J AddCommGrpCat.{w}] [HasWeakSheafify K AddCommGrpCat.{w}]
  {T : C} (hT : IsTerminal T) {T' : D} (hT' : IsTerminal T')
  {F : Sheaf J AddCommGrpCat.{w} ⥤ Sheaf K AddCommGrpCat.{w}}
  {G : Sheaf K AddCommGrpCat.{w} ⥤ Sheaf J AddCommGrpCat.{w}} (adj : F ⊣ G)
  (ι : G ⋙ (sheafSections J AddCommGrpCat.{w}).obj (op T) ≅
    (sheafSections K AddCommGrpCat.{w}).obj (op T'))

/-- **Global sections and the comparison of constant sheaves along a left adjoint.** For a left
adjoint `F ⊣ G` such that `G` commutes with global sections via `ι`, the comparison
`F(ℤ) ≅ ℤ` obtained by uniqueness of left adjoints satisfies: the global section of the
composite `ℤ ⟶ F(ℤ) ⟶ F(X)` is the image of the global section of `m : ℤ ⟶ X` under the unit
of the adjunction. -/
lemma constantSection_leftAdjointUniq_inv_app_comp {X : Sheaf J AddCommGrpCat.{w}}
    (m : (constantSheaf J AddCommGrpCat.{w}).obj (AddCommGrpCat.of (ULift.{w} ℤ)) ⟶ X) :
    constantSection hT'
      (((((constantSheafAdj J AddCommGrpCat.{w} hT).comp adj).ofNatIsoRight ι).leftAdjointUniq
        (constantSheafAdj K AddCommGrpCat.{w} hT')).inv.app (AddCommGrpCat.of (ULift.{w} ℤ)) ≫
          F.map m) =
      ι.hom.app (F.obj X) ((adj.unit.app X).hom.app (op T) (constantSection hT m)) := by
  let a := constantSheafAdj J AddCommGrpCat.{w} hT
  let c := (a.comp adj).ofNatIsoRight ι
  let d := constantSheafAdj K AddCommGrpCat.{w} hT'
  have hc : d.homEquiv _ _ ((c.leftAdjointUniq d).inv.app _ ≫ F.map m) =
      c.homEquiv _ _ (F.map m) := by
    rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_leftAdjointUniq_hom_app, Adjunction.homEquiv_unit]
  have hc' : c.homEquiv _ _ (F.map m) =
      a.homEquiv _ _ m ≫ (adj.unit.app X).hom.app (op T) ≫ ι.hom.app (F.obj X) := by
    rw [Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv]
    have h₁ : adj.homEquiv _ _ (F.map m) = m ≫ adj.unit.app X := by
      rw [Adjunction.homEquiv_unit, adj.unit_naturality]
    erw [Equiv.trans_apply, h₁, Adjunction.homEquiv_naturality_right]
    rfl
  change (d.homEquiv _ _ ((c.leftAdjointUniq d).inv.app _ ≫ F.map m)) (ULift.up 1) = _
  rw [hc, hc']
  rfl

end Adjunction

end CategoryTheory.Sheaf
