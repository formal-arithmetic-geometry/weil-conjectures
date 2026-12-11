/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.AlgebraicGeometry.Diagonal.DiagonalTowerSystemInterface

/-! # Comparison of ordinary reduction presentations along exact functors

Ordinary reductions `M ↦ (L M / ℓ^(n+1))_n` are cokernels levelwise, so a cokernel-preserving
functor `G` together with a comparison `L ⋙ G ≅ F ⋙ L'` of the scalar extensions induces a
comparison of the reduction towers (`DiagonalReductionPresentation.comparison`).
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite
namespace AlgebraicGeometry.ProEtale

namespace DiagonalReductionPresentation

variable {A B C D : Type*} [Category A] [Abelian A] [Category B] [Abelian B]
  [Category C] [Abelian C] [Category D] [Abelian D]
  {l : ℕ} {L : A ⥤ B} {L' : C ⥤ D}

/-- The quotient maps of a reduction presentation are compatible with all transition maps. -/
theorem π_comp_map (O : DiagonalReductionPresentation l L) (M : A) {k m : ℕ} (h : k ≤ m) :
    (O.π m).app M ≫ (O.E.obj M).map (homOfLE h).op = (O.π k).app M := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m hkm ih =>
    have hc : (homOfLE (hkm.trans (Nat.le_succ m))).op =
        (homOfLE (Nat.le_succ m)).op ≫ (homOfLE hkm).op := rfl
    rw [hc, Functor.map_comp, ← Category.assoc, O.transition, ih]

/-- The quotient maps of a reduction presentation are epimorphisms. -/
instance π_epi (O : DiagonalReductionPresentation l L) (n : ℕ) (M : A) :
    Epi ((O.π n).app M) :=
  Cofork.IsColimit.epi (O.quotient n M)

variable (F : A ⥤ C) (G : B ⥤ D) [G.Additive] [PreservesFiniteColimits G]
  (O : DiagonalReductionPresentation l L) (O' : DiagonalReductionPresentation l L')
  (e : L ⋙ G ≅ F ⋙ L')

/-- The image under `G` of a quotient map is a cokernel of `ℓ^(n+1)`. -/
def mapQuotient (n : ℕ) (M : A) :
    IsColimit (CokernelCofork.ofπ (G.map ((O.π n).app M))
      (by rw [← G.map_comp, O.zero, G.map_zero]) :
        Cofork (G.map (l ^ (n + 1) • 𝟙 (L.obj M))) 0) :=
  isColimitCoforkMapOfIsColimit' G (O.zero n M) (O.quotient n M)

private theorem nsmul_conj {X Y Z : D} (k : ℕ) (a : X ⟶ Y) (b : Y ⟶ Z) :
    (k • 𝟙 X) ≫ a ≫ b = a ≫ (k • 𝟙 Y) ≫ b := by
  simp only [Preadditive.nsmul_comp, Preadditive.comp_nsmul, Category.id_comp]

/-- The levelwise comparison of the reductions along `G` and `e`. -/
def levelHom (n : ℕ) (M : A) :
    G.obj ((O.E.obj M).obj (op n)) ⟶ (O'.E.obj (F.obj M)).obj (op n) :=
  (CokernelCofork.IsColimit.desc' (mapQuotient G O n M)
    (e.hom.app M ≫ (O'.π n).app (F.obj M)) (by
      rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, nsmul_conj]
      erw [O'.zero]
      rw [Limits.comp_zero])).val

@[reassoc]
theorem levelHom_spec (n : ℕ) (M : A) :
    G.map ((O.π n).app M) ≫ levelHom F G O O' e n M = e.hom.app M ≫ (O'.π n).app (F.obj M) :=
  (CokernelCofork.IsColimit.desc' (mapQuotient G O n M) _ _).property

/-- The inverse levelwise comparison. -/
def levelInv (n : ℕ) (M : A) :
    (O'.E.obj (F.obj M)).obj (op n) ⟶ G.obj ((O.E.obj M).obj (op n)) :=
  (CokernelCofork.IsColimit.desc' (O'.quotient n (F.obj M))
    (e.inv.app M ≫ G.map ((O.π n).app M)) (by
      have h : (l ^ (n + 1) • 𝟙 (G.obj (L.obj M))) ≫ G.map ((O.π n).app M) = 0 := by
        rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, ← Functor.map_comp, O.zero,
          Functor.map_zero]
      rw [nsmul_conj]
      erw [h]
      rw [Limits.comp_zero])).val

omit [PreservesFiniteColimits G] in
theorem levelInv_spec (n : ℕ) (M : A) :
    (O'.π n).app (F.obj M) ≫ levelInv F G O O' e n M = e.inv.app M ≫ G.map ((O.π n).app M) :=
  (CokernelCofork.IsColimit.desc' (O'.quotient n (F.obj M)) _ _).property

instance (n : ℕ) (M : A) : Epi (G.map ((O.π n).app M)) :=
  Cofork.IsColimit.epi (mapQuotient G O n M)

/-- The levelwise comparison isomorphism. -/
def levelIso (n : ℕ) (M : A) :
    G.obj ((O.E.obj M).obj (op n)) ≅ (O'.E.obj (F.obj M)).obj (op n) where
  hom := levelHom F G O O' e n M
  inv := levelInv F G O O' e n M
  hom_inv_id := by
    rw [← cancel_epi (G.map ((O.π n).app M)), ← Category.assoc, levelHom_spec,
      Category.assoc, levelInv_spec, Iso.hom_inv_id_app_assoc]
    exact (Category.comp_id _).symm
  inv_hom_id := by
    rw [← cancel_epi ((O'.π n).app (F.obj M)), ← Category.assoc, levelInv_spec,
      Category.assoc, levelHom_spec, Iso.inv_hom_id_app_assoc]
    exact (Category.comp_id _).symm

/-- The comparison of the reduction towers along `G` and `e`. -/
def comparison : O.E ⋙ (Functor.whiskeringRight ℕᵒᵖ B D).obj G ≅ F ⋙ O'.E :=
  NatIso.ofComponents
    (fun M ↦ NatIso.ofComponents (fun n ↦ levelIso F G O O' e n.unop M) (by
      intro n m h
      have hle : m.unop ≤ n.unop := leOfHom h.unop
      have hh : h = (homOfLE hle).op := rfl
      subst hh
      rw [← cancel_epi (G.map ((O.π n.unop).app M))]
      dsimp only [Functor.comp_obj, Functor.whiskeringRight_obj_obj, Functor.comp_map,
        Functor.whiskeringRight_obj_map, levelIso, Functor.whiskerRight_app]
      rw [← Category.assoc, ← Functor.map_comp, O.π_comp_map M hle, levelHom_spec,
        ← Category.assoc, levelHom_spec, Category.assoc, O'.π_comp_map (F.obj M) hle]))
    (by
      intro M N φ
      ext n
      rw [← cancel_epi (G.map ((O.π n.unop).app M))]
      dsimp only [NatIso.ofComponents_hom_app, levelIso, Functor.comp_map,
        Functor.whiskeringRight_obj_map, Functor.whiskerRight_app, NatTrans.comp_app]
      have h₁ := (O.π n.unop).naturality φ
      have h₂ := (O'.π n.unop).naturality (F.map φ)
      have h₃ := e.hom.naturality φ
      dsimp only [Functor.comp_map, Functor.comp_obj, evaluation_obj_map, op_unop] at h₁ h₂ h₃
      rw [← Category.assoc, ← Functor.map_comp, ← h₁, Functor.map_comp, Category.assoc]
      erw [levelHom_spec F G O O' e n.unop N, levelHom_spec_assoc F G O O' e n.unop M]
      rw [← Category.assoc, h₃, Category.assoc, h₂])

theorem comparison_spec (n : ℕ) (M : A) :
    G.map ((O.π n).app M) ≫ ((comparison F G O O' e).hom.app M).app (op n) =
      e.hom.app M ≫ (O'.π n).app (F.obj M) :=
  levelHom_spec F G O O' e n M

end DiagonalReductionPresentation

end AlgebraicGeometry.ProEtale
