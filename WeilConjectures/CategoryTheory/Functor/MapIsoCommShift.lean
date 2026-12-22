/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Functor.Category
public import Mathlib.CategoryTheory.NatIso

/-!
# Identifications built from a functor commuting with endofunctors

Let `C : D₁ ⥤ D₂` commute with endofunctors `S₁`, `S₂` through `cs : S₁ ⋙ C ≅ C ⋙ S₂` (for instance
a functor of triangulated categories and the shift functors). We rewrite identifications of the form
`C.mapIso t ≪≫ cs.app T ≪≫ S₂.mapIso (…)` when the isomorphisms involved are changed.

## Main results

- `CategoryTheory.Functor.mapIso_trans_commShift_trans_eq`
- `CategoryTheory.Functor.mapIso_trans_commShift_trans_mapIso_eq`
- `CategoryTheory.Functor.mapIso_commShift_mapIso_trans_eq`
-/

@[expose] public section

open CategoryTheory Category

namespace CategoryTheory

namespace Functor

section


variable {D₀ D₁ : Type*} [Category* D₀] [Category* D₁]

/-- If `L t_P⁻¹ ≫ u = σ ≫ t ≫ t_W⁻¹`, then `L (e₀ ≪≫ S₀ t_P)` followed by the commutation of `L`
with the shifts at `L_P` and `S₁ σ`, `S₁ t` is `L e₀` followed by the commutation at `T_P`,
`S₁ u` and `S₁ t_W`. -/
lemma mapIso_trans_commShift_trans_eq (La : D₀ ⥤ D₁) (S0 : D₀ ⥤ D₀) (S1 : D₁ ⥤ D₁)
    (csLa : S0 ⋙ La ≅ La ⋙ S1) {N TP LP : D₀} {TW LW' LW : D₁} (e0 : N ≅ S0.obj TP)
    (tP : TP ≅ LP) (u : La.obj TP ≅ TW) (tW : TW ≅ LW) (σ : La.obj LP ≅ LW') (t : LW' ≅ LW)
    (h : La.map tP.inv ≫ u.hom = σ.hom ≫ t.hom ≫ tW.inv) :
    (La.mapIso (e0 ≪≫ S0.mapIso tP) ≪≫ csLa.app LP ≪≫ S1.mapIso σ) ≪≫ S1.mapIso t =
      (La.mapIso e0 ≪≫ (csLa.app TP ≪≫ S1.mapIso u)) ≪≫ S1.mapIso tW := by
  have hn := csLa.hom.naturality tP.hom
  simp only [Functor.comp_map] at hn
  have h' : u.hom ≫ tW.hom = La.map tP.hom ≫ σ.hom ≫ t.hom := by
    rw [← cancel_epi (La.map tP.inv), reassoc_of% h]
    simp [← La.map_comp_assoc]
  ext
  simp only [Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% hn]
  simp only [← Functor.map_comp, h']

end

section


variable {D₁ D₂ D₃ : Type*} [Category* D₁] [Category* D₂] [Category* D₃]

/-- Let `C : D₁ ⥤ D₂` commute with endofunctors `S₁`, `S₂` through `cs`. Then the identification
`C K ≅ S₂ (G M)` given by `t : K ≅ S₁ T`, `u : T ≅ L` and `G j₀`, `G j₁` after
`α : C L ≅ G N` is the one given by `t ≪≫ S₁ u`, `α` and `G (j₀ ≪≫ j₁)`. -/
lemma mapIso_trans_commShift_trans_mapIso_eq (C : D₁ ⥤ D₂) (S1 : D₁ ⥤ D₁) (S2 : D₂ ⥤ D₂)
    (G : D₃ ⥤ D₂) (cs : S1 ⋙ C ≅ C ⋙ S2) {K T L : D₁} {N N' M : D₃}
    (t : K ≅ S1.obj T) (u : T ≅ L) (α : C.obj L ≅ G.obj N) (j₀ : N ≅ N') (j₁ : N' ≅ M) :
    C.mapIso t ≪≫ cs.app T ≪≫ S2.mapIso ((C.mapIso u ≪≫ α ≪≫ G.mapIso j₀) ≪≫ G.mapIso j₁) =
      C.mapIso (t ≪≫ S1.mapIso u) ≪≫ cs.app L ≪≫ S2.mapIso (α ≪≫ G.mapIso (j₀ ≪≫ j₁)) := by
  have h := cs.hom.naturality u.hom
  simp only [Functor.comp_map] at h
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc,
    reassoc_of% h]

end

section


variable {A B DA DB : Type*} [Category* A] [Category* B] [Category* DA] [Category* DB]

/-- Let `C : DA ⥤ DB` commute with endofunctors `S₁`, `S₂` (through `cs`) and with functors
`F : A ⥤ DA`, `G : B ⥤ DB` over `Φ : A ⥤ B` (through `md`). An identification
`C K ≅ S₂ (G M)` built from `e : K ≅ S₁ (F L)` and `Φ τ ≪≫ j` for `τ : L ≅ L'` is the one built
from `e ≪≫ S₁ (F τ)` and `j`. -/
lemma mapIso_commShift_mapIso_trans_eq (C : DA ⥤ DB) (S1 : DA ⥤ DA) (S2 : DB ⥤ DB) (F : A ⥤ DA)
    (G : B ⥤ DB) (Φ : A ⥤ B) (cs : S1 ⋙ C ≅ C ⋙ S2) (md : F ⋙ C ≅ Φ ⋙ G) {K : DA} {L L' : A}
    {M : B} (e : K ≅ S1.obj (F.obj L)) (τ : L ≅ L') (j : Φ.obj L' ≅ M) :
    C.mapIso e ≪≫ cs.app (F.obj L) ≪≫ S2.mapIso (md.app L ≪≫ G.mapIso (Φ.mapIso τ ≪≫ j)) =
      C.mapIso (e ≪≫ S1.mapIso (F.mapIso τ)) ≪≫ cs.app (F.obj L') ≪≫
        S2.mapIso (md.app L' ≪≫ G.mapIso j) := by
  have h₁ := cs.hom.naturality (F.map τ.hom)
  have h₂ := md.hom.naturality τ.hom
  simp only [Functor.comp_map] at h₁ h₂
  ext
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₁, ← S2.map_comp_assoc (C.map (F.map τ.hom)), h₂, S2.map_comp_assoc]

end

end Functor

end CategoryTheory
