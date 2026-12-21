/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMate

/-!
# Transport of the inverse projection map at the unit along a square of adjunctions

In the setting of `CategoryTheory.Adjunction.map_rightAdjointProjectionMap_comp_mateEquiv`, let
`T_C` have a unit object `𝟙` with a unit constraint `λ : T_C 𝟙 ≅ 𝟭` and `T_C'` a unit object `O'`
with a unit constraint `λ'`, and let `u : N_C 𝟙 ≅ O'` be compatible with `m_C`, `λ` and `λ'`. The
composite `G (F L) ≅ G (𝟙 ⊗ F L) ≅ G 𝟙 ⊗ L` (the unit constraint followed by the inverse of the
projection map) is the part of the kernel of a class `c : G 𝟙 ⟶ K` before `c`
(`CategoryTheory.Adjunction.kernelOfClass`). We show that `N_D` carries it to the analogous
composite for `adj'`, up to `m_D`, `α`, `u` and the base change map `β`.

## Main results

- `CategoryTheory.Adjunction.map_unitorProjectionInv_comp_mateEquiv`
- `CategoryTheory.Adjunction.map_unitorProjectionInv_comp_whisker_comp_mateEquiv`: the same for
  the kernel of a class, followed by the class.
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory.Functor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {F' : D' ⥤ C'} {G' : C' ⥤ D'} (adj' : F' ⊣ G')
  {N_D : D ⥤ D'} {N_C : C ⥤ C'} {α : N_D ⋙ F' ≅ F ⋙ N_C}
  {T_C : C ⥤ C ⥤ C} {T_D : D ⥤ D ⥤ D} {T_C' : C' ⥤ C' ⥤ C'} {T_D' : D' ⥤ D' ⥤ D'}
  {φ : (postcompose₂.obj F).obj T_D ⟶ (((whiskeringLeft₂ C).obj F).obj F).obj T_C}
  {φ' : (postcompose₂.obj F').obj T_D' ⟶ (((whiskeringLeft₂ C').obj F').obj F').obj T_C'}
  {m_C : (postcompose₂.obj N_C).obj T_C ≅ (((whiskeringLeft₂ C').obj N_C).obj N_C).obj T_C'}
  {m_D : (postcompose₂.obj N_D).obj T_D ≅ (((whiskeringLeft₂ D').obj N_D).obj N_D).obj T_D'}

/-- **Transport of the inverse projection map at the unit.** Let `λ : T_C 𝟙 ≅ 𝟭` and
`λ' : T_C' O' ≅ 𝟭` be unit constraints and `u : N_C 𝟙 ≅ O'` an isomorphism such that `N_C` carries
`λ` to `m_C` followed by `u ⊗ 1` and `λ'`. If the projection maps of `adj` at `(𝟙, L)` and of
`adj'` at `(O', N_D L)` are invertible, then `N_D` carries
`G (F L) ≅ G (𝟙 ⊗ F L) ≅ G 𝟙 ⊗ L`, followed by `m_D` and `β ⊗ 1`, `G' u ⊗ 1`, to `β`, followed by
`G' α⁻¹` and the analogous composite `G' (F' L') ≅ G' (O' ⊗ F' L') ≅ G' O' ⊗ L'` for `adj'`. -/
@[reassoc]
lemma map_unitorProjectionInv_comp_mateEquiv (H : ComparisonCompatible α φ φ' m_C m_D)
    {U : C} (lC : T_C.obj U ≅ 𝟭 C) {O' : C'} (lC' : T_C'.obj O' ≅ 𝟭 C')
    (u : N_C.obj U ≅ O')
    (hU : ∀ M, N_C.map (lC.hom.app M) =
      (m_C.hom.app U).app M ≫ (T_C'.map u.hom).app (N_C.obj M) ≫ lC'.hom.app (N_C.obj M))
    (L : D) [IsIso (((adj.rightAdjointProjectionMap φ).app U).app L)]
    [IsIso (((adj'.rightAdjointProjectionMap φ').app O').app (N_D.obj L))] :
    N_D.map (G.map (lC.inv.app (F.obj L)) ≫
        inv (((adj.rightAdjointProjectionMap φ).app U).app L)) ≫
      (m_D.hom.app (G.obj U)).app L ≫
      (T_D'.map ((mateEquiv adj adj' α.hom).app U ≫ G'.map u.hom)).app (N_D.obj L) =
    (mateEquiv adj adj' α.hom).app (F.obj L) ≫ G'.map (α.inv.app L) ≫
      G'.map (lC'.inv.app (F'.obj (N_D.obj L))) ≫
      inv (((adj'.rightAdjointProjectionMap φ').app O').app (N_D.obj L)) := by
  have hP := adj.map_rightAdjointProjectionMap_comp_mateEquiv adj' H U L
  have hQ := NatTrans.congr_app ((adj'.rightAdjointProjectionMap φ').naturality u.hom)
    (N_D.obj L)
  have hβ := (mateEquiv adj adj' α.hom).naturality (lC.inv.app (F.obj L))
  have hl := lC'.inv.naturality (α.inv.app L)
  have hx := (T_C'.map u.hom).naturality (α.inv.app L)
  have hU' : N_C.map (lC.inv.app (F.obj L)) ≫ (m_C.hom.app U).app (F.obj L) ≫
      (T_C'.map u.hom).app (N_C.obj (F.obj L)) = lC'.inv.app (N_C.obj (F.obj L)) := by
    rw [← cancel_mono (lC'.hom.app _), Category.assoc, Category.assoc, ← hU, ← N_C.map_comp,
      Iso.inv_hom_id_app, CategoryTheory.Functor.map_id, Iso.inv_hom_id_app]
    rfl
  dsimp at hQ hβ hl hx ⊢
  simp only [← Category.assoc]
  rw [IsIso.eq_comp_inv]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, Functor.map_inv]
  rw [hQ, ← reassoc_of% hP, IsIso.inv_hom_id_assoc, reassoc_of% hβ, ← G'.map_comp,
    ← G'.map_comp, ← G'.map_comp]
  congr 2
  rw [Category.assoc, hx, reassoc_of% hU', hl]

/-- **Transport of the kernel of a class.** Under the hypotheses of
`CategoryTheory.Adjunction.map_unitorProjectionInv_comp_mateEquiv`, let `c : G 𝟙 ⟶ K` be a class
and `γ : G' O' ⟶ K'` a class for `adj'` with `N_D c ≫ θ = β ≫ G' u ≫ γ` for some `θ : N_D K ⟶ K'`.
Then `N_D` carries `G (F L) ≅ G (𝟙 ⊗ F L) ≅ G 𝟙 ⊗ L ⟶ K ⊗ L`, followed by `m_D` and `θ ⊗ 1`, to
`β`, followed by `G' α⁻¹` and `G' (F' L') ≅ G' (O' ⊗ F' L') ≅ G' O' ⊗ L' ⟶ K' ⊗ L'`. -/
lemma map_unitorProjectionInv_comp_whisker_comp_mateEquiv
    (H : ComparisonCompatible α φ φ' m_C m_D)
    {U : C} (lC : T_C.obj U ≅ 𝟭 C) {O' : C'} (lC' : T_C'.obj O' ≅ 𝟭 C')
    (u : N_C.obj U ≅ O')
    (hU : ∀ M, N_C.map (lC.hom.app M) =
      (m_C.hom.app U).app M ≫ (T_C'.map u.hom).app (N_C.obj M) ≫ lC'.hom.app (N_C.obj M))
    (L : D) [IsIso (((adj.rightAdjointProjectionMap φ).app U).app L)]
    [IsIso (((adj'.rightAdjointProjectionMap φ').app O').app (N_D.obj L))]
    {K : D} (c : G.obj U ⟶ K) {K' : D'} (θ : N_D.obj K ⟶ K') (γ : G'.obj O' ⟶ K')
    (hc : N_D.map c ≫ θ = (mateEquiv adj adj' α.hom).app U ≫ G'.map u.hom ≫ γ) :
    N_D.map (G.map (lC.inv.app (F.obj L)) ≫
        inv (((adj.rightAdjointProjectionMap φ).app U).app L) ≫ (T_D.map c).app L) ≫
      (m_D.hom.app K).app L ≫ (T_D'.map θ).app (N_D.obj L) =
    (mateEquiv adj adj' α.hom).app (F.obj L) ≫ G'.map (α.inv.app L) ≫
      G'.map (lC'.inv.app (F'.obj (N_D.obj L))) ≫
      inv (((adj'.rightAdjointProjectionMap φ').app O').app (N_D.obj L)) ≫
      (T_D'.map γ).app (N_D.obj L) := by
  have hm := NatTrans.congr_app (m_D.hom.naturality c) L
  dsimp at hm
  rw [← map_unitorProjectionInv_comp_mateEquiv_assoc adj adj' H lC lC' u hU L]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hm, ← NatTrans.comp_app, ← T_D'.map_comp, hc, ← NatTrans.comp_app,
    ← T_D'.map_comp]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]

end CategoryTheory.Adjunction
