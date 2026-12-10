/-
Copyright (c) 2026 Claude. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import WeilConjectures.CategoryTheory.Adjunction.ProjectionMapMate

/-!
# Transport of trace counits along a square of adjunctions

Let `adj : F ⊣ G` and `adj' : F' ⊣ G'` be adjunctions related by functors `N_D`, `N_C` and an
isomorphism `α : N_D ⋙ F' ≅ F ⋙ N_C` compatible with tensor comparisons
(`CategoryTheory.Adjunction.ComparisonCompatible`), and let `β` be the mate of `α`. For an object
`X` and a *trace* `τ : G X ⟶ I`, the *trace counit* at `L` is the inverse of the right adjoint
projection map `G X ⊗ L ⟶ G (X ⊗ F L)` followed by `τ ⊗ L`. We show that `N_D` carries the
trace counit of `τ` to the trace counit of `β_X⁻¹ ≫ N_D τ`, up to the comparisons
(`CategoryTheory.Adjunction.rightAdjointProjectionMap_comp_map_comp_inv_mateEquiv_comp_map`),
and that the property of being a representing pair (`γ ↦ G γ ≫ ε` bijective) is carried along
(`CategoryTheory.Adjunction.bijective_map_comp_inv_mateEquiv_comp_map`).

## Main results

- `CategoryTheory.Adjunction.rightAdjointProjectionMap_comp_map_comp_inv_mateEquiv_comp_map`
- `CategoryTheory.Adjunction.bijective_map_comp_inv_mateEquiv_comp_map`
-/

@[expose] public section

namespace CategoryTheory.Adjunction

open _root_.CategoryTheory.Functor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {F : D ⥤ C} {G : C ⥤ D} (adj : F ⊣ G) {F' : D' ⥤ C'} {G' : C' ⥤ D'} (adj' : F' ⊣ G')
  {N_D : D ⥤ D'} {N_C : C ⥤ C'} (α : N_D ⋙ F' ≅ F ⋙ N_C)

section TraceCounit

variable {T_C : C ⥤ C ⥤ C} {T_D : D ⥤ D ⥤ D} {T_C' : C' ⥤ C' ⥤ C'} {T_D' : D' ⥤ D' ⥤ D'}
  {φ : (postcompose₂.obj F).obj T_D ⟶ (((whiskeringLeft₂ C).obj F).obj F).obj T_C}
  {φ' : (postcompose₂.obj F').obj T_D' ⟶ (((whiskeringLeft₂ C').obj F').obj F').obj T_C'}
  {m_C : (postcompose₂.obj N_C).obj T_C ≅ (((whiskeringLeft₂ C').obj N_C).obj N_C).obj T_C'}
  {m_D : (postcompose₂.obj N_D).obj T_D ≅ (((whiskeringLeft₂ D').obj N_D).obj N_D).obj T_D'}

/-- **Transport of a trace counit.** If the projection map of `adj` is invertible at `(X, L)`
and the base change map `β` (the mate of `α`) is invertible at `X` and at `X ⊗ F L`, then the
projection map of `adj'` at `(N_C X, N_D L)`, followed by `N_D` of the trace counit
`π⁻¹ ≫ (τ ⊗ L)` of `τ : G X ⟶ I` (up to the comparisons), is `(β_X⁻¹ ≫ N_D τ) ⊗ N_D L`
followed by the tensor comparison of `N_D`. -/
lemma rightAdjointProjectionMap_comp_map_comp_inv_mateEquiv_comp_map
    (H : ComparisonCompatible α φ φ' m_C m_D) (X : C) {I : D} (τ : G.obj X ⟶ I) (L : D)
    [IsIso (((adj.rightAdjointProjectionMap φ).app X).app L)]
    [IsIso ((mateEquiv adj adj' α.hom).app X)]
    [IsIso ((mateEquiv adj adj' α.hom).app ((T_C.obj X).obj (F.obj L)))] :
    ((adj'.rightAdjointProjectionMap φ').app (N_C.obj X)).app (N_D.obj L) ≫
        G'.map ((T_C'.obj (N_C.obj X)).map (α.hom.app L) ≫ (m_C.inv.app X).app (F.obj L)) ≫
        inv ((mateEquiv adj adj' α.hom).app ((T_C.obj X).obj (F.obj L))) ≫
        N_D.map (inv (((adj.rightAdjointProjectionMap φ).app X).app L) ≫ (T_D.map τ).app L) ≫
        (m_D.hom.app I).app L =
      (T_D'.map (inv ((mateEquiv adj adj' α.hom).app X) ≫ N_D.map τ)).app (N_D.obj L) := by
  have h := adj.map_rightAdjointProjectionMap_comp_mateEquiv adj' H X L
  rw [← cancel_epi ((m_D.hom.app (G.obj X)).app L ≫
    (T_D'.map ((mateEquiv adj adj' α.hom).app X)).app (N_D.obj L))]
  simp only [Category.assoc]
  rw [← reassoc_of% h]
  have hm := NatTrans.congr_app (m_D.hom.naturality τ) L
  dsimp at hm
  have he : G'.map ((m_C.hom.app X).app (F.obj L) ≫ (T_C'.obj (N_C.obj X)).map (α.inv.app L)) ≫
      G'.map ((T_C'.obj (N_C.obj X)).map (α.hom.app L) ≫ (m_C.inv.app X).app (F.obj L)) =
        𝟙 _ := by
    rw [← G'.map_comp]
    simp [← Functor.map_comp_assoc]
  rw [reassoc_of% he, IsIso.hom_inv_id_assoc, ← N_D.map_comp_assoc, IsIso.hom_inv_id_assoc, hm, ← NatTrans.comp_app,
    ← T_D'.map_comp, IsIso.hom_inv_id_assoc]


/-- **Transport of representing pairs.** Let `ε : G Y ⟶ Z` be such that `γ ↦ G γ ≫ ε` is a
bijection on morphisms `N ⟶ Y`. If `N_C` is bijective on morphisms `N ⟶ Y`, `N_D` is bijective on
morphisms `G N ⟶ Z` and the base change map `β` (the mate of `α`) is invertible at `N` and at
`Y`, then `γ ↦ G' γ ≫ G' e⁻¹ ≫ β_Y⁻¹ ≫ N_D ε` is a bijection on morphisms `N_C N ⟶ Y'`, for any
isomorphism `e : N_C Y ≅ Y'`. -/
lemma bijective_map_comp_inv_mateEquiv_comp_map {N Y : C} {Z : D} (ε : G.obj Y ⟶ Z) {Y' : C'}
    (e : N_C.obj Y ≅ Y') (hε : Function.Bijective fun γ : N ⟶ Y ↦ G.map γ ≫ ε)
    (hC : Function.Bijective (N_C.map : (N ⟶ Y) → _))
    (hD : Function.Bijective (N_D.map : (G.obj N ⟶ Z) → _))
    [IsIso ((mateEquiv adj adj' α.hom).app N)] [IsIso ((mateEquiv adj adj' α.hom).app Y)] :
    Function.Bijective fun γ : N_C.obj N ⟶ Y' ↦
      G'.map γ ≫ G'.map e.inv ≫ inv ((mateEquiv adj adj' α.hom).app Y) ≫ N_D.map ε := by
  have h : (fun γ : N_C.obj N ⟶ Y' ↦
      G'.map γ ≫ G'.map e.inv ≫ inv ((mateEquiv adj adj' α.hom).app Y) ≫ N_D.map ε) ∘
        (e.homToEquiv ∘ N_C.map) =
      (asIso ((mateEquiv adj adj' α.hom).app N)).homFromEquiv ∘ N_D.map ∘
        fun γ : N ⟶ Y ↦ G.map γ ≫ ε := by
    funext γ
    have hβ := (mateEquiv adj adj' α.hom).naturality γ
    dsimp at hβ ⊢
    rw [← Functor.map_comp_assoc, Category.assoc, e.hom_inv_id, Category.comp_id,
      Iso.homFromEquiv_apply, asIso_inv, IsIso.eq_inv_comp, ← reassoc_of% hβ,
      IsIso.hom_inv_id_assoc, Functor.map_comp]
  exact (Function.Bijective.of_comp_iff _ (e.homToEquiv.bijective.comp hC)).mp
    (h ▸ (Equiv.bijective _).comp (hD.comp hε))

end TraceCounit


section Monoidal

open MonoidalCategory

variable {C D : Type*} [Category* C] [Category* D] [instD : MonoidalCategory D]

/-- Let `F ⊣ G` be an adjunction whose counit at `K` is a trace counit
`F (G K) ≅ F Y ⟶ F T ⊗ K ⟶ 𝟙 ⊗ K ≅ K`, built from the inverse of a map `π : F T ⊗ K ⟶ F Y`, a
trace `F T ⟶ F' T ⟶ 𝟙` through an isomorphism `ρ : F ≅ F'` and the left unitor. If `π`
corresponds to `π' : F' T ⊗ K ⟶ F' Y` under `ρ`, then `γ ↦ F' γ ≫ π'⁻¹ ≫ (t ▷ K)` is a bijection
on morphisms `N ⟶ Y`. -/
lemma bijective_map_comp_inv_comp_whiskerRight_of_counit_eq {F F' : C ⥤ D} {G : D ⥤ C}
    (adj : F ⊣ G) (ρ : F ≅ F') {T Y : C} {K : D} (e : G.obj K ≅ Y)
    (π : F.obj T ⊗ K ⟶ F.obj Y) [hπ₀ : IsIso π] (π' : F'.obj T ⊗ K ⟶ F'.obj Y)
    [hπ'₀ : IsIso π']
    (hπ : π ≫ ρ.hom.app Y = ρ.hom.app T ▷ K ≫ π') {t₀ : F.obj T ⟶ 𝟙_ D} (t : F'.obj T ⟶ 𝟙_ D)
    (ht : t₀ = ρ.hom.app T ≫ t)
    (hε : adj.counit.app K = F.map e.hom ≫ inv π ≫ t₀ ▷ K ≫ (λ_ K).hom)
    (N : C) :
    Function.Bijective fun γ : N ⟶ Y ↦ F'.map γ ≫ inv π' ≫ t ▷ K := by
  have h : (fun γ : N ⟶ Y ↦ F'.map γ ≫ inv π' ≫ t ▷ K) =
      (Iso.homCongr (ρ.app N) (λ_ K).symm) ∘ (adj.homEquiv N K).symm ∘ e.symm.homToEquiv := by
    funext γ
    have hπ' : inv π ≫ ρ.hom.app T ▷ K = ρ.hom.app Y ≫ inv π' := by
      rw [IsIso.inv_comp_eq, reassoc_of% hπ, IsIso.hom_inv_id, Category.comp_id]
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.homToEquiv_apply, Iso.symm_hom,
      homEquiv_counit, hε, ht, Iso.app_inv, Iso.symm_hom, comp_whiskerRight, Category.assoc,
      Iso.hom_inv_id, Category.comp_id, ← F.map_comp_assoc, Iso.inv_hom_id, reassoc_of% hπ']
    rw [← ρ.inv.naturality_assoc, Iso.inv_hom_id_app_assoc]
  rw [h]
  exact (Equiv.bijective _).comp ((Equiv.bijective _).comp (Equiv.bijective _))

end Monoidal

end CategoryTheory.Adjunction
